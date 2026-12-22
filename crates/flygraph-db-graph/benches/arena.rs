#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::env;
use std::fs;
use std::hint::black_box;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use flygraph_core::{
    Change as CoreChange, ClaimRow as CoreClaim, EdgeRow as CoreEdge, EventId as CoreEventId,
    GraphStore as CoreStore, NodeRow as CoreNode,
};
use flygraph_db::{Durability, EventLog};
use flygraph_db_graph::{
    Change, ClaimRow, EdgeRow, EventId, GraphReader, GraphStore, NodeRow, WriteOp, encode_graph_op,
};

#[path = "arena/sqlite_fullsync.rs"]
mod sqlite_fullsync;

use sqlite_fullsync::FullSyncStore;

const DEFAULT_EVENTS: u64 = 10_000;
const DEFAULT_SEGMENT_BYTES: u64 = 67_108_864;
const DEFAULT_TAIL: u64 = 500;
const DEFAULT_WORKERS: u64 = 4;
const DEFAULT_SEED: u64 = 0x00C0_FFEE_F17A_2026;
const DEFAULT_READ_ITERS: u64 = 200;
const DEFAULT_DURABLE_CAP: u64 = 2_000;
const KIND_COUNT: usize = 50;
const NODE_KIND: &str = "kind00";
const EDGE_KIND: &str = "kind10";
const CLAIM_HORIZON: i64 = 10_000_000;
const QUERY_NOW_PAD: i64 = 1;
const POINT_QUERIES: [&str; 8] = [
    "last_recorded_at",
    "active_node",
    "active_edge",
    "active_lease",
    "edges_from",
    "edges_to",
    "node_history",
    "claim_history",
];
const VIEW_QUERIES: [&str; 7] = [
    "vocabulary",
    "active_nodes",
    "active_edges",
    "active_claims",
    "nodes_by_kinds",
    "unclaimed_nodes",
    "events_after",
];

#[derive(Clone)]
struct Config {
    events: u64,
    segment_bytes: u64,
    tail_events: u64,
    workers: u64,
    seed: u64,
    json: Option<PathBuf>,
    worker: bool,
    role: String,
    engine: String,
    dir: PathBuf,
    ops: u64,
    wid: u64,
    durable_events: u64,
    read_iters: u64,
    view_iters: u64,
    phase_timeout_secs: u64,
    durable_events_set: bool,
    read_iters_set: bool,
    view_iters_set: bool,
    phase_timeout_set: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EngineKind {
    Fg,
    Core,
    CoreFullSync,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tier {
    DurableSingle,
    BufferedSync,
    InMemory,
}

#[derive(Clone)]
enum Op {
    AddKind {
        now: i64,
        kind: String,
    },
    RecordNode {
        now: i64,
        node_id: String,
        kind: String,
        value: Option<String>,
    },
    RecordEdge {
        now: i64,
        edge_id: String,
        src: String,
        dst: String,
        kind: String,
    },
    AcquireClaim {
        now: i64,
        node_id: String,
        holder: String,
        expires_at: i64,
        claim_id: String,
        claim_uuid: flygraph_core::Uuid,
    },
    TransferClaim {
        now: i64,
        old_claim_id: String,
        old_claim_uuid: flygraph_core::Uuid,
        new_holder: String,
        new_expires_at: i64,
        new_claim_id: String,
        new_claim_uuid: flygraph_core::Uuid,
    },
    RetireClaim {
        now: i64,
        claim_id: String,
        claim_uuid: flygraph_core::Uuid,
    },
    RetireNode {
        now: i64,
        node_id: String,
    },
}

enum Engine {
    Fg(GraphStore),
    Core(CoreHandle),
}

enum CoreHandle {
    Default(CoreStore),
    FullSync(FullSyncStore),
}

struct Rng {
    state: u64,
}

struct Sample {
    lat_ns: Vec<u64>,
    elapsed_ns: u64,
    ops: u64,
    timed_out: bool,
}

struct QueryMeans {
    names: Vec<&'static str>,
    fg_ns: Vec<u64>,
    core_ns: Vec<u64>,
    fg_n: Vec<u64>,
    core_n: Vec<u64>,
}

struct ReadPass {
    sample: Sample,
    means: QueryMeans,
}

struct Fixture {
    fg_paths: Paths,
    core_paths: Paths,
    ops: Vec<Op>,
}

struct Stats {
    p50: u64,
    p95: u64,
    p99: u64,
    p999: u64,
    ops_per_s: f64,
}

struct Row {
    workload: String,
    tier: String,
    fg: Stats,
    core: Stats,
    speedup: f64,
    fg_disk: u64,
    core_disk: u64,
    parity: Parity,
    extra: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Parity {
    Pass,
    Skip,
    Fail,
}

impl Parity {
    fn label(self) -> &'static str {
        match self {
            Parity::Pass => "PASS",
            Parity::Skip => "SKIP",
            Parity::Fail => "FAIL",
        }
    }

    fn from_ok(ok: bool) -> Self {
        if ok { Parity::Pass } else { Parity::Fail }
    }
}

struct Report {
    rows: Vec<Row>,
}

struct World {
    nodes: Vec<String>,
    node_kinds: Vec<Vec<String>>,
    node_pos: HashMap<String, usize>,
    unclaimed: Vec<String>,
    unclaimed_pos: HashMap<String, usize>,
    claimed: Vec<String>,
    claimed_pos: HashMap<String, usize>,
    claims: Vec<(String, String)>,
    claim_pos: HashMap<String, usize>,
    node_claim: HashMap<String, String>,
    next_node: u64,
    next_edge: u64,
    next_claim: u64,
    now: i64,
}

struct Paths {
    fg: PathBuf,
    core: PathBuf,
}

struct TempDirGuard {
    path: PathBuf,
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
        cleanup_arena_root();
    }
}

fn arena_root() -> &'static Mutex<Option<PathBuf>> {
    static ROOT: OnceLock<Mutex<Option<PathBuf>>> = OnceLock::new();
    ROOT.get_or_init(|| Mutex::new(None))
}

fn set_arena_root(path: PathBuf) {
    if let Ok(mut slot) = arena_root().lock() {
        *slot = Some(path);
    }
}

fn cleanup_arena_root() {
    if let Ok(mut slot) = arena_root().lock()
        && let Some(path) = slot.take()
    {
        let _ = fs::remove_dir_all(path);
    }
}

fn die(msg: &str) -> ! {
    cleanup_arena_root();
    eprintln!("{msg}");
    process::exit(1);
}

fn must<T, E: std::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(err) => die(&format!("{err:?}")),
    }
}

fn arena_clock() -> &'static Instant {
    static CLOCK: OnceLock<Instant> = OnceLock::new();
    CLOCK.get_or_init(Instant::now)
}

fn start_arena_clock() {
    let _ = arena_clock();
}

fn progress(msg: &str) {
    let elapsed = arena_clock().elapsed().as_secs_f64();
    eprintln!("[arena {elapsed:7.1}s] {msg}");
    let _ = io::stderr().flush();
}

fn phase_deadline(cfg: &Config) -> Instant {
    Instant::now() + Duration::from_secs(cfg.phase_timeout_secs.max(1))
}

fn phase_expired(deadline: Instant) -> bool {
    Instant::now() >= deadline
}

fn engine_tag(kind: EngineKind) -> &'static str {
    match kind {
        EngineKind::Fg => "fg",
        EngineKind::Core => "core",
        EngineKind::CoreFullSync => "corefs",
    }
}

fn heartbeat_due(done: u64, total: u64, next_pct: &mut u64) -> bool {
    if total == 0 {
        return false;
    }
    let pct = done.saturating_mul(100) / total;
    if pct >= *next_pct && *next_pct <= 75 {
        *next_pct += 25;
        true
    } else {
        false
    }
}

fn timeout_suffix(timed_out: bool) -> &'static str {
    if timed_out { " TIMEOUT" } else { "" }
}

fn extra_with_timeout(extra: String, timed_out: bool) -> String {
    if !timed_out {
        extra
    } else if extra.is_empty() {
        "TIMEOUT".into()
    } else {
        format!("{extra} TIMEOUT")
    }
}

fn extra_timeout_ops(extra: String, timed_out: bool, fg_ops: u64, core_ops: u64) -> String {
    let extra = extra_with_timeout(extra, timed_out);
    if timed_out {
        format!("{extra} ops fg={fg_ops} core={core_ops}")
    } else {
        extra
    }
}

fn skip_parity() -> Parity {
    progress("parity skipped after TIMEOUT");
    Parity::Skip
}

fn overall_parity(report: &Report) -> Parity {
    if report.rows.iter().any(|row| row.parity == Parity::Fail) {
        Parity::Fail
    } else if report.rows.iter().any(|row| row.parity == Parity::Skip) {
        Parity::Skip
    } else {
        Parity::Pass
    }
}

fn main() {
    let cfg = parse_args();
    if cfg.worker {
        run_worker(&cfg);
        return;
    }
    start_arena_clock();
    print_banner(&cfg);
    progress("arena start");
    let mut report = Report { rows: Vec::new() };
    let root = fresh_root("arena");
    set_arena_root(root.clone());
    let _guard = TempDirGuard { path: root.clone() };
    run_w1(&cfg, &root, &mut report);
    run_w2(&cfg, &root, &mut report);
    run_w3(&cfg, &root, &mut report);
    let fixture = run_w4(&cfg, &root, &mut report);
    run_w5(&cfg, &root, &mut report);
    run_w6(&cfg, &fixture, &mut report);
    let rss = rss_bytes();
    run_fullsync_durable(&cfg, &root, &mut report);
    print_scorecard(&report);
    if let Some(path) = &cfg.json {
        write_json(path, &cfg, &report, rss);
    }
    cleanup_arena_root();
    progress("arena done");
    let parity = overall_parity(&report);
    println!("parity {}", parity.label());
    if parity == Parity::Fail {
        process::exit(1);
    }
}

fn default_config() -> Config {
    Config {
        events: DEFAULT_EVENTS,
        segment_bytes: DEFAULT_SEGMENT_BYTES,
        tail_events: DEFAULT_TAIL,
        workers: DEFAULT_WORKERS,
        seed: DEFAULT_SEED,
        json: None,
        worker: false,
        role: String::new(),
        engine: String::new(),
        dir: PathBuf::new(),
        ops: 0,
        wid: 0,
        durable_events: DEFAULT_DURABLE_CAP,
        read_iters: DEFAULT_READ_ITERS,
        view_iters: 30,
        phase_timeout_secs: 60,
        durable_events_set: false,
        read_iters_set: false,
        view_iters_set: false,
        phase_timeout_set: false,
    }
}

fn parse_args() -> Config {
    let mut cfg = default_config();
    let args: Vec<String> = env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        i = apply_arg(&mut cfg, &args, i);
    }
    finalize_config(&mut cfg);
    cfg
}

fn finalize_config(cfg: &mut Config) {
    if !cfg.durable_events_set {
        cfg.durable_events = cfg.events.min(DEFAULT_DURABLE_CAP);
    }
    if !cfg.read_iters_set {
        cfg.read_iters = DEFAULT_READ_ITERS;
    }
    if !cfg.view_iters_set {
        cfg.view_iters = if cfg.events >= 10_000 { 10 } else { 30 };
    }
    if !cfg.phase_timeout_set {
        cfg.phase_timeout_secs = default_phase_timeout(cfg.events);
    }
    if cfg.phase_timeout_secs == 0 {
        cfg.phase_timeout_secs = 1;
    }
}

fn default_phase_timeout(events: u64) -> u64 {
    if events <= 1_000 {
        30
    } else if events <= 10_000 {
        60
    } else {
        120
    }
}

fn apply_arg(cfg: &mut Config, args: &[String], i: usize) -> usize {
    let key = args[i].as_str();
    if key == "--worker" {
        cfg.worker = true;
        return i + 1;
    }
    if key == "--bench" {
        return i + 1;
    }
    let Some(val) = args.get(i + 1) else {
        die(&format!("missing value for {key}"));
    };
    apply_valued(cfg, key, val);
    i + 2
}

fn apply_valued(cfg: &mut Config, key: &str, val: &str) {
    match key {
        "--events" => cfg.events = parse_u64(val, key),
        "--segment-bytes" => cfg.segment_bytes = parse_u64(val, key),
        "--tail-events" => cfg.tail_events = parse_u64(val, key),
        "--workers" => cfg.workers = parse_u64(val, key),
        "--seed" => cfg.seed = parse_u64(val, key),
        "--durable-events" => {
            cfg.durable_events = parse_u64(val, key);
            cfg.durable_events_set = true;
        }
        "--read-iters" => {
            cfg.read_iters = parse_u64(val, key);
            cfg.read_iters_set = true;
        }
        "--view-iters" => {
            cfg.view_iters = parse_u64(val, key);
            cfg.view_iters_set = true;
        }
        "--phase-timeout-secs" => {
            cfg.phase_timeout_secs = parse_u64(val, key);
            cfg.phase_timeout_set = true;
        }
        "--json" => cfg.json = Some(PathBuf::from(val)),
        "--role" => cfg.role = val.to_string(),
        "--engine" => cfg.engine = val.to_string(),
        "--dir" => cfg.dir = PathBuf::from(val),
        "--ops" => cfg.ops = parse_u64(val, key),
        "--wid" => cfg.wid = parse_u64(val, key),
        other => die(&format!("unknown flag {other}")),
    }
}

fn parse_u64(val: &str, key: &str) -> u64 {
    match val.parse::<u64>() {
        Ok(n) => n,
        Err(_) => die(&format!("invalid {key} value {val}")),
    }
}

fn apple_os() -> bool {
    matches!(env::consts::OS, "macos" | "ios")
}

fn fg_sync_method() -> &'static str {
    if apple_os() {
        "fcntl_F_FULLFSYNC"
    } else if env::consts::OS == "linux" {
        "fdatasync"
    } else {
        "platform_sync_data"
    }
}

fn sqlite_sync_method() -> &'static str {
    if apple_os() {
        "fsync"
    } else if env::consts::OS == "linux" {
        "fdatasync"
    } else {
        "platform_default"
    }
}

fn like_for_like_durable() -> bool {
    env::consts::OS == "linux"
}

fn comparison_label() -> &'static str {
    if apple_os() {
        "comparison=default_sqlite fullfsync=OFF sqlite_sync=fsync fg_sync=F_FULLFSYNC like_for_like=no"
    } else if env::consts::OS == "linux" {
        "comparison=default_sqlite sqlite_sync=fdatasync fg_sync=fdatasync like_for_like=yes"
    } else {
        "comparison=default_sqlite"
    }
}

fn fullsync_comparison_label() -> &'static str {
    if apple_os() {
        "comparison=sqlite_fullfsync fullfsync=ON checkpoint_fullfsync=ON sqlite_sync=F_FULLFSYNC fg_sync=F_FULLFSYNC like_for_like=yes"
    } else if env::consts::OS == "linux" {
        "comparison=sqlite_fullfsync fullfsync=ON checkpoint_fullfsync=ON sqlite_sync=fdatasync fg_sync=fdatasync like_for_like=yes fullfsync_has_effect=no"
    } else {
        "comparison=sqlite_fullfsync"
    }
}

fn fullfsync_platform_note() -> &'static str {
    if env::consts::OS == "linux" {
        "PRAGMA fullfsync has no effect on Linux."
    } else if apple_os() {
        "On macOS, PRAGMA fullfsync=ON makes SQLite use F_FULLFSYNC."
    } else {
        "PRAGMA fullfsync changes the sync call only on platforms that support F_FULLFSYNC."
    }
}

fn sqlite_fullsync_method() -> &'static str {
    if apple_os() {
        "fcntl_F_FULLFSYNC"
    } else if env::consts::OS == "linux" {
        "fdatasync"
    } else {
        "platform_default"
    }
}

fn like_for_like_durable_fullsync() -> bool {
    apple_os() || env::consts::OS == "linux"
}

fn workload_note() -> &'static str {
    "PR #16 changed the generated operation sequence (swap_remove in World), so runs before and after it are not op-for-op identical"
}

fn like_for_like_note() -> &'static str {
    "durable_single keeps the default SQLite result so earlier runs stay comparable. On macOS that default is PRAGMA fullfsync=OFF with fsync, which is not like-for-like with flygraph-db F_FULLFSYNC. The harness also reports a second SQLite durable result with PRAGMA fullfsync=ON and PRAGMA checkpoint_fullfsync=ON. The harness reads those pragmas back and stops if they did not take effect. On macOS that second result uses F_FULLFSYNC, like flygraph-db. On Linux both engines use fdatasync, and PRAGMA fullfsync has no effect, so a Linux difference between the default SQLite result and the fullfsync SQLite result is not meaningful."
}

fn sync_disclosure() -> String {
    let os = env::consts::OS;
    format!(
        "Durability disclosure ({os}): flygraph-db EventLog Durability::Full calls File::sync_data(). \
         On macOS, Rust 1.89 and 1.100.1 File::sync_data issue fcntl F_FULLFSYNC. On Linux, Rust 1.89 \
         and 1.100.1 File::sync_data issue fdatasync. flygraph-core 1.1.0 opens bundled SQLite 3.55.0 \
         in WAL mode with PRAGMA synchronous=FULL and leaves default PRAGMA fullfsync=OFF. On macOS \
         that SQLite default issues fsync, which moves data to the drive without flushing the drive \
         cache; F_FULLFSYNC asks the drive to flush that cache. On Linux that SQLite default issues \
         fdatasync. Tier 1 durable_single is production defaults: flygraph-db-graph Durability::Full \
         vs flygraph-core 1.1.0 WAL+synchronous=FULL with SQLite default PRAGMA fullfsync=OFF. {like} \
         Durable write workloads that time SQLite FULL commits also report a matching SQLite \
         fullfsync result: W1 durable_single, W1 buffered_sync, W3 durable_single, and W5. {fs} \
         Tier 2 compares flygraph-db-graph buffered writes plus a final sync against the same default \
         SQLite FULL reference to show flush cost; GraphStore public open currently records through \
         EventLog Durability::Full and does not export set_durability/sync, so Tier 2 GraphStore \
         writes stay Full-durable on the GraphStore API. The harness times Tier 2 flygraph-db-graph \
         writes through EventLog Durability::Buffered plus a final sync of identical encoded graph \
         ops. Tier 3 is open_in_memory on both engines. GraphStore also opens EventLog at the 64 MiB \
         default segment size; --segment-bytes is recorded in meta.",
        fs = fullfsync_platform_note(),
        like = like_for_like_note()
    )
}

fn print_banner(cfg: &Config) {
    println!("flygraph head-to-head arena");
    println!("{}", sync_disclosure());
    println!("{}", comparison_label());
    println!("{}", fullsync_comparison_label());
    println!("{}", fullfsync_platform_note());
    println!("{}", workload_note());
    println!(
        "events={} durable_events={} read_iters={} view_iters={} phase_timeout_secs={} segment_bytes={} tail_events={} workers={} seed={}",
        cfg.events,
        cfg.durable_events,
        cfg.read_iters,
        cfg.view_iters,
        cfg.phase_timeout_secs,
        cfg.segment_bytes,
        cfg.tail_events,
        cfg.workers,
        cfg.seed
    );
}

impl Rng {
    fn new(seed: u64) -> Self {
        let state = if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        };
        Self { state }
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    fn usize(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }

    fn pct(&mut self) -> u64 {
        self.next_u64() % 100
    }
}

fn kind_name(i: usize) -> String {
    format!("kind{i:02}")
}

fn claim_id_at(n: u64) -> String {
    format!("00000000-0000-4000-8000-{n:012x}")
}

fn parsed_claim(n: u64) -> (String, flygraph_core::Uuid) {
    let claim_id = claim_id_at(n);
    let claim_uuid = parse_uuid(&claim_id);
    (claim_id, claim_uuid)
}

fn parse_uuid(text: &str) -> flygraph_core::Uuid {
    match flygraph_core::Uuid::parse_str(text) {
        Ok(id) => id,
        Err(err) => die(&format!("claim id {text}: {err}")),
    }
}

fn seed_ops() -> Vec<Op> {
    let mut ops = Vec::new();
    for i in 0..KIND_COUNT {
        ops.push(Op::AddKind {
            now: 1 + i as i64,
            kind: kind_name(i),
        });
    }
    ops
}

fn swap_remove_id(
    ids: &mut Vec<String>,
    pos: &mut HashMap<String, usize>,
    idx: usize,
) -> Option<String> {
    let last = ids.len().checked_sub(1)?;
    if idx > last {
        return None;
    }
    ids.swap(idx, last);
    let removed = ids.pop()?;
    pos.remove(&removed);
    if idx < ids.len()
        && let Some(moved) = ids.get(idx)
    {
        pos.insert(moved.clone(), idx);
    }
    Some(removed)
}

fn push_id(ids: &mut Vec<String>, pos: &mut HashMap<String, usize>, id: String) {
    pos.insert(id.clone(), ids.len());
    ids.push(id);
}

impl World {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            node_kinds: Vec::new(),
            node_pos: HashMap::new(),
            unclaimed: Vec::new(),
            unclaimed_pos: HashMap::new(),
            claimed: Vec::new(),
            claimed_pos: HashMap::new(),
            claims: Vec::new(),
            claim_pos: HashMap::new(),
            node_claim: HashMap::new(),
            next_node: 0,
            next_edge: 0,
            next_claim: 1,
            now: 100,
        }
    }

    fn tick(&mut self) -> i64 {
        self.now += 1;
        self.now
    }

    fn add_node(&mut self, node_id: String, kinds: Vec<String>) {
        self.node_pos.insert(node_id.clone(), self.nodes.len());
        self.nodes.push(node_id.clone());
        self.node_kinds.push(kinds);
        push_id(&mut self.unclaimed, &mut self.unclaimed_pos, node_id);
    }

    fn swap_remove_node(&mut self, idx: usize) -> Option<String> {
        let last = self.nodes.len().checked_sub(1)?;
        if idx > last {
            return None;
        }
        self.nodes.swap(idx, last);
        self.node_kinds.swap(idx, last);
        let node_id = self.nodes.pop()?;
        self.node_kinds.pop();
        self.node_pos.remove(&node_id);
        if idx < self.nodes.len()
            && let Some(moved) = self.nodes.get(idx)
        {
            self.node_pos.insert(moved.clone(), idx);
        }
        Some(node_id)
    }

    fn swap_remove_claim(&mut self, idx: usize) -> Option<(String, String)> {
        let last = self.claims.len().checked_sub(1)?;
        if idx > last {
            return None;
        }
        self.claims.swap(idx, last);
        let removed = self.claims.pop()?;
        self.claim_pos.remove(&removed.0);
        if idx < self.claims.len()
            && let Some((moved_id, _)) = self.claims.get(idx)
        {
            self.claim_pos.insert(moved_id.clone(), idx);
        }
        Some(removed)
    }

    fn bind_claim(&mut self, claim_id: String, node_id: String) {
        if let Some(idx) = self.unclaimed_pos.get(&node_id).copied() {
            swap_remove_id(&mut self.unclaimed, &mut self.unclaimed_pos, idx);
        }
        push_id(&mut self.claimed, &mut self.claimed_pos, node_id.clone());
        self.claim_pos.insert(claim_id.clone(), self.claims.len());
        self.node_claim.insert(node_id.clone(), claim_id.clone());
        self.claims.push((claim_id, node_id));
    }

    fn release_claim_at(&mut self, idx: usize) -> Option<(String, String)> {
        let (claim_id, node_id) = self.swap_remove_claim(idx)?;
        self.node_claim.remove(&node_id);
        if let Some(cidx) = self.claimed_pos.get(&node_id).copied() {
            swap_remove_id(&mut self.claimed, &mut self.claimed_pos, cidx);
        }
        Some((claim_id, node_id))
    }

    fn drop_claim_for_node(&mut self, node_id: &str) {
        let Some(claim_id) = self.node_claim.get(node_id).cloned() else {
            return;
        };
        if let Some(idx) = self.claim_pos.get(&claim_id).copied() {
            let _ = self.release_claim_at(idx);
        }
    }

    fn drop_node(&mut self, node_id: &str) {
        self.drop_claim_for_node(node_id);
        if let Some(idx) = self.unclaimed_pos.get(node_id).copied() {
            swap_remove_id(&mut self.unclaimed, &mut self.unclaimed_pos, idx);
        }
        if let Some(idx) = self.node_pos.get(node_id).copied() {
            self.swap_remove_node(idx);
        }
    }
}

fn generate_w1(seed: u64, events: u64) -> Vec<Op> {
    let mut rng = Rng::new(seed);
    let mut world = World::new();
    let mut ops = seed_ops();
    world.now = 1 + KIND_COUNT as i64;
    for _ in 0..events {
        ops.push(next_w1_op(&mut rng, &mut world));
    }
    ops
}

fn timed_generate(label: &str, seed: u64, events: u64) -> Vec<Op> {
    let start = Instant::now();
    let ops = generate_w1(seed, events);
    progress(&format!(
        "{label} fixture generated in {} ms",
        start.elapsed().as_millis()
    ));
    ops
}

fn next_w1_op(rng: &mut Rng, world: &mut World) -> Op {
    let roll = rng.pct();
    if roll < 40 {
        return op_record_node(rng, world);
    }
    if roll < 65 {
        return op_record_edge(rng, world);
    }
    if roll < 80 {
        return op_acquire(rng, world);
    }
    if roll < 90 {
        return op_transfer(rng, world);
    }
    op_retire(rng, world)
}

fn op_record_node(rng: &mut Rng, world: &mut World) -> Op {
    let now = world.tick();
    if world.nodes.is_empty() || rng.pct() < 60 {
        return new_node(rng, world, now);
    }
    let idx = rng.usize(world.nodes.len());
    let node_id = world.nodes[idx].clone();
    let kind = extra_kind(rng, &world.node_kinds[idx]);
    if !world.node_kinds[idx].iter().any(|k| k == &kind) {
        world.node_kinds[idx].push(kind.clone());
    }
    Op::RecordNode {
        now,
        node_id,
        kind,
        value: Some(format!("v{}", rng.next_u64() % 1000)),
    }
}

fn new_node(rng: &mut Rng, world: &mut World, now: i64) -> Op {
    let node_id = format!("n{}", world.next_node);
    world.next_node += 1;
    world.add_node(node_id.clone(), vec![NODE_KIND.to_string()]);
    Op::RecordNode {
        now,
        node_id,
        kind: NODE_KIND.to_string(),
        value: Some(format!("v{}", rng.next_u64() % 1000)),
    }
}

fn extra_kind(rng: &mut Rng, have: &[String]) -> String {
    let candidate = format!("kind{:02}", 2 + rng.usize(8));
    if have.iter().any(|k| k == NODE_KIND) {
        candidate
    } else {
        NODE_KIND.to_string()
    }
}

fn op_record_edge(rng: &mut Rng, world: &mut World) -> Op {
    if world.nodes.len() < 2 {
        return op_record_node(rng, world);
    }
    let now = world.tick();
    let src_i = rng.usize(world.nodes.len());
    let mut dst_i = rng.usize(world.nodes.len());
    if dst_i == src_i {
        dst_i = (dst_i + 1) % world.nodes.len();
    }
    let edge_id = format!("e{}", world.next_edge);
    world.next_edge += 1;
    let src = world.nodes[src_i].clone();
    let dst = world.nodes[dst_i].clone();
    Op::RecordEdge {
        now,
        edge_id,
        src,
        dst,
        kind: EDGE_KIND.to_string(),
    }
}

fn op_acquire(rng: &mut Rng, world: &mut World) -> Op {
    if world.unclaimed.is_empty() {
        return op_record_node(rng, world);
    }
    let now = world.tick();
    let node_id = world.unclaimed[rng.usize(world.unclaimed.len())].clone();
    let (claim_id, claim_uuid) = parsed_claim(world.next_claim);
    world.next_claim += 1;
    world.bind_claim(claim_id.clone(), node_id.clone());
    Op::AcquireClaim {
        now,
        node_id,
        holder: format!("h{}", rng.usize(8)),
        expires_at: now + CLAIM_HORIZON,
        claim_id,
        claim_uuid,
    }
}

fn op_transfer(rng: &mut Rng, world: &mut World) -> Op {
    if world.claims.is_empty() {
        return op_acquire(rng, world);
    }
    let now = world.tick();
    let idx = rng.usize(world.claims.len());
    let old = world.claims[idx].0.clone();
    let node_id = world.claims[idx].1.clone();
    let old_claim_uuid = parse_uuid(&old);
    let (new_claim_id, new_claim_uuid) = parsed_claim(world.next_claim);
    world.next_claim += 1;
    world.claim_pos.remove(&old);
    world.claims[idx].0 = new_claim_id.clone();
    world.claim_pos.insert(new_claim_id.clone(), idx);
    world.node_claim.insert(node_id, new_claim_id.clone());
    Op::TransferClaim {
        now,
        old_claim_id: old,
        old_claim_uuid,
        new_holder: format!("h{}", rng.usize(8)),
        new_expires_at: now + CLAIM_HORIZON,
        new_claim_id,
        new_claim_uuid,
    }
}

fn op_retire(rng: &mut Rng, world: &mut World) -> Op {
    if !world.claims.is_empty() && (world.nodes.len() < 8 || rng.pct() < 50) {
        return retire_claim(world);
    }
    if world.nodes.len() > 8 {
        return retire_node(rng, world);
    }
    if !world.claims.is_empty() {
        return retire_claim(world);
    }
    op_record_node(rng, world)
}

fn retire_claim(world: &mut World) -> Op {
    let now = world.tick();
    let (claim_id, node_id) = match world.release_claim_at(0) {
        Some(pair) => pair,
        None => die("retire_claim on empty claims"),
    };
    if world.node_pos.contains_key(&node_id) {
        push_id(&mut world.unclaimed, &mut world.unclaimed_pos, node_id);
    }
    let claim_uuid = parse_uuid(&claim_id);
    Op::RetireClaim {
        now,
        claim_id,
        claim_uuid,
    }
}

fn retire_node(rng: &mut Rng, world: &mut World) -> Op {
    let now = world.tick();
    let idx = rng.usize(world.nodes.len());
    let node_id = world.nodes[idx].clone();
    world.drop_node(&node_id);
    Op::RetireNode { now, node_id }
}

fn op_payload_bytes(op: &Op) -> u64 {
    encode_graph_op(&op_to_write(op)).len() as u64
}

fn op_to_write(op: &Op) -> WriteOp {
    match op {
        Op::AddKind { kind, .. } => WriteOp::AddKind { kind: kind.clone() },
        Op::RecordNode {
            node_id,
            kind,
            value,
            ..
        } => WriteOp::RecordNode {
            node_id: node_id.clone(),
            kind: kind.clone(),
            value: value.clone(),
        },
        Op::RecordEdge {
            edge_id,
            src,
            dst,
            kind,
            ..
        } => WriteOp::RecordEdge {
            edge_id: edge_id.clone(),
            src: src.clone(),
            dst: dst.clone(),
            kind: kind.clone(),
        },
        Op::AcquireClaim {
            node_id,
            holder,
            expires_at,
            claim_id,
            ..
        } => WriteOp::AcquireClaim {
            node_id: node_id.clone(),
            holder: holder.clone(),
            expires_at: *expires_at,
            claim_id: claim_id.clone(),
        },
        Op::TransferClaim {
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
            ..
        } => WriteOp::TransferClaim {
            old_claim_id: old_claim_id.clone(),
            new_holder: new_holder.clone(),
            new_expires_at: *new_expires_at,
            new_claim_id: new_claim_id.clone(),
        },
        Op::RetireClaim { claim_id, .. } => WriteOp::RetireClaim {
            claim_id: claim_id.clone(),
        },
        Op::RetireNode { node_id, .. } => WriteOp::RecordNode {
            node_id: node_id.clone(),
            kind: "flygraph:retired".into(),
            value: None,
        },
    }
}

fn logical_bytes(ops: &[Op]) -> u64 {
    ops.iter().map(op_payload_bytes).sum()
}

impl CoreHandle {
    fn open_default(path: PathBuf) -> Result<Self, flygraph_core::StoreError> {
        CoreStore::open(path).map(Self::Default)
    }

    fn open_default_in_memory() -> Result<Self, flygraph_core::StoreError> {
        CoreStore::open_in_memory().map(Self::Default)
    }

    fn open_default_existing(path: PathBuf) -> Result<Self, flygraph_core::StoreError> {
        CoreStore::open_existing(path).map(Self::Default)
    }

    fn open_fullsync(path: PathBuf) -> Result<Self, flygraph_core::StoreError> {
        FullSyncStore::open(path).map(Self::FullSync)
    }

    fn open_fullsync_existing(path: PathBuf) -> Result<Self, flygraph_core::StoreError> {
        FullSyncStore::open_existing(path).map(Self::FullSync)
    }

    fn add_kind(&mut self, now: i64, kind: &str) -> Result<CoreEventId, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.add_kind(now, kind),
            Self::FullSync(store) => store.add_kind(now, kind),
        }
    }

    fn record_node(
        &mut self,
        now: i64,
        node_id: &str,
        kind: &str,
        value: Option<&str>,
    ) -> Result<CoreEventId, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.record_node(now, node_id, kind, value),
            Self::FullSync(store) => store.record_node(now, node_id, kind, value),
        }
    }

    fn record_edge(
        &mut self,
        now: i64,
        edge_id: &str,
        src: &str,
        dst: &str,
        kind: &str,
    ) -> Result<CoreEventId, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.record_edge(now, edge_id, src, dst, kind),
            Self::FullSync(store) => store.record_edge(now, edge_id, src, dst, kind),
        }
    }

    fn retire_node(
        &mut self,
        now: i64,
        node_id: &str,
    ) -> Result<CoreEventId, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.retire_node(now, node_id),
            Self::FullSync(store) => store.retire_node(now, node_id),
        }
    }

    fn acquire_claim(
        &mut self,
        now: i64,
        node_id: &str,
        holder: &str,
        expires_at: i64,
        claim_id: flygraph_core::Uuid,
    ) -> Result<CoreEventId, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.acquire_claim(now, node_id, holder, expires_at, claim_id),
            Self::FullSync(store) => {
                store.acquire_claim(now, node_id, holder, expires_at, claim_id)
            }
        }
    }

    fn retire_claim(
        &mut self,
        now: i64,
        claim_id: flygraph_core::Uuid,
    ) -> Result<CoreEventId, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.retire_claim(now, claim_id),
            Self::FullSync(store) => store.retire_claim(now, claim_id),
        }
    }

    fn transfer_claim(
        &mut self,
        now: i64,
        old_claim_id: flygraph_core::Uuid,
        new_holder: &str,
        new_expires_at: i64,
        new_claim_id: flygraph_core::Uuid,
    ) -> Result<CoreEventId, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => {
                store.transfer_claim(now, old_claim_id, new_holder, new_expires_at, new_claim_id)
            }
            Self::FullSync(store) => {
                store.transfer_claim(now, old_claim_id, new_holder, new_expires_at, new_claim_id)
            }
        }
    }

    fn vocabulary(&self) -> Result<flygraph_core::VocabState, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.vocabulary(),
            Self::FullSync(store) => store.vocabulary(),
        }
    }

    fn active_nodes(&self) -> Result<Vec<CoreNode>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.active_nodes(),
            Self::FullSync(store) => store.active_nodes(),
        }
    }

    fn active_edges(&self) -> Result<Vec<CoreEdge>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.active_edges(),
            Self::FullSync(store) => store.active_edges(),
        }
    }

    fn active_claims(&self, now: i64) -> Result<Vec<CoreClaim>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.active_claims(now),
            Self::FullSync(store) => store.active_claims(now),
        }
    }

    fn last_recorded_at(&self) -> Result<i64, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.last_recorded_at(),
            Self::FullSync(store) => store.last_recorded_at(),
        }
    }

    fn active_node(&self, node_id: &str) -> Result<Vec<CoreNode>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.active_node(node_id),
            Self::FullSync(store) => store.active_node(node_id),
        }
    }

    fn active_edge(&self, edge_id: &str) -> Result<Option<CoreEdge>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.active_edge(edge_id),
            Self::FullSync(store) => store.active_edge(edge_id),
        }
    }

    fn active_lease(
        &self,
        node_id: &str,
        now: i64,
    ) -> Result<Option<CoreClaim>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.active_lease(node_id, now),
            Self::FullSync(store) => store.active_lease(node_id, now),
        }
    }

    fn nodes_by_kinds(
        &self,
        all_of: &[&str],
        none_of: &[&str],
        limit: u32,
    ) -> Result<Vec<CoreNode>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.nodes_by_kinds(all_of, none_of, limit),
            Self::FullSync(store) => store.nodes_by_kinds(all_of, none_of, limit),
        }
    }

    fn unclaimed_nodes(
        &self,
        all_of: &[&str],
        none_of: &[&str],
        now: i64,
        limit: u32,
    ) -> Result<Vec<CoreNode>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.unclaimed_nodes(all_of, none_of, now, limit),
            Self::FullSync(store) => store.unclaimed_nodes(all_of, none_of, now, limit),
        }
    }

    fn edges_from(&self, node_id: &str) -> Result<Vec<CoreEdge>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.edges_from(node_id),
            Self::FullSync(store) => store.edges_from(node_id),
        }
    }

    fn edges_to(&self, node_id: &str) -> Result<Vec<CoreEdge>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.edges_to(node_id),
            Self::FullSync(store) => store.edges_to(node_id),
        }
    }

    fn node_history(
        &self,
        node_id: &str,
    ) -> Result<Vec<flygraph_core::Recorded<CoreNode>>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.node_history(node_id),
            Self::FullSync(store) => store.node_history(node_id),
        }
    }

    fn claim_history(
        &self,
        node_id: &str,
    ) -> Result<Vec<flygraph_core::Recorded<CoreClaim>>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.claim_history(node_id),
            Self::FullSync(store) => store.claim_history(node_id),
        }
    }

    fn events_after(
        &self,
        after: CoreEventId,
        limit: u32,
    ) -> Result<Vec<flygraph_core::Recorded<CoreChange>>, flygraph_core::StoreError> {
        match self {
            Self::Default(store) => store.events_after(after, limit),
            Self::FullSync(store) => store.events_after(after, limit),
        }
    }
}

impl Engine {
    fn open(kind: EngineKind, tier: Tier, paths: &Paths) -> Self {
        match (kind, tier) {
            (EngineKind::Fg, Tier::InMemory) => Engine::Fg(must(GraphStore::open_in_memory())),
            (EngineKind::Core, Tier::InMemory) => {
                Engine::Core(must(CoreHandle::open_default_in_memory()))
            }
            (EngineKind::CoreFullSync, Tier::InMemory) => Engine::Core(must(
                FullSyncStore::open_in_memory().map(CoreHandle::FullSync),
            )),
            (EngineKind::Fg, _) => {
                must(fs::create_dir_all(&paths.fg));
                Engine::Fg(must(GraphStore::open(&paths.fg)))
            }
            (EngineKind::Core, _) => {
                must(fs::create_dir_all(&paths.core));
                Engine::Core(must(CoreHandle::open_default(paths.core.join("graph.db"))))
            }
            (EngineKind::CoreFullSync, _) => {
                must(fs::create_dir_all(&paths.core));
                Engine::Core(must(CoreHandle::open_fullsync(paths.core.join("graph.db"))))
            }
        }
    }

    fn open_existing(kind: EngineKind, paths: &Paths) -> Self {
        match kind {
            EngineKind::Fg => Engine::Fg(must(GraphStore::open_existing(&paths.fg))),
            EngineKind::Core => Engine::Core(must(CoreHandle::open_default_existing(
                paths.core.join("graph.db"),
            ))),
            EngineKind::CoreFullSync => Engine::Core(must(CoreHandle::open_fullsync_existing(
                paths.core.join("graph.db"),
            ))),
        }
    }

    fn apply(&mut self, op: &Op) -> Result<i64, String> {
        match self {
            Engine::Fg(store) => apply_fg(store, op),
            Engine::Core(store) => apply_core(store, op),
        }
    }

    fn apply_ok(&mut self, op: &Op) {
        if let Err(err) = self.apply(op) {
            die(&format!("write failed: {err}"));
        }
    }

    fn last_recorded_at(&mut self) -> i64 {
        match self {
            Engine::Fg(store) => must(store.last_recorded_at()),
            Engine::Core(store) => must(store.last_recorded_at()),
        }
    }

    fn write_snapshot(&mut self) {
        match self {
            Engine::Fg(store) => must(store.write_snapshot()),
            Engine::Core(_) => {}
        }
    }
}

fn apply_fg(store: &mut GraphStore, op: &Op) -> Result<i64, String> {
    let result = match op {
        Op::AddKind { now, kind } => store.add_kind(*now, kind),
        Op::RecordNode {
            now,
            node_id,
            kind,
            value,
        } => store.record_node(*now, node_id, kind, value.as_deref()),
        Op::RecordEdge {
            now,
            edge_id,
            src,
            dst,
            kind,
        } => store.record_edge(*now, edge_id, src, dst, kind),
        Op::AcquireClaim {
            now,
            node_id,
            holder,
            expires_at,
            claim_id,
            ..
        } => store.acquire_claim(*now, node_id, holder, *expires_at, claim_id),
        Op::TransferClaim {
            now,
            old_claim_id,
            new_holder,
            new_expires_at,
            new_claim_id,
            ..
        } => store.transfer_claim(
            *now,
            old_claim_id,
            new_holder,
            *new_expires_at,
            new_claim_id,
        ),
        Op::RetireClaim { now, claim_id, .. } => store.retire_claim(*now, claim_id),
        Op::RetireNode { now, node_id } => store.retire_node(*now, node_id),
    };
    result.map(|id| id.0).map_err(|err| err.to_string())
}

fn apply_core(store: &mut CoreHandle, op: &Op) -> Result<i64, String> {
    let result = match op {
        Op::AddKind { now, kind } => store.add_kind(*now, kind),
        Op::RecordNode {
            now,
            node_id,
            kind,
            value,
        } => store.record_node(*now, node_id, kind, value.as_deref()),
        Op::RecordEdge {
            now,
            edge_id,
            src,
            dst,
            kind,
        } => store.record_edge(*now, edge_id, src, dst, kind),
        Op::AcquireClaim {
            now,
            node_id,
            holder,
            expires_at,
            claim_uuid,
            ..
        } => store.acquire_claim(*now, node_id, holder, *expires_at, *claim_uuid),
        Op::TransferClaim {
            now,
            old_claim_uuid,
            new_holder,
            new_expires_at,
            new_claim_uuid,
            ..
        } => store.transfer_claim(
            *now,
            *old_claim_uuid,
            new_holder,
            *new_expires_at,
            *new_claim_uuid,
        ),
        Op::RetireClaim {
            now, claim_uuid, ..
        } => store.retire_claim(*now, *claim_uuid),
        Op::RetireNode { now, node_id } => store.retire_node(*now, node_id),
    };
    result.map(|id| id.0).map_err(|err| err.to_string())
}

fn apply_all(engine: &mut Engine, ops: &[Op]) {
    for op in ops {
        engine.apply_ok(op);
    }
}

fn op_now(op: &Op) -> i64 {
    match op {
        Op::AddKind { now, .. }
        | Op::RecordNode { now, .. }
        | Op::RecordEdge { now, .. }
        | Op::AcquireClaim { now, .. }
        | Op::TransferClaim { now, .. }
        | Op::RetireClaim { now, .. }
        | Op::RetireNode { now, .. } => *now,
    }
}

fn monotonic_ts(last: Option<i64>, now: i64) -> i64 {
    match last {
        Some(prev) if now < prev => prev,
        _ => now,
    }
}

fn seeded_node_ids(ops: &[Op]) -> Vec<String> {
    let mut ids = Vec::new();
    for op in ops {
        if let Op::RecordNode { node_id, .. } = op
            && !ids.iter().any(|id| id == node_id)
        {
            ids.push(node_id.clone());
        }
        if let Op::RetireNode { node_id, .. } = op {
            ids.retain(|id| id != node_id);
        }
    }
    ids
}

fn nanos_since(start: Instant) -> u64 {
    let n = start.elapsed().as_nanos();
    if n > u128::from(u64::MAX) {
        u64::MAX
    } else {
        n as u64
    }
}

fn time_ops(engine: &mut Engine, ops: &[Op], cfg: &Config, label: &str) -> Sample {
    let mut lat_ns = Vec::with_capacity(ops.len());
    let start = Instant::now();
    let deadline = phase_deadline(cfg);
    let mut timed_out = false;
    let mut next_pct = 25;
    let total = ops.len() as u64;
    let mut done = 0u64;
    for op in ops {
        if phase_expired(deadline) {
            timed_out = true;
            progress(&format!("{label} TIMEOUT after {done} ops"));
            break;
        }
        let t0 = Instant::now();
        engine.apply_ok(op);
        lat_ns.push(nanos_since(t0));
        done += 1;
        if heartbeat_due(done, total, &mut next_pct) {
            progress(&format!(
                "{label} {done}/{total} ({:.0}%)",
                (done * 100) / total.max(1)
            ));
        }
    }
    Sample {
        elapsed_ns: nanos_since(start),
        ops: lat_ns.len() as u64,
        lat_ns,
        timed_out,
    }
}

fn merge_samples(parts: &[Sample]) -> Sample {
    let mut lat_ns = Vec::new();
    let mut elapsed_ns = 0;
    let mut ops = 0;
    let mut timed_out = false;
    for part in parts {
        lat_ns.extend_from_slice(&part.lat_ns);
        elapsed_ns += part.elapsed_ns;
        ops += part.ops;
        timed_out |= part.timed_out;
    }
    Sample {
        lat_ns,
        elapsed_ns,
        ops,
        timed_out,
    }
}

fn stats_of(sample: &Sample) -> Stats {
    let mut sorted = sample.lat_ns.clone();
    sorted.sort_unstable();
    let secs = (sample.elapsed_ns as f64) / 1_000_000_000.0;
    let ops_per_s = if secs > 0.0 {
        (sample.ops as f64) / secs
    } else {
        0.0
    };
    Stats {
        p50: percentile(&sorted, 0.50),
        p95: percentile(&sorted, 0.95),
        p99: percentile(&sorted, 0.99),
        p999: percentile(&sorted, 0.999),
        ops_per_s,
    }
}

fn percentile(sorted: &[u64], p: f64) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let last = sorted.len() - 1;
    let idx = ((p * last as f64).round() as usize).min(last);
    sorted[idx]
}

fn finite_f64(value: f64) -> f64 {
    if value.is_finite() { value } else { 0.0 }
}

fn speedup(fg: &Stats, core: &Stats) -> f64 {
    if fg.ops_per_s > 0.0 && core.ops_per_s > 0.0 {
        return finite_f64(fg.ops_per_s / core.ops_per_s);
    }
    if fg.p50 > 0 && core.p50 > 0 {
        return finite_f64((core.p50 as f64) / (fg.p50 as f64));
    }
    0.0
}

fn empty_stats() -> Stats {
    Stats {
        p50: 0,
        p95: 0,
        p99: 0,
        p999: 0,
        ops_per_s: 0.0,
    }
}

fn fresh_root(tag: &str) -> PathBuf {
    let nanos = match SystemTime::now().duration_since(UNIX_EPOCH) {
        Ok(d) => d.as_nanos(),
        Err(_) => 0,
    };
    let dir = env::temp_dir().join(format!("flygraph-arena-{tag}-{nanos}"));
    must(fs::create_dir_all(&dir));
    dir
}

fn pair_paths(root: &Path, tag: &str) -> Paths {
    let base = root.join(tag);
    must(fs::create_dir_all(&base));
    Paths {
        fg: base.join("fg"),
        core: base.join("core"),
    }
}

fn tier_name(tier: Tier) -> &'static str {
    match tier {
        Tier::DurableSingle => "durable_single",
        Tier::BufferedSync => "buffered_sync",
        Tier::InMemory => "in_memory",
    }
}

fn warmup_count(events: u64) -> u64 {
    events.clamp(1, 32)
}

fn query_now(engine: &mut Engine) -> i64 {
    engine.last_recorded_at() + QUERY_NOW_PAD
}

fn observe(engine: &mut Engine, now: i64) -> Vec<String> {
    match engine {
        Engine::Fg(store) => observe_fg(store, now),
        Engine::Core(store) => observe_core(store, now),
    }
}

fn observe_fg(store: &mut GraphStore, now: i64) -> Vec<String> {
    let mut lines = Vec::new();
    lines.push(format!("clock {}", must(store.last_recorded_at())));
    let vocab = must(store.vocabulary());
    lines.push(format!("vocab {} {:?}", vocab.version, vocab.kinds));
    push_fg_nodes(&mut lines, &must(store.active_nodes()));
    push_fg_edges(&mut lines, &must(store.active_edges()));
    push_fg_claims(&mut lines, &must(store.active_claims(now)));
    push_fg_queries(store, now, &mut lines);
    lines
}

fn observe_core(store: &CoreHandle, now: i64) -> Vec<String> {
    let mut lines = Vec::new();
    lines.push(format!("clock {}", must(store.last_recorded_at())));
    let vocab = must(store.vocabulary());
    lines.push(format!("vocab {} {:?}", vocab.version, vocab.kinds));
    push_core_nodes(&mut lines, &must(store.active_nodes()));
    push_core_edges(&mut lines, &must(store.active_edges()));
    push_core_claims(&mut lines, &must(store.active_claims(now)));
    push_core_queries(store, now, &mut lines);
    lines
}

fn node_line(event_id: i64, node_id: &str, kind: &str, value: &Option<String>) -> String {
    format!("node {event_id} {node_id} {kind} {value:?}")
}

fn edge_line(event_id: i64, edge_id: &str, src: &str, dst: &str, kind: &str) -> String {
    format!("edge {event_id} {edge_id} {src} {dst} {kind}")
}

fn claim_line(
    event_id: i64,
    claim_id: &str,
    node_id: &str,
    holder: &str,
    kind: &str,
    expires_at: i64,
) -> String {
    format!("claim {event_id} {claim_id} {node_id} {holder} {kind} {expires_at}")
}

fn push_fg_nodes(lines: &mut Vec<String>, rows: &[NodeRow]) {
    lines.push(format!("active_nodes {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "[{i}] {}",
            node_line(row.event_id.0, &row.node_id, &row.kind, &row.value)
        ));
    }
}

fn push_core_nodes(lines: &mut Vec<String>, rows: &[CoreNode]) {
    lines.push(format!("active_nodes {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "[{i}] {}",
            node_line(row.event_id.0, &row.node_id, &row.kind, &row.value)
        ));
    }
}

fn push_fg_edges(lines: &mut Vec<String>, rows: &[EdgeRow]) {
    lines.push(format!("active_edges {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "[{i}] {}",
            edge_line(
                row.event_id.0,
                &row.edge_id,
                &row.src_node_id,
                &row.dst_node_id,
                &row.kind
            )
        ));
    }
}

fn push_core_edges(lines: &mut Vec<String>, rows: &[CoreEdge]) {
    lines.push(format!("active_edges {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "[{i}] {}",
            edge_line(
                row.event_id.0,
                &row.edge_id,
                &row.src_node_id,
                &row.dst_node_id,
                &row.kind
            )
        ));
    }
}

fn push_fg_claims(lines: &mut Vec<String>, rows: &[ClaimRow]) {
    lines.push(format!("active_claims {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "[{i}] {}",
            claim_line(
                row.event_id.0,
                &row.claim_id,
                &row.node_id,
                &row.holder,
                &row.kind,
                row.expires_at
            )
        ));
    }
}

fn push_core_claims(lines: &mut Vec<String>, rows: &[CoreClaim]) {
    lines.push(format!("active_claims {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "[{i}] {}",
            claim_line(
                row.event_id.0,
                &row.claim_id.to_string(),
                &row.node_id,
                &row.holder,
                &row.kind,
                row.expires_at
            )
        ));
    }
}

fn sample_ids(engine: &mut Engine) -> (Vec<String>, Vec<String>) {
    match engine {
        Engine::Fg(store) => {
            let nodes = must(store.active_nodes());
            let edges = must(store.active_edges());
            sample_from_fg(&nodes, &edges)
        }
        Engine::Core(store) => {
            let nodes = must(store.active_nodes());
            let edges = must(store.active_edges());
            sample_from_core(&nodes, &edges)
        }
    }
}

fn sample_from_fg(nodes: &[NodeRow], edges: &[EdgeRow]) -> (Vec<String>, Vec<String>) {
    let mut nids: Vec<String> = nodes.iter().map(|n| n.node_id.clone()).collect();
    nids.sort();
    nids.dedup();
    nids.truncate(8);
    let mut eids: Vec<String> = edges.iter().map(|e| e.edge_id.clone()).collect();
    eids.sort();
    eids.truncate(8);
    (nids, eids)
}

fn sample_from_core(nodes: &[CoreNode], edges: &[CoreEdge]) -> (Vec<String>, Vec<String>) {
    let mut nids: Vec<String> = nodes.iter().map(|n| n.node_id.clone()).collect();
    nids.sort();
    nids.dedup();
    nids.truncate(8);
    let mut eids: Vec<String> = edges.iter().map(|e| e.edge_id.clone()).collect();
    eids.sort();
    eids.truncate(8);
    (nids, eids)
}

fn push_fg_queries(store: &mut GraphStore, now: i64, lines: &mut Vec<String>) {
    let (nids, eids) = {
        let nodes = must(store.active_nodes());
        let edges = must(store.active_edges());
        sample_from_fg(&nodes, &edges)
    };
    for nid in &nids {
        push_fg_node_queries(store, nid, now, lines);
    }
    for eid in &eids {
        match must(store.active_edge(eid)) {
            Some(row) => lines.push(format!(
                "active_edge {eid} {}",
                edge_line(
                    row.event_id.0,
                    &row.edge_id,
                    &row.src_node_id,
                    &row.dst_node_id,
                    &row.kind
                )
            )),
            None => lines.push(format!("active_edge {eid} none")),
        }
    }
    push_fg_nodes_named(
        lines,
        "nodes_by_kinds",
        &must(store.nodes_by_kinds(&[NODE_KIND], &[], u32::MAX)),
    );
    push_fg_nodes_named(
        lines,
        "unclaimed_nodes",
        &must(store.unclaimed_nodes(&[], &[], now, u32::MAX)),
    );
    push_fg_events(store, lines);
}

fn push_core_queries(store: &CoreHandle, now: i64, lines: &mut Vec<String>) {
    let (nids, eids) = {
        let nodes = must(store.active_nodes());
        let edges = must(store.active_edges());
        sample_from_core(&nodes, &edges)
    };
    for nid in &nids {
        push_core_node_queries(store, nid, now, lines);
    }
    for eid in &eids {
        match must(store.active_edge(eid)) {
            Some(row) => lines.push(format!(
                "active_edge {eid} {}",
                edge_line(
                    row.event_id.0,
                    &row.edge_id,
                    &row.src_node_id,
                    &row.dst_node_id,
                    &row.kind
                )
            )),
            None => lines.push(format!("active_edge {eid} none")),
        }
    }
    push_core_nodes_named(
        lines,
        "nodes_by_kinds",
        &must(store.nodes_by_kinds(&[NODE_KIND], &[], u32::MAX)),
    );
    push_core_nodes_named(
        lines,
        "unclaimed_nodes",
        &must(store.unclaimed_nodes(&[], &[], now, u32::MAX)),
    );
    push_core_events(store, lines);
}

fn push_fg_nodes_named(lines: &mut Vec<String>, label: &str, rows: &[NodeRow]) {
    lines.push(format!("{label} {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "{label}[{i}] {}",
            node_line(row.event_id.0, &row.node_id, &row.kind, &row.value)
        ));
    }
}

fn push_core_nodes_named(lines: &mut Vec<String>, label: &str, rows: &[CoreNode]) {
    lines.push(format!("{label} {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "{label}[{i}] {}",
            node_line(row.event_id.0, &row.node_id, &row.kind, &row.value)
        ));
    }
}

fn push_fg_edges_named(lines: &mut Vec<String>, label: &str, rows: &[EdgeRow]) {
    lines.push(format!("{label} {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "{label}[{i}] {}",
            edge_line(
                row.event_id.0,
                &row.edge_id,
                &row.src_node_id,
                &row.dst_node_id,
                &row.kind
            )
        ));
    }
}

fn push_core_edges_named(lines: &mut Vec<String>, label: &str, rows: &[CoreEdge]) {
    lines.push(format!("{label} {}", rows.len()));
    for (i, row) in rows.iter().enumerate() {
        lines.push(format!(
            "{label}[{i}] {}",
            edge_line(
                row.event_id.0,
                &row.edge_id,
                &row.src_node_id,
                &row.dst_node_id,
                &row.kind
            )
        ));
    }
}

fn push_fg_node_queries(store: &mut GraphStore, nid: &str, now: i64, lines: &mut Vec<String>) {
    push_fg_nodes_named(
        lines,
        &format!("active_node {nid}"),
        &must(store.active_node(nid)),
    );
    push_fg_edges_named(
        lines,
        &format!("edges_from {nid}"),
        &must(store.edges_from(nid)),
    );
    push_fg_edges_named(
        lines,
        &format!("edges_to {nid}"),
        &must(store.edges_to(nid)),
    );
    match must(store.active_lease(nid, now)) {
        Some(row) => lines.push(format!(
            "lease {nid} {}",
            claim_line(
                row.event_id.0,
                &row.claim_id,
                &row.node_id,
                &row.holder,
                &row.kind,
                row.expires_at
            )
        )),
        None => lines.push(format!("lease {nid} none")),
    }
    for (i, rec) in must(store.node_history(nid)).iter().enumerate() {
        lines.push(format!(
            "nhist[{i}] {} {}",
            rec.recorded_at,
            node_line(
                rec.event_id.0,
                &rec.row.node_id,
                &rec.row.kind,
                &rec.row.value
            )
        ));
    }
    for (i, rec) in must(store.claim_history(nid)).iter().enumerate() {
        lines.push(format!(
            "chist[{i}] {} {}",
            rec.recorded_at,
            claim_line(
                rec.event_id.0,
                &rec.row.claim_id,
                &rec.row.node_id,
                &rec.row.holder,
                &rec.row.kind,
                rec.row.expires_at
            )
        ));
    }
}

fn push_core_node_queries(store: &CoreHandle, nid: &str, now: i64, lines: &mut Vec<String>) {
    push_core_nodes_named(
        lines,
        &format!("active_node {nid}"),
        &must(store.active_node(nid)),
    );
    push_core_edges_named(
        lines,
        &format!("edges_from {nid}"),
        &must(store.edges_from(nid)),
    );
    push_core_edges_named(
        lines,
        &format!("edges_to {nid}"),
        &must(store.edges_to(nid)),
    );
    match must(store.active_lease(nid, now)) {
        Some(row) => lines.push(format!(
            "lease {nid} {}",
            claim_line(
                row.event_id.0,
                &row.claim_id.to_string(),
                &row.node_id,
                &row.holder,
                &row.kind,
                row.expires_at
            )
        )),
        None => lines.push(format!("lease {nid} none")),
    }
    for (i, rec) in must(store.node_history(nid)).iter().enumerate() {
        lines.push(format!(
            "nhist[{i}] {} {}",
            rec.recorded_at,
            node_line(
                rec.event_id.0,
                &rec.row.node_id,
                &rec.row.kind,
                &rec.row.value
            )
        ));
    }
    for (i, rec) in must(store.claim_history(nid)).iter().enumerate() {
        lines.push(format!(
            "chist[{i}] {} {}",
            rec.recorded_at,
            claim_line(
                rec.event_id.0,
                &rec.row.claim_id.to_string(),
                &rec.row.node_id,
                &rec.row.holder,
                &rec.row.kind,
                rec.row.expires_at
            )
        ));
    }
}

fn push_fg_events(store: &mut GraphStore, lines: &mut Vec<String>) {
    for rec in must(store.events_after(EventId(0), u32::MAX)) {
        lines.push(format!(
            "event {} {} {}",
            rec.event_id.0,
            rec.recorded_at,
            fg_change(&rec.row)
        ));
    }
}

fn push_core_events(store: &CoreHandle, lines: &mut Vec<String>) {
    for rec in must(store.events_after(CoreEventId(0), u32::MAX)) {
        lines.push(format!(
            "event {} {} {}",
            rec.event_id.0,
            rec.recorded_at,
            core_change(&rec.row)
        ));
    }
}

fn fg_change(change: &Change) -> String {
    match change {
        Change::Kind(row) => format!("k {} {} {}", row.kind, row.version, row.retired),
        Change::Node(row) => format!("n {} {} {:?}", row.node_id, row.kind, row.value),
        Change::Edge(row) => edge_line(
            row.event_id.0,
            &row.edge_id,
            &row.src_node_id,
            &row.dst_node_id,
            &row.kind,
        ),
        Change::Claim(row) => claim_line(
            row.event_id.0,
            &row.claim_id,
            &row.node_id,
            &row.holder,
            &row.kind,
            row.expires_at,
        ),
        _ => "other".into(),
    }
}

fn core_change(change: &CoreChange) -> String {
    match change {
        CoreChange::Kind(row) => format!("k {} {} {}", row.kind, row.version, row.retired),
        CoreChange::Node(row) => format!("n {} {} {:?}", row.node_id, row.kind, row.value),
        CoreChange::Edge(row) => edge_line(
            row.event_id.0,
            &row.edge_id,
            &row.src_node_id,
            &row.dst_node_id,
            &row.kind,
        ),
        CoreChange::Claim(row) => claim_line(
            row.event_id.0,
            &row.claim_id.to_string(),
            &row.node_id,
            &row.holder,
            &row.kind,
            row.expires_at,
        ),
        _ => "other".into(),
    }
}

fn check_parity(fg: &mut Engine, core: &mut Engine) -> Parity {
    let now = query_now(fg).max(query_now(core));
    let left = observe(fg, now);
    let right = observe(core, now);
    if left == right {
        return Parity::Pass;
    }
    dump_diff(&left, &right);
    Parity::Fail
}

fn dump_diff(left: &[String], right: &[String]) {
    println!("PARITY FAIL");
    println!("flygraph-db-graph lines {}", left.len());
    println!("flygraph-core lines {}", right.len());
    let n = left.len().max(right.len());
    let mut shown = 0;
    for i in 0..n {
        let a = left.get(i).map(String::as_str).unwrap_or("<missing>");
        let b = right.get(i).map(String::as_str).unwrap_or("<missing>");
        if a != b {
            println!("diff {i}: fg={a} core={b}");
            shown += 1;
            if shown >= 32 {
                break;
            }
        }
    }
}

fn dir_bytes(path: &Path) -> u64 {
    if !path.exists() {
        return 0;
    }
    let mut total = 0;
    walk_bytes(path, &mut total);
    total
}

fn walk_bytes(path: &Path, total: &mut u64) {
    let entries = match fs::read_dir(path) {
        Ok(entries) => entries,
        Err(_) => {
            if let Ok(meta) = fs::metadata(path) {
                *total += meta.len();
            }
            return;
        }
    };
    for entry in entries.flatten() {
        let child = entry.path();
        if child.is_dir() {
            walk_bytes(&child, total);
        } else if let Ok(meta) = fs::metadata(&child) {
            *total += meta.len();
        }
    }
}

fn sqlite_bytes(dir: &Path) -> u64 {
    let db = dir.join("graph.db");
    let mut total = file_len(&db);
    total += file_len(&dir.join("graph.db-wal"));
    total += file_len(&dir.join("graph.db-shm"));
    total
}

fn file_len(path: &Path) -> u64 {
    fs::metadata(path).map(|m| m.len()).unwrap_or(0)
}

fn rss_bytes() -> u64 {
    if let Ok(text) = fs::read_to_string("/proc/self/status") {
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("VmRSS:") {
                let kb: u64 = rest
                    .split_whitespace()
                    .next()
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(0);
                return kb * 1024;
            }
        }
    }
    rss_from_ps()
}

fn rss_from_ps() -> u64 {
    let pid = process::id().to_string();
    let Ok(output) = Command::new("ps").args(["-o", "rss=", "-p", &pid]).output() else {
        return 0;
    };
    let text = String::from_utf8_lossy(&output.stdout);
    let kb: u64 = text.trim().parse().unwrap_or(0);
    kb * 1024
}

fn populate(kind: EngineKind, tier: Tier, paths: &Paths, ops: &[Op]) -> Engine {
    if kind == EngineKind::Fg && tier == Tier::BufferedSync {
        write_fg_log(paths, ops, true, true);
        return Engine::open_existing(kind, paths);
    }
    let mut engine = Engine::open(kind, tier, paths);
    apply_all(&mut engine, ops);
    engine
}

fn populate_fixture(
    kind: EngineKind,
    tier: Tier,
    paths: &Paths,
    ops: &[Op],
    label: &str,
) -> Engine {
    progress(&format!("{label} populate {}", engine_tag(kind)));
    let engine = if tier == Tier::InMemory {
        populate(kind, Tier::InMemory, paths, ops)
    } else {
        populate(kind, Tier::BufferedSync, paths, ops)
    };
    progress(&format!("{label} populate {} done", engine_tag(kind)));
    engine
}

fn write_fg_log(paths: &Paths, ops: &[Op], buffered: bool, do_sync: bool) {
    must(fs::create_dir_all(&paths.fg));
    let mut log = must(EventLog::open(&paths.fg));
    if buffered {
        log.set_durability(Durability::Buffered);
    }
    append_fg_ops(&mut log, ops, None, "");
    if do_sync {
        must(log.sync());
    }
}

fn append_fg_ops(log: &mut EventLog, ops: &[Op], cfg: Option<&Config>, label: &str) -> Sample {
    let mut lat_ns = Vec::with_capacity(ops.len());
    let start = Instant::now();
    let deadline = cfg.map(phase_deadline);
    let mut timed_out = false;
    let mut next_pct = 25;
    let total = ops.len() as u64;
    let mut done = 0u64;
    let mut last = log.last_timestamp();
    for op in ops {
        if let Some(deadline) = deadline
            && phase_expired(deadline)
        {
            timed_out = true;
            progress(&format!("{label} TIMEOUT after {done} ops"));
            break;
        }
        let ts = monotonic_ts(last, op_now(op));
        last = Some(ts);
        let payload = encode_graph_op(&op_to_write(op));
        let t0 = Instant::now();
        must(log.append(ts, &payload));
        if cfg.is_some() {
            lat_ns.push(nanos_since(t0));
        }
        done += 1;
        if cfg.is_some() && heartbeat_due(done, total, &mut next_pct) {
            progress(&format!(
                "{label} {done}/{total} ({:.0}%)",
                (done * 100) / total.max(1)
            ));
        }
    }
    Sample {
        elapsed_ns: nanos_since(start),
        ops: lat_ns.len() as u64,
        lat_ns,
        timed_out,
    }
}

fn abba_writes(
    cfg: &Config,
    tier: Tier,
    root: &Path,
    ops: &[Op],
    tag: &str,
    core_kind: EngineKind,
) -> (Sample, Sample, Paths, Paths) {
    let warm_n = warmup_count(cfg.events) as usize;
    let warm = &ops[..ops.len().min(warm_n + KIND_COUNT)];
    progress(&format!("{tag} warmup fg"));
    warmup_engine(EngineKind::Fg, tier, root, &format!("{tag}-wfg"), warm);
    progress(&format!("{tag} warmup core"));
    warmup_engine(core_kind, tier, root, &format!("{tag}-wcore"), warm);
    let mut fg_parts = Vec::new();
    let mut core_parts = Vec::new();
    let order = [EngineKind::Fg, core_kind, core_kind, EngineKind::Fg];
    let mut last_fg = pair_paths(root, &format!("{tag}-fg-last"));
    let mut last_core = pair_paths(root, &format!("{tag}-core-last"));
    for (round, kind) in order.iter().enumerate() {
        let paths = pair_paths(root, &format!("{tag}-r{round}"));
        let label = format!("{tag} pass {}/4 ({})", round + 1, engine_tag(*kind));
        progress(&format!("{label} ..."));
        let sample = timed_populate(*kind, tier, &paths, ops, cfg, &label);
        progress(&format!(
            "{label} done in {} ms{}",
            sample.elapsed_ns / 1_000_000,
            timeout_suffix(sample.timed_out)
        ));
        match kind {
            EngineKind::Fg => {
                fg_parts.push(sample);
                last_fg = paths;
            }
            EngineKind::Core | EngineKind::CoreFullSync => {
                core_parts.push(sample);
                last_core = paths;
            }
        }
    }
    (
        merge_samples(&fg_parts),
        merge_samples(&core_parts),
        last_fg,
        last_core,
    )
}

fn warmup_engine(kind: EngineKind, tier: Tier, root: &Path, tag: &str, ops: &[Op]) {
    let paths = pair_paths(root, tag);
    if kind == EngineKind::Fg && tier == Tier::BufferedSync {
        write_fg_log(&paths, ops, true, true);
        return;
    }
    let mut engine = Engine::open(kind, tier, &paths);
    apply_all(&mut engine, ops);
    black_box(engine.last_recorded_at());
}

fn timed_populate(
    kind: EngineKind,
    tier: Tier,
    paths: &Paths,
    ops: &[Op],
    cfg: &Config,
    label: &str,
) -> Sample {
    let seed = KIND_COUNT.min(ops.len());
    if kind == EngineKind::Fg && tier == Tier::BufferedSync {
        must(fs::create_dir_all(&paths.fg));
        let mut log = must(EventLog::open(&paths.fg));
        log.set_durability(Durability::Buffered);
        let _ = append_fg_ops(&mut log, &ops[..seed], None, label);
        let mut sample = append_fg_ops(&mut log, &ops[seed..], Some(cfg), label);
        let sync_ns = {
            let t0 = Instant::now();
            must(log.sync());
            nanos_since(t0)
        };
        sample.elapsed_ns = sample.elapsed_ns.saturating_add(sync_ns);
        return sample;
    }
    let mut engine = Engine::open(kind, tier, paths);
    apply_all(&mut engine, &ops[..seed]);
    time_ops(&mut engine, &ops[seed..], cfg, label)
}

fn run_w1(cfg: &Config, root: &Path, report: &mut Report) {
    progress("W1 start");
    let full_ops = timed_generate("W1", cfg.seed, cfg.events);
    let durable_ops = timed_generate("W1-durable", cfg.seed, cfg.durable_events);
    for tier in [Tier::DurableSingle, Tier::BufferedSync, Tier::InMemory] {
        let ops = if tier == Tier::DurableSingle {
            durable_ops.as_slice()
        } else {
            full_ops.as_slice()
        };
        progress(&format!(
            "W1/{} start events={}",
            tier_name(tier),
            ops.len().saturating_sub(KIND_COUNT)
        ));
        run_w1_tier(
            cfg,
            root,
            report,
            ops,
            tier,
            EngineKind::Core,
            tier_name(tier),
        );
        progress(&format!("W1/{} done", tier_name(tier)));
    }
    progress("W1 done");
}

fn run_w1_tier(
    cfg: &Config,
    root: &Path,
    report: &mut Report,
    ops: &[Op],
    tier: Tier,
    core_kind: EngineKind,
    tier_label: &str,
) {
    let tag = format!("w1-{tier_label}");
    let (fg_sample, core_sample, fg_paths, core_paths) =
        abba_writes(cfg, tier, root, ops, &tag, core_kind);
    let timed_out = fg_sample.timed_out || core_sample.timed_out;
    let parity = if timed_out {
        skip_parity()
    } else {
        let mut fg = Engine::open_existing_or_memory(EngineKind::Fg, tier, &fg_paths, ops);
        let mut core = Engine::open_existing_or_memory(core_kind, tier, &core_paths, ops);
        check_parity(&mut fg, &mut core)
    };
    let fg_stats = stats_of(&fg_sample);
    let core_stats = stats_of(&core_sample);
    report.rows.push(Row {
        workload: "W1".into(),
        tier: tier_label.into(),
        speedup: speedup(&fg_stats, &core_stats),
        fg_disk: disk_for(tier, &fg_paths, EngineKind::Fg),
        core_disk: disk_for(tier, &core_paths, core_kind),
        extra: extra_timeout_ops(
            format!("p99.9 fg={} core={}", fg_stats.p999, core_stats.p999),
            timed_out,
            fg_sample.ops,
            core_sample.ops,
        ),
        fg: fg_stats,
        core: core_stats,
        parity,
    });
}

impl Engine {
    fn open_existing_or_memory(kind: EngineKind, tier: Tier, paths: &Paths, ops: &[Op]) -> Self {
        if tier == Tier::InMemory {
            populate(kind, tier, paths, ops)
        } else {
            Engine::open_existing(kind, paths)
        }
    }
}

fn disk_for(tier: Tier, paths: &Paths, kind: EngineKind) -> u64 {
    if tier == Tier::InMemory {
        return 0;
    }
    match kind {
        EngineKind::Fg => dir_bytes(&paths.fg),
        EngineKind::Core | EngineKind::CoreFullSync => sqlite_bytes(&paths.core),
    }
}

fn run_w2(cfg: &Config, root: &Path, report: &mut Report) {
    progress("W2 start");
    let ops = timed_generate("W2", cfg.seed ^ 2, cfg.events);
    for tier in [Tier::DurableSingle, Tier::InMemory] {
        progress(&format!("W2/{} start", tier_name(tier)));
        run_w2_tier(cfg, root, report, &ops, tier);
        progress(&format!("W2/{} done", tier_name(tier)));
    }
    progress("W2 done");
}

fn run_w2_tier(cfg: &Config, root: &Path, report: &mut Report, ops: &[Op], tier: Tier) {
    let fg_paths = pair_paths(root, &format!("w2-fg-{}", tier_name(tier)));
    let core_paths = pair_paths(root, &format!("w2-core-{}", tier_name(tier)));
    let mut fg = populate_fixture(EngineKind::Fg, tier, &fg_paths, ops, "W2");
    let mut core = populate_fixture(EngineKind::Core, tier, &core_paths, ops, "W2");
    run_w2_group_inner(&mut W2Group {
        cfg,
        report,
        fg: &mut fg,
        core: &mut core,
        fg_paths: &fg_paths,
        core_paths: &core_paths,
        tier,
        workload: "W2-point",
        iters: cfg.read_iters,
        queries: &POINT_QUERIES,
    });
    run_w2_group_inner(&mut W2Group {
        cfg,
        report,
        fg: &mut fg,
        core: &mut core,
        fg_paths: &fg_paths,
        core_paths: &core_paths,
        tier,
        workload: "W2-views",
        iters: cfg.view_iters,
        queries: &VIEW_QUERIES,
    });
}

struct W2Group<'a> {
    cfg: &'a Config,
    report: &'a mut Report,
    fg: &'a mut Engine,
    core: &'a mut Engine,
    fg_paths: &'a Paths,
    core_paths: &'a Paths,
    tier: Tier,
    workload: &'a str,
    iters: u64,
    queries: &'a [&'static str],
}

fn run_w2_group_inner(group: &mut W2Group<'_>) {
    progress(&format!(
        "{}/{} warmup",
        group.workload,
        tier_name(group.tier)
    ));
    warmup_reads(group.fg, group.cfg, group.queries);
    warmup_reads(group.core, group.cfg, group.queries);
    let (fg_pass, core_pass) = abba_reads(group);
    let parity = check_parity(group.fg, group.core);
    let fg_stats = stats_of(&fg_pass.sample);
    let core_stats = stats_of(&core_pass.sample);
    let extra = extra_with_timeout(
        slowest_extra(&fg_pass.means),
        fg_pass.sample.timed_out || core_pass.sample.timed_out,
    );
    progress(&format!(
        "{}/{} {extra}",
        group.workload,
        tier_name(group.tier)
    ));
    group.report.rows.push(Row {
        workload: group.workload.into(),
        tier: tier_name(group.tier).into(),
        speedup: speedup(&fg_stats, &core_stats),
        fg_disk: disk_for(group.tier, group.fg_paths, EngineKind::Fg),
        core_disk: disk_for(group.tier, group.core_paths, EngineKind::Core),
        extra,
        fg: fg_stats,
        core: core_stats,
        parity,
    });
}

fn abba_reads(group: &mut W2Group<'_>) -> (ReadPass, ReadPass) {
    let mut fg_parts = Vec::new();
    let mut core_parts = Vec::new();
    let mut fg_means = QueryMeans::new(group.queries);
    let mut core_means = QueryMeans::new(group.queries);
    for (round, kind) in [
        EngineKind::Fg,
        EngineKind::Core,
        EngineKind::Core,
        EngineKind::Fg,
    ]
    .into_iter()
    .enumerate()
    {
        let label = format!(
            "{}/{} pass {}/4 ({})",
            group.workload,
            tier_name(group.tier),
            round + 1,
            engine_tag(kind)
        );
        progress(&format!("{label} ..."));
        let pass = match kind {
            EngineKind::Fg => time_reads(group.fg, group.cfg, group.iters, group.queries, &label),
            EngineKind::Core | EngineKind::CoreFullSync => {
                time_reads(group.core, group.cfg, group.iters, group.queries, &label)
            }
        };
        let slow = slowest_pair(&pass.means, kind);
        progress(&format!(
            "{label} done in {} ms (slowest={} {:.1}ms){}",
            pass.sample.elapsed_ns / 1_000_000,
            slow.0,
            slow.1,
            timeout_suffix(pass.sample.timed_out)
        ));
        match kind {
            EngineKind::Fg => {
                fg_means.add_from(&pass.means, EngineKind::Fg);
                fg_parts.push(pass.sample);
            }
            EngineKind::Core | EngineKind::CoreFullSync => {
                core_means.add_from(&pass.means, EngineKind::Core);
                core_parts.push(pass.sample);
            }
        }
    }
    (
        ReadPass {
            sample: merge_samples(&fg_parts),
            means: fg_means,
        },
        ReadPass {
            sample: merge_samples(&core_parts),
            means: core_means,
        },
    )
}

impl QueryMeans {
    fn new(names: &[&'static str]) -> Self {
        let n = names.len();
        Self {
            names: names.to_vec(),
            fg_ns: vec![0; n],
            core_ns: vec![0; n],
            fg_n: vec![0; n],
            core_n: vec![0; n],
        }
    }

    fn add(&mut self, kind: EngineKind, idx: usize, ns: u64) {
        match kind {
            EngineKind::Fg => {
                self.fg_ns[idx] = self.fg_ns[idx].saturating_add(ns);
                self.fg_n[idx] = self.fg_n[idx].saturating_add(1);
            }
            EngineKind::Core | EngineKind::CoreFullSync => {
                self.core_ns[idx] = self.core_ns[idx].saturating_add(ns);
                self.core_n[idx] = self.core_n[idx].saturating_add(1);
            }
        }
    }

    fn add_from(&mut self, other: &QueryMeans, kind: EngineKind) {
        for i in 0..self.names.len() {
            match kind {
                EngineKind::Fg => {
                    self.fg_ns[i] = self.fg_ns[i].saturating_add(other.fg_ns[i]);
                    self.fg_n[i] = self.fg_n[i].saturating_add(other.fg_n[i]);
                }
                EngineKind::Core | EngineKind::CoreFullSync => {
                    self.core_ns[i] = self.core_ns[i].saturating_add(other.core_ns[i]);
                    self.core_n[i] = self.core_n[i].saturating_add(other.core_n[i]);
                }
            }
        }
    }

    fn mean_ms(&self, kind: EngineKind, idx: usize) -> f64 {
        let (total, n) = match kind {
            EngineKind::Fg => (self.fg_ns[idx], self.fg_n[idx]),
            EngineKind::Core | EngineKind::CoreFullSync => (self.core_ns[idx], self.core_n[idx]),
        };
        if n == 0 {
            0.0
        } else {
            (total as f64) / (n as f64) / 1_000_000.0
        }
    }
}

fn slowest_pair(means: &QueryMeans, kind: EngineKind) -> (&'static str, f64) {
    let mut best = ("none", 0.0);
    for (i, name) in means.names.iter().enumerate() {
        let ms = means.mean_ms(kind, i);
        if ms > best.1 {
            best = (*name, ms);
        }
    }
    best
}

fn slowest_extra(means: &QueryMeans) -> String {
    let fg = slowest_pair(means, EngineKind::Fg);
    format!("slowest={} {:.1}ms", fg.0, fg.1)
}

fn warmup_reads(engine: &mut Engine, cfg: &Config, queries: &[&'static str]) {
    let n = warmup_count(cfg.events);
    let _ = time_reads(engine, cfg, n, queries, "warmup");
}

fn time_reads(
    engine: &mut Engine,
    cfg: &Config,
    n: u64,
    queries: &[&'static str],
    label: &str,
) -> ReadPass {
    let now = query_now(engine);
    let (nids, eids) = sample_ids(engine);
    let mut lat_ns = Vec::new();
    let mut means = QueryMeans::new(queries);
    let kind = match engine {
        Engine::Fg(_) => EngineKind::Fg,
        Engine::Core(_) => EngineKind::Core,
    };
    let start = Instant::now();
    let deadline = phase_deadline(cfg);
    let mut timed_out = false;
    for (done, i) in (0..n).enumerate() {
        if phase_expired(deadline) {
            timed_out = true;
            progress(&format!("{label} TIMEOUT after {done} reads"));
            break;
        }
        let t0 = Instant::now();
        run_query_set(
            engine,
            &QuerySet {
                now,
                nids: &nids,
                eids: &eids,
                i: i as usize,
                queries,
            },
            &mut means,
            kind,
        );
        lat_ns.push(nanos_since(t0));
    }
    ReadPass {
        sample: Sample {
            elapsed_ns: nanos_since(start),
            ops: lat_ns.len() as u64,
            lat_ns,
            timed_out,
        },
        means,
    }
}

struct QuerySet<'a> {
    now: i64,
    nids: &'a [String],
    eids: &'a [String],
    i: usize,
    queries: &'a [&'static str],
}

fn run_query_set(
    engine: &mut Engine,
    set: &QuerySet<'_>,
    means: &mut QueryMeans,
    kind: EngineKind,
) {
    let nid = pick(set.nids, set.i, "n0");
    let eid = pick(set.eids, set.i, "e0");
    for (idx, name) in set.queries.iter().enumerate() {
        let t0 = Instant::now();
        run_named_query(engine, set.now, nid, eid, name);
        means.add(kind, idx, nanos_since(t0));
    }
}

fn pick<'a>(ids: &'a [String], i: usize, fallback: &'a str) -> &'a str {
    if ids.is_empty() {
        fallback
    } else {
        ids[i % ids.len()].as_str()
    }
}

fn run_named_query(engine: &mut Engine, now: i64, nid: &str, eid: &str, name: &str) {
    match engine {
        Engine::Fg(store) => read_fg_named(store, now, nid, eid, name),
        Engine::Core(store) => read_core_named(store, now, nid, eid, name),
    }
}

fn read_fg_named(store: &mut GraphStore, now: i64, nid: &str, eid: &str, name: &str) {
    match name {
        "last_recorded_at" => {
            black_box(must(store.last_recorded_at()));
        }
        "active_node" => {
            black_box(must(store.active_node(nid)));
        }
        "active_edge" => {
            black_box(must(store.active_edge(eid)));
        }
        "active_lease" => {
            black_box(must(store.active_lease(nid, now)));
        }
        "edges_from" => {
            black_box(must(store.edges_from(nid)));
        }
        "edges_to" => {
            black_box(must(store.edges_to(nid)));
        }
        "node_history" => {
            black_box(must(store.node_history(nid)));
        }
        "claim_history" => {
            black_box(must(store.claim_history(nid)));
        }
        "vocabulary" => {
            black_box(must(store.vocabulary()));
        }
        "active_nodes" => {
            black_box(must(store.active_nodes()));
        }
        "active_edges" => {
            black_box(must(store.active_edges()));
        }
        "active_claims" => {
            black_box(must(store.active_claims(now)));
        }
        "nodes_by_kinds" => {
            black_box(must(store.nodes_by_kinds(&[NODE_KIND], &[], 32)));
        }
        "unclaimed_nodes" => {
            black_box(must(store.unclaimed_nodes(&[], &[], now, 32)));
        }
        "events_after" => {
            black_box(must(store.events_after(EventId(0), 32)));
        }
        _ => {}
    }
}

fn read_core_named(store: &CoreHandle, now: i64, nid: &str, eid: &str, name: &str) {
    match name {
        "last_recorded_at" => {
            black_box(must(store.last_recorded_at()));
        }
        "active_node" => {
            black_box(must(store.active_node(nid)));
        }
        "active_edge" => {
            black_box(must(store.active_edge(eid)));
        }
        "active_lease" => {
            black_box(must(store.active_lease(nid, now)));
        }
        "edges_from" => {
            black_box(must(store.edges_from(nid)));
        }
        "edges_to" => {
            black_box(must(store.edges_to(nid)));
        }
        "node_history" => {
            black_box(must(store.node_history(nid)));
        }
        "claim_history" => {
            black_box(must(store.claim_history(nid)));
        }
        "vocabulary" => {
            black_box(must(store.vocabulary()));
        }
        "active_nodes" => {
            black_box(must(store.active_nodes()));
        }
        "active_edges" => {
            black_box(must(store.active_edges()));
        }
        "active_claims" => {
            black_box(must(store.active_claims(now)));
        }
        "nodes_by_kinds" => {
            black_box(must(store.nodes_by_kinds(&[NODE_KIND], &[], 32)));
        }
        "unclaimed_nodes" => {
            black_box(must(store.unclaimed_nodes(&[], &[], now, 32)));
        }
        "events_after" => {
            black_box(must(store.events_after(CoreEventId(0), 32)));
        }
        _ => {}
    }
}

fn run_w3(cfg: &Config, root: &Path, report: &mut Report) {
    progress("W3 start");
    let seed_stream = timed_generate("W3", cfg.seed ^ 3, cfg.events.min(1_000));
    for tier in [Tier::DurableSingle, Tier::InMemory] {
        progress(&format!("W3/{} start", tier_name(tier)));
        run_w3_tier(
            cfg,
            root,
            report,
            &seed_stream,
            tier,
            EngineKind::Core,
            tier_name(tier),
        );
        progress(&format!("W3/{} done", tier_name(tier)));
    }
    progress("W3 done");
}

fn w3_loops(tier: Tier) -> u64 {
    if tier == Tier::InMemory { 200 } else { 50 }
}

fn run_w3_tier(
    cfg: &Config,
    root: &Path,
    report: &mut Report,
    seed_ops: &[Op],
    tier: Tier,
    core_kind: EngineKind,
    tier_label: &str,
) {
    let loops = w3_loops(tier);
    let nodes = seeded_node_ids(seed_ops);
    let mut fg_parts = Vec::new();
    let mut core_parts = Vec::new();
    let mut last_fg = pair_paths(root, &format!("w3-fg-last-{tier_label}"));
    let mut last_core = pair_paths(root, &format!("w3-core-last-{tier_label}"));
    for (round, kind) in [EngineKind::Fg, core_kind, core_kind, EngineKind::Fg]
        .into_iter()
        .enumerate()
    {
        let paths = pair_paths(root, &format!("w3-{tier_label}-r{round}"));
        let label = format!(
            "W3/{tier_label} pass {}/4 ({})",
            round + 1,
            engine_tag(kind)
        );
        progress(&format!("{label} ..."));
        let mut engine = populate(kind, tier, &paths, seed_ops);
        warmup_loops(&mut engine, 4, cfg, 0, &nodes);
        let sample = time_loops(&mut engine, loops, cfg, 4, &nodes, &label);
        progress(&format!(
            "{label} done in {} ms{}",
            sample.elapsed_ns / 1_000_000,
            timeout_suffix(sample.timed_out)
        ));
        match kind {
            EngineKind::Fg => {
                fg_parts.push(sample);
                last_fg = paths;
            }
            EngineKind::Core | EngineKind::CoreFullSync => {
                core_parts.push(sample);
                last_core = paths;
            }
        }
    }
    let fg_merged = merge_samples(&fg_parts);
    let core_merged = merge_samples(&core_parts);
    let timed_out = fg_merged.timed_out || core_merged.timed_out;
    let parity = if timed_out {
        skip_parity()
    } else {
        let mut fg = reopen_w3(EngineKind::Fg, tier, &last_fg, seed_ops, loops, cfg, &nodes);
        let mut core = reopen_w3(core_kind, tier, &last_core, seed_ops, loops, cfg, &nodes);
        check_parity(&mut fg, &mut core)
    };
    let fg_stats = stats_of(&fg_merged);
    let core_stats = stats_of(&core_merged);
    report.rows.push(Row {
        workload: "W3".into(),
        tier: tier_label.into(),
        speedup: speedup(&fg_stats, &core_stats),
        fg_disk: disk_for(tier, &last_fg, EngineKind::Fg),
        core_disk: disk_for(tier, &last_core, core_kind),
        extra: extra_timeout_ops("loops/s".into(), timed_out, fg_merged.ops, core_merged.ops),
        fg: fg_stats,
        core: core_stats,
        parity,
    });
}

fn reopen_w3(
    kind: EngineKind,
    tier: Tier,
    paths: &Paths,
    seed_ops: &[Op],
    loops: u64,
    cfg: &Config,
    nodes: &[String],
) -> Engine {
    if tier == Tier::InMemory {
        let mut engine = populate(kind, tier, paths, seed_ops);
        warmup_loops(&mut engine, 4, cfg, 0, nodes);
        let _ = time_loops(&mut engine, loops, cfg, 4, nodes, "W3-reopen");
        engine
    } else {
        Engine::open_existing(kind, paths)
    }
}

fn warmup_loops(engine: &mut Engine, n: u64, cfg: &Config, base: u64, nodes: &[String]) {
    let _ = time_loops(engine, n, cfg, base, nodes, "W3-warmup");
}

fn time_loops(
    engine: &mut Engine,
    loops: u64,
    cfg: &Config,
    base: u64,
    nodes: &[String],
    label: &str,
) -> Sample {
    let mut lat_ns = Vec::new();
    let start = Instant::now();
    let deadline = phase_deadline(cfg);
    let mut timed_out = false;
    for (done, i) in (0..loops).enumerate() {
        if phase_expired(deadline) {
            timed_out = true;
            progress(&format!("{label} TIMEOUT after {done} loops"));
            break;
        }
        let t0 = Instant::now();
        agent_loop(engine, cfg.seed, base + i, nodes);
        lat_ns.push(nanos_since(t0));
    }
    Sample {
        elapsed_ns: nanos_since(start),
        ops: lat_ns.len() as u64,
        lat_ns,
        timed_out,
    }
}

fn agent_loop(engine: &mut Engine, seed: u64, i: u64, nodes: &[String]) {
    let now = query_now(engine);
    let node_id = first_unclaimed(engine, now);
    let Some(node_id) = node_id else {
        return;
    };
    let (claim_id, claim_uuid) = parsed_claim(1_000_000 + seed % 1000 + i);
    engine.apply_ok(&Op::AcquireClaim {
        now: now + 1,
        node_id: node_id.clone(),
        holder: "agent".into(),
        expires_at: now + CLAIM_HORIZON,
        claim_id: claim_id.clone(),
        claim_uuid,
    });
    engine.apply_ok(&Op::RecordNode {
        now: now + 2,
        node_id: node_id.clone(),
        kind: NODE_KIND.into(),
        value: Some(format!("loop{i}")),
    });
    maybe_loop_edge(engine, &node_id, now + 3, i, nodes);
    engine.apply_ok(&Op::RetireClaim {
        now: now + 4,
        claim_id,
        claim_uuid,
    });
}

fn first_unclaimed(engine: &mut Engine, now: i64) -> Option<String> {
    match engine {
        Engine::Fg(store) => must(store.unclaimed_nodes(&[], &[], now, 1))
            .first()
            .map(|row| row.node_id.clone()),
        Engine::Core(store) => must(store.unclaimed_nodes(&[], &[], now, 1))
            .first()
            .map(|row| row.node_id.clone()),
    }
}

fn maybe_loop_edge(engine: &mut Engine, node_id: &str, now: i64, i: u64, nodes: &[String]) {
    let other = other_node(nodes, node_id);
    let Some(dst) = other else {
        return;
    };
    engine.apply_ok(&Op::RecordEdge {
        now,
        edge_id: format!("loop-e{i}"),
        src: node_id.to_string(),
        dst,
        kind: EDGE_KIND.into(),
    });
}

fn other_node(nodes: &[String], node_id: &str) -> Option<String> {
    nodes.iter().find(|nid| nid.as_str() != node_id).cloned()
}

fn run_w4(cfg: &Config, root: &Path, report: &mut Report) -> Fixture {
    progress("W4 start");
    let ops = timed_generate("W4", cfg.seed ^ 4, cfg.events);
    let tail = cfg
        .tail_events
        .clamp(1, cfg.events.saturating_sub(1).max(1));
    let cut = ops.len().saturating_sub(tail as usize);
    let cold_paths_fg = pair_paths(root, "w4-cold-fg");
    let cold_paths_core = pair_paths(root, "w4-cold-core");
    drop(populate_fixture(
        EngineKind::Fg,
        Tier::DurableSingle,
        &cold_paths_fg,
        &ops,
        "W4-cold",
    ));
    drop(populate_fixture(
        EngineKind::Core,
        Tier::DurableSingle,
        &cold_paths_core,
        &ops,
        "W4-cold",
    ));
    let warm_paths = pair_paths(root, "w4-warm-fg");
    let snap = write_warm_store(&warm_paths, &ops, cut);
    let iters = 5;
    progress("W4 warmup opens");
    warmup_opens(EngineKind::Fg, &cold_paths_fg);
    warmup_opens(EngineKind::Core, &cold_paths_core);
    warmup_opens(EngineKind::Fg, &warm_paths);
    let (cold_sample, core_sample) =
        abba_opens(cfg, &cold_paths_fg, &cold_paths_core, iters, "W4-cold");
    let (warm_sample, warm_core_sample) =
        abba_opens(cfg, &warm_paths, &cold_paths_core, iters, "W4-warm");
    let mut fg_cold = Engine::open_existing(EngineKind::Fg, &cold_paths_fg);
    let mut core = Engine::open_existing(EngineKind::Core, &cold_paths_core);
    let mut fg_warm = Engine::open_existing(EngineKind::Fg, &warm_paths);
    let p1 = check_parity(&mut fg_cold, &mut core);
    let p2 = check_parity(&mut fg_warm, &mut core);
    let cold_extra = extra_with_timeout(
        String::new(),
        cold_sample.timed_out || core_sample.timed_out,
    );
    push_w4_row(
        report,
        W4Row {
            name: "W4-cold",
            fg: &cold_sample,
            core: &core_sample,
            parity: p1,
            extra: &cold_extra,
            fg_disk: dir_bytes(&cold_paths_fg.fg),
            core_disk: sqlite_bytes(&cold_paths_core.core),
        },
    );
    let warm_extra = extra_with_timeout(
        format!("save_snapshot_ns={} snapshot_bytes={}", snap.0, snap.1),
        warm_sample.timed_out || warm_core_sample.timed_out,
    );
    push_w4_row(
        report,
        W4Row {
            name: "W4-warm",
            fg: &warm_sample,
            core: &warm_core_sample,
            parity: p2,
            extra: &warm_extra,
            fg_disk: dir_bytes(&warm_paths.fg),
            core_disk: sqlite_bytes(&cold_paths_core.core),
        },
    );
    progress("W4 done");
    Fixture {
        fg_paths: cold_paths_fg,
        core_paths: cold_paths_core,
        ops,
    }
}

fn warmup_opens(kind: EngineKind, paths: &Paths) {
    let mut engine = Engine::open_existing(kind, paths);
    first_active_node(&mut engine);
}

fn abba_opens(
    cfg: &Config,
    fg_paths: &Paths,
    core_paths: &Paths,
    iters: u64,
    workload: &str,
) -> (Sample, Sample) {
    let mut fg_parts = Vec::new();
    let mut core_parts = Vec::new();
    for (round, kind) in [
        EngineKind::Fg,
        EngineKind::Core,
        EngineKind::Core,
        EngineKind::Fg,
    ]
    .into_iter()
    .enumerate()
    {
        let label = format!("{workload} pass {}/4 ({})", round + 1, engine_tag(kind));
        progress(&format!("{label} ..."));
        let sample = match kind {
            EngineKind::Fg => time_opens(cfg, EngineKind::Fg, fg_paths, iters, &label),
            EngineKind::Core | EngineKind::CoreFullSync => {
                time_opens(cfg, kind, core_paths, iters, &label)
            }
        };
        progress(&format!(
            "{label} done in {} ms{}",
            sample.elapsed_ns / 1_000_000,
            timeout_suffix(sample.timed_out)
        ));
        match kind {
            EngineKind::Fg => fg_parts.push(sample),
            EngineKind::Core | EngineKind::CoreFullSync => core_parts.push(sample),
        }
    }
    (merge_samples(&fg_parts), merge_samples(&core_parts))
}

fn write_warm_store(paths: &Paths, ops: &[Op], cut: usize) -> (u64, u64) {
    progress("W4-warm populate fg");
    write_fg_log(paths, &ops[..cut], true, true);
    let mut engine = Engine::open_existing(EngineKind::Fg, paths);
    let t0 = Instant::now();
    engine.write_snapshot();
    let snap_ns = nanos_since(t0);
    apply_all(&mut engine, &ops[cut..]);
    drop(engine);
    let bytes = file_len(&paths.fg.join("snapshot.fgsnap"));
    progress("W4-warm populate fg done");
    (snap_ns, bytes)
}

fn time_opens(cfg: &Config, kind: EngineKind, paths: &Paths, iters: u64, label: &str) -> Sample {
    let mut lat_ns = Vec::new();
    let start = Instant::now();
    let deadline = phase_deadline(cfg);
    let mut timed_out = false;
    for (done, _) in (0..iters).enumerate() {
        if phase_expired(deadline) {
            timed_out = true;
            progress(&format!("{label} TIMEOUT after {done} opens"));
            break;
        }
        let t0 = Instant::now();
        let mut engine = Engine::open_existing(kind, paths);
        first_active_node(&mut engine);
        lat_ns.push(nanos_since(t0));
    }
    Sample {
        elapsed_ns: nanos_since(start),
        ops: lat_ns.len() as u64,
        lat_ns,
        timed_out,
    }
}

fn first_active_node(engine: &mut Engine) {
    match engine {
        Engine::Fg(store) => {
            black_box(must(store.active_node("n0")));
        }
        Engine::Core(store) => {
            black_box(must(store.active_node("n0")));
        }
    }
}

struct W4Row<'a> {
    name: &'a str,
    fg: &'a Sample,
    core: &'a Sample,
    parity: Parity,
    extra: &'a str,
    fg_disk: u64,
    core_disk: u64,
}

fn push_w4_row(report: &mut Report, row: W4Row<'_>) {
    let fg_stats = stats_of(row.fg);
    let core_stats = stats_of(row.core);
    report.rows.push(Row {
        workload: row.name.into(),
        tier: "durable_single".into(),
        speedup: speedup(&fg_stats, &core_stats),
        fg_disk: row.fg_disk,
        core_disk: row.core_disk,
        extra: row.extra.into(),
        fg: fg_stats,
        core: core_stats,
        parity: row.parity,
    });
}

fn w5_counts(workers: u64) -> (u64, u64) {
    let workers = workers.max(2);
    let writers = (workers / 2).max(1);
    let readers = workers.saturating_sub(writers).max(1);
    (writers, readers)
}

fn run_w5(cfg: &Config, root: &Path, report: &mut Report) {
    run_w5_kind(cfg, root, report, EngineKind::Core, "durable_single", "w5");
}

fn run_w5_kind(
    cfg: &Config,
    root: &Path,
    report: &mut Report,
    core_kind: EngineKind,
    tier_label: &str,
    tag: &str,
) {
    progress("W5 start");
    let (writers, readers) = w5_counts(cfg.workers);
    let ops_each = (cfg.durable_events / writers).max(1);
    let mut fg_writer_parts = Vec::new();
    let mut core_writer_parts = Vec::new();
    let mut fg_reader_parts = Vec::new();
    let mut core_reader_parts = Vec::new();
    let mut last_fg = pair_paths(root, &format!("{tag}-fg-last"));
    let mut last_core = pair_paths(root, &format!("{tag}-core-last"));
    let mut fg_retries = 0;
    let mut core_retries = 0;
    let mut fg_errors = 0;
    let mut core_errors = 0;
    for (round, kind) in [EngineKind::Fg, core_kind, core_kind, EngineKind::Fg]
        .into_iter()
        .enumerate()
    {
        let paths = pair_paths(root, &format!("{tag}-r{round}"));
        let label = format!("W5 pass {}/4 ({})", round + 1, engine_tag(kind));
        progress(&format!("{label} ..."));
        seed_w5(kind, &paths);
        let result = run_w5_engine(cfg, kind, &paths, writers, readers, ops_each);
        progress(&format!(
            "{label} done in {} ms{}",
            result.writer.elapsed_ns / 1_000_000,
            timeout_suffix(result.writer.timed_out || result.reader.timed_out)
        ));
        match kind {
            EngineKind::Fg => {
                fg_writer_parts.push(result.writer);
                fg_reader_parts.push(result.reader);
                fg_retries += result.retries;
                fg_errors += result.errors;
                last_fg = paths;
            }
            EngineKind::Core | EngineKind::CoreFullSync => {
                core_writer_parts.push(result.writer);
                core_reader_parts.push(result.reader);
                core_retries += result.retries;
                core_errors += result.errors;
                last_core = paths;
            }
        }
    }
    let fg_writers = merge_samples(&fg_writer_parts);
    let core_writers = merge_samples(&core_writer_parts);
    let fg_readers = merge_samples(&fg_reader_parts);
    let core_readers = merge_samples(&core_reader_parts);
    let writer_timed_out = fg_writers.timed_out || core_writers.timed_out;
    let reader_timed_out = fg_readers.timed_out || core_readers.timed_out;
    let parity = if writer_timed_out {
        skip_parity()
    } else {
        w5_parity(
            &last_fg,
            &last_core,
            writers,
            ops_each,
            fg_errors,
            core_errors,
            core_kind,
        )
    };
    let reader_parity = if writer_timed_out || reader_timed_out {
        skip_parity()
    } else {
        parity
    };
    let fg_stats = stats_of(&fg_writers);
    let core_stats = stats_of(&core_writers);
    let fg_reader = stats_of(&fg_readers);
    let core_reader = stats_of(&core_readers);
    report.rows.push(Row {
        workload: "W5".into(),
        tier: tier_label.into(),
        speedup: speedup(&fg_stats, &core_stats),
        fg_disk: dir_bytes(&last_fg.fg),
        core_disk: sqlite_bytes(&last_core.core),
        extra: extra_timeout_ops(
            format!(
                "writers={writers} readers={readers} retries fg={fg_retries} core={core_retries} reader_p50_ns fg={} core={}",
                fg_reader.p50, core_reader.p50
            ),
            writer_timed_out,
            fg_writers.ops,
            core_writers.ops,
        ),
        fg: fg_stats,
        core: core_stats,
        parity,
    });
    report.rows.push(Row {
        workload: "W5-readers".into(),
        tier: tier_label.into(),
        speedup: speedup(&fg_reader, &core_reader),
        fg_disk: dir_bytes(&last_fg.fg),
        core_disk: sqlite_bytes(&last_core.core),
        extra: extra_with_timeout(
            format!(
                "reader processes fg/core p95_ns {}/{}",
                fg_reader.p95, core_reader.p95
            ),
            reader_timed_out,
        ),
        fg: fg_reader,
        core: core_reader,
        parity: reader_parity,
    });
    progress("W5 done");
}

struct MpResult {
    writer: Sample,
    reader: Sample,
    retries: u64,
    errors: u64,
}

fn w5_parity(
    last_fg: &Paths,
    last_core: &Paths,
    writers: u64,
    ops_each: u64,
    fg_errors: u64,
    core_errors: u64,
    core_kind: EngineKind,
) -> Parity {
    let expected_ids = expected_w5_nodes(writers, ops_each);
    let fg_ids = reopen_node_ids(EngineKind::Fg, last_fg);
    let core_ids = reopen_node_ids(core_kind, last_core);
    let expected_events = 2 + writers * ops_each;
    let fg_events = reopen_events(EngineKind::Fg, last_fg);
    let core_events = reopen_events(core_kind, last_core);
    let ok = fg_ids == expected_ids
        && core_ids == expected_ids
        && fg_events == expected_events
        && core_events == expected_events
        && fg_errors == 0
        && core_errors == 0;
    if !ok {
        eprintln!(
            "PARITY FAIL W5 fg_events={fg_events} core_events={core_events} expected={expected_events} fg_err={fg_errors} core_err={core_errors}"
        );
        dump_diff(&fg_ids, &core_ids);
        dump_diff(&expected_ids, &fg_ids);
    }
    Parity::from_ok(ok)
}

fn seed_w5(kind: EngineKind, paths: &Paths) {
    let mut engine = Engine::open(kind, Tier::DurableSingle, paths);
    engine.apply_ok(&Op::AddKind {
        now: 1,
        kind: NODE_KIND.into(),
    });
}

fn run_w5_engine(
    cfg: &Config,
    kind: EngineKind,
    paths: &Paths,
    writers: u64,
    readers: u64,
    ops_each: u64,
) -> MpResult {
    let dir = match kind {
        EngineKind::Fg => paths.fg.clone(),
        EngineKind::Core | EngineKind::CoreFullSync => paths.core.clone(),
    };
    let engine = match kind {
        EngineKind::Fg => "fg",
        EngineKind::Core => "core",
        EngineKind::CoreFullSync => "corefs",
    };
    let mut writers_h = Vec::new();
    let mut readers_h = Vec::new();
    for wid in 0..writers {
        writers_h.push(spawn_worker(cfg, "writer", engine, &dir, ops_each, wid));
    }
    for rid in 0..readers {
        readers_h.push(spawn_worker(
            cfg,
            "reader",
            engine,
            &dir,
            ops_each,
            writers + rid,
        ));
    }
    let mut writer_lat = Vec::new();
    let mut reader_lat = Vec::new();
    let mut retries = 0;
    let mut errors = 0;
    let mut writer_elapsed = 0;
    let mut reader_elapsed = 0;
    let mut writer_ops = 0;
    let mut reader_ops = 0;
    let mut writer_timed_out = false;
    let mut reader_timed_out = false;
    collect_workers(
        cfg,
        writers_h,
        CollectOut {
            lat_ns: &mut writer_lat,
            retries: &mut retries,
            errors: &mut errors,
            elapsed_ns: &mut writer_elapsed,
            ops: &mut writer_ops,
            timed_out: &mut writer_timed_out,
        },
        "W5-writers",
    );
    let _ = fs::write(dir.join("done"), b"1");
    collect_workers(
        cfg,
        readers_h,
        CollectOut {
            lat_ns: &mut reader_lat,
            retries: &mut retries,
            errors: &mut errors,
            elapsed_ns: &mut reader_elapsed,
            ops: &mut reader_ops,
            timed_out: &mut reader_timed_out,
        },
        "W5-readers",
    );
    MpResult {
        writer: Sample {
            lat_ns: writer_lat,
            elapsed_ns: writer_elapsed,
            ops: writer_ops,
            timed_out: writer_timed_out,
        },
        reader: Sample {
            lat_ns: reader_lat,
            elapsed_ns: reader_elapsed,
            ops: reader_ops,
            timed_out: reader_timed_out,
        },
        retries,
        errors,
    }
}

struct CollectOut<'a> {
    lat_ns: &'a mut Vec<u64>,
    retries: &'a mut u64,
    errors: &'a mut u64,
    elapsed_ns: &'a mut u64,
    ops: &'a mut u64,
    timed_out: &'a mut bool,
}

fn collect_workers(
    cfg: &Config,
    children: Vec<process::Child>,
    mut out: CollectOut<'_>,
    label: &str,
) {
    let deadline = phase_deadline(cfg);
    let mut next_pct = 25;
    let total = children.len() as u64;
    let mut done = 0u64;
    for mut child in children {
        wait_child(&mut child, deadline, &mut out, label);
        done += 1;
        if heartbeat_due(done, total, &mut next_pct) {
            progress(&format!("{label} collected {done}/{total}"));
        }
    }
}

fn wait_child(
    child: &mut process::Child,
    deadline: Instant,
    out: &mut CollectOut<'_>,
    label: &str,
) {
    loop {
        match child.try_wait() {
            Ok(Some(_)) => {
                let finished = must(child.wait_with_output_owned());
                record_worker_output(finished, out);
                return;
            }
            Ok(None) => {
                if phase_expired(deadline) {
                    *out.timed_out = true;
                    progress(&format!("{label} TIMEOUT waiting for worker"));
                    let _ = child.kill();
                    let finished = must(child.wait_with_output_owned());
                    record_worker_output(finished, out);
                    return;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(_) => {
                *out.errors += 1;
                return;
            }
        }
    }
}

trait WaitOwned {
    fn wait_with_output_owned(&mut self) -> std::io::Result<process::Output>;
}

impl WaitOwned for process::Child {
    fn wait_with_output_owned(&mut self) -> std::io::Result<process::Output> {
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        if let Some(pipe) = self.stdout.as_mut() {
            let _ = pipe.read_to_end(&mut stdout);
        }
        if let Some(pipe) = self.stderr.as_mut() {
            let _ = pipe.read_to_end(&mut stderr);
        }
        let status = self.wait()?;
        Ok(process::Output {
            status,
            stdout,
            stderr,
        })
    }
}

fn record_worker_output(out: process::Output, dest: &mut CollectOut<'_>) {
    let text = String::from_utf8_lossy(&out.stdout);
    let parsed = parse_worker_line(&text);
    if parsed.is_none() && !out.status.success() {
        *dest.errors += 1;
        eprintln!("W5 worker fail {text}");
        let _ = io::stderr().flush();
    }
    if let Some(parsed) = parsed {
        dest.lat_ns.push(parsed.elapsed_ns);
        *dest.retries += parsed.retries;
        *dest.errors += parsed.errors;
        *dest.ops = dest.ops.saturating_add(parsed.ops);
        *dest.elapsed_ns = (*dest.elapsed_ns).max(parsed.elapsed_ns);
        if parsed.timed_out {
            *dest.timed_out = true;
        }
    }
}

fn spawn_worker(
    cfg: &Config,
    role: &str,
    engine: &str,
    dir: &Path,
    ops: u64,
    wid: u64,
) -> process::Child {
    let exe = must(env::current_exe());
    must(
        Command::new(exe)
            .arg("--worker")
            .arg("--role")
            .arg(role)
            .arg("--engine")
            .arg(engine)
            .arg("--dir")
            .arg(dir)
            .arg("--ops")
            .arg(ops.to_string())
            .arg("--seed")
            .arg(cfg.seed.to_string())
            .arg("--wid")
            .arg(wid.to_string())
            .arg("--phase-timeout-secs")
            .arg(cfg.phase_timeout_secs.to_string())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn(),
    )
}

struct WorkerLine {
    elapsed_ns: u64,
    retries: u64,
    errors: u64,
    ops: u64,
    timed_out: bool,
}

fn parse_worker_line(text: &str) -> Option<WorkerLine> {
    let line = text.lines().find(|l| l.starts_with("WORKER "))?;
    Some(WorkerLine {
        elapsed_ns: field_u64(line, "elapsed_ns"),
        retries: field_u64(line, "retries"),
        errors: field_u64(line, "errors"),
        ops: field_u64(line, "ops"),
        timed_out: field_u64(line, "timed_out") != 0,
    })
}

fn field_u64(line: &str, key: &str) -> u64 {
    for part in line.split_whitespace() {
        if let Some(val) = part.strip_prefix(&format!("{key}=")) {
            return val.parse().unwrap_or(0);
        }
    }
    0
}

fn core_last_event(store: &CoreHandle) -> u64 {
    must(store.events_after(CoreEventId(0), u32::MAX))
        .iter()
        .map(|rec| rec.event_id.0 as u64)
        .max()
        .unwrap_or(0)
}

fn reopen_events(kind: EngineKind, paths: &Paths) -> u64 {
    let mut engine = Engine::open_existing(kind, paths);
    match &mut engine {
        Engine::Fg(store) => store.graph_state().last_event_id(),
        Engine::Core(store) => core_last_event(store),
    }
}

fn reopen_node_ids(kind: EngineKind, paths: &Paths) -> Vec<String> {
    let mut engine = Engine::open_existing(kind, paths);
    let mut ids = match &mut engine {
        Engine::Fg(store) => must(store.active_nodes())
            .into_iter()
            .map(|row| row.node_id)
            .collect::<Vec<_>>(),
        Engine::Core(store) => must(store.active_nodes())
            .into_iter()
            .map(|row| row.node_id)
            .collect::<Vec<_>>(),
    };
    ids.sort();
    ids.dedup();
    ids
}

fn expected_w5_nodes(writers: u64, ops_each: u64) -> Vec<String> {
    let mut ids = Vec::new();
    for wid in 0..writers {
        for i in 0..ops_each {
            ids.push(format!("w{wid}-n{i}"));
        }
    }
    ids.sort();
    ids
}

fn run_worker(cfg: &Config) {
    if cfg.role == "writer" {
        worker_writer(cfg);
    } else {
        worker_reader(cfg);
    }
}

fn worker_writer(cfg: &Config) {
    start_arena_clock();
    let start = Instant::now();
    let mut retries = 0u64;
    let mut errors = 0u64;
    let mut engine = open_worker_engine(cfg);
    let deadline = phase_deadline(cfg);
    let mut next_pct = 25;
    let mut done = 0u64;
    for i in 0..cfg.ops {
        if phase_expired(deadline) {
            progress(&format!("W5 writer {} TIMEOUT after {done} ops", cfg.wid));
            break;
        }
        let op = Op::RecordNode {
            now: 10 + (cfg.wid * 1_000_000) as i64 + i as i64,
            node_id: format!("w{}-n{i}", cfg.wid),
            kind: NODE_KIND.into(),
            value: None,
        };
        write_with_retry(&mut engine, &op, &mut retries, &mut errors);
        done += 1;
        if heartbeat_due(done, cfg.ops, &mut next_pct) {
            progress(&format!(
                "W5 writer {} {done}/{} ({:.0}%)",
                cfg.wid,
                cfg.ops,
                (done * 100) / cfg.ops.max(1)
            ));
        }
    }
    println!(
        "WORKER role=writer elapsed_ns={} retries={} errors={} ops={} timed_out={}",
        nanos_since(start),
        retries,
        errors,
        done,
        u64::from(done < cfg.ops)
    );
}

fn write_with_retry(engine: &mut Engine, op: &Op, retries: &mut u64, errors: &mut u64) {
    for attempt in 0..50 {
        match engine.apply(op) {
            Ok(_) => return,
            Err(err) => {
                if attempt + 1 == 50 {
                    *errors += 1;
                    eprintln!("{err}");
                    return;
                }
                *retries += 1;
                std::thread::sleep(std::time::Duration::from_millis(2));
            }
        }
    }
}

fn open_worker_engine(cfg: &Config) -> Engine {
    if cfg.engine == "core" {
        Engine::Core(must(CoreHandle::open_default(cfg.dir.join("graph.db"))))
    } else if cfg.engine == "corefs" {
        Engine::Core(must(CoreHandle::open_fullsync(cfg.dir.join("graph.db"))))
    } else {
        Engine::Fg(must(GraphStore::open(&cfg.dir)))
    }
}

fn worker_reader(cfg: &Config) {
    start_arena_clock();
    let start = Instant::now();
    let mut retries = 0u64;
    let mut errors = 0u64;
    let (seen, timed_out) = if cfg.engine == "core" {
        let store = must(CoreHandle::open_default_existing(cfg.dir.join("graph.db")));
        reader_loop_core(&store, &cfg.dir, &mut errors, cfg)
    } else if cfg.engine == "corefs" {
        let store = must(CoreHandle::open_fullsync_existing(cfg.dir.join("graph.db")));
        reader_loop_core(&store, &cfg.dir, &mut errors, cfg)
    } else {
        let mut reader = must(GraphReader::open_dir(&cfg.dir));
        reader_loop_fg(&mut reader, &cfg.dir, &mut retries, &mut errors, cfg)
    };
    println!(
        "WORKER role=reader elapsed_ns={} retries={} errors={} seen={} ops=1 timed_out={}",
        nanos_since(start),
        retries,
        errors,
        seen,
        u64::from(timed_out)
    );
}

fn reader_loop_fg(
    reader: &mut GraphReader,
    dir: &Path,
    retries: &mut u64,
    errors: &mut u64,
    cfg: &Config,
) -> (u64, bool) {
    let mut seen = 0;
    let deadline = phase_deadline(cfg);
    for _ in 0..10_000 {
        match reader.refresh() {
            Ok(_) => {
                seen = reader.active_nodes().len() as u64;
            }
            Err(_) => {
                *errors += 1;
                *retries += 1;
            }
        }
        if dir.join("done").exists() {
            let _ = reader.refresh();
            return (reader.active_nodes().len() as u64, false);
        }
        if phase_expired(deadline) {
            progress("W5 reader TIMEOUT");
            return (seen, true);
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    (seen, false)
}

fn reader_loop_core(store: &CoreHandle, dir: &Path, errors: &mut u64, cfg: &Config) -> (u64, bool) {
    let mut seen = 0;
    let deadline = phase_deadline(cfg);
    for _ in 0..10_000 {
        match store.active_nodes() {
            Ok(rows) => seen = rows.len() as u64,
            Err(_) => *errors += 1,
        }
        if dir.join("done").exists() {
            return (must(store.active_nodes()).len() as u64, false);
        }
        if phase_expired(deadline) {
            progress("W5 reader TIMEOUT");
            return (seen, true);
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    (seen, false)
}

fn run_w6(cfg: &Config, fixture: &Fixture, report: &mut Report) {
    progress("W6 start");
    let _ = cfg;
    let mut fg = Engine::open_existing(EngineKind::Fg, &fixture.fg_paths);
    fg.write_snapshot();
    drop(fg);
    let mut fg = Engine::open_existing(EngineKind::Fg, &fixture.fg_paths);
    let mut core = Engine::open_existing(EngineKind::Core, &fixture.core_paths);
    let parity = check_parity(&mut fg, &mut core);
    let fg_disk = dir_bytes(&fixture.fg_paths.fg);
    let core_disk = sqlite_bytes(&fixture.core_paths.core);
    let logical = logical_bytes(&fixture.ops);
    let events = fixture.ops.len() as u64;
    let disk_ratio = if fg_disk > 0 {
        finite_f64((core_disk as f64) / (fg_disk as f64))
    } else {
        0.0
    };
    report.rows.push(Row {
        workload: "W6".into(),
        tier: "durable_single".into(),
        fg: empty_stats(),
        core: empty_stats(),
        speedup: disk_ratio,
        fg_disk,
        core_disk,
        parity,
        extra: format!(
            "logical_bytes={logical} fg_bpe={:.2} core_bpe={:.2} rss={}",
            fg_disk as f64 / events.max(1) as f64,
            core_disk as f64 / events.max(1) as f64,
            rss_bytes()
        ),
    });
    progress("W6 done");
}

fn run_fullsync_durable(cfg: &Config, root: &Path, report: &mut Report) {
    progress("fullsync durable start");
    let full_ops = timed_generate("W1", cfg.seed, cfg.events);
    let durable_ops = timed_generate("W1-durable", cfg.seed, cfg.durable_events);
    progress(&format!(
        "W1/durable_single_fullsync start events={}",
        durable_ops.len().saturating_sub(KIND_COUNT)
    ));
    run_w1_tier(
        cfg,
        root,
        report,
        durable_ops.as_slice(),
        Tier::DurableSingle,
        EngineKind::CoreFullSync,
        "durable_single_fullsync",
    );
    progress("W1/durable_single_fullsync done");
    progress(&format!(
        "W1/buffered_sync_fullsync start events={}",
        full_ops.len().saturating_sub(KIND_COUNT)
    ));
    run_w1_tier(
        cfg,
        root,
        report,
        full_ops.as_slice(),
        Tier::BufferedSync,
        EngineKind::CoreFullSync,
        "buffered_sync_fullsync",
    );
    progress("W1/buffered_sync_fullsync done");
    let seed_stream = timed_generate("W3", cfg.seed ^ 3, cfg.events.min(1_000));
    progress("W3/durable_single_fullsync start");
    run_w3_tier(
        cfg,
        root,
        report,
        &seed_stream,
        Tier::DurableSingle,
        EngineKind::CoreFullSync,
        "durable_single_fullsync",
    );
    progress("W3/durable_single_fullsync done");
    run_w5_kind(
        cfg,
        root,
        report,
        EngineKind::CoreFullSync,
        "durable_single_fullsync",
        "w5fs",
    );
    progress("fullsync durable done");
}

fn core_engine_name(row: &Row) -> &'static str {
    if row.tier.ends_with("_fullsync") {
        "flygraph-core-fullsync"
    } else {
        "flygraph-core"
    }
}

fn print_scorecard(report: &Report) {
    println!(
        "{:<10} {:<24} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>8} {:>8} {:>6}",
        "workload",
        "tier",
        "fg_p50us",
        "fg_p95us",
        "fg_p99us",
        "fg_ops/s",
        "c_p50us",
        "c_p95us",
        "c_p99us",
        "c_ops/s",
        "speedup",
        "fg/coreMB",
        "parity"
    );
    for row in &report.rows {
        print_row(row);
    }
}

fn print_row(row: &Row) {
    let disk = format!(
        "{:.3}/{:.3}",
        row.fg_disk as f64 / 1_048_576.0,
        row.core_disk as f64 / 1_048_576.0
    );
    let parity = row.parity.label();
    println!(
        "{:<10} {:<24} {:>10.1} {:>10.1} {:>10.1} {:>10.1} {:>10.1} {:>10.1} {:>10.1} {:>10.1} {:>8.2} {:>12} {:>6}",
        row.workload,
        row.tier,
        us(row.fg.p50),
        us(row.fg.p95),
        us(row.fg.p99),
        row.fg.ops_per_s,
        us(row.core.p50),
        us(row.core.p95),
        us(row.core.p99),
        row.core.ops_per_s,
        finite_f64(row.speedup),
        disk,
        parity
    );
    if !row.extra.is_empty() {
        println!("  {}", row.extra);
    }
}

fn us(ns: u64) -> f64 {
    ns as f64 / 1000.0
}

fn write_json(path: &Path, cfg: &Config, report: &Report, rss: u64) {
    let mut out = String::new();
    out.push_str("{\n  \"meta\": {\n");
    push_meta(&mut out, cfg, report, rss);
    out.push_str("  },\n  \"results\": [\n");
    push_results(&mut out, report);
    out.push_str("  ],\n  \"speedups\": [\n");
    push_speedups(&mut out, report);
    out.push_str("  ]\n}\n");
    must(fs::write(path, out));
}

fn push_meta(out: &mut String, cfg: &Config, report: &Report, rss: u64) {
    out.push_str(&format!("    \"events\": {},\n", cfg.events));
    out.push_str(&format!(
        "    \"durable_events\": {},\n",
        cfg.durable_events
    ));
    out.push_str(&format!("    \"read_iters\": {},\n", cfg.read_iters));
    out.push_str(&format!("    \"view_iters\": {},\n", cfg.view_iters));
    out.push_str(&format!(
        "    \"phase_timeout_secs\": {},\n",
        cfg.phase_timeout_secs
    ));
    out.push_str(&format!("    \"segment_bytes\": {},\n", cfg.segment_bytes));
    out.push_str(&format!("    \"tail_events\": {},\n", cfg.tail_events));
    out.push_str(&format!("    \"workers\": {},\n", cfg.workers));
    out.push_str(&format!("    \"seed\": {},\n", cfg.seed));
    out.push_str(&format!("    \"os\": {},\n", json_str(env::consts::OS)));
    out.push_str(&format!(
        "    \"sync_disclosure\": {},\n",
        json_str(&sync_disclosure())
    ));
    out.push_str(&format!(
        "    \"workload_note\": {},\n",
        json_str(workload_note())
    ));
    out.push_str(&format!(
        "    \"fg_sync\": {},\n",
        json_str(fg_sync_method())
    ));
    out.push_str(&format!(
        "    \"sqlite_sync\": {},\n",
        json_str(sqlite_sync_method())
    ));
    out.push_str("    \"sqlite_pragma_fullfsync\": \"off\",\n");
    out.push_str("    \"durable_single_comparison\": \"default_sqlite\",\n");
    out.push_str(&format!(
        "    \"like_for_like_durable_single\": {},\n",
        like_for_like_durable()
    ));
    out.push_str("    \"sqlite_fullsync_pragma_fullfsync\": \"on\",\n");
    out.push_str("    \"sqlite_fullsync_pragma_checkpoint_fullfsync\": \"on\",\n");
    out.push_str(&format!(
        "    \"sqlite_fullsync_sync\": {},\n",
        json_str(sqlite_fullsync_method())
    ));
    out.push_str(&format!("    \"fullfsync_has_effect\": {},\n", apple_os()));
    out.push_str(&format!(
        "    \"fullfsync_platform_note\": {},\n",
        json_str(fullfsync_platform_note())
    ));
    out.push_str("    \"durable_fullsync_comparison\": \"sqlite_fullfsync\",\n");
    out.push_str(&format!(
        "    \"like_for_like_durable_fullsync\": {},\n",
        like_for_like_durable_fullsync()
    ));
    out.push_str(&format!("    \"rss_bytes\": {rss},\n"));
    out.push_str(&format!(
        "    \"parity\": {}\n",
        json_str(overall_parity(report).label())
    ));
}

fn push_results(out: &mut String, report: &Report) {
    for (i, row) in report.rows.iter().enumerate() {
        push_result_row(out, row, "flygraph-db-graph", &row.fg, row.fg_disk);
        out.push_str(",\n");
        push_result_row(out, row, core_engine_name(row), &row.core, row.core_disk);
        if i + 1 != report.rows.len() {
            out.push_str(",\n");
        } else {
            out.push('\n');
        }
    }
}

fn push_result_row(out: &mut String, row: &Row, engine: &str, stats: &Stats, disk: u64) {
    let parity = row.parity.label();
    out.push_str("    {\n");
    out.push_str(&format!(
        "      \"workload\": {},\n",
        json_str(&row.workload)
    ));
    out.push_str(&format!("      \"tier\": {},\n", json_str(&row.tier)));
    out.push_str(&format!("      \"engine\": {},\n", json_str(engine)));
    out.push_str(&format!("      \"p50_ns\": {},\n", stats.p50));
    out.push_str(&format!("      \"p95_ns\": {},\n", stats.p95));
    out.push_str(&format!("      \"p99_ns\": {},\n", stats.p99));
    out.push_str(&format!("      \"p999_ns\": {},\n", stats.p999));
    out.push_str(&format!(
        "      \"ops_per_s\": {:.6},\n",
        finite_f64(stats.ops_per_s)
    ));
    out.push_str(&format!("      \"disk_bytes\": {disk},\n"));
    out.push_str(&format!("      \"parity\": {},\n", json_str(parity)));
    out.push_str(&format!("      \"extra\": {}\n", json_str(&row.extra)));
    out.push_str("    }");
}

fn push_speedups(out: &mut String, report: &Report) {
    for (i, row) in report.rows.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!(
            "      \"workload\": {},\n",
            json_str(&row.workload)
        ));
        out.push_str(&format!("      \"tier\": {},\n", json_str(&row.tier)));
        out.push_str(&format!(
            "      \"speedup\": {:.6}\n",
            finite_f64(row.speedup)
        ));
        out.push_str("    }");
        if i + 1 != report.rows.len() {
            out.push_str(",\n");
        } else {
            out.push('\n');
        }
    }
}

fn json_str(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
