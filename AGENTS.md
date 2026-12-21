# AGENTS.md

## Do Not
- Do not write comments of any kind in any file. Only the Cargo.lock header and `#!` shebangs are exempt.
- Do not add external crates to `[dependencies]`. `[dependencies]` MUST stay empty. `src/` is `std`-only.
- `proptest` is allowed in `[dev-dependencies]` for differential property testing.
- Do not use Mathlib, Lake, `sorry`, `admit`, or nonstandard axioms in Lean. Pure core Lean 4.37.1 only.
- Do not use `unsafe` anywhere.
- Do not use `.unwrap()` or `.expect()` in `src/`.
- Do not `mod` or import `tests/` or `tests/oracle/` from `src/`.
- Do not overwrite or compact closed segments. `open` and `open_existing` never truncate `log.fglog`. Truncation to the last valid CRC frame happens only in explicit `EventLog::repair`.
- Do not add `utils.rs`, `helpers.rs`, or `common.rs`.
- Do not exceed 2 directory levels in `src/`.
- Keep PRs small, focused, and simple.

## Workflow
Lean first, then Oracle, then Tests, then Implementation. One component at a time.

## Verification
```
cargo check
cargo fmt --check
cargo clippy --all-targets -- -D warnings -W clippy::unwrap_used -W clippy::expect_used -W clippy::cognitive_complexity
cargo test
lean --root tests/lean -o tests/lean/EventLog.olean tests/lean/EventLog.lean
LEAN_PATH=tests/lean lean --root tests/lean -o tests/lean/Index.olean tests/lean/Index.lean
LEAN_PATH=tests/lean lean --root tests/lean -o tests/lean/Segments.olean tests/lean/Segments.lean
LEAN_PATH=tests/lean lean --root tests/lean -o tests/lean/Snapshot.olean tests/lean/Snapshot.lean
LEAN_PATH=tests/lean lean --root tests/lean -o tests/lean/Reader.olean tests/lean/Reader.lean
LEAN_PATH=tests/lean lean --root tests/lean tests/lean/Trace.lean
```
Lean compiles `tests/lean/EventLog.lean` to `.olean`, then `Index.lean`, `Segments.lean`, `Snapshot.lean`, `Reader.lean`, and `Trace.lean` with `LEAN_PATH`. All commands must exit 0 with no output. Zero comments across the repository.
Default `cargo test` and CI stay lightweight. Heavy benches run locally, not in default test or CI.
