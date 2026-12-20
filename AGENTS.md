# AGENTS.md

## Do Not
- Do not write comments of any kind in any file. Only the Cargo.lock header and `#!` shebangs are exempt.
- Do not add external crates to `[dependencies]`. `[dependencies]` MUST stay empty. `src/` is `std`-only.
- `proptest` is allowed in `[dev-dependencies]` for differential property testing.
- Do not use Mathlib, Lake, `sorry`, `admit`, or nonstandard axioms in Lean. Pure core Lean 4.37.1 only.
- Do not use `unsafe` anywhere.
- Do not use `.unwrap()` or `.expect()` in `src/`.
- Do not `mod` or import `tests/` or `tests/oracle/` from `src/`.
- Do not modify Step 0 files `tests/flygraph-db.lean` or `tests/oracle/mod.rs` without explicit owner unlock.
- Do not overwrite or compact closed segments. Active-segment truncation is allowed only for torn-tail recovery to the last valid CRC frame.
- Do not add `utils.rs`, `helpers.rs`, or `common.rs`.
- Do not exceed 2 directory levels in `src/`.

## Workflow
Lean first, then Oracle, then Tests, then Implementation. One component at a time.

## Verification
```
cargo check
cargo fmt --check
cargo clippy --all-targets -- -D warnings -W clippy::unwrap_used -W clippy::expect_used -W clippy::cognitive_complexity
cargo test
lean tests/flygraph-db.lean
```
`lean tests/flygraph-db.lean` must exit 0 with no output. Zero comments across the repository.
Default `cargo test` and CI stay lightweight. Heavy benches run locally, not in default test or CI.
