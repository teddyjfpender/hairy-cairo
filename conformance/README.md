# Conformance

Everything hairy-cairo emits is compared against something it does not control.

* `corpus/` — small Cairo programs, one directory each (`<name>/program.cairo`), with the pinned
  output of the upstream oracle (cairo-lang 2.19.6, see `corpus/PROVENANCE.json`):
  `program.sierra.json` (upstream versioned JSON), `program.sierra` (upstream text),
  `program.casm.json` (bytecode, per-instruction placement and hints) and `run.json` (status,
  return values, steps, memory holes, builtin counts). `corpus/MANIFEST.sha256` holds the
  SHA-256 of every pinned file.
* `forgeries/` — certificates the checker must reject; see `forgeries/README.md`.

`make conform` runs, in order:

1. `hc-conform verify` — recompiles every corpus program with the oracle and requires byte
   equality with the pinned files, a matching manifest, and that every instruction word
   round-trips through `rs/hc-casm` (the Haskell `hc-casm` test-suite does the same).
2. `hc-conform differential` — runs the Rust (`hc`) and Haskell (`hc-hs`) Sierra readers on every
   corpus program and requires byte-identical output.
3. Certificate round trip — `hc-hs cert-casm` emits a `casm-encoding` certificate for every
   corpus program; `hc-check` must accept each.
4. `hc-conform forgeries` — `hc-check` must reject every forgery here and every mutant derived
   from the certificates of step 3.

Corpus programs keep their interesting arithmetic behind `#[inline(never)]` functions so that
constant folding cannot reduce them to a constant return.

To add a program: create `corpus/<name>/program.cairo` with a `fn main()` and run
`make pin-corpus`, then review the new files. Re-pinning existing programs is a deliberate act
(an oracle upgrade) and its diff must be reviewed.
