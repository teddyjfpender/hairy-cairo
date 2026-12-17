# Conformance

Everything hairy-cairo emits is compared against something it does not control.

* `corpus/` — 49 small Cairo programs, one directory each (`<name>/program.cairo`), with the
  pinned output of the upstream oracle (cairo-lang 2.19.6, see `corpus/PROVENANCE.json`):
  `program.sierra.json` (upstream versioned JSON), `program.sierra` (upstream text),
  `program.casm.json` (bytecode, per-instruction placement and hints) and `run.json` (status,
  return values, steps, memory holes, builtin counts). `corpus/MANIFEST.sha256` holds the
  SHA-256 of every pinned file. The lint requires at least 40 programs.
* `forgeries/` — inputs the checker must reject; see `forgeries/README.md`.

## Coverage of the corpus

Arithmetic: felt252 (including field division and comparisons through u256), u8, u16, u32,
u64, u128, u256 (add, mul, div/rem, bitwise, square roots), u512 division, i8, i128, wide
multiplication, DivRem, conversions with failed narrowing. Data: arrays, spans and slices,
nested arrays, structs and tuples, enums with payloads, Option/Result with `?`, Box and
Nullable, ByteArray, bytes31, Felt252Dict (insert/get and the entry API, with squash).
Control: loops with `break` values, nested loops, recursion and mutual recursion, generics
over traits, closures, panics with felt and formatted ByteArray messages. Builtins and
syscalls: range_check, bitwise, pedersen, poseidon, ec_op, add_mod/mul_mod (circuits),
keccak and sha256 (syscalls, served by the oracle runner's Starknet context).

Which generic libfuncs this exercises is not computed yet (`hc-conform coverage`, TODO(M2),
docs/spec/09 §9.1).

## `make conform`

1. `hc-conform verify` — recompiles every corpus program with the oracle and requires byte
   equality with the pinned files, a matching manifest, and that every instruction word
   round-trips through `rs/hc-casm`.
2. `hc-conform differential` — runs the Rust (`hc`) and Haskell (`hc-hs`) implementations on
   every corpus program, stage by stage, and compares with the pinned oracle output and with
   each other:

   | Stage | Command each implementation must provide | Compared with |
   |-------|------------------------------------------|---------------|
   | `sierra-sections` | `<bin> sierra-sections <program.sierra>` | the other implementation |
   | `sierra-text` | `<bin> sierra-text <program.sierra.json>` (Sierra text on stdout) | `program.sierra` |
   | `casm` | `<bin> compile <program.sierra.json> -o <out.casm.json>` | `program.casm.json` |
   | `run` | follows `casm`: identical CASM runs identically | `run.json` |

   An implementation that lacks a stage's subcommand (binary missing, or exit 2 with its usage
   text) is **PENDING** for that stage: counted and printed, not a failure. Anything else that
   is not byte-identical is a failure. Running CASM that differs from the oracle's is not
   implemented yet, so a CASM mismatch also fails `run` (TODO(M3), D-EXEC).
3. Precursor certificate round trip — `hc-hs cert-casm` emits a `casm-encoding` certificate for
   every corpus program; `hc-check` must accept each.
4. `hc-conform forgeries` — `hc-check` must reject every precursor forgery
   (`forgeries/encoding`, `forgeries/envelope`) and every mutant derived from step 3; and every
   Sierra→CASM recipe (`forgeries/sierra-casm`) is replayed, must reproduce its recorded
   digests, and is judged by `hc-check sierra-casm` — **PENDING** until the checker has that
   subcommand (docs/spec/04 §4.2, M1).

Corpus programs keep their interesting arithmetic behind `#[inline(never)]` functions so that
constant folding cannot reduce them to a constant return.

To add a program: create `corpus/<name>/program.cairo` with a `fn main()`, run
`make pin-corpus` and `make forge`, then review the new files. Re-pinning existing programs is
a deliberate act (an oracle upgrade) and its diff must be reviewed.
