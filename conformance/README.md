# Conformance

Everything hairy-cairo emits is compared against something it does not control.

> **Supported target.** Cairo 2.22.0 is the only supported target and the only profile in the
> release gate (`make check`, `make production-preflight`). The committed `corpus/` below holds its
> artifacts, pinned by `profiles/2.22.0`. `make corpus` builds them again in
> `build/targets/2.22.0/corpus` and compares both with the pins.

* `corpus/` — 100 Cairo programs, one directory each (`<name>/program.cairo`), with the
  pinned output of the upstream oracle (cairo-lang 2.22.0, see `profiles/2.22.0/PROVENANCE.json`):
  `program.sierra.json` (upstream versioned JSON), `program.sierra` (upstream text),
  `program.casm.json` (bytecode, per-instruction placement and hints) and `run.json` (status,
  return values, steps, memory holes, builtin counts). `corpus/MANIFEST.sha256` holds the
  SHA-256 of every pinned file. The lint requires at least 40 programs.
* [Direct Sierra](sierra/README.md) exercises coupons, size-estimation calls and
  all widths of the second limb verifier. Together the suites invoke the 287
  generic IDs that the pinned oracle reports.
* `descriptions/ranges.sierra` holds operation instances that no Cairo program of the corpus
  reaches, and `descriptions/refused/` holds programs that upstream and both backends refuse. `make check-descriptions`
  uses them to compare the [shared descriptions](../libfuncs/README.md) with upstream. It also generates
  declarations of every operation and type and compares which of them each side accepts.
* `gas/` holds two versions of a small contract and what Starknet Foundry saved for their tests, for
  `tools/test_gas.py`. `tools/gen_gas_fixture.py` writes `saved.json.gz`.
* `advice/` holds a contract with places that `hc advise` must improve and places that it must leave
  alone, for `tools/test_advise.py`. `tools/gen_advice_fixture.py` writes `saved.json.gz`.
* `bound/` holds two contracts for `tools/test_bound.py`: functions named `fixed_...` have a gas limit
  for all inputs, and functions named `open_...` have a parameter. `tools/gen_bound_fixture.py` writes
  `saved.json.gz`. `runner-prices.json` has the system call prices of the Cairo runner.
* [`openzeppelin-erc20/`](openzeppelin-erc20/README.md) holds the OpenZeppelin ERC20 class that the proofs about a real
  token use, with its build settings and digests. `tools/oz_erc20.py` checks it and builds it again.
* `operations/` holds the samples and hand-written proofs of the
  [operation workbench](../docs/operation-workbench.md). `make check-operations` runs them.
* `rules/` holds the samples of the [optimization lab](../docs/optimization-lab.md). `make check-rules`
  runs them.
* `forgeries/` — inputs the checker must reject; see `forgeries/README.md`.
* [Memory probes](probes/memory/README.md) preserve exploratory inputs outside the pinned corpus.
* `dishonest-memory/` holds the sources of the executions with a dishonest allocator in the
  [trust base](../docs/spec/02-trust-base.md). `tools/check_dishonest_memory.py` compiles them again.
* `arena-check/` holds two executables whose upstream wrapper `tools/check_arena_validation.py`
  compares with the arena check of the trust base.
* `vm-contracts.json` pins, for each 2.22.0 corpus program and route, the result of checking both
  memory contracts on its run on the Cairo VM (`tools/check_vm_contracts.py`).
* `certify-coverage.json` pins, for each corpus program with and without gas and each pinned Starknet class,
  the claims and refusals of `hc certify` (`tools/certify_coverage.py`). The README table comes from it. It also has the
  corpus with gas through the official front end, and the programs of `official/`.
* `official/` holds small programs in the style of a tutorial, most of them with `println!`. `hc certify` must certify each
  one with the official front end, and offer that front end if ours refuses the program.
* `source-frontier.json` lists, for the corpus programs, the guide examples and the pinned Starknet classes, everything
  that we know to be missing from Cairo source to CASM (`tools/source_frontier.py`). It is
  [a plan](../docs/spec/source-frontier.md) and not evidence.
* `dictionary-runs.json` pins, for each 2.22.0 corpus program with a dictionary and each route, the
  recorded run behind upstream's executable wrapper that meets every premise of the dictionary
  theorem (`tools/check_dictionary_runs.py`).

## Native front-end regression checks

`make conform` checks [the native floor](native-floor.json) for each corpus and
O1 program in both gas modes. `pass` means that both native backends matched
the oracle CASM and the pinned VM returned the same outcome and values.
`both_reject` records a verified rejection of a gas-only API in unmetered
mode. The `renumbered` check preserves all Sierra names and allows only
identifier renumbering. `same_resources` requires exact step, memory-hole and
builtin counts on every listed input. Bytecode length and gas remain separate
measurements. A match on another program cannot compensate for a lost match.

To propose a new floor, rerun the complete `tools/check_native.py` command
from `make conform` with `--propose-floor build/native-floor.next.json`.
Review `git diff --no-index conformance/native-floor.json build/native-floor.next.json`
before updating the tracked file. Subset runs with `--only` or
`--metered-corpus` can check the selected programs against the existing
floor. Generating a proposal requires both modes and the full inventory.

## Coverage of the corpus

Arithmetic: felt252 (including field division and comparisons through u256), u8, u16, u32,
u64, u128, u256 (add, mul, div/rem, bitwise, square roots), u512 division, i8, i128, wide
multiplication, DivRem, conversions with failed narrowing. Data: arrays, spans and slices,
nested arrays, structs and tuples, enums with payloads, Option/Result with `?`, Box and
Nullable, ByteArray, bytes31, Felt252Dict (insert/get and the entry API, with squash).
Control: loops with `break` values, nested loops, recursion and mutual recursion, generics
over traits, closures, panics with felt and formatted ByteArray messages. Builtins and
syscalls: range_check, bitwise, pedersen, poseidon, ec_op, add_mod/mul_mod (circuits),
keccak, SHA-256, SHA-512 and Starknet operations. The breadth additions exercise
integer constants, narrow arithmetic, signed conversions, storage, contract calls,
events, execution information and elliptic curve syscalls.

The [breadth checkpoint](../docs/milestones/BREADTH-status.md) distinguishes libfunc
invocations in the source Sierra from support in the compilers and checker. It is history, for Cairo 2.19.6.

The additional 24 Cairo cases exercise AP revocation, gas reserves, both
BLAKE2s opcodes, M31 and QM31, circuit inversion and failure, deferred array
lengths, snapshot operations and diagnostics. The registry test runs both
producers with `--claims registry`. The Lean gas solver recomputes the
constant amounts using the verifier's local costs and token usages.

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
   | `casm` | `<bin> compile <program.sierra.json> -o <out.casm.json> --cert-v1 <cert.json>` | `program.casm.json`, every field but `producer` |
   | Sierra text input | `<bin> compile-sierra <program.sierra> -o <out> --cert-v1 <cert>` | same CASM and certificate as the JSON input |
   | `certificate` | the `<cert.json>` that `compile` wrote | the oracle's v1 certificate (`hc-oracle cert`), byte for byte |
   | `checked` | `hc-check sierra-casm <program.sierra.json> <out.casm.json> <cert.json>` | exit 0 |
   | `run` | follows `casm`: identical CASM runs identically | `run.json` |
   | `casm (rust = haskell)` | the two `compile` outputs | each other, every field but `producer` (D-HS-RS) |
   | `certificate (rust = haskell)` | the two `<cert.json>`s | each other, byte for byte |

   The pairwise stages also fail when one implementation compiles a program the other declines
   (08 §8.2 item 4: they must agree on accept vs reject).

   An implementation that lacks a stage's subcommand (binary missing, or exit 2 with its usage
   text) is **PENDING** for that stage, and one that declines a program outside its subset
   (exit 3) is **UNSUPPORTED** for it: both are counted and printed, not failures. Anything else
   that is not identical is a failure. Running CASM that differs from the oracle's is not
   implemented yet, so a CASM mismatch also fails `run` (TODO(M3), D-EXEC).
3. Precursor certificate round trip — `hc-hs cert-casm` emits a `casm-encoding` certificate for
   every corpus program; `hc-check` must accept each.
4. `hc-conform forgeries` — `hc-check` must reject every precursor forgery
   (`forgeries/encoding`, `forgeries/envelope`) and every mutant derived from step 3; and every
   Sierra→CASM recipe (`forgeries/sierra-casm`) is replayed, must reproduce its recorded
   digests, and is judged by `hc-check sierra-casm`. Every genuine triple must be accepted and
   every *claimed* forgery rejected; an accepted claimed forgery is a soundness failure and fails
   the run (`forgeries/README.md`).

The oracle compiles each `program.cairo` mounted at a fixed virtual directory
(`hc_oracle::compile::VIRTUAL_ROOT`, `/hc-oracle`), because upstream embeds source paths in some
debug names (closure types); the pinned Sierra therefore does not depend on where the checkout
lives.

Corpus programs keep their interesting arithmetic behind `#[inline(never)]` functions so that
constant folding cannot reduce them to a constant return.

To add a program: create `corpus/<name>/program.cairo` with a `fn main()`, run
`make pin-corpus` and `make forge`, then review the new files. Re-pinning existing programs is
a deliberate act (an oracle upgrade) and its diff must be reviewed.

### Advancing the proof coverage gate

The registry floor tracks unproved statement indices for each pinned Sierra
digest. A newly missing proof fails even if a different statement gained one.
To protect new proofs, run the same `tools/check_gas.py` command as
`make conform` with `--write-floor build/proposed-floor.json` appended.
Choose a fresh output path. All producer comparisons, Lean checks, negative
controls and the existing gate must pass before the tool writes the proposal.
Review its diff against `conformance/registry-floor.json` before adopting it.

### Public corelib coverage

`corelib-api.json` pins declarations parsed by `hc-syntax` on the verified
Cairo 2.22.0 corelib tree, including configuration differences between gas
modes. It also freezes the concrete examples linked to those declarations.
A declaration without an example is untested. A positive example covers
the recorded call and inputs only. The conformance run repeats these
calls through both driver CLIs with the builtin and indexed corelibs and
writes the execution evidence to `build/conform/corelib-api.json` (the
legacy run adds the version delta). To review an upgrade, replace `--check`
in that Makefile recipe with `--freeze` and a fresh path, then inspect both
the declaration changes and the executable examples before changing the pin.

There are 100 pinned examples, including 13 expected rejections.
Across metered and unmetered surfaces, positive cases link to 986 of 4,056
declaration entries, and 3,070 are untested. A declaration can have both positive and negative cases.
The pin binds the input, the exact examples and their expected diagnostics.

### Independent semantic checks

`make test-assurance` runs the [shared wrong-answer regression](probes/equality/obligations.json),
mathematical and mutation checks, and the recorded [gas](../docs/spec/gas-model.md),
[control flow](../docs/spec/control-flow.md), [dictionary](../docs/spec/dictionary-model.md),
[host](../docs/spec/host-assurance.md)
and [publication](../docs/spec/publication.md) histories. `make assurance-coverage`
checks both metered manifests, the individual [automatic typing floors](../docs/spec/automatic-typing.md)
and [class bindings](../docs/spec/class-binding.md). They run in
`make check`. See [independent assurance](../docs/spec/18-independent-assurance.md)
for the optional OCaml execution check, fresh Quint runs and limits of the evidence.

For metered compatibility run `python3 -I tools/check_readiness.py --require gas`
after conformance. A passing regression floor allows existing discrepancies.
The stricter command fails on a difference in any measured outcome or counter.
