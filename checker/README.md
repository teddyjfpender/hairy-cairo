# checker — HairyCairoChecker and `hc-check`

The small program that decides whether a certificate is valid. Depends on `../spec` and Lean core
only; the compilers never link it, they only emit the JSON it reads. It starts the Lean runtime, but not the Lean
compiler, which is not in the program ([`lakefile.toml`](lakefile.toml)). `make test-lean` checks that.

```
hc-check lir-sierra <placed.json> <program.sierra.json> <witness.json> [--json]
hc-check sierra-casm <program.sierra.json> <program.casm.json> <cert.json>
hc-check sierra-casm-typed SIERRA CASM CERT --no-gas --json
hc-check source-names SOURCE SIERRA [--module PATH] --json
hc-check source-sierra SOURCE SIERRA --no-gas --json
hc-check source-casm SOURCE SIERRA CASM CERT COSTS --no-gas --json
hc-check sierra-casm-run SIERRA CASM CERT EXECUTION [--trace | --expect-trace FILE] --no-gas --json
hc-check source-eval TARGET SOURCE
hc-check source-compare TARGET POLICY SOURCE CANDIDATE-OBSERVATION REFERENCE-OBSERVATION
hc-check source-check TARGET SOURCE SIERRA CASM CERT EXECUTION [--lir LOWERED LIR-CERT] --no-gas --json
hc-check <certificate.json>...    v1 certificates name their inputs; M0 envelopes are self-contained
hc-check type-sizes <program.sierra.json>   the checker's type sizes (compared with upstream's)
exit 0 = all accepted, 1 = some rejected, 2 = usage / I/O error
```

| Module | Contents |
|--------|----------|
| `HairyCairoChecker/LirSierra` | Typed Lowered replay, AP tracking, stack placement, backward simulation and composition with complete Sierra verification |
| `HairyCairoChecker/Matching` | The same Lowered programs through the [simulation library](../docs/spec/22-simulation.md#229-lowered-blocks-against-sierra). Used by no receipt |
| `HairyCairoChecker/Registry` | the certified implementations: `Impl.build` (runs the proved builders), `Impl.sem`, `Impl.build_sound` (every built fragment implements its Sierra relation), the lemma each hint must cite |
| `HairyCairoChecker/SierraCasm/` | `hc-cert/sierra-casm/v1`: `Json` readers; `Sierra` (program, upstream type sizes, libfunc-to-registry table); `Casm` (words, hint text); `Cert`; `Glue` (layout, entries, references, calls and their ap changes, instances, branches, hints; `docs/spec/04-certificates.md` §4.2) |
| `HairyCairoChecker/SierraCasm/Kernel` | the entry table check, the soundness kernel (Bool re-checks of `Annot.Valid` over the glue's environments), `check`, and `kernelC` (calls), and the theorems `check_sound : CheckSound` and `check_sound_callFree` |
| `HairyCairoChecker/Certificate`, `Check` | the M0 `casm-encoding` envelope (§4.7), kept for the M0 producers |
| `SierraCasm/Automatic*.lean` | [Automatic typing and progress](../docs/spec/automatic-typing.md), all-witness conditional refinement and checked machine replay |
| `Target/{Artifact,Typing,Readout,Sierra}` | [Whole-program claim for one artifact](../docs/spec/21-target-progress.md): inputs, the typing gate, the view of returned cells, and the Sierra side derived from the gate |
| `Target/{Contain,Reflect,Metered}` | [Soundness for every accepted memory](../docs/spec/21-target-progress.md), and the checks that decide the two classes of programs |
| `Target/{Advise,Realize}` | [The reference prover for compiled code](../docs/spec/21-target-progress.md), and the check from which `Whole` follows |
| `Target/Joined` | [Connections](../docs/spec/21-target-progress.md) of the whole-program claim with the simulation library, the passes from Lowered and the end-to-end receipt for addition |
| `Target/{Length,Pass}` | [End-to-end claims](../docs/spec/21-target-progress.md) for whole programs, from Sierra or Lowered blocks, with a bound on the steps computed from the code |
| `Target/{Replay,ContainControls}` | Decide whether a finite memory is an accepted run, and counterexamples for each control-flow check |
| `SourceSierra/*` | [The check from Cairo source bytes to Sierra](../docs/spec/24-source-to-sierra.md): the statements (`Claim`, and `ClaimMetered` with a gas counter), rules for library functions, the exploration and its proof, invariants for loops and recursion (`Fit`, `Widen`), a bound on every run for sources without them (`Stops`), and the composition with the CASM passes |
| `Starknet/*` | [Compiled contract classes](../docs/spec/26-starknet-host.md#268-compiled-contract-classes): every accepted run of a certified class is an execution of its Sierra program with the same system calls and the same hash functions. `Report` makes the receipt of `hc-check finished-calls` |
| `Source/Translation.lean` | [Closed comparison artifacts](../docs/spec/18-independent-assurance.md) from original bytes through a VM return and cross-compiler equivalence |
| `Main` | the executable |

For an open execution, `--trace` adds the pre-step registers, operand
addresses, terminal registers and touched cells. `--expect-trace FILE`
checks a [separate CPU observation](../docs/spec/automatic-typing.md#compare-the-touched-cpu-cells)
against the replay. Both modes require the original execution witness.

To verify a native emission from saved files, run

```sh
hc-hs compile-cairo program.cairo -o program.sierra.json \
  --lir placed.json --lir-cert witness.json --target-cairo 2.22.0
hc-check lir-sierra placed.json program.sierra.json witness.json --json
```

The checker reconstructs numbered operations and edges from the
[post-placement blocks](../docs/adr/0047-placed-lir.md). The receipt binds the
three files, compiler target and metering choice. Compare these with your
expected inputs. The proof starts at the saved blocks. Source elaboration
and the transformations that produced those blocks remain outside its
scope. To extend the result to CASM, check a complete Sierra certificate
against the same Sierra bytes. Under the downstream execution and builtin
assumptions, `LirSierra.check_sound` gives matching return values or a
reachable violation of a primitive precondition. The stronger
`LirSierra.check_sound_typed` requires separate semantic typing evidence
and admissible arguments to exclude that second outcome.

The separate `source-check` mode derives that evidence inside its admitted
fragment and checks both directions of preservation through placed LIR
when `--lir` is supplied. The unmetered execution image is mandatory.
The new receipts cannot authorize a production claim. For the versioned
policies, limits and consumer replay procedure see [chapter 18](../docs/spec/18-independent-assurance.md).

For metered contracts, the v2 local gas table binds fixed entry costs to
Sierra function entry statements. The checker solves the wallet equations
with these constraints. Entry selection, local prices and external effects
remain assumptions. See the [strict verification example](../bench/backend/README.md#reproduce).

Self-tests (`tools/run_checker_tests.py`, `make test-lean`):

- `test/accept/v1-<program>.json`: partial certificates for every program in
  `conformance/corpus/`; `v1-u128_add_call.json` is a complete certificate for
  `test/fixtures/u128_add_call/` (a two-function Sierra program written for this test and
  compiled by cairo-lang 2.22.0).
- `test/reject/v1-*.json`: forgeries. `v1-dropped-range-check` removes the range check that
  constrains the `TestLessThan` hint of `u128_overflowing_add`; `v1-hint-unconstrained` adds a
  hint the certificate does not account for; `v1-hint-uncited`, `v1-hint-wrong-lemma`,
  `v1-hint-in-uncertified`, `v1-scope-overclaimed` and `v1-param-refs` break one claim each.
- `test/accept/v1-callfree-complete.json`: a complete certificate for `test/fixtures/callfree/`
  (call-free; felt252 arithmetic, `u32_overflowing_sub` with both branches, `struct_construct`),
  on which the soundness kernel runs. `test/reject/v1-entry-pc-{wrong,missing}.json` break its
  entry table.
- `test/accept/v1-<program>-claimed.json`: producer certificates for corpus programs rewritten by
  `test/claim_registry.py` to claim the statements the registry gained (locals, structs, gas,
  identities); `test/reject/v1-withdraw-gas-refs.json` and `v1-alloc-local-slot.json` forge one
  claim each.
- `test/accept/ret.json`, `test/reject/{bad-version,empty-body,truncated}.json`: M0 envelope.

Provenance of the v1 fixtures: the certificates were produced from upstream's own compilation
data (statement offsets, reference expressions and `ap` changes from
`cairo-lang-sierra-to-casm 2.22.0` debug info) with `rs/target/release/hc-oracle cert --claims
registry`. The fixtures without `-claimed` in their name then mark some statements as
`uncertified`, to test partial certificates. `test/reasons.json` gives the text that each refusal
must contain, so a case never passes because an unrelated check refused it first.
The checker does not trust the certificates: everything except the fields listed as unverified
in §4.2 is recomputed.

Regression tests for the M1 review findings live in `conformance/forgeries/review/` (run by
`make test-lean`): five forged CASM/certificate pairs this checker accepted at `272443a`, each of
which must now be rejected by a named obligation.

## Entry table (M1-5)

The CASM artifact has no entry table, so the certificate carries one: each `functions[i]` may
give `entry_pc`, the pc of function `i`'s entry. The checker rejects (OBL-GLUE-ENTRY) any given
`entry_pc` that is not the pc of the function's entry statement, and, for every `complete`
certificate (with or without calls), a missing one (`check_entries`, `entries_given`), so the
soundness statements quantify over every function (review2 finding 5). The table is bound to
the certificate's own pcs only: binding it to a deployed class's entry-point table is open.

## Checking gas amounts

The verifier can supply upstream amounts, local costs, or both.

```sh
hc-oracle gas-meta program.sierra.json -o amounts.json
hc-oracle gas-costs program.sierra.json -o costs.json
hc-check sierra-casm program.sierra.json program.casm.json cert.json --costs costs.json --meta amounts.json
```

With `--costs`, the Lean solver computes the constant wallet and checks that
every branch is covered. With both options it requires exact agreement with
`--meta`. The trusted local inputs include regular libfunc costs, builtin
token counts and alignment changes. The checker binds both files to the
SHA-256 of the Sierra JSON and rejects duplicate rows. Neither file can be
supplied by the certificate. The older certificate-file interface accepts
`--meta` alone. Without either input the checker rejects claims requiring a
gas amount. The metadata covers withdrawals, redeposits and unspent gas
queries. See [ADR 0012](../docs/adr/0012-partial-checks-and-gas.md).

OBL-GLUE-FRAME: every certified `alloc_local` must lie inside the cells its function's
`finalize_locals` reserves, without overlapping another, and every `alloc_local` and
`finalize_locals` of such a function must be certified (review2 finding 3).

## Check a gas limit

```sh
hc-check gas-limit SIERRA COSTS LIMITS --json
```

`LIMITS` (`hc-cert/gas-limit/v1`) proposes one number for each Sierra statement: the most gas that
the program takes from there on. It also has a price for each repetition of a loop, the prices of
the builtins and those of the system calls. The checker computes the composed gas ledger, as for
`gas-costs`, and compares each statement with those that can follow. A proposal that is too low
anywhere is refused with `OBL-GAS-LIMIT`.

`HairyCairoChecker.Gas.Limit.Capped.sound` is the theorem behind the receipt
(`hc-check/gas-limit/v1`). It speaks about the Sierra program and not about CASM. It counts
repetitions but does not limit them. [`hc bound`](../docs/bound.md) makes the proposal.

## Check an exact set of artifacts

Append `--json` to `hc-check sierra-casm-complete SIERRA CASM CERT --meta META --costs COSTS`
or `hc-check sierra-casm-complete SIERRA CASM CERT --no-gas`. The checker prints
one [verification receipt](../docs/adr/0025-receipts.md) after the kernel accepts.
Its SHA-256 fields bind every input byte. It also records the gas mode and counts
of conditional proof scopes. Retain the original artifacts for independent replay.
A receipt is unsigned and cannot establish acceptance on its own.

## Soundness

`check_sound : CheckSound` (`SierraCasm/Kernel.lean`; axioms: `propext`, `Classical.choice`,
`Quot.sound`): if `check` accepts a `complete` certificate, then for every function `f` with table
entry `e`, every entry state with `ap = fp` and arguments of `f`'s parameter sizes laid out at
`[fp - n - 2] .. [fp - 3]`, every run of the loaded code from `base + e` that stays in the code
and ends when a `return` executes in `f`'s own frame (`fp` back at the entry's; callees' `ret`s
run in deeper frames) is matched by a Sierra execution of `f`, callees included (`Returns.call`),
returning exactly the values at `[ap - m] .. [ap - 1]`, or by one that reaches an ill-typed
invocation. Recursion is covered: the induction is on the run's length, and a callee's run is a
strict part of its caller's. Hypotheses: memory total; code below `2^64`; `ap < 2^64` and the
range-check hypothesis at every state the run visits. For such certificates `check` runs
`kernelC` after the glue (`OBL-SOUND` if it disagrees) and the summary says "check_sound
applies"; the glue is then not trusted. `check_sound_callFree` is the earlier call-free form
(runs that stop at the first `ret`), kept proved.

The call kernel needs per-statement frame facts (`Frm`: the returned values' cell counts, the
function's `ap` change if known, `ap - fp` if known). `frmsOf` computes them by unverified code;
only their check (`stmtOkCB`) is proved, so a wrong computation can only cause a rejection.
After a call, `ap`-based references survive shifted by `2 + d` when the callee's `ap` change `d`
is known, and are dropped otherwise (`Env.keepAcross`).

The theorem is about `meaning p md` under the chosen gas amounts. Layout
parameters such as a slot or frame size leave this meaning unchanged
(`Sierra.implFor_sem` and `meaning_of_instAt`).

A partial certificate can omit a proof even where the registry has one.
Use `--claims registry` when producing certificates to exercise the full
registry. `Shape.lean` checks structural properties of unproved bodies.
Acceptance remains conditional on their effects, output references and AP
changes. The structural checks do not upgrade a partial certificate.
