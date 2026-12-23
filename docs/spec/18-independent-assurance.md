# 18 Independent assurance for Cairo

**Status on 19 December 2026**. Experimental, for Cairo 2.22.0, the only supported
target. Cairo 2.19.6 is legacy, no longer part of the release gate and pending
removal; 2.19.6 results below are legacy measurements from `make legacy-2.19.6`.
A small closed language, five exact open addition templates and ten
metered programs have a checked path from original source bytes
through an actual VM return.
The general production gate remains closed.
[Chapter 17](17-source-assurance.md) specifies the full release obligations.
[ADR 0050](../adr/0050-independent-assurance.md) explains the change in authority.

## Run the check

After `make setup` and `make hs rs lean`, run from the repository root.
Each compilation needs a new destination. Keep the original source outside
the submitted bundle and choose the version independently.

```sh
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)"
export HC_CHECK="$PWD/checker/.lake/build/bin/hc-check"
hc=rs/target/release/hc
src=conformance/probes/equality/runtime.cairo
mkdir -p build
out=$(mktemp -d "$PWD/build/compare.XXXXXXXX")
"$HC_CHECK" source-eval 2.22.0 "$src"
for side in native upstream; do
  "$hc" compile-closed "$src" --target-cairo 2.22.0 --pipeline "$side" -o "$out/$side"
  "$hc" verify-closed "$out/$side" --against "$src" --target-cairo 2.22.0 --pipeline "$side"
done
```

The native pipeline runs the Haskell frontend, saves placed LIR, compares
the Rust and Haskell backend outputs, and checks the exact Sierra used in
the LIR replay. Upstream mode runs the matching release oracle to produce
Sierra, CASM and the registry certificate. No upstream LIR is assumed.
A native build works without the oracle. If `HC_ORACLE` is set for an
upstream build, it must point at the requested release.

Both modes compute a memory witness with the [Rust interpreter](../../rs/hc-compile/src/execution.rs).
Lean independently decodes the bytecode, proves the return on that image
and compares the complete result against its source interpretation. The
[driver](../../rs/hc-cli/src/closed.rs) publishes a new directory only after
a successful check. A refusal leaves no new bundle. Replay needs `hc`,
`hc-check`, the selected profile, the independent source and these exact files.

| File | Where used |
| --- | --- |
| `program.sierra.json`, `program.casm.json`, `program.cert.json` | Both modes, typed and complete backend verification |
| `program.lir.json`, `program.lir-cert.json` | Required in native mode, both LIR and Sierra digests checked |
| `execution.json` | Both modes, relocated memory and step count up to the final RET |
| `source-receipt.json` | Both modes, recomputed byte for byte when consuming a bundle |

Replay uses the verifier's selected checker. It executes neither submitted
code nor a submitted compiler. The source hash covers every original byte.
SHA-256 digests bind each input to the receipt. A receipt is unsigned.
Authenticating the source, version, toolchain, environment and publication
channel is the consumer's responsibility. The `upstream` label identifies
a profile. Neither that label nor a successful replay proves who ran a
compiler. The fields `compatibility` and `producer_provenance` explicitly
record those limits.

## Evidence levels

| Entry point | What the consumer obtains | What still needs evidence |
| --- | --- | --- |
| `sierra-casm` with partial sites | Local checks with dependencies on unchecked sites | All missing sites and the complete kernel check |
| `sierra-casm-complete` | Conditional refinement for the selected Sierra relations | The machine premises and the possible `IllTyped` outcome |
| `sierra-casm-typed` | A total, unique, typed Sierra return for all admissible inputs to every function, and matching stacks for admissible returning machine runs | An actual machine execution, input admissibility at use, and any earlier stages |
| [`sierra-casm-funded`](automatic-typing.md#explicit-counter-domains-for-charged-calls) | Every function is safe and has exactly its declared return family for typed inputs within the printed gas limit. Paying the entry reserve bounds the returned gas by the original budget. | The caller must enforce the counter domain. A machine return requires `Automatic.Run`. No source or deployment proof. |
| [`sierra-casm-outcomes`](automatic-typing.md#exact-return-families-for-panic-paths) | Safe Sierra execution and the exact set of possible returns, including all pointer choices on the supported panic paths | Machine execution existence, allocation and panic contents |
| [`sierra-casm-math-report`](mathematical-operations.md#checking-concrete-invocations) | A diagnostic for every concrete invocation, with a standalone proof for each positive row | All unresolved rows, composition inside the program and source correctness |
| `sierra-casm-rc-plan` | A diagnostic: whether each range-check site has the local chain shape (stage A), whether the whole program threads one range-check pointer from each function's parameter to its return (stage B), and whether the program passes the proved check `rcValidB` (`checked`). For a passing certificate, `Annot.rc_of_segment` (`Refine/RcFlow.lean`) derives every reachable invocation's `RcHyp` from the AIR range-check segment premise on the received and returned pointers | The report itself discharges nothing. It shows the kernel's verdict as `range_segment`. The kernel's `rcSegmentB` (`SierraCasm/Kernel.lean`) adds entry and ABI checks to `rcValidB` and sets `Report.rcSegment`, which is evaluated only when a receipt reads it (`check_rcSegment` holds either way). When it passes, `V1.check_rc` (`SierraCasm/RcSound.lean`) derives `check_sound`'s per-site range-check premise from the trusted AIR builtin contract `V1.RcAir`, a run shorter than 2^64 steps (justified by the proof system's maximum trace length) and code loaded at least 2^32 below 2^64. These three premises form the opt-in trust policy `air.range_check`, **off by default** (`tools/trust-policy.json`, `tools/trusted-sources.txt`, [trust base](02-trust-base.md#opt-in-trusted-contracts)). `RcAir` assumes, for the received pointer `P` and the returned pointer `Q`, that `P < 2^64`, `P <= Q`, `Q < 2^64` and every cell of `[P, Q)` is below `2^128`. The AIR justifies it for a top-level entry function when the runner or bootloader passes the range-check segment base and ties `Q` to the public `stop_ptr`. For a contract entry point, which receives a mid-segment pointer, it also needs the Starknet OS conditions in [the trust base](02-trust-base.md#contract-entry-points-receive-a-mid-segment-pointer), pending human review. Any other instantiation is not covered. An artifact that calls the runner's return word right after the bytecode (a `runtime_return` row) also needs `V1.RcTail`, the separate opt-in policy `starknet_os.program_tail`, off by default ([trust base](02-trust-base.md#helper-calls-and-the-runners-return-word)). The operation report states the verdict, the open obligations and the assumptions as `range_segment`. The release gate (`tools/check_release_coverage.py`) always checks the verdict with `inspect_range_segment`, which re-derives the open list from the indexed obligations, the verdict and the exact theorem and assumption names, so a missing, forged or detached verdict discharges nothing. It reads `range_segment.open_obligations` only under `--assume air.range_check` (`HC_ASSUME`), plus `starknet_os.program_tail` when `range_segment.runtime_return.required`; with the policy off every `range_check` row stays open. `RANGE_DISCHARGED` (`tools/check_automatic_coverage.py`) pins exactly which programs each release and route discharges, so a lost or new discharge needs review, and `RANGE_RUNTIME_RETURN` which of them need the runner's word. Every other program keeps its `range_check` rows. The cells a branch relies on are counted per path ([trust base](02-trust-base.md#range-check-cells-per-path)): a path that relies on a cell past the pointer it hands on is refused (`rcCarOk`, controls in `tools/check_rc_plan.lean`, mutations in `tools/check_source_mutations.py`). The report's `path_sites` lists each path-dependent site, and `tools/measure_rc_plan.py` compares it with its own decoding of the emitted bytecode |
| `sierra-casm-run` | The typed result and a constructive execution on a closed or open image through RET | Source interpretation and the premises for runs on other images |
| `source-check` | Source legality and both directions of preservation for the closed fragment, including a checked execution. Optional LIR is checked against the same Sierra. | Broader Cairo, costs, external effects, compatibility and deployment |
| [Open addition harness](#open-overflowing-addition) | Source, Sierra, native LIR and VM results for all operand pairs on accepted unsigned addition layouts. | Audited proofs for fixed files, unmetered execution, one pointer base and two bytecode layouts. |
| [Field arithmetic harness](#field-arithmetic-and-a-nested-call) | Both entries of one exact metered source, native LIR, typed Sierra and VM execution for every field input on both pipelines. | Audited proof invoked by the coverage driver. One layout without hints, builtins or gas operations. |
| [Finite input harness](#finite-input-domains) | Both entries of `boolean_ops` and `bounded_nonzero` through native LIR, Sierra and the VM on both pipelines, covering the full declared domains. | Audited proofs invoked by the coverage driver. Exact files and layouts with no hints, builtins or gas operations. |
| [Constant pair](#constant-pair) | Every invocation and the complete source return through RET on both pipelines. | One closed file with two literal extern declarations and an empty gas ledger. |
| [Retained fields and integer constants](#retained-fields-and-integer-constants) | All six entries on both pipelines, including all field inputs, AP revocation and the complete returned tuple. | Two exact files with no hints or builtin pointers. |
| [Starknet address conversions](#starknet-address-conversions) | Four entries including both open conversions over the whole field. The actual three range cells and selector are checked at each cast, including five nested casts. | One exact program. This proof covers values and leaves host interaction open. |
| [Unsigned narrowing](#unsigned-narrowing) | Both entries, all u128 inputs, all three option tags and payloads, and the actual range cells in every admissible return. | One exact file and layout. The general return theorem assumes `Automatic.Run`. |
| [Gas balance](#gas-balance) | Token conservation and the two readings through RET for all 64-bit gas inputs. | One exact file with fixed gas costs and no runtime prices. |
| [Deferred guarantees](#deferred-guarantees) | Both pipelines implement all three `bounded_guarantees` entries, including the physical cells of both nested splits. | Exact file and layout. Returning runs must satisfy the machine and range-check premises. |
| `source-eval`, `source-compare` | Independent expected values and an optional policy decision on two observations | No claim about the origin, execution or verification of either artifact |

The new gates never promote partial or conditional evidence to a stronger
level. They emit `production: false`. A diagnostic for an unsupported
fragment is a coverage result. A recognized illegal constant has a separate
diagnostic. The [automatic typing guide](automatic-typing.md) names the
admitted types, rules, traversal limits, VM assumptions and receipt formats.

For a standalone typed build, use distinct paths for each output. Keep the
original Sierra. For a metered build replace `--no-gas` with `--costs COSTS
--gas-meta META` and supply `--costs COSTS --meta META` at replay.

```sh
s="$out/native/program.sierra.json"
"$hc" compile "$s" --target-cairo 2.22.0 --no-gas --require-complete --require-typed \
  --cert-v1 "$out/cert.json" --receipt "$out/typed.json" -o "$out/casm.json"
"$HC_CHECK" sierra-casm-typed "$s" "$out/casm.json" "$out/cert.json" --no-gas --json
```

## Constant pair

[Constants.lean](../../checker/HairyCairoChecker/Source/Constants.lean)
recognizes the exact `legacy_constants` file for each release. There is
one entry with no arguments. Its result is the ordered tuple of the Cairo
prime minus 11 and the unsigned bytes31 value `0x89abcdef`. The proof
checks the nominal field types and requires the unique entry at offset zero,
two signed immediate stores, no hints and the final RET. The memory image
reads its data from the machine words. The source result comes from the
two mathematical literals.

The [paired test](../../tools/check_compiled_constants.lean) checks each
producer separately and rejects 20 changes per translation. These include
reordering the tuple, replacing a signed word with a congruent residue,
changing a saved pointer and stopping at the wrong instruction.
The coverage gate also requires standalone proofs for all four invocations
on both routes. This closed example exercises the full set of checks for
one fixed file with an empty gas ledger.
The [external VM suite](cairo-vm-lean.md#plain-executions) checks the entire
image and all three CPU steps on 2.22.0, and on 2.19.6 if the legacy oracle
is given, with 26 additional rejections per release and producer.

## Direct metered source check

`hc-check source-check-metered` recognizes the exact release-specific
files for [field arithmetic](#field-arithmetic-and-a-nested-call),
[Boolean operations and positive bounded values](#finite-input-domains),
[the constant pair](#constant-pair), [deferred guarantees](#deferred-guarantees),
[revocation and integer constants](#retained-fields-and-integer-constants),
[unsigned narrowing](#unsigned-narrowing), [Starknet address conversions](#starknet-address-conversions)
and [gas balance](#gas-balance). It constructs executions
internally. The verifier supplies the original file, version, metadata
and local costs. Neither a producer's observation nor a test report is an
input to the command.

To check the pinned 2.19.6 caller and both of its open functions, use the
following commands after the build above.

```sh
oracle=rs/oracle-219/target/release/hc-oracle-219
base=conformance/corpus/bounded_guarantees
s="$base/program.sierra.json"
"$oracle" cert "$s" --claims registry -o "$out/ref-cert.json"
"$oracle" gas-meta "$s" -o "$out/ref-meta.json"
"$oracle" gas-costs "$s" -o "$out/ref-costs.json"
"$HC_CHECK" source-check-metered 2.19.6 "$base/program.cairo" "$s" \
  "$base/program.casm.json" "$out/ref-cert.json" \
  --meta "$out/ref-meta.json" --costs "$out/ref-costs.json" --json
```

For the native pipeline insert `--lir LIR LIR_CERT` before `--meta` and
use the native Sierra, CASM, certificate and their own pricing inputs.
The [selector](../../checker/HairyCairoChecker/Source/Metered.lean) retains
the proof for the entire selected file. `Metered.sound` applies to all
admissible inputs and Sierra execution contexts. `Metered.lowered` also
applies to the placed blocks after a successful replay. Every source
behavior has a machine execution through RET. The converse covers every
returning image satisfying `Automatic.Run`.

The file and release determine a single `Kind.specification`, input
encoding and full result before either artifact is examined. The
`policy_source` and `policy_abi` theorems require every selected policy
to use them. `Metered.distinct` proves that the selected entry and flattened
arguments together distinguish all legal calls. `exact_return` fixes every
returned cell, and `exact_execution` proves an honest execution exists
with exactly that answer and cannot get stuck.

For two separately checked artifacts of the same file and release,
`Metered.compatible` transfers every possible result to an honest execution
of the other artifact. `Metered.agree` proves equality even for different
allowed returning images. Both conclusions use the independent source
proofs. Running two compilers and comparing their answers alone would still
allow a shared error. These theorems make no claim about gas equality.

The `hc-check/source-metered/v2` receipt binds the source and all five
backend files and, when present, the LIR and its certificate. Nine
programs require an empty gas ledger. The gas balance proof checks fixed gas reads
and reports `fixed-gas-reads`. These proofs do not establish pricing
parity, general parsing, compiler provenance or production readiness.
`make assurance-coverage` runs the installed command and the test drivers
on both pipelines for the 2.22.0 release profile. Look for `source_receipts` and
`source_proof` in each supported row of `build/conform/metered-coverage.json`.
That file is the release report: it is labelled `"release": "2.22.0"` and holds
exactly the 2.22.0 profile. `make legacy-2.19.6` writes the legacy profile to a
separate, unlabelled report.

`make production-preflight` requires a fresh run, refuses a report that omits,
mislabels or adds to the 2.22.0 profile, and checks each registered
proof against both installed receipts. This comparison includes the full
report schemas, release, entry counts, proof scopes, rejection counts and
all artifact digests. It checks reference source, Sierra, CASM and observation
digests against the pinned files. It also rereads the Lean operation inventory
and compares it with the reviewed snapshot. Each complete artifact must
also have a [statement report](mathematical-operations.md#checking-concrete-invocations).
Preflight checks each invocation against its actual Sierra bytes and the
audited rules inventory and rejects any missing specialization. For the
paired programs the operation report must carry exactly the same backend
receipt as the source proof. A program without a registered
proof remains a gap even if a report lists two matching source hashes.
These consistency checks depend on the fresh build and replay. A copied
report by itself cannot certify a submission.

### Obligation frontier

`make obligation-frontier` (or `python3 -I tools/obligation_frontier.py REPORT`)
reads an existing `metered-coverage.json` and shows which proofs would clear
the most preflight rows. It calls the same structured gap functions as
[the gate](../../tools/check_release_coverage.py). A row is one version,
program and route, and it is clean only when it has no gap. Blockers come in
two granularities. A generic operation ID (with its uncovered invocations) or
a premise scope is one shared blocker across all programs and both versions.
Every other gap is one blocker per program instance, for example
`typing @ 2.22.0/sn_storage` or `semantic typing @ 2.19.6/felt_arith/native`.
A per-program gap blocks both routes of that program. Each missing bridge is a
global blocker and blocks no row. Shared premise scopes are a planning
assumption: the gate itself discharges a scope only per program, through an
exact paired `SOURCE_OBLIGATIONS` policy. Whole-program call IDs
(`uncovered_whole_program_calls` in the bridge evidence) are never shared
blockers. Their `function_call` sites belong to the program's paired-proof
blocker, and any other whole-program call is one blocker per program route.
Replay issues attach by their readiness names: native_partial
(`MODE/corpus/NAME`) and the per-row native replay lines block the native
route, `pinned_partial` the reference route, `optimized_partial` the side it
names, and gas and transition issues both routes. Issues of the `o1/*` loop
workloads are global.

The gate couples some blockers, and the tool models this through
`paired_relief` in the gate. An exact paired source proof also discharges the
indexed premise scopes when the registered `SOURCE_OBLIGATIONS` policy
matches, and it settles the `bounded_guarantees` word. A program without a
registered policy keeps its scopes. This credit is optimistic: the gate also
requires the operation backend to match the proof's receipt and the direct
calls to check. For each blocker the tool lists the rows it blocks, the program
instances, the invocations it leaves uncovered, what a paired proof also
clears, and the rows it would finish alone. It then gives a greedy order. At
each step it picks the blocker that finishes the most rows given the earlier
picks. Ties go to rows still blocked, then invocations still uncovered, then
name. Blockers that earlier picks have cleared are listed separately.

The self-check recounts the typing and bridge lines directly from the
report. For a v2 report it also recounts the semantic typing, operation,
premise and word lines exactly, and the paired proof and invalid operation
lines within bounds. Replay lines are not recounted. It also classifies every line from its text
and requires each per-program gap to name a report row. With `--checker` and
a v2 report, it also runs the real gate in a fresh interpreter and requires
identical printed lines. Any failure exits nonzero. Without `--checker` the
gate is not run, and the output says so. With the default `--rules lean`, the
tool rebuilds the bridge evidence from the live Lean inventory, as the gate
does. With `--rules report` or a v1 report, it reads the committed snapshot
instead. Use `--current-corpus` to read a pinned 2.22.0 corpus from another
checkout. A v1 report has only typing, paired proof and bridge gaps, so its
count of clean rows is an upper bound. The latest run is in
[obligation-frontier.md](obligation-frontier.md). It is a planning aid and
certifies nothing.

## Complete invocation coverage

The installed command requires [`Invocations.sound`](../../checker/HairyCairoChecker/Source/Invocations.lean).
Each static invocation must have a local mathematical rule for its exact
declaration and implementation context or a proof of the call within its
parent execution. This includes statements in branches that a sample run
never takes. The ordered call list comes from the source policy.
`Complete.coordinates_exact` binds every pair of statement indices in
`direct_calls` to the actual call and callee entry. The checker requires
the same multiplicities, even for repeated calls to a single function.

| Program | Local rules | Direct calls, from statement to entry |
| --- | ---: | --- |
| `felt_arith` | 25 | 26 → 0 |
| `boolean_ops` | 24 | 20 → 0, 24 → 0 |
| `bounded_nonzero` | 6 | 7 → 0 |
| `bounded_guarantees` | 28 | 20 and 23 → 10, 26, 29 and 32 → 0 |
| `legacy_constants` | 4 | None |
| `ap_revocation` | 11 | 12 → 0 |
| `int_consts` | 55 | 54 → 0, 55 → 20, 58 → 40 |
| `gas_balance` | 5 | None |
| `conversions` | 78 | 44 → 0 |
| `sn_addresses` | 51 | 33, 37 and 41 → 0, 45 and 49 → 11, 50 → 22 |
| `i128_ops` (2.22.0) | 166 (native 168) | 144, 150 and 156 → 0, 160, 164, 168 and 172 → 128 (native 146, 152, 158 → 0; 162–174 → 130) |
| `sint_ops` (2.22.0) | 568 (native 576) | 519 and 524 → 0, 530 and 536 → 100, 542 and 548 → 207, 554 and 560 → 314, 564 to 584 in steps of 4 → 421 (native 527 and 532 → 0, 538 and 544 → 102, 550 and 556 → 211, 562 and 568 → 320, 572 to 592 in steps of 4 → 429) |

On 2.19.6 each route covers 307 of 307 invocations across 23 functions and 333
statements: 287 local sites and 20 calls. On 2.22.0, with `i128_ops` and
`sint_ops`, the reference route covers 1,062 of 1,062 (1,021 local, 41 calls)
and the native route 1,072 of 1,072 (1,031 local, 41 calls), across 32
functions. These are the counts in the `source_invocations` summary. The standalone operation report continues to leave calls
open. Preflight discharges one of these gaps only for the matching site
with the paired source proof and matching artifact digests.

[`DirectCall`](../../checker/HairyCairoChecker/Source/DirectCall.lean)
replays from the closed caller's real entry in its unchanged memory.
`Embedded` splits the accepted parent path into the prefix, the complete
CALL through RET, and the remaining continuation. `Effect` proves the
argument cells, saved frame and return address, the child's `Automatic.Run`,
the unique strict Sierra result, the restored registers and the entire
stack result observed by the caller. `Nested.all_returns` also covers
other qualifying returning images for the same child input.

The two nested splits read consecutive range-check intervals [118,126)
and [126,134) in the caller. Their isolated execution starts at 82.
[Replay controls](../../tools/check_direct_calls.lean) change the target,
saved addresses, arguments, results, step limits and range cells on both
routes. A separately valid child image cannot stand in for the call.
These policies handle the listed, nonrecursive source programs. Further
programs must establish their own input, call and resource obligations.

## Retained fields and integer constants

The [independent field programs](../../spec/HairyCairoSpec/Source/PlainField.lean)
fix the exact spelling on each release. The source interpreter checks
literal widths, reduces signed integers to canonical field residues
and specifies division by its mathematical equation. The
[open trace proof](../../checker/HairyCairoChecker/Source/CompiledScalar.lean)
uses an explicit inverse of five and proves that multiplying the quotient
by five recovers the numerator, including zero.

* `ap_revocation` computes `x*y + x` for all field pairs. Its nested call
  has an unknown static AP change. The verifier requires the actual
  nullary `revoke_ap_tracking` declaration, its zero-length fallthrough
  and the unknown claim. Execution proves a four-cell movement, including
  the two saved links. A tracked call must carry the exact measured change.
* `int_consts` checks the two five-width sums, the expression for every
  field input and the client's ordered three-cell tuple. Three entries
  have no arguments. Replacing one entry with another must fail even when
  their input cells are identical.

[`Leaf.Trace.execution`](../../checker/HairyCairoChecker/Source/Leaf.lean)
checks every live prefix before the final RET, the original frame and
all parameter and output groups. Its straight-line interval excludes
intermediate returns and range-check cells. The two
[`all_inputs` theorems](../../checker/HairyCairoChecker/Source/ScalarPrograms.lean)
also recover a source invocation from every admissible target input
at every declared entry. The [independent driver](../../tools/check_scalar_programs.lean)
adds 10 and 13 concrete executions and requires 147 and 322 refusals,
respectively, per release and producer.

## Unsigned narrowing

The independent [source relation](../../spec/HairyCairoSpec/Source/Conversions.lean)
covers both functions of `conversions`. For every unsigned 128-bit input
the helper returns an option for each of 8, 32 and 64 bits, followed by
the original integer as a field element. The relation fixes the tag, the
successful payload and the padding of a failed alternative. The caller
passes `0xfedcba98` at statement 44 and adds the four projections with
defaults 1, 2 and 3 for the three absent alternatives, respectively.

[`Bound.all_inputs`](../../checker/HairyCairoChecker/Source/Conversions.lean)
characterizes the admissible arguments, including the implicit cursor.
`Bound.composed` constructs a complete honest execution through RET for
each source input. Its returned stack and its three range-check cells
belong to that same execution. The canonical images use addresses 147
through 149. [`Bound.range_values`](../../checker/HairyCairoChecker/Source/ConversionLaw.lean)
also determines the physical cells under every `Automatic.Run` at an
arbitrary input cursor. This proof follows the nested call from the
caller's entry at word 78. With pointer headroom, the three field
addresses are consecutive natural numbers. The [cast law](mathematical-operations.md#checked-narrowing-and-starknet-addresses)
fixes the value of each cell at statements 1, 13 and 25, including
on failure.

The [control driver](../../tools/check_compiled_conversions.lean)
checks 14 replays and 453 refusals per producer and release. The native
binding also rejects two detached LIR artifacts.

## Starknet address conversions

The [source law](../../spec/HairyCairoSpec/Source/Addresses.lean)
uses the interval `[0, 2^251)` for both `ContractAddress` and `ClassHash`.
Every field representative in this interval converts to itself.
Outside it the first function returns 1 and the second returns 2. The
entry identity is part of the contract even when the two functions
receive identical raw cells. A third entry constructs and adds the two
constants. The caller evaluates five conversions and the constant
helper, returning 7,720.

The [layout check](../../checker/HairyCairoChecker/Source/AddressPlan.lean)
requires AP adjustments 1, 0, 1 and 0 at statements 1, 6, 12 and 17,
and zero at every other statement. The two range checks originate at
statements 0 and 11. Each checked cast consumes three range cells.
[`Bound.witnesses`](../../checker/HairyCairoChecker/Source/AddressReturn.lean)
follows the selector, pointer and split equations in the actual memory
of each admissible return. This includes the five child stacks inside
the caller. The canonical caller uses the interval [179,194).
`Bound.composed` puts the source answer, physical checks and final RET
in the same execution.

The [driver](../../tools/check_compiled_addresses.lean) checks 32 images
and 674 refusals per route and release. Its second pass admits nine
alternative valid witnesses and rejects nine invalid ones after verifying
that **all eighteen pass raw CPU execution through RET**. For example,
changing one column of the caller's second split to exceed the 128-bit
limit preserves the full output, including pointer 194. An output-only
comparison passes. The builtin check fails. This control exercises
soundness independently of the particular hint choice and the final
answer.

## Gas balance

[`gas_balance`](../../spec/HairyCairoSpec/Source/GasBalance.lean) observes
the counter after entry prepayment. For every 64-bit `g` the returned
gas token is `g`, and the two ordinary 128-bit values are `g` and
`g + 300`. Only the ordinary values appear in the pinned observation.
The reserve comes from the cost of materializing one token and a
two-cell tuple, under the selected fixed tariff.

[`Bound.composed`](../../checker/HairyCairoChecker/Source/GasBalance.lean)
places both reads in the same memory and frame as the four-step execution
through RET. It binds the difference between the observations to the
actual solved wallet at statement 1. The verifier checks the original
cost graph and wallet, seven zero builtin usages and both variable chains.
Only this file admits the `gas_metadata` premise at that statement.
The [driver](../../tools/check_gas_balance.lean) includes zero, the maximum
counter and cases around the 64-bit boundary of the wider result. Nine
concrete executions and 200 refusals are required per producer and release.
Changing compensating prices while keeping their sum fixed is also refused.
Runtime-priced reads need a separate proof.

## Scope of a source proof

For each complete backend acceptance the kernel independently reconstructs
the ordered [obligations at each Sierra statement](mathematical-operations.md#statement-level-proof-obligations).
The proof for a metered source file carries the exact permitted list.
[`Checked.obligations`](../../checker/HairyCairoChecker/Source/Metered.lean)
derives the match with the reconstructed list through a genuine checked
execution. Source input inhabitation is essential to this step.
`Checked.static_site` covers every registered static requirement and
`Checked.range_sites` gives both directions for range uses.
`Checked.static_limit` restricts static premises to the split at
statement 10 and the unspent reading at statement 1 in their respective
files. `Checked.local_requirements` excludes runtime-supplied return sites
and exported word checks in all ten programs.

The split in `bounded_guarantees` requires deferred validation at statement
10 and range checks at statements 11 through 14 on both routes. The
producer, four consumer declarations, exact variable flow and the
correctness of both calls are separate obligations. Apart from this split,
the three casts in `conversions`, the two casts in `sn_addresses` and
the one `gas_balance` read, the metered policies require the empty list. The open addition gate
requires its sole range check at the selected function entry.

When adding a primitive, review its mathematical definition, registry
classification, dynamic resource uses, and assumptions about the incoming
state. A new source policy must declare the exact sites it discharges,
provide the corresponding proofs, exercise both installed pipelines and
reject a changed statement index even if the totals are unchanged.
A raw array descriptor law alone does not justify a fresh allocation or
an exclusive append. Those obligations remain visible in preflight.

## Source language and proof

The [reader](../../spec/HairyCairoSpec/Source/Reader.lean) consumes the whole
UTF-8 file. The grammar has a parameter-free `main` returning one Boolean
or a tuple of at least two Booleans. Operands are decimal unsigned integers
of width 8, 16, 32, 64 or 128. A file may define one homogeneous record
with `Copy` and `Drop` derived in either order, and one `PartialEq` implementation. The method
compares one named field of each operand with `==` or `!=`. The projections
may differ. Field labels determine the values even when the record literals
use a different order. The reader checks each width, the complete field
set, distinct declarations and the names introduced by the derive.
Examples appear in the [probe directory](../../conformance/probes/equality).

Mandatory Boolean constants are checked even when unused. Direct `eq` needs
its own `const fn` permission. An explicit `const fn eq` does not confer
that permission on default `ne`. Matching paths of snapshots, singleton tuples and populated
`Some` values forward to the inner method. The legacy profile permits
these in constants. The correction exception remains limited to one
snapshot layer. The [original reproducer](../../conformance/regressions/cairo-10394.cairo)
and [controls](../../tools/check_forwarding.lean) exercise source evaluation
and comparison policy independently of either compiler. At runtime the method
always controls the answer. The reader rejects unsupported syntax and
unresolved declarations with `OBL-SRC-FRAGMENT`. It rejects recognized
ineligible constants with `OBL-SRC-STATIC: E2127`. This grammar does not
cover arbitrary attributes, modules, macros, generic resolution, ownership,
panic, loops, inputs, gas, storage, calls or nondeterministic host operations.

1. [Closed.lean](../../spec/HairyCairoSpec/Source/Closed.lean) defines the
   normative result by equality of mathematical naturals and the two
   possible complements. A separate intrinsically typed Core interpreter
   evaluates equality by two inequalities. `Comparison.core_correct` proves
   agreement. `Expr.simulation` and `Expr.fold_context` quantify over
   arbitrary continuations and stacks in the small reference machine.
2. [Translation.lean](../../checker/HairyCairoChecker/Source/Translation.lean)
   checks the requested version, one zero-argument entry at offset zero,
   an effect-free libfunc allowlist, no hints, and the nominal Boolean or
   tuple ABI using actual type identifiers. It rejects a different answer
   with `OBL-SRC-VALUE` even if every downstream proof succeeds.
3. `Verified.sierra` proves the [preservation contract](../../spec/HairyCairoSpec/Source/Contract.lean)
   for all contexts. `Verified.lir` uses the forward and backward simulations
   for actual placed blocks to prove the same contract. This is validation
   of the emitted program by its meaning. It does not reconstruct every
   internal Haskell pass or identify the reference stack with the placed LIR.
4. `Completed.preserves` relates the original source to `machineSem`.
   Reflection quantifies over all memories, load addresses and returning
   runs satisfying `Automatic.Run`. Honest execution on the checked image
   has no stuck prefix, reaches the required frame, reads the exact ABI
   cells and executes the final RET. There is only one admissible input and
   one source observation in this fragment.
5. `Preserves.parallel` shows that two translations of the same source
   preserve each other, including when the specification allows multiple
   observations. `Completed.compatible` applies it to two verified programs
   indexed by identical source bytes and profile. Their code, witnesses
   and step counts may differ. Determinism gives equality of results here.

The Lean kernel checks these mathematical statements. The specification,
its correspondence with the intended Cairo language, the JSON and source
decoders, the executable runtime, SHA-256 implementation and the chosen VM
model remain [review obligations](02-trust-base.md). Canonical integer
limbs, constructor tags, code boundaries and saved return pointers are
checked. Instruction text is descriptive. The decoded words and checked
hints determine execution. This proof does not certify an external prover.

## Open overflowing addition

The [source model](../../spec/HairyCairoSpec/Source/Addition.lean)
admits exactly five files. Here is the full 8-bit file, including a final
newline. The other four use `u16`, `u32`, `u64` or `u128` at all three type
positions. Both pinned profiles use the same mathematical contract.

```cairo
use core::num::traits::OverflowingAdd;
fn main(x: u8, y: u8) -> (u8, bool) { x.overflowing_add(y) }
```

The installed command selects the width from the source. It constructs
the memory image inside the checker, so no caller-supplied test operands
or expected values appear in its inputs. With the build and variables from
[Run the check](#run-the-check), this verifies the native 8-bit program.

```sh
add="$out/add"
mkdir "$add"
cat > "$add/input.cairo" <<'CAIRO'
use core::num::traits::OverflowingAdd;
fn main(x: u8, y: u8) -> (u8, bool) { x.overflowing_add(y) }
CAIRO
"$hc" compile-cairo "$add/input.cairo" --target-cairo 2.22.0 --frontend native \
  --no-gas -o "$add/sierra.json" --casm "$add/casm.json" --cert-v1 "$add/cert.json" \
  --require-complete --require-typed --receipt "$add/typed.json" --require-lir \
  --lir "$add/lir.json" --lir-cert "$add/lir-cert.json" --lir-receipt "$add/placed.json"
"$HC_CHECK" source-check-open 2.22.0 "$add/input.cairo" "$add/sierra.json" \
  "$add/casm.json" "$add/cert.json" --lir "$add/lir.json" "$add/lir-cert.json" --no-gas --json
```

For the reference route omit the LIR pair and use the selected release's
Sierra, labelled CASM and certificate. The `hc-check/source-open/v1`
receipt records the width, function, exact input digests, route and proof
scope. The result covers this one open function on the specified ABI.

The input type contains **every pair of operands** below the word modulus
`M`. The result must satisfy `value < M` and
`x + y = value + carry × M` over natural numbers. This uniquely determines
the value and the Boolean. The observable ABI also returns the implicit
range-check pointer, advanced from 128 to 129.

1. The [translation checker](../../checker/HairyCairoChecker/Source/AddTranslation.lean) checks the source
   bytes, profile, entry, allowed operations, nominal tuple and Boolean,
   argument domains, return grouping and complete typed backend evidence.
   For native output it validates the placed LIR and uses the Sierra value
   returned by that check. A different source, detached Sierra or changed
   profile cannot supply a proof for the pair.
2. The [machine construction](../../checker/HairyCairoChecker/Source/CompiledAdd.lean) checks the
   complete bytecode and annotation layout, builds a memory image for
   arbitrary bounded operands and proves the instruction path to each
   return. It handles the distinct stack layout at 128 bits. Every live
   prefix satisfies the AP bound and its required range obligations.
3. `Verified.value` recovers the unique structured Sierra result from that
   stack. `Verified.sierra` and `Verified.lir` establish preservation and
   type safety in every run context. `Verified.total` gives the actual
   machine execution, including RET in 8 steps without carry and 9 with
   carry. It proves the exact three cells as natural numbers.
4. `Verified.all_runs` fixes those cells for any other returning execution
   satisfying `Automatic.Run`. `Verified.preserves` proves honest progress
   and reflection of observations in the [source contract](17-source-assurance.md).
   `Verified.compatible` composes two independent proofs indexed by the
   same source bytes, profile and width.

Run [the arithmetic gate](automatic-typing.md#regression-checks) or
`make test-assurance`. Both producers and both versions give 20 accepted
translations, including 10 native LIR validations. The harness checks
80 concrete images and rejects 716 layout changes, 180 changes to source,
profile or interface, and 20 incorrect LIR bindings. Separate exhaustive
execution checks all 262,144 input and artifact combinations at 8 bits.
The installed command also rejects 80 changed inputs across the 20
translations, including a different legal width and a missing native replay.
The external [cairo-vm-lean comparison](cairo-vm-lean.md#range-check-builtin)
is a separate test on selected inputs.

The source model, ABI, machine construction and translation proofs are
in the audited packages. They instantiate the same [preservation
theorem](../../checker/HairyCairoChecker/Source/ProgramProof.lean) as the metered
programs. The [test driver](../../tools/check_compiled_add.lean) emits
experimental `hc-test/source-add/v1` reports with `production: false`. The proof assumes the stated meaning
of the imported trait. It does not check general Cairo elaboration, any
other source text, metering, arbitrary hint implementations, other code
layouts or equivalence with an external VM.

## Field arithmetic and a nested call

The [source model](../../spec/HairyCairoSpec/Source/FieldMix.lean) admits
one complete file. For any canonical field operands it computes
`c = a * b + a - b`, divides by seven and evaluates `d * 7 - c + d`
using natural-number residues. The closed caller supplies 1234567 and 89.
The [machine proof](../../checker/HairyCairoChecker/Source/CompiledField.lean) constructs the quotient
using a fixed reciprocal and proves that it is the **only** canonical
solution of `7 * q = c (mod p)`. It then proves that the full source
expression produces this value.

When lowering `try_into().unwrap()` to `NonZero<felt252>`, the
[native frontend](../../hs/hc-front/src/HairyCairo/Front/Lower/Numeric.hs)
can construct a nested constant directly for a typed literal with a
nonzero residue. Zero and dynamic operands retain the zero test and its
failure path. `literal_iff` and `literal_none` characterize both branches
of the mathematical rule for every integer. `literal_division` proves
the exact division outcome when the literal qualifies. The Haskell
implementation is covered by boundary tests and translation validation
on this file. These theorems do not verify the Haskell implementation.

The [binding check](../../checker/HairyCairoChecker/Source/FieldTranslation.lean) requires the original
bytes, release, both functions, nominal return types, all 21 signed words
and complete typed evidence for the same parsed artifacts.
`Bound.sierra` rules out an ill-typed execution at either entry.
`Bound.preserves` constructs a run for every input and proves that every
return satisfying `Automatic.Run` agrees with the entire three-cell
result, including the zero success selector and zero padding. The open
entry takes ten instructions through RET. The closed caller takes fourteen,
including the call and both returns. `Bound.compatible` composes two such
proofs for the same source bytes.

The [driver](../../tools/check_compiled_field.lean) audits transitive
axioms and requires the cost solver and supplied metadata to agree on the
empty gas ledger. The return proof makes no claim about total transaction
costs. The fixed model does not cover a general parser, heap operations,
the panic branch or other machine layouts.

`make assurance-coverage` builds the proof in the audited checker and
elaborates the test driver in a fresh directory for each pin. It compiles the original file through the native Haskell
frontend and Rust backend and supplies independent local costs for that
Sierra. The native check requires verified metered LIR, no external
proof scopes, and the same original bytes as the pinned pipeline.
`Bound.lowered` proves preservation on the actual placed blocks. The
driver constructs `Bound.compatible` for the two checked images. A
producer label alone gives no evidence of origin.

The `felt_arith` row in `build/conform/metered-coverage.json` records
seven reference digests and eight native digests, including the placed
LIR and its certificate. Each of the four translations has ten concrete
replays and 202 expected refusals, including changes to the original
source, each machine word, nominal identifiers and execution frames.
Each native translation has two additional LIR digest refusals.
Nineteen additional mutations change definitions in the literal rule,
source model and machine proof. Each must break its named proof obligation.

The [external VM test](cairo-vm-lean.md#plain-executions) feeds
`cairo-vm-lean` only program words, an entry and a step limit. It checks
the resulting images against the same typed theorem, with 10 executions
and 873 altered traces on 2.22.0, and as many on 2.19.6 if the legacy oracle
is given. The optional OCaml VM
must agree on every populated cell and pre-instruction register triple.

## Finite input domains

The [source definitions](../../spec/HairyCairoSpec/Source/FiniteSource.lean) have no imports.
They fix the exact files, allowed arguments and results using Booleans
and natural numbers. The verifier selects the release, including the
`extern_outside_corelib` attribute in the 2.22.0 bounded program.
Both programs have one open entry and one closed caller.

| Program | Open domain and source result | Closed result | Replays per artifact | Refusals per artifact |
| --- | --- | --- | ---: | ---: |
| `boolean_ops` | All four ordered Boolean pairs, returning AND, OR and XOR as field elements | `((0,1,1),(1,1,0))` | 5 | 123 |
| `bounded_nonzero` | Every integer from 1 through 42, preserved by wrapping, unwrapping and widening | `17` | 43 | 286 |

The [finite checker](../../checker/HairyCairoChecker/Source/FiniteTranslation.lean) requires proof
that the enumeration covers every legal input. It checks the caller
separately, proves distinct open arguments remain distinct in memory,
and checks the raw input and output cells before any field reduction
can hide a difference. [Machine frames](../../checker/HairyCairoChecker/Source/FiniteLayouts.lean)
are constructed from instructions and temporaries without reading the
source answer. Each accepted image supplies an actual execution through
the final RET, including both nested calls for the Boolean caller.

The [shared theorem](../../checker/HairyCairoChecker/Source/ProgramProof.lean) takes that evidence
for all inputs and proves Sierra preservation in every execution context,
preservation of native placed LIR after replay, and machine preservation.
It checks progress at every prefix of the honest image and covers all
returning images satisfying `Automatic.Run`. It does not assume that every
arbitrary memory image admits an execution. The native and reference
machines agree by composition through the same source meaning.

`make assurance-coverage` runs the [driver](../../tools/check_compiled_finite.lean)
on both releases and both producers. The eight artifacts account for
192 executions and 1,636 expected refusals, plus two detached LIR
bindings per native artifact. Changes include individual machine words
and frame cells, wrong source results, altered nominal IDs, different
bounds and a result differing by a field modulus. Twelve additional
[source mutations](../../tools/check_source_mutations.py) check the
interpretation and coverage proofs themselves. The resulting
`hc-test/source-boolean/v1` and `hc-test/source-bounded/v1` reports bind
the same files as the field report. The two source models and the proof of
preservation are in the audited packages. The driver reads files and
exercises the checkers and rejection controls. The compiler frontend, the meaning
of the declared external function and general source parsing remain
outside these proofs.

The [external VM suite](cairo-vm-lean.md#plain-executions) also executes
all 48 Boolean and bounded calls on 2.22.0, and again on 2.19.6 if the
legacy oracle is given. Both metered
proofs must accept the same CPU trace and relocated memory for each input.
[Lean](../../tools/FiniteVm.lean) checks completeness against the source
enumeration and proves that each input determines exactly one accepted
observation. Each producer must reject 474 changes for the Boolean program
and 1,717 for the bounded program on each release.

## Deferred guarantees

The [integer specification](../../spec/HairyCairoSpec/Source/GuaranteeSource.lean)
fixes the two release-specific source files, the interval from −5 to 5,
the zero branch returning 1000 and four little-endian 32-bit words.
Each word consumes two range-check cells. The second value is the first
plus `2^128 - 2^32`. Both fit the builtin's 128-bit limit exactly when the
word fits 32 bits.

The [three-entry checker](../../checker/HairyCairoChecker/Source/Guarantees.lean)
binds those meanings to the nominal signatures, three offsets, all 63 signed
words and the three division hints. It requires whole-program semantic typing.
The source proof accepts exactly one deferred producer and four range checks.
Both zero AP changes must agree with the alignment rows required by the solver.
The [independent producer proof](mathematical-operations.md#deferred-word-decomposition)
also constructs a noncanonical result for each omitted check. The preflight
tracks each unresolved producer separately, even when a local proof covers
the full set of raw witnesses.

* The checker constructs a complete run through RET for every signed input,
  every `u128` split input and the closed caller. The caller takes 67 steps,
  consumes 16 cells and returns `(1000, -3, 4)`.
* [SplitLaw](../../checker/HairyCairoChecker/Source/SplitLaw.lean) recovers
  the eight prescribed cells from any returning split under `Automatic.Run`.
  [CallerLaw](../../checker/HairyCairoChecker/Source/CallerLaw.lean) tracks
  both nested calls in the caller's trace. The second block starts at the
  first returned pointer. These are disjoint blocks even if the pointer
  wraps in the field. When `rc.val + 8 < PRIME`, including the constructed
  image, they form one contiguous 16-cell interval.
* The [driver](../../tools/check_compiled_guarantees.lean) runs 20 examples
  and 460 refusals per artifact. These include changing every signed word,
  altering each hint, dropping a range cell and changing every non-code
  witness cell individually. Both releases and both producers are checked.
  The `hc-test/source-guarantees/v1` report binds the same files as the
  finite-domain reports. The source interpretation of the external
  declarations remains an explicit specification choice.

## Compatibility and the shared error

For the [constant fixture](../../conformance/probes/equality/constant.cairo),
two books have the same ID and different editions. The selected method
compares IDs. Structural equality of the records changes the first answer.

| Profile | Mathematical judgment | Observed reference | Decision |
| --- | --- | --- | --- |
| 2.19.6 | Legal, `true, true` | `false, true` | Reject that translation. A corrected native result can receive a separate, explicit divergence decision. |
| 2.22.0 | Ineligible initializer, `E2127` | `E2127` | Reject both candidate values before evaluation or publication. |
| Both profiles, runtime control | Legal, `true, false` | `true, false` | Require separate proof for each artifact. |

This is the [reported constant evaluation issue](https://github.com/starkware-libs/cairo/issues/10394).
It occurs before backend verification. The test does not identify any
separate, unspecified Sierra incident.

[check_closed.py](../../tools/check_closed.py) preserves the incorrect
upstream Sierra as input to both native backends. The real upstream lowering
and native pair emit identical bytecode. Both pass automatic typing and VM
replay. Both fail the source check for the wrong result. The test repeats
the experiment with different fields, widths, order, projections and
inequality. The defect is reproduced by sharing the faulty intermediate
program. The current native frontend itself returns the corrected result.
The generated controls use all five unsigned widths and two method bodies.
They compare fields from different positions so that two identical records
can compare unequal. Each program tests ten results including explicit
method calls, direct comparisons, and comparisons of snapshots. Replacing
one projection in the source must invalidate both original translations
at `OBL-SRC-VALUE`, even though the ABI is unchanged.

The full six-result fixture also goes through both pipelines. For 2.19.6
the native execution returns `1 1 1 1 0 0`. Both lowerings of the faulty
upstream Sierra return `0 1 0 1 1 0`. The source check rejects both
with `OBL-SRC-VALUE`. Comparing the correct execution with the faulty
execution still yields `OBL-SRC-COMPAT` under the narrow snapshot exception.
The 2.22.0 profile requires static refusal and no published artifact.
This is a closed, unmetered test.

The [obligation inventory](../../conformance/probes/equality/obligations.json)
records version, property, phase, expected rejection and theorem.

For diagnosis, compare complete result vectors from unmetered runs. This
command checks supplied observations only. The optional runner label and
resource summary do not determine the result. Use `source-check` or
`verify-closed` on the original inputs for artifact validation.

```sh
legacy=conformance/probes/equality/constant.cairo
printf '%s\n' '{"status":"success","values":["1","1"]}' > "$out/native.json"
printf '%s\n' '{"status":"success","values":["0","1"]}' > "$out/legacy.json"
"$HC_CHECK" source-compare 2.19.6 corrected "$legacy" \
  "$out/native.json" "$out/legacy.json" --allow=snapshot-constant-2.19.6
```

| Requested policy | Acceptance condition in [Policy.lean](../../spec/HairyCairoSpec/Source/Policy.lean) |
| --- | --- |
| `strict-compatible` | Both full observations independently equal the mathematical result of the legal program. |
| `corrected` | Explicit flag, 2.19.6 only. The candidate must be correct. The reference must be correct or equal the complete historical vector computed by applying structural equality only to forwarded constant uses. |
| `optimised-repriced` | Always refused by this unmetered comparison. A changed resource policy requires separate evidence. |

`Policy.reject_shared` proves that an identical wrong answer fails every
policy. `Policy.correction_bound` limits the exception to the historical
observation. No policy changes the candidate's semantics or the artifact
checker. Review each intentional divergence against affected contracts.

## Terminal certificate rows

A Sierra `return` has no branches. The former checker executed the correct
RET but ignored additional branch metadata. For example, an added branch
with AP change 1 and empty outputs at statement 17 of `i8_math` previously
passed. This did not change execution. The glue now rejects such metadata
with `OBL-GLUE-BRANCH`, including on partial certificates. The kernel
independently checks the terminal shape.
[`check_return_shape`](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean)
proves that every terminal row of every accepted complete certificate
exists, is labelled `return` and has an empty branch list.

The coverage driver submits one well-formed extra branch on the first
terminal row of every measured artifact with a return. It requires the
specific refusal at the original statement index on both compiler routes.

## Reproduce coverage

```sh
make test-assurance audit-axioms
make assurance-coverage
make test-ocaml HC_OCAML_VM="$HOME/code/starknet/cairo-vm-ocaml/_build/default/bin/main.exe"
make test-cairo-vm-lean HC_CAIRO_VM_LEAN="$HOME/code/starknet/cairo-vm-lean" \
  HC_OCAML_VM="$HOME/code/starknet/cairo-vm-ocaml/_build/default/bin/main.exe"
make check
```

`make check` includes the default assurance and coverage targets. Ordinary
checks replay recorded state-machine traces without Node. Fresh Quint
generation and [external VM replay](cairo-vm-lean.md) are additional checks.
Closed images run directly. A seven-word caller supplies arguments in the
open control-flow fixture. For these two suites, run either VM alone or
supply both to compare the entire relocated memory and every pre-instruction
register triple. Lean checks the supplied images again, including final RET.
The separately pinned Lean VM also exercises its range-check builtin.

| Gate | Measured evidence | Remaining boundary |
| --- | --- | --- |
| [Mathematical operations](mathematical-operations.md) | 284 of 288 generic 2.22.0 IDs have at least one proved specialization with an exact result or result family and a constructive standalone VM run. Both signed and unsigned byte pairs are exhausted, with 5,189 boundary replays. | 4 lack this bridge. Other specializations, composition in whole programs and independent mathematical review remain open. |
| [Whole-program ownership](automatic-typing.md#ownership-at-every-reachable-statement) | Every complete backend acceptance checks linear Sierra frames. The semantic checker proves operand preconditions for every reachable invocation on 29 programs per route. Entry construction covers 846 calls across both versions and routes, including 490 payloads checked in the same CPU execution. | The frame invariant alone gives no guarantee about an operation’s domain or about heap separation. Physical payload isolation applies to the checked runs. |
| [Open VM replay](automatic-typing.md#cli-and-witness-format) | 80 runs from 20 native and upstream images. All 60 wrong-arm or incomplete witnesses pass raw steps but fail range validation. All 65,536 ordered inputs pass for each of four compiled `u8` programs. | Unmetered addition at a fixed initial range-check pointer. The universal backend theorem still requires `Automatic.Run` for other images. |
| [Independent range validation](cairo-vm-lean.md#range-check-builtin) | The external Lean VM executes 1,305 CPU instructions in 90 runs, accepts 60 and rejects 30 wrong branches at the builtin. Of these, 60 runs are for 2.22.0 and 30 for native 2.19.6. Another 16 malformed requests or VM errors must fail separately. | One untrusted hint bit and one standard range-check cell. The two VM models are not equivalent. [Chapter 23](23-machine-models.md) proves one direction. |
| [Control flow](control-flow.md) | Two compiler outputs, 32 typed paths, 496 Sierra steps per compiler, 264 upstream instruction PCs and 798 negative checks. External replay verifies 656 register rows and adds 736 negative checks. | One unmetered acyclic program with one suspended Sierra caller. The test caller is outside its Sierra certificate. |
| [Common semantic contract](automatic-typing.md#common-semantic-contract-on-both-routes) | 400 backend checks across both producers and releases. Each group of 100 proves semantic typing for the same 29 programs. The native theorem also covers placed LIR. | 71 still require proofs on each route. Machine existence, source preservation and allocation remain separate obligations. |
| [Charged programs](automatic-typing.md#explicit-counter-domains-for-charged-calls) | Eight additional programs have a checked counter domain and guarded return theorem at all 62 entries on each route. There are 148 admitted executions and six first-excluded controls per release and route. | The ordinary gate continues to refuse these eight programs. Enforcement of the external budget by a deployed runner remains open. |
| [Execution at every proved entry](automatic-typing.md#execution-through-ret-at-every-proved-entry) | Per release, all 124 reference and 126 native entries in the 29 proved programs have a checked machine run through RET. Placed LIR returns the same result for the native witness. | On each route 23 entries on 2.19.6 and 32 on 2.22.0 have all-input source proofs. The additional 209 reference and 214 native calls on 2.19.6, and 190 and 195 on 2.22.0, establish existence for sampled inputs. |
| [Reference typed coverage](automatic-typing.md) | Per pinned profile, 100 of 100 metered backend proofs, 13 of 100 typed programs and 35 of 650 functions within accepted programs. | The other 87 are conditional. The gate protects `ap_revocation`, `boolean_ops`, `bounded_guarantees`, `bounded_nonzero`, `conversions`, `felt_arith`, `gas_balance`, `i128_ops`, `int_consts`, `legacy_constants`, `sint_ops`, `sn_addresses` and `u512_divmod` by name. See `build/conform/metered-coverage.json`. |
| [Reference Sierra return families](automatic-typing.md#exact-return-families-for-panic-paths) | Sixteen of the 87 conditional programs per release have safety and exact return proofs for all 89 functions and 2,137 statements. The controls cover 42 terminal error arms in their open entries. | Each profile has 186 concrete executions. The terminal payload helper has a separate all-input existence and word proof. Arbitrary caller heaps and general panic-message preservation remain open. |
| [Byte caller](automatic-typing.md#byte-arithmetic-with-a-bitwise-segment) | The installed checker verifies three total entries and one caller with an exact heap-dependent relation on each profile. Lean constructs the fifteen-cell segment inside total memory. | The XOR result requires three correct records and a compatible machine run. The program remains conditional. |
| [Dictionaries](dictionary-model.md) | 12 histories, 72 accesses, 24 finalizations, 396 negative controls. The live run compares 234 returned cells from native and upstream 2.22.0. | Explicit addresses in the model and one shared VM. A complete proof of the squash routine and its range-check trace remains open. |
| [Stateful host and Ekubo](host-assurance.md) | 30 synthetic nested transactions. One real Core class, 180 recorded and 318 generated calls, 3,452 effects, 22 successful swaps and 44 expected panics for seed 130. | Two code images share a runner. Nested callbacks are modeled. Arbitrary Starknet environments and complete business invariants remain open. |
| [Gas](gas-model.md) | Lean proves a reserve bound on every finite graph prefix under the supplied tariff. Quint replay covers 13 complete paths, 239 transitions, withdrawal thresholds, refunds and unspent gas. | The tariff, selected control-flow path, external charges and their relationship to physical work need independent justification. |
| [Publication](publication.md) | Three modeled histories and 36 CLI operations, including 27 expected refusals. | Sequential tests only. No concurrent writer, crash or durable-storage theorem. |
| [Class binding](class-binding.md) | 17 serialized class pairs and 116 ABI entries per profile with fresh backend replay. | Local comparison by Python with a reviewer-selected original and pinned tools. No on-chain identity or deployment proof. |

The [gas path theorem](../../spec/HairyCairoSpec/Gas/Path.lean) bounds net
cost plus the final wallet by the entry wallet. The solver checks the
actual transfer variables. Call reservations and coupon releases are
accounted for at the caller. For the separate Core stack tariff, freezing
the charge preserves the fold under every budget. `Expr.reprice_differs`
constructs a distinguishing budget whenever the new price is lower.
Structural replay of general repriced Sierra still has the limits in
[ADR 0045](../adr/0045-repriced-sierra.md).

The [matched-budget replay](gas-model.md#observed-compatibility) checks
174 budgets across all 55 measured 2.22.0 corpus programs. Both translations
of `serde_roundtrip` now succeed at 60,070 gas and panic at 60,069. The
test computes the expected serialization checksum from the order fields
and retains the former failure budgets. The gate requires agreement on
these probes. Other inputs and budgets remain open.

The mandatory mutation tests edit copies of actual Lean definitions and
remove or change evidence. Require the expected failed theorem or named
rejection stage. A syntax error, a missing executable or any unrelated
rejection fails the test. The [source](../../tools/check_source_mutations.py),
[arithmetic](../../tools/check_math_mutations.py) and [host](../../tools/host_mutations.py)
controls complement the existing registry and certificate suites.

## Qualify optimization submissions

Use [qualify_closed.py](../../tools/qualify_closed.py) in a reviewer-owned
checkout with an independently selected OCaml executable, pinned oracle,
trusted PATH and build tools. Supply a read-only export containing exactly
three directories named `builtin`, `declared` and `runtime`. Each contains
only the seven native bundle files. The verifier snapshots the allowlist
and records digests. Put submissions outside the verifier's source tree.
The script does not sandbox its host, authorize a producer to modify the
checkout or run producer-supplied executables.

The following is an unchanged-baseline control. Expect exit code 3.

```sh
proposal=$(mktemp -d)
for name in builtin declared runtime; do
  "$hc" compile-closed "conformance/probes/equality/$name.cairo" \
    --target-cairo 2.22.0 -o "$proposal/$name"
done
python3 -I tools/qualify_closed.py "$proposal" \
  --ocaml "$HOME/code/starknet/cairo-vm-ocaml/_build/default/bin/main.exe" \
  > "$out/qualification.json"
```

1. Run structure checks, the axiom audit, the assurance suite and both
   coverage profiles on the trusted checkout. Record the Lean inventory
   snapshot, control files and tool identities. Check for changes before
   scoring and again before returning a verdict. Rebuild references from the
   reviewer's workloads. Verify each submission against the same source.
2. Reject any failed proof, unsupported operation, missing input, divergent
   observation or changed verifier input. Record the stage and available
   evidence. Keep the original submission and report together for review.
3. Require independent OCaml image equality and strict unmetered comparison
   for each case. Report execution steps including RET and relocated memory
   cells excluding address zero. No assumed weights convert them into
   prover costs, compile times or protocol gas.
4. Exit 0 means `eligible-for-review` only when every metric on every case
   is no worse than **both** native and upstream and at least one metric
   improves over native. Exit 3 means `no-improvement`. Exit 1 means
   `rejected` with no scores. A missing or malformed report is a failed gate.

This gate qualifies these translations only. An optimization rule still
needs a general proof or translation validation for every application.
The broader tests apply to the trusted baseline. Reviewed new workloads,
isolated execution of candidate compilers and calibrated proving and
compilation measurements are separate work.

The [token and account model](token-preservation.md) includes supply
conservation across each transfer, metered account batches, authenticated
voter identities as inputs, and two-leg settlement of a pool quote.
Its endpoint is a logical instruction machine. Compiled contract execution
remains a separate proof obligation.

## Opt-in trusted contracts

`tools/trust-policy.json` (`hc-trust-policy/v2`) declares every trusted
external contract the release gate can count, enables none, and pins the
Lean module of each. `make production-preflight` counts a contract's rows
only when `HC_ASSUME` (or `--assume ID[,ID]`) names its id or `--assume-all`
selects every production contract,
and always prints the policy-off view as well. See the
[trust base](02-trust-base.md#opt-in-trusted-contracts) for each premise.

| Id | Contract | Scope it may close |
| --- | --- | --- |
| `air.pedersen`, `air.poseidon`, `air.bitwise`, `air.ec_op`, `air.range_check96`, `air.add_mod`, `air.mul_mod` | `Trust.AirContract` | `external_air`, `external_rc96`, `external_circuit` contract rows (`Provenance.contract_discharged`) |
| `starknet_os.program_tail` | `Trust.ProgramTail` | `runtime_return`; also `range_check`, only together with `air.range_check` |
| `starknet_os.syscall_io` | `Trust.SyscallIo` | `external_system` |
| `runtime.ec_init_alloc` | `Trust.EcInitAlloc` | `external_random` |
| `host.cheatcode` | `Trust.CheatcodeAnswered` | `external_cheatcode` |
| `runtime.segment_arena` | `Trust.ArenaFresh` | `external_arena` |
| `runtime.dict_squash` | `Trust.SquashRuntime` | none in the gate: the `external_squash` receipt row leaves the squash's range checks out, so its line stays open |
| `runtime.builtin_costs` | `Trust.BuiltinCosts` | `runtime_table` |
| `host.returned_block` | `Trust.ReturnedBlock` | `deferred`, `external_boxed_guarantee` and that producer's word settlement, only when `--assume` names it: a requirement on the caller, not in `--assume-all` |
| `air.range_check` | `V1.RcAir` | `range_check`, through the kernel's range-segment verdict |
| `alloc.segments` | `Trust.AllocatorContract` | `allocation` of `into_box`, `array_new` and `blake2s`, through the ownership receipt's verified `contract` field |
| `alloc.provenance` | `Trust.SegmentProvenance` | `array ownership` of `array_new` and `array_append`, only together with `alloc.segments` and through the receipt's verified `append` field; a line that lists an array read stays open |
| `alloc.entry` | `Trust.EntryContract` | `array ownership` of appends to arrays that functions pass to each other, only together with the two ids above and through the receipt's verified `calls` field. A requirement on the caller, not in `--assume-all` |
| `arena.validated` | `Trust.ArenaCondition` | the three dictionary scopes, through the receipt's verified `arena` field. A requirement on the caller, not in `--assume-all` |
| `starknet_os.syscall_gas` | `Gas.SyscallGasHost` (receipt name `STARKNET-SYSCALL-GAS-HOST`) | `gas_metadata` of receipts with status `conditional-on-contracts` |
| `runtime.segment_arena_gas` | `Gas.ArenaHost` (receipt name `SEGMENT-ARENA-VALIDATED`) | `gas_metadata` of receipts with status `conditional-on-contracts` that have dictionaries |

## Work remaining before a production decision

| Priority | Required extension and acceptance test |
| --- | --- |
| P0 | Review the language and mathematical definitions independently of their authors and of both compiler implementations. Record parameter provenance, applicable versions, laws, boundary examples and mutations per rule. Require a checked bridge for every admitted operation. |
| P0 | Extend semantic typing to aggregates, linear resources, all builtins, deferred verifiers, dictionaries, recursion and loops. Prove progress or an explicit semantic outcome for every admitted execution. Keep unsupported programs out of the stronger gate. |
| P0 | Generalize execution construction to open inputs, calls, allocation, ranges, hints and external services. Quantify soundness over every permitted witness. Require a constructive valid execution for every required source behavior under the same assumptions. |
| P1 | Bind complete module closures, macro expansion, inference, trait selection, ownership, specialization, lowering and each selected rewrite. Check all reachable entries and exact intermediary identities. Include panic, exhaustion, rollback and ordered effects in the observation. |
| P1 | Connect the VM and real syscall protocol to the host transition relation. Extend generated tests to all supported engines and classes, dictionaries, allocation, arbitrary caller histories and independently specified economic invariants. Minimize and retain each mismatch. |
| P2 | Prove byte decoding, ABI and entry dispatch, class identity and deployment binding against the actual consumer. Relate the tariff to executed resources, failure thresholds and refunds. Require a separate proof for a changed pricing policy. |
| P2 | Isolate the optimization producer from the verifier, gate all proposed rewrites and artifacts, calibrate performance objectives and commission independent release review. No score can override a rejected obligation. |

For changes to a rule, rerun the 2.22.0 gate (and `make legacy-2.19.6` while the
legacy profile remains), check the [trusted inventory](../../tools/trusted-sources.txt)
and axiom audit, regenerate the affected traces with new seeds, inspect
every altered assumption and keep the old counterexamples. A changed
meaning or observation scope needs a new version and an explicit migration.
The absence of a counterexample is never a universal proof.
