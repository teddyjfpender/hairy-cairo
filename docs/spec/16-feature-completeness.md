# 16 Feature completeness for Haskell, Rust and Lean

**Proposed acceptance criteria.** This chapter applies the [requirements](../../REQUIREMENTS.md)
and [M2–M6 roadmap](13-roadmap.md) to the implementation at `902d1b1`.
The [baseline and reproduction commands](../milestones/completeness-baseline.md)
record what passed, what failed and which programs to fix first. A passing
test closes only the claim that it measures.

## What would be complete?

| Deliverable | Working today | Remaining release condition |
| --- | --- | --- |
| [Haskell reference compiler](#haskell) | Native Cairo front end, Sierra generation, independent CASM and certificate production, optimizer proposals | Accept the target language and projects, preserve observable gas behavior, reproduce reference Sierra in compatibility mode and certify Lowered → Sierra. |
| [Rust production compiler](#rust) | Independent Sierra backend, source driver, strict publication and bundle replay | Deliver the same source behavior through the shared front end, ship a working Scarb build and editor integration, and meet the compile-time target. |
| [Lean specification and checker](#lean) | Checks Sierra → CASM, gas and individual optimization stages | Cover the supported specializations and proof obligations, add executable differential tests and a general Lowered → Sierra checker, and publish the remaining assumptions. |

**None of the three is feature-complete in its role.** Haskell and Rust
already agree on the pinned backend corpus. Rust's native source path calls
`hc-hs`, so fixing a source bug there benefits both CLIs. Lean checks
certificates. For the next certified stage, Haskell must expose its
Lowered intermediate representation (LIR) and Lean must check how it
became Sierra.

The [current measurements](../milestones/completeness-baseline.md#results-by-stage)
make source compatibility the priority. All 213 native lowerings were
complete, yet only 98 matched reference Sierra after renumbering. Tight
budgets changed status or data in 19 of 55 metered corpus cases with
visible counters.

Use **Cairo 2.19.6** as the reference for this checkout. There is already
a [2.22.0 target switch](../adr/0038-enum-match-v2.md). The separate
`upgrade/cairo-2.22` snapshot at `83ffc70` already makes **2.22.0** the
default and retains the legacy target. Integrate and requalify its work
before changing the reference here. Report each target independently.
A release names its Cairo, Sierra, corelib, Scarb, runner and cost-table
versions, gas mode, front-end policy and supported project types.

### Claims to keep separate

| Claim | Required evidence |
| --- | --- |
| Same backend output | Give both compilers and the oracle the **same Sierra**, flags and entry costs. Compare CASM words, instructions and hints, ignoring only artifact producer attribution. Compare canonical certificates under the same claim policy. Check AP changes and gas metadata separately. |
| Same source behavior | Compile **the same Cairo** independently. Match acceptance, return or panic data, visible effects and gas at identical inputs and budgets. Preserve entry refusal as a distinct outcome. Test the native path with the oracle unavailable to it. |
| Same source artifact | In compatibility mode, match Sierra under the existing [comparison rule](../../rs/hc-cli/src/compare.rs). Renumber concrete declaration IDs only. Preserve order, names, user type hashes, variables, signatures, operands and targets. Report raw byte equality separately. |
| Complete lowering | Replay the exact Sierra, CASM, certificate and gas inputs as in [ADR 0025](../adr/0025-receipts.md). Require a successful kernel verdict and no unproved statements. State the external contracts. An accepted partial certificate cannot satisfy this claim. |
| Certified optimization | Bind every transformation to the preceding checked artifact. Replay the chain and compare executions. Report unchanged fallbacks separately. State which translation steps still rely on trusted code. |

The source artifact rule is a proposed release gate for upstream-compatible
output. It differs from [F5 execution and F6 modulo debug names](15-front-end.md#157-fidelity-ladder-per-corpus-program).
Keep those measurements distinct. Exact source reproduction does not apply
to intentionally optimized artifacts.

## Delivery order

| Priority | Work that can start together | Exit condition |
| --- | --- | --- |
| P0 | Fix the diagnostic regression in LN-1. Freeze the target and coverage manifest in X-1. Add the small HS-1 regressions. | The full gate runs to completion and the baseline can be reproduced on a clean checkout. Known failures stay visible. |
| P1 | HS-1 to HS-4 for source compatibility. X-2 and LN-2 for backend breadth. RS-1 for strict builds. | No source, gas or Sierra differences in the pinned suite. Every supported backend case has a matching, complete lowering. |
| P2 | Agree on the HS-5 and LN-3 certificate format early. Build RS-2 and RS-3 against versioned fixtures. Extend the optimizer under X-3 and LN-4. | The LIR proof chain, project builds, editor diagnostics and optimization evidence all replay on the supported inventory. |
| Release | RS-4 and LN-5 on the integrated build, with X-1 repeated for every profile | Publish the compatibility matrix, benchmarks, proof scopes and exclusions with the release. |

P1 closes the current corpus gaps. A feature missing from that corpus
still blocks a claim of parity if the reference supports it in the declared
profile. Treat a new mismatch as a regression fixture before fixing it.

## Shared work

### X-1 · Define and freeze the coverage inventory

Extend the [conformance manifests](../../conformance/README.md) and
[readiness report](../../tools/check_readiness.py). Index every case by
target, project or source digest, mode, flags, inputs and budget. Pin the
reference result, expected diagnostic and span for negative cases, artifact
digests, producer, proof scope and reproducing command. Record generator
seeds and retain minimized failures.

Build the inventory from the target's language and edition fixtures,
public corelib APIs, generic libfunc and allowlist sets, project and plugin
fixtures, direct Sierra, generated cases and benchmark programs. Reconcile
the inventory with the pin on every upgrade. Separate a tested match,
expected reference rejection, native-only rejection, mismatch, unsupported
feature and untested case. A timeout, missing tool, stale digest or skipped
case cannot count as a match. Paired refusals need the same reason and
an explicit negative case. An exclusion limits the published claim.

**Done when** CI fails on new gaps, lost cases, unclassified features or
weakened comparisons. Regenerate the reports from one build. Keep the coverage
rows in `REQUIREMENTS.md` consistent with that evidence. Follow
REQ-PROC-3 for version, proof, toolchain and certificate decisions.

### X-2 · Finish the independent backends

Both `hs/hc-compile` and `rs/hc-compile` own REQ-FUN-1–3 and REQ-FID-1–3.
Keep the current text/JSON, entry-cost and certificate differentials.
Distinguish generic IDs, actual specializations, executed branches and
certified statements. The [allowlist inventory](../milestones/completeness-baseline.md#libfunc-coverage)
identifies exactly which allowed IDs currently rely on direct Sierra.

- Generate well-typed Sierra with branch joins, loops, recursion, local
  frames, zero-sized and composite layouts, nontrivial generic values,
  offset limits, const segments, extended instructions and version-specific
  enum dispatch. Include gas withdrawals, refunds and constrained entries.
- Exercise success, failure and boundary branches. Vary one invalid input
  at a time for declaration, type, layout, AP, gas, entry and size errors.
  Check diagnostic category and that no output is published on rejection.
- Enforce the selected allowlist on restricted output. Keep host, test and
  unrestricted execution cases separate. A direct Sierra witness closes
  backend coverage only. Record whether the reference can emit it from Cairo.

**Done when** the oracle and both producers agree for every mandatory
case, strict checks pass on accepted cases and LN-2 independently exercises
the semantics. Preserve paired offset refusals as negative fixtures. Use
the reachable-frame changes on the upgrade branch before duplicating work.

### X-3 · Close the optimizer and cost requirements

Haskell proposes transformations, Rust selects and publishes bundles, and
Lean checks the stages. Track REQ-FUN-5, REQ-FID-4–5, REQ-SND-10 and
REQ-PERF-1–4 separately from plain compilation.

- Run [full replay](../../tools/check_optimized.py) for both front ends.
  Count unchanged, rewritten, unrepresentable and executed cases separately.
  Extend the structured IR or provide an equivalent checked execution path
  for the [current fallbacks](../milestones/completeness-baseline.md#optimization).
  Verify the final bytes against the upstream **source** result on generated
  inputs as well as against the unoptimized base. Require an actual rewrite
  on each rule's positive fixtures. A safe no-op is valid elsewhere.
- Qualify unmetered and metered transformations separately. Integrate the
  upgrade branch's metered work with its stated pricing policy. Test entry
  refusal, withdrawals, refunds, remaining-gas observations and effects at
  the same budgets. Withhold a transformation when its obligations fail.
- Replace the [placeholder weights](../../bench/cost-tables/stwo-cairo-v0.json)
  with a versioned calibration and held-out error report. Record measured
  resource vectors, bytecode and provenance for each implementation.
  Populate every `cost.json` and `lower_bound.json`. Derive the hottest
  twenty from the benchmark profile and provide searched or proved bounds
  for them as required by [M3](13-roadmap.md#m3-cost-driven-sierracasm-optimiser-with-lower-bounds).

**Done when** replay covers each shipped rule and fallback, LN-4 records
its proof status, and a clean `make bench` compares the same workloads with
the reference, including losses. Keep any uncertified research output
ineligible for certificates, release bundles and certified performance claims.

## Haskell

### HS-1 · Complete corelib calls and language semantics

Start with the [four failing programs](../milestones/completeness-baseline.md#native-source-reproducers).
Resolve `ByteArrayTrait.append_word_rev`, select the `ByteArray` iterator
and infer `FromIterator` from the requested collection type. Check both the
default path and the indexed corelib. Exercise byte order, empty and
partial words, crossing a full word, iterator exhaustion and invalid types.

For the coupon project, propagate the feature flag through name resolution.
Resolve the function-specific `Coupon` type and the `__coupon__` argument.
Check purchase, use and refund, including ownership and gas effects.
Compare diagnostics with the feature disabled, a ticket for another
function, a reused ticket and an unconsumed ticket.

Audit [resolution](../../hs/hc-front/src/HairyCairo/Front/Resolve.hs),
[builtin signatures](../../hs/hc-front/src/HairyCairo/Front/Typecheck/Builtin/Signature.hs),
[iterator selection](../../hs/hc-front/src/HairyCairo/Front/Typecheck/Iterator.hs)
and lowering together. Keep the [syntax differential](../../tools/check_syntax.py)
for acceptance, canonical AST dumps, UTF-8 spans and round trips.
Inventory public methods, constants, aliases,
associated types and impls by target. Resolve library definitions where
possible. Check every special-case adapter against the pinned declaration
and a runnable example. Cover generic bounds and inference, closures,
patterns, snapshots, ownership, const evaluation, macros, derives, edition
and feature gates. Include invalid and unused generic bodies.

**Done when** the reproducers return the reference values through both
CLIs, all in-scope positive and negative cases agree with upstream, and
every remaining unsupported API is visible in X-1. A parser pass alone
cannot close a semantic case.

### HS-2 · Make Core and Lowered invariants independently checkable

Add a lint of the actual post-monomorphization Core and final
[Lowered program](../../hs/hc-front/src/HairyCairo/Front/Lower/IR.hs)
to complement the existing source diagnostics. Follow [chapter 15](15-front-end.md)
for where the checks belong. Validate closed types and calls, resolved
traits, registry externs and implicit threading. In Lowered check dominance,
reachability, complete edge remaps, match arms, explicit duplication and
destruction, snapshots, panic paths and linear resource tokens.

**Done when** `hc-hs` can report a stable invariant ID, source location
and function or block for each failure. Every accepted program passes
both lints. A direct IR test that breaks each invariant fails before
Sierra emission. This closes REQ-FUN-8 alongside HS-1.

### HS-3 · Restore metered source behavior

Work from the [witnessed budgets](../milestones/completeness-baseline.md#gas-backlog).
For each case compare the first divergent call, block, withdrawal or
refund on native and reference Sierra. Inspect effect inference,
specialization, inlining, ownership and store placement in
[`Front.Lower`](../../hs/hc-front/src/HairyCairo/Front/Lower.hs).
Keep a minimal source and the triggering budget. Fix compatibility emission
before applying optional cost improvements. A lower charge can also change
what a program returns.

**Done when** `--require gas` passes and the expanded suite agrees on
status, data and observable counters for ordinary runs, adjacent spend
and transition probes, zero gas, nested calls, reserve and redeposit,
and programs branching on remaining gas. Exercise multiple runtime inputs.
Classify cases without visible counters separately. A single observed
transition cannot establish behavior for every budget.

### HS-4 · Make reference Sierra reproducible

Add a first-difference report for type declarations, libfuncs, statements
and functions with the relevant source location. Start with
`bitwise_u256` where both declaration sections agree. Then isolate
unmetered-only drift in `felt_div`, `shifts_pow2` and `u256_divmod`.
In [circuit lowering](../../hs/hc-front/src/HairyCairo/Front/Lower/Circuit.hs),
select the reference verifier sequence for the target. Check the
[`u96` and bounded-integer differences](../milestones/completeness-baseline.md#libfunc-coverage)
before attributing drift to declaration order. Compare generic
specialization order, helper naming, block order, variable IDs, stores,
drops, AP actions and branch remapping.

**Done when** the existing `--require sierra` policy passes in both modes,
including runtime workloads. `hc compile-cairo --frontend compare` must still reject
deliberately changed programs with `OBL-FRONTEND` and leave no output.
Require repeatable bytes across fresh builds of the same sources. Extend
the generated source and project suites under REQ-FID-6.

### HS-5 · Emit a Lowered → Sierra witness

Agree on the versioned LIR representation with LN-3. Serialize the actual
validated blocks, types, representations and interval facts consumed by
the generator. Record block and variable maps, inserted operations, AP
changes and their reasons per [chapter 4](04-certificates.md#45-lirsierra-certificate-hc-certlir-sierrav1-m4).
Bind the witness to that LIR, its exact Sierra output and the target.
Allow independent replay from a saved LIR input. Supply the upstream
lowering import path specified by M4 or record a reviewed replacement.

Build the first shared HS-5 / LN-3 test from a field addition.
Then add `felt_arith` for a call and field division, `match_enum` for
branches, `loop_sum` and `recursion_fib` for recursion, `panic_path` for
panic propagation and `bounded_guarantees` for interval evidence.
For each one, check a genuine pair and a changed operand or edge before
extending the format.

**Done when** every supported native build can supply its own witness,
the proposed `hc-check lir-sierra` accepts it, and RS-1 can chain it to
the same Sierra bytes used for CASM. Exercise inferred and explicitly
checked intervals, joins, loops, calls and panics. Apply the restricted
allowlist and reference compilation checks in REQ-FUN-6–7.

## Rust

### RS-1 · Make production builds reproducible and strict

Preserve [independent lowering](../../rs/hc-compile/), the
[strict driver](../../rs/hc-cli/src/checked.rs) and
[bundle replay](../../rs/hc-cli/src/bundle/). Carry the front-end policy,
target, source graph, entry map and gas authority through compilation,
publication and replay. The native front end must function with the oracle
disabled. An explicit upstream or comparison request must fail if the
required compiler is missing. Never silently switch policy.

**Done when** direct and project builds produce the same artifacts for
identical inputs. Strict publication independently compares both producers
and requires the exact Lean receipt. Test missing tools, wrong profiles,
mixed gas inputs, partial or unrelated receipts and stale source graphs.
Failures leave existing outputs intact. Exercise `--reject-external`
separately. Once HS-5 and LN-3 land, require a matching LIR receipt for
the stronger chain and reject a substituted intermediate.

### RS-2 · Build projects and contract artifacts

Turn [offline metadata loading](15-front-end.md#offline-scarb-projects)
into a versioned, tested Scarb build integration under REQ-FUN-9. Choose
the supported integration mechanism in an ADR. Test clean builds, multiple
packages and targets, features, dependency aliases, cached registry and
Git dependencies, profile selection and rebuilds after a dependency edit.
Pin any plugin host explicitly. Report unsupported plugins before emitting
an incomplete package.

For a Starknet build, Haskell owns expansion, storage, events, components
and entry wrappers. Rust must emit and validate the artifact manifest,
ABI, Sierra class, selectors, entry indices and builtin lists, entry-cost
configuration and compiled class. Compare serialized artifacts and class
hashes where the reference emits them. Verify every method, including
constructors and L1 handlers, with the correct entry budget. Replay stateful
call sequences and compare results, reverts, events, storage and gas in
the same test environment.

**Done when** a clean consumer can build and use those artifacts without
substituting Scarb-generated Sierra. Require a native-source comparison
and an independent same-Sierra backend comparison for each fixture.
Reuse [the ecosystem workload](../../bench/ecosystem/README.md) and the
upgrade branch's execution tests. Keep class packaging, proof receipts
and any protocol approval as separate claims.

### RS-3 · Deliver usable diagnostics

Agree the editor interface and supported operations in an ADR. Preserve
file identity, error class, severity, related locations and macro origins
through the driver. Translate UTF-8 byte spans to negotiated editor ranges.
Handle changes to open files, dependencies, features and the target.

**Done when** an automated editor session and the build CLI agree on
multi-file and non-ASCII fixtures, including errors in generated code.
Fixing the input clears stale diagnostics. A cancelled or superseded
request never publishes stale results.

### RS-4 · Qualify the shipped toolchain

Test the installed package away from the checkout with only documented
dependencies. Run `make ci` from a clean tree. Measure the release driver
and pinned reference on the same benchmark set with the same inputs and
outputs. Record host, versions, samples and per-case results. Separate
source compilation, backend-only time, strict dual production and checking.

**Done when** the equivalent compile workload meets the
[REQ-PERF-6](../../REQUIREMENTS.md#performance-and-cost) limit of twice the
reference time. For this gate, alternate run order and compare the
medians of total elapsed time per full benchmark round from source to
CASM. Keep the inputs, cache policy and repetitions fixed before the run.
Publish per-case regressions and additional verification cost separately.
Backend timings alone do not qualify the source driver.

### RS-5 · Optional independent Rust source compiler

The shared front end is sufficient for the production role above. Claiming
**two independent source compilers** requires additional work. Implement
project loading, lexing, parsing and expansion in Rust, then resolution,
typing, impl selection, ownership, monomorphization, Core and Lowered lint,
Sierra generation and the HS-5 witness format. Qualify each stage against
the frozen HS-1 through HS-5 cases and the pinned oracle independently.
An independent Rust optimizer also needs its own proposal engine for
the shipped rules.

**Done when** an isolated Rust build from clean Cairo sources produces
the compatibility artifacts with no Haskell tools, optimizer binaries,
upstream compiler libraries, oracle process or prebuilt Sierra. Test the
independent optimization claim in the same environment if offered.
Run cross-compiler comparison and Lean verification separately with
their declared dependencies. Preserve the existing dual-producer policy.

## Lean

Keep the [current theorem boundary](05-lean-spec.md#what-a-complete-certificate-proves)
explicit. [`check_sound`](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean)
starts from parsed Sierra and CASM. For a returning run in the function's
own frame it yields a corresponding Sierra return **or an ill-typed
invocation**, subject to the entry layout, code and AP bounds, total
memory, range checks, gas semantics and applicable external contracts.
It provides no termination guarantee or proof of Cairo parsing.

### LN-1 · Recover the gate and complete negative coverage

[`check_tuple_inverse`](../../tools/check_proof_scopes.py) currently
expects `OBL-GLUE-HINT` for the wrong pair type. Changing the parameter
width trips [entry layout validation](../../checker/HairyCairoChecker/SierraCasm/Glue.lean)
first with `OBL-GLUE-ENTRY`. Preserve that rejection. Split the test
into a width error and a well-shaped case that reaches the intended hint
obligation. Keep a genuine positive control for each. Run the rest of
the suite and resolve any further mismatches individually.

Map every [forgery class](09-conformance-and-forgeries.md) to a current
checker path and expected obligation. Include relocation and constant
segments, understated costs, frame state, wallet changes, hint coverage,
canonical encoding and malformed, duplicate or misbound certificate
fields. Count applicability, exercised cases and rejections by class.
Distinguish the old encoding envelopes, baseline claims, registry mode,
strict mode and optimization certificates. In particular, replay the
[unclaimed gas edits](../milestones/completeness-baseline.md#lean-checks)
with fresh complete registry certificates and verifier-supplied metering.
Require rejection of every changed gas constant in that mode.

**Done when** `make conform` completes, all valid controls pass, each
applicable class has tests and every invalid case fails for the expected
reason. Enforce the exit contract in REQ-FUN-4 and the mutation target in
REQ-SND-7. A parser failure cannot satisfy a deeper semantic test.

### LN-2 · Verify supported specializations and exercise Sierra semantics

Connect the registry to X-2. For each specialization family record type
and size constraints, supported layouts, branches, hint outputs, AP change,
preconditions and external dependencies. Cover deferred guarantees across
calls, returns, nested values and control-flow joins. Require the claimed
relation to be strong enough for its consumers. Classify out-of-domain
shapes explicitly and refuse to issue a complete receipt for an unproved
case. Retain the decoder round-trip and kernel checks in REQ-SND-1–5.

Build D-SIERRA-SIM and D-GEN. Run an executable Lean interpretation, the
pinned upstream Sierra simulator and the CASM VM on the same inputs.
Supply identical deterministic host responses where needed. Compare
return values, branch and panic behavior and observable effects. Record
missing simulator operations explicitly and require a reviewed independent
test for each gap. The generated **Cairo** suite alone cannot establish
this three-way Sierra comparison.

**Done when** each in-scope specialization family has positive, boundary
and negative evidence, every accepted mandatory program has a complete
registry certificate and the comparison report lists no unexplained
disagreement or silent skip. An independent substitute can support a
narrower claim. REQ-FID-3 stays open for any case missing a participant.

### LN-3 · Prove and check Lowered → Sierra

Define the semantics of HS-5's typed SSA blocks, values, effects, calls,
loops and returns in `spec/`. Model panic results, builtin tokens, bounded
representations and the interval facts at joins. Implement the proposed
`hc-check lir-sierra` in `checker/`. Reconstruct coverage, variable maps,
edge transfers, stores, copies, drops, branch ordering and AP operations
from the actual inputs. Check every inferred bound or explicit range check.

**Done when** acceptance implies backward simulation for the supported
LIR, every corpus witness passes and a mutation of each obligation is
rejected. Compose the result with Sierra → CASM using the same intermediate,
entry, inputs and assumptions. Document what remains trusted before LIR.
This closes REQ-SND-8–9. The existing
[`check_sound_core`](../../checker/HairyCairoChecker/SierraCasm/Closed.lean)
covers a witnessed straight-line field fragment returning a single felt.

### LN-4 · Separate wallet checks, resource proofs and rewrite soundness

Retain independent wallet solving from verifier-supplied local costs,
including constrained entries. Check incorrect token amounts, entry maps,
refunds and gas-mode substitutions. Separately discharge `OBL-LF-COST`
for the resource use of each claimed implementation on each branch.
A correct wallet calculation alone says nothing about the cost of
executing a replacement body.

For every shipped rule, inventory its mathematical lemma, recognizer,
IR interpretation, generated code template, operand and hint relocation,
and final reassembly. Connect the executable transformation to the
semantic proof or label the remaining trusted step explicitly. Start
with the [sorting template](../adr/0031-sorting.md) and the
[guarded folds](../adr/0023-guarded-integer-folds.md).

**Done when** every certified optimization claim has a replayable,
scope-accurate proof and cost bound for its advertised mode. A trusted
translation step precludes a claim of fully proved machine-code refinement
for that step. Keep tested improvements and proved bounds distinct.

### LN-5 · Publish assumptions, audit size and measure scaling

**19 December 2026 update.** [Automatic typing](automatic-typing.md) now
accepts 13 of the 100 complete backend programs in each pinned metered
profile, covering 35 of 650 functions. The other 87 programs remain
conditional. [Source assurance](18-independent-assurance.md)
also covers closed unmetered comparisons, the five exact open overflowing
addition templates, both entries of `felt_arith`, `boolean_ops` and
`bounded_nonzero`, the closed `legacy_constants` pair and all three entries
of `bounded_guarantees` on both
compiler pipelines.
The inventory and measurement procedure are in [ADR 0046](../adr/0046-lean-trust-budget.md).

Make every verdict distinguish partial claims, complete conditional
lowerings and any stronger typed result. [`check_sound_typed`](../adr/0022-typed-refinement.md)
requires a Lean `Typing` invariant and admissible entry arguments. Extend
the typed CLI only with a derived invariant and checked input domains.
Otherwise leave that stronger claim unavailable. Preserve
the named System, builtin, dictionary, arena and other external contracts
in receipts and test rejection under the stricter external policy.

**Done when** `make audit-axioms`, `make test-lean` and the full gate
pass. Record the trusted-base count under REQ-SND-6 with a reviewed file
list, excluding per-libfunc proof modules, and publish the inclusive total.
Document parsing, runtime and price authorities separately. Measure checker
time and peak memory over increasing program and certificate sizes,
including the largest case. Show linear scaling of the glue checks under
REQ-PERF-5 and identify any superlinear phase.

## Release decision

Run the following after a clean build with the selected profile. These
commands exist today. The [baseline](../milestones/completeness-baseline.md)
shows how to reproduce the narrower measurements while the gate is red.

```sh
make check
python3 -I tools/check_readiness.py --work build/conform --write --require all
```

The readiness command combines complete lowerings, measured gas and
normalized Sierra agreement on its fixed inventory. It accepts the
documented paired unmetered refusal. Its optimized input is the quick
suite. It cannot close the added language, project, LIR, proof, full
optimizer or performance work above. Attach the X-1 inventory and each
task's evidence to the release. Report any open condition by ID and limit
the claim accordingly.

Feature completeness and source correctness have distinct exit criteria.
Apply [the source assurance contract](17-source-assurance.md) before making
any source-level claim. Record an upstream discrepancy separately from a
semantic failure. Never require an incorrect historical result for correctness.

A **third compiler written in Lean** would be a separate project. It
would need its own source front end, Sierra generation, AP and gas
solvers for production, CASM emission, certificate generation and driver.
Its acceptance test would run the same source and backend suites with
the other compilers unavailable during generation. Today's Lean checker
can serve as its verifier.

Full verification of Cairo source, independent Rust source compilation,
elimination of all runtime assumptions and Cairo 0 performance research
are separate goals. Local compiler and VM results do not establish
Starknet deployment eligibility.
