# 17 Source assurance and semantic preservation

**Release rule.** Only a successful proof chain from the exact source under the
selected policy to the exact published artifact can justify a source correctness
claim. If any link is missing, reject that claim and publish no artifact in that
mode. Agreement with a reference compiler, a green test suite and a complete
Sierra receipt cannot replace a link.

> **Supported target.** Cairo 2.22.0 is the only supported target and the only profile in the
> release gate (`make check`, `make production-preflight`). Cairo 2.19.6 is legacy: it is no longer
> part of the release gate and is pending removal. Its 2.19.6-only checks run only under the opt-in
> `make legacy-2.19.6`. Statements below about the 2.19.6 profile describe legacy behaviour and are
> not release obligations.

**Current status.** The [Lean contract](../../spec/HairyCairoSpec/Source/Contract.lean)
and [validator composition](../../checker/HairyCairoChecker/Source/Validator.lean)
are implemented. [Chapter 18](18-independent-assurance.md) describes a
machine-checked path from original source bytes through execution for
unmetered, closed comparisons. The general production claim remains
unavailable. This chapter specifies its requirements.
The claim that joins source, artifact and machine is defined in
[chapter 19](19-end-to-end.md).
See [ADR 0049](../adr/0049-source-assurance.md) and
[ADR 0050](../adr/0050-independent-assurance.md).

## 17.1 Claims and authority

The verifier's policy selects the language version, supported fragment, execution
model, entry points, complete input domain, observation relation and trusted
dependencies. A compiler may propose artifacts and evidence. It cannot choose
the rules that validate them. A deployment verifier must also establish
that the actual execution system enforces the assumed model.

| Claim | Exact question | Required evidence |
| --- | --- | --- |
| Compatibility | What does this pinned implementation accept, produce and charge? | Differential tests with versioned inputs and reviewed differences, as in [chapter 16](16-feature-completeness.md). |
| Source legality | Does the source have the claimed resolved meaning in this profile? | Replay from authenticated source, including every static premise. |
| Soundness | Can any accepted target execution produce an observation forbidden by the source? | A universal proof ruling this out for all admitted inputs and witness choices. |
| Semantic completeness | Can every required source behavior actually be realized by an honest target execution? | A forward existence proof, plus progress and freedom from stuck honest executions. |
| Validator coverage | Which legal programs can this checker certify? | An explicit domain, a proof of acceptance for that domain where claimed, and an inventory of unsupported cases. |
| Operational validity | Do the bytes and execution environment satisfy the theorem's premises? | Exact artifact binding, independent replay and discharge of every environmental premise. |

A correct checker may conservatively refuse a program. Such a refusal counts
against feature coverage. Calling a program illegal requires a language rule.
Report inability to certify separately from a source diagnostic or a runtime
panic. Throughput, artifact size and proving cost are independent release
measures. No performance improvement offsets a semantic discrepancy.

## 17.2 Formal contract

For each fixed policy, let `A` and `B` be adjacent representations, `I` the type
of all admitted invocation contexts, and `O` the complete observation type.
Each representation has the following [semantics](../../spec/HairyCairoSpec/Source/Contract.lean).

- `admissible p` states all static rules for the program, including type,
  entry, layout and profile constraints.
- `possible p i o` describes every permitted observation. At a target boundary
  it includes every execution accepted by the actual constraints, over all
  witnesses, memories and hint choices allowed by the model.
- `honest p i (some o)` is an honest maximal execution producing observation
  `o`. Every such execution is possible. `honest p i none` represents a stuck
  honest path. A failed attempt to supply an invalid witness is outside the
  honest relation.
- `Defined p` requires a nonempty domain, admissibility, an honest execution
  for every input, and no stuck honest path.

For all artifacts `a`, `b` and candidate evidence `w`, acceptance must entail
`Preserves S T a b`. In mathematical notation the obligations are

```text
check(a, b, w) = true  ⇒
    Defined(S, a) ∧ admissible(T, b)
  ∧ (∀ i,    ¬ honest(T, b, i, none))
  ∧ (∀ i o,  possible(T, b, i, o) → possible(S, a, i, o))
  ∧ (∀ i o,  possible(S, a, i, o) → honest(T, b, i, some o))
```

[The proofs](../../spec/HairyCairoSpec/Source/Contract.lean) derive target
definedness, equality of possible observations and composition. If the source
is deterministic at an input, any two accepting target executions there must
give identical observations. Intermediate witness cells may differ. For
nondeterministic programs, fix the external choices in the context when
appropriate. Any permitted nondeterminism left in the source must have its
entire set of outcomes preserved by this exact contract.

**Why both directions matter.** A target that never executes could satisfy a
statement beginning “if it returns.” A target with a correct honest execution
and another accepted wrong execution could pass every ordinary test. A target
with one successful honest path and another stuck path could satisfy a mere
existence theorem. These are three separate rejection cases.

**Coverage is a proof obligation.** A nonempty type alone cannot show that it
covers all legal inputs. For each profile prove that every legal entry,
argument encoding, initial state, host choice and budget maps to an `I`, and
that every in-scope real execution is represented by the corresponding
relation. Prove the reverse adequacy needed to realize modeled honest runs.
Forbid domains defined by successful compilation, a particular observed path
or the existence of a target witness. Treat inconsistent premises, excluded
legal paths and empty entry sets as blockers. Make a positive witness of the
premises available for each supported entry family.

`Validator.Covers D` separately requires that every program in the declared
domain `D` has some output and evidence the validator accepts.
`Validator.Covers.compose` requires coverage of the next stage on the first
stage's accepted outputs. This establishes existence. To claim the actual
compiler covers `D`, additionally prove that its production algorithm
terminates and supplies such an output and evidence for each member of `D`.

## 17.3 What must be observable

Fix the public observation format before considering an optimization.
Attach a proof to every abstraction that hides physical representation.
A projection is valid only if no permitted caller can distinguish what it
hides. For example, a private stack slot can move when all reads and layout
obligations are preserved.

| Part | Minimum information to retain where applicable |
| --- | --- |
| Invocation | Entry identity, typed arguments and ABI, initial memory and state, host environment, gas mode, initial budget and pricing policy. These are held fixed on both sides. |
| Outcome | Success with exact return values, panic with exact data, entry refusal, exhaustion at execution, other defined failures, and any observable divergence. Keep these cases distinct. |
| Effects | Ordered public trace, calls and responses, events, storage updates, rollback, returned resources, builtin advances and other externally observable state. |
| Accounting | Every visible gas observation and charge, deposits, withdrawals, refunds, branch decisions and final balance. Compare at identical starting budgets, including zero. |
| Safety | Stuck evaluation, invalid encodings, undefined primitives and violated resource invariants cannot be mapped to a normal observation. |

For unbounded semantics, account for infinite behavior and observable prefixes,
or prove termination for the declared domain. A timeout is an inconclusive
check. It cannot stand for divergence, rejection or out-of-gas. For cost-changing
modes, state a separate contract with explicit observables. A cheaper execution
can change branch selection. It cannot silently qualify as exact metered parity.

## 17.4 Obligations at each boundary

An implementation may combine adjacent stages in one theorem if it proves all
the same properties. Otherwise each stage must supply an executable validator
and a universally quantified proof of its acceptance implication.

| Boundary | Evidence required before a source claim |
| --- | --- |
| Files → syntax → expansion | Bind the full project, dependencies, corelib, edition, feature flags, plugin versions, generated files and compilation options. Validate decoding, parsing, name hygiene, expansion and all generated code. Unverified plugin behavior limits the claim to the supplied expanded input. |
| Expansion → typed Core | Check scope, visibility, inference, overload selection, associated types, impl identity, substitutions, effects, ownership, constants and static errors in all bodies where required by the profile. Prove resolution is the one prescribed by the language. |
| Core → specialization → Lowered IR | Prove substitution, representation and arithmetic invariants, evaluation order, branching, closures, recursion, duplication, destruction, panic propagation and call conventions. Justify every elimination with its side conditions. |
| Lowered IR → placed blocks → Sierra | Verify all inserted moves, slots, aliases, AP changes, lifetimes, branch remaps and intervals. Relate selected high-level operations to their actual specialized meanings and prove entry and join invariants. A proof starting at placed blocks leaves earlier passes open. |
| Sierra → CASM | Check every concrete specialization, instruction, hint, branch, call, return, metadata and gas table. Discharge typing and entry premises, primitive preconditions, layout, memory, range checks, external effects and termination or progress obligations. |
| Every optimization and fallback | Replay each transformation on the checked predecessor. Prove preservation under its actual flags and prices. An unchanged fallback must be the checked original. A failed proof cannot select an unchecked rewrite. |
| Bytes → execution or proving system | Check decoding, entry indices, offsets, bounds and the exact loaded program. Connect the VM, builtins, host contracts and relevant constraints to the target semantics. State precisely which external enforcement is assumed. |

For the existing [backend theorem](../../checker/README.md#soundness), a return
can be related to a source return **or** a reachable violation of a primitive
precondition. The typed form requires a semantic invariant and admissible
entry arguments. Establish these for each entry, including preservation across
calls and joins. A type-size check alone is insufficient. Complete statement
coverage, AP facts and successful receipt replay do not supply the missing
premises or prove forward execution. See [ADR 0022](../adr/0022-typed-refinement.md).

A conditional theorem must name its assumptions. It cannot authorize an
unconditional release. A validator can only establish facts within the model
it checks. Any stronger claim needs a bridge to the actual system.

### Sierra operations and witness soundness

For each **concrete specialization** specify the legal inputs, representation
invariant, branch relation, ordered effects, resource transitions and allowed
exits independently of the instruction generator. Let `i` include the public
invocation and fixed host choices, `w` include every private choice allowed by
the execution system, and `o` be the full observation. The target relation must
cover at least the following implication.

```text
∀ i w o, AcceptedExecution(bytes, i, w, o) → possible(T, bytes, i, o)
```

Combining this with `reflect` quantifies over **all** accepted witnesses.
Running a particular hint generator produces one sample. It cannot discharge
this obligation. Prove the reverse realization for the honest relation as well.
For example, a constraint system with no satisfying execution must fail progress
even if it trivially implies the desired result.

| Obligation | Required proof |
| --- | --- |
| Entry and induction | Establish the [typing invariant](../../spec/HairyCairoSpec/Refine/Typing.lean) at every exported entry and preserve it at each successor, call, return, loop and join. Derive each operation's precondition from that invariant before using its result. |
| Representation | Relate field values to the intended mathematical values. Prove all required bounds, injectivity on the claimed domain, normalization, sign, width and range-check coverage. Field equality alone cannot establish integer equality outside the proved range. |
| Branch and state | Cover every possible exit and the complete state transition. Prove each selected branch satisfies its guard, the results have the right types, and no forbidden memory, pointer, resource or control-flow transition is admitted. Prove honest progress on every permitted input. |
| Hints and builtins | Treat every hint result as arbitrary until constrained. Prove what the instructions and enforced builtin rules require of every accepting execution. Bind builtin segments and host transcripts to the execution policy. |
| Deferred facts | Track the precise originating value, outstanding guarantee and required consumer. Prove discharge on all relevant continuations before any use that depends on the stronger fact. Preserve obligations through moves, joins, calls and returns. No unverified exported obligation may remain at the final boundary. |
| Whole program | Compose [local refinement](../../spec/HairyCairoSpec/Refine/Implements.lean) with the actual continuation and entry proof. Cover progress, visible faults, gas, recursion and the final state. A proof about a fragment that exits successfully cannot by itself establish these properties. |

Reject circular reasoning. In particular, an unverified result cannot justify
the precondition of the operation intended to verify it. For each premise,
record the lemma that establishes it, the preceding invariant or execution
rule that lemma uses, and where the premise is discharged. Any premise still
assumed at the public boundary must be part of an explicit conditional claim.

## 17.5 Constant evaluation

**Rule for every operation.** Fix the original expression, its type, resolved
method and transitively selected implementations, all type and constant
arguments, profile and evaluation context. Retain the pre-rewrite term through
validation. Derive these facts from the source or from prior verified
steps. Comparing a literal to the same literal read back from the compiler's
optimized IR is circular.

A proposed replacement by a context-independent literal `v` has two obligations.

1. **Permission.** The expression is well typed and permitted at this site.
   Validate the entire static dependency tree, even a method under a snapshot,
   a branch whose value short-circuits, or an absent optional payload. Resolve
   the actual operation. For example, a separately defined inequality method
   needs its own justification.
2. **Value and context.** Prove the original has a defined execution and every
   permitted evaluation yields `v` in every admitted context. For a simple
   literal the removed computation must be pure, total and context independent.
   For a program rewrite also prove that the replacement preserves all
   observable effects, control behavior and charges **in the enclosing program**.
   If a panic, dependency on input, state transition or gas effect matters, a
   proof about the returned number alone cannot justify the rewrite.

In a **mandatory constant position**, an illegal expression must receive the
profile's diagnostic. An eligible but unsupported expression cannot receive
a certificate. In an **optional optimization**, leave the checked original
operation in place when the replacement lacks evidence. Never silently
reinterpret a mandatory constant as a runtime call.

The Lean theorem `fold_iff` proves, for arbitrary semantics of a pure expression,
that preservation by a literal is equivalent to definedness and equality of
every possible result to that literal. `no_fold_of_difference` rules out
**every** proposed literal once any two results differ, even on different
inputs. Apply this same rule to conversions, integer arithmetic, field
normalization, pattern selection and other constant computations. Specify
widths, ranges, signedness, exceptional cases, canonical encodings and dispatch
before implementing each rule.

### Worked example and scope

The [published Cairo bug](https://github.com/starkware-libs/cairo/issues/10394)
concerns compile-time equality through a generic wrapper. The [upstream
fix](https://github.com/starkware-libs/cairo/pull/10395) restricts static
admission. Our [fixture](../../conformance/probes/equality/constant.cairo)
compares two editions of a book. The selected equality method compares only
the ID. Structural comparison and the actual method give different answers.

| Check | Required treatment |
| --- | --- |
| Pure runtime comparison | Equal IDs compare equal. Distinct IDs compare unequal. Keep this control even if the constant is rejected. |
| Built-in constants | Verify both equal and unequal values independently of the reference compiler. |
| Cairo 2.19.6 legacy observation | Record upstream's `false, true` separately. The native regression requires `true, true`. Only explicit corrected policy can accept a disagreement matching the entire historical snapshot observation. The upstream artifact still fails the source proof. |
| Cairo 2.22.0 restriction | Require rejection with `E2127` and no published output. Both candidate Boolean values must fail the strict comparison check. |
| Cairo 2.22.0 [direct const method](../../conformance/probes/equality/declared.cairo) | An explicitly declared `const fn` can be called directly in this example. Require `true, false` from the two direct calls. A forwarding implementation still needs its own permission. |
| Change the resolved method to structural equality | The same operands now have a different meaning. Reject the substitution at the resolution boundary even if all later translations are correct. |

The [formal example](../../spec/HairyCairoSpec/Source/Equality.lean) models
already resolved closed comparisons of naturals, Booleans, pairs, options
and snapshots. A user method has a mathematical runtime meaning and no
permission for constant use under this strict policy. The [validator](../../checker/HairyCairoChecker/Source/Equality.lean)
reconstructs a comparator only if all selected methods are eligible. It never
invokes a user body. The proofs hold for arbitrary nesting and operands.

| Lean theorem | Guarantee |
| --- | --- |
| `Method.eligible_eq` | For permitted built-ins, the runtime answer agrees with mathematical equality. |
| `prepare_spec` | Preparation recovers the runtime comparator or establishes ineligibility. |
| `check_iff` | Acceptance is equivalent to preservation for the closed fragment. This covers both rejection of wrong folds and acceptance of every permitted correct fold. |
| `checked_eq` | For any accepted literal, the Boolean is true if and only if the operands are equal. |
| `covers` | Every comparison in the eligible domain has an accepted value and evidence. |

These theorems start **after method selection**. A compiler could supply a
different, internally consistent method. A source checker must reconstruct
selection from the authenticated source and profile before calling the
validator. A separate [source reader](../../spec/HairyCairoSpec/Source/Reader.lean)
now resolves the closed textual fragment. The [regression harness](../../tools/check_source_contract.lean)
uses that interpretation in both profiles. The legacy observation remains
separate from mathematical evaluation. Neither model defines general Cairo.

**Native implementation boundary.** In the 2.22.0 profile the shared Haskell
[operator checker](../../hs/hc-front/src/HairyCairo/Front/Typecheck/Operator.hs)
records the receiver and selected implementation for equality in constant
initializers. It checks their nested type and implementation arguments after
inference. Free module constants are checked even if unused. Local constants
are checked in the bodies visited by the type checker. The frontend checks
direct calls against the selected user declaration and checks visited
`const fn` bodies in constant context. A direct user const method can be
legal in Cairo while lying outside the original resolved-only Lean fragment.
The newer textual fragment proves the direct projection case.

The native guard relies on the frontend's own resolution and its internal
representation of core types. It has no Lean proof linking Haskell to the
model. Checking every declaration context, associated constant, builtin,
operator and transitive body is still an open task. Both releases require
direct method permission. The legacy profile separately accepts forwarded
snapshot constants. The Rust source driver calls this same frontend.

## 17.6 What the harness must enforce

**Verifier inputs.** Read the exact source closure, selected profile, supported
entry manifest, allowed external contracts, gas policy and expected final
artifact from the consumer. Bind compiler-independent versions of the
specification, checker and schemas. Capture immutable input bytes once. A
changed dependency, feature flag, target, entry or cost table invalidates
reuse. A receipt from a previous invocation is a record to replay.

**Evidence.** Each candidate stage supplies its exact input and output,
witness, representation version and required semantic facts. The verifier
checks the stage list against the selected pipeline and checks all reachable
entries, branches, calls and specializations. The policy controls allowable
identity stages. Reject duplicated, skipped, reordered, unconsumed or unknown
claims. Recompute rather than trust producer-supplied flags such as “pure,”
“eligible,” “typed,” “complete” and “same gas.”

**Composition.** `Validator.compose` gives the same intermediate value to both
checks. The input type, observation type and intermediate semantics also agree
by construction. Serialized artifacts require an additional proof or explicitly
trusted validation of the decoding boundary. Compare the actual bytes and
decoded values on replay. Digests are useful for binding and caching, subject
to their stated assumptions. A matching digest alone does not imply semantic
preservation.

**Endpoint proofs.** [`Boundary`](../../checker/HairyCairoChecker/Source/Validator.lean)
requires two verifier-owned readers and proofs connecting their results to
the external semantics. `Validator.bindEndpoints` rejects either failed read.
For successful reads it derives the required internal definedness and composes
both bridges with the checked translation. `Validator.authorize_iff` proves
that the only returned value is the exact candidate checked under that policy
and that preservation holds. `Validator.withhold` proves that even one forbidden
possible outcome forces rejection for every piece of submitted evidence.
The executable controls instantiate this interface on a single-bit packet to
test malformed data, trailing data and substitution. Concrete Cairo and VM
readers, their proofs and atomic file publication remain separate obligations.

**Decision.** The following is the required publication policy for a future
source mode. The pseudocode describes operations a release driver must implement.

```text
qualify(request, candidate):
    policy  := verifier.select(request.profile)
    source  := verifySourceClosure(request, policy)
    program := checkStaticMeaning(source, policy)
    require coverage(program, request.entries, policy.inputs)
    for stage in policy.requiredPipeline:
        next := candidate.consumeExactly(stage)
        require stage.validator.check(program, next.output, next.witness)
        program := next.output
    require candidate.exhausted
    require allTypingAndEnvironmentPremisesDischarged
    require exactPublishedBytes(program, request.artifact)
    require noUnresolvedReleaseDisagreements
    publishAtomically(program, evidenceOfThisRun)
```

Reject by default. Any exception, timeout, missing checker, invalid input,
unknown version, unsupported rule, partial evidence, open obligation, stale
file or disagreement must leave no new source-certified artifact or receipt.
Preserve previously published good artifacts. A user asking for a strong
claim must never be silently downgraded. A separately requested partial or
experimental result must use its own unmistakable scope.

| Proposed obligation | Failure that must block the stronger claim |
| --- | --- |
| `OBL-SRC-PROFILE` | Wrong pin, input closure, execution policy or domain. |
| `OBL-SRC-STATIC` | Illegal acceptance, wrong resolution, unsupported feature or unproved admission. |
| `OBL-SRC-VALUE` | A replacement can change an allowed observation or introduce a forbidden one. |
| `OBL-SRC-RUN` | A required honest run is missing, stuck or inconclusive. |
| `OBL-SRC-CHAIN` | Evidence is missing or does not bind the exact intermediate and final artifacts. |
| `OBL-SRC-PREMISE` | A typing, environment, host, gas or execution-model premise remains unresolved. |

The [closed mode](18-independent-assurance.md) uses more specific diagnostics
for unsupported syntax, static permission, entry selection, ABI, execution,
values and policy. Keep the first failing reason and stage.
A test expecting a semantic rejection must fail if it instead
encounters malformed input, usage errors or tool failures.

## 17.7 Verification and change control

Use the following procedures for different kinds of evidence.

```sh
make audit-axioms test-lean
make test-source
make test-assurance assurance-coverage
```

The first command compiles the proofs with warnings as errors, audits the
trusted modules and executes the Lean controls. The second builds the pinned
toolchain and checks the [Cairo fixtures](../../conformance/probes/equality/)
through upstream, native Haskell and the Rust driver. The two native CLIs
share one source front end. The pinned runner executes the resulting Sierra.
The default test also requires both native drivers to return `E2127` under
2.22.0, leave an empty output directory untouched and preserve a pre-existing
output on rejection. This negative control needs no second runner.
These are regression tests with independent expected answers. The Lean proof
has a narrower input language and quantifies over all inputs in it.

The dual-profile build checks the two configured pins automatically.
The third command also checks the actual artifacts, shared incorrect
translations, witness changes, generated traces and typed coverage.

**Minimum controls for every new rule**

- Exercise at least one admitted case and a legal alternative, so a checker
  that always rejects cannot pass. Give each unsupported case its own reason.
- Change only the claimed value. Then change the selected method, arguments
  or input context together with downstream artifacts. Hold the original
  source fixed. Include unused generic arguments, inactive branches and
  short-circuiting operations. Exercise nested wrappers and negative values.
- Omit an intermediate, substitute another valid intermediate, change the
  policy, replay stale evidence and attempt publication with a failed check.
  Assert that the appropriate obligation fires and no output is published.
- Distinguish an empty input type, a silent target, a stuck path beside a
  successful one and two accepting witnesses with different public outcomes.
  The [Lean controls](../../tools/check_source_contract.lean) cover these
  logical cases. File binding and real deployment controls are separate work.
- Exercise optimized and unoptimized builds at identical inputs and budgets.
  Independently compare returns, panics, traces and gas at transition edges.
  Include known upstream mistakes with expectations derived from the language
  rule and a separate historical record.

**Independent review of the specification.** Have a reviewer independent of
the producer reconstruct the intended behavior from the language rule and
small hand-evaluated examples. A second reviewer should check quantifiers,
premises, input coverage, rejected programs, progress and the connection to
the execution model. Record potential counterexamples and which lemma or
control rules each out. Compare the model with independent implementations,
but never define the expected semantics as the producer's output. Reject a
model that merely rephrases the same implementation on both sides. Pin the
toolchain and packages. Audit every reachable proof and executable definition
under the repository's [Lean policy](05-lean-spec.md). Review changes to the
policy, defaults, trust boundary and missing coverage as changes to the claim.

**Incident procedure.** Keep the input, version, flags, environment and
first divergent stage. Classify a difference as a compiler defect, reference
defect, intended policy change, specification or checker defect, or unresolved.
Block the affected claim while unresolved. For an accepted wrong translation,
suspend that claim, identify affected releases and revalidate them before
restoring it. Follow the project's disclosure process. A reviewed upstream
defect gets a version-specific historical expectation, an independently
justified correct result or rejection, a regression and a retirement condition.
No exception can waive a failed semantic proof.

## 17.8 Implementation order and exit criteria

| Requirement | Deliverable and exit test |
| --- | --- |
| REQ-SND-11 | Give the consumer full ownership of source meaning. Reconstruct or verify the source closure, elaboration, selected methods and input coverage. Reject a coherent downstream chain rooted in the wrong method. |
| REQ-SND-12 | Generalize the closed validator. Replay every required constant and optional replacement with a proof of permission and contextual preservation. Include both legal and illegal real-world fixtures per profile. |
| REQ-SND-13 | Prove progress, safety and both directions of preservation for every supported translation. Discharge typed entry and call invariants. No primitive failure alternative may remain for admitted inputs. |
| REQ-SND-14 | Compose real decoders, validators and execution contracts on the exact artifacts. Verify all published entries and reject any missing stage or unmet premise. |
| REQ-SND-15 | Introduce a distinct source publication mode only after independent review. Require replay in CI and at consumption. Demonstrate clean failure on every negative control and preserve the historical cases. |

A source claim is **closed only for the named profile, admitted domain,
observation model and discharged assumptions**. Lean can rule out a class
of counterexamples for every accepted translation in that domain. It cannot
decide whether a human chose the right language specification or whether a
deployed system actually implements it. Those questions require their own
evidence and remain part of release review.
