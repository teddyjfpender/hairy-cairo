# 02 Trust base

## 2.1 Three tiers

| Tier | Contents | What the evidence covers |
|------|----------|---------------------------|
| **Trusted** | The reviewed Lean specifications and checker, their parsers, the Lean kernel, compiler, runtime, platform and selected external contracts | Errors here can change the meaning of acceptance or invalidate its premises. |
| **Checked** | Lowering artifacts from Haskell, Rust or the oracle, for the particular stages, input bytes and relations the checker accepted | Producers can cause rejection. A complete registry certificate still has the premises below. |
| **Tested** | Source translation outside a proved stage, simulator and VM adapters, host models, benchmark tools and upstream compatibility | Differential and negative evidence applies only to the cases and releases run. |

## 2.2 Sierra → CASM verdicts

Use the statement of
[check_sound](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean)
and [the typed corollary](../../checker/HairyCairoChecker/SierraCasm/Closed.lean)
to interpret [the checking procedure](05-lean-spec.md).

| Verdict | Meaning | Additional evidence needed |
|---------|---------|----------------------------|
| Partial | The glue checks passed. Each checked site relies on unchecked sites supplying the claimed outputs and AP changes. The program has no complete receipt. | Prove the missing sites and rerun complete mode. |
| Complete, conditional | All sites passed for the selected implementations. The verifier checked the entry table and ran the applicable kernels. | Establish the execution premises, applicable proof scopes and Sierra typing conditions. |
| Typed | [Automatic checking](automatic-typing.md) derives the semantic invariant and a unique typed result for each admissible input of every accepted function. | Establish actual input admissibility and the `Automatic.Run` premises at execution. |
| Closed execution | A replay witness discharges those premises for one closed image through RET. | Check the source closure and applicable profile to extend the claim beyond Sierra. |
| Closed source | [Source validation](18-independent-assurance.md) proves reflection and honest realization for the closed comparison grammar. | Review the specification, decoder, runtime and model. Broader Cairo, metered execution, deployment and production review remain open. |

A complete returning execution starts at a verified function entry with
the declared argument cell sizes and layout, the code loaded in total
memory and the initial AP equal to FP. The theorem assumes bounded code
addresses and AP, the specified live path and return PC, restoration of
the frame and the range-check premise for every reached implementation.
It yields a Sierra return under `strictMeaning` with the same flattened
stack values, **or** a finite `IllTyped` witness. A panic variant is a
normal Sierra return. The theorem does not promise termination, success
for an honest prover, source-language equivalence, gas optimality or
Starknet deployment eligibility.

The stock metered receipt binds Sierra, CASM, certificate, metadata and
costs by SHA-256. The unmetered mode omits the price inputs and uses
zero wallet charges. A receipt is a replay record. Consumers still need
the input bytes, the intended verifier and the authority for the prices.
Alternate lowering and optimization formats have their own obligations.

### Opt-in weaker typing contracts

These are weaker contracts, not trusted assumptions. Each one is opt-in and
off by default in
[check_release_coverage.py](../../tools/check_release_coverage.py), and only
`--policy NAME` enables it. The switches for trusted external contracts
(`--assume ID`, `--assume-all` and `HC_ASSUME`, below) never enable a weaker
contract: it changes what is claimed, not what is assumed. The gate refuses
a weaker contract's name in any of them, and `--policy` enables no trusted
contract. Both kinds together discharge exactly the rows that each discharges
alone. When a policy is enabled, the rows it discharges are printed apart from the remaining issues.
A run that passes only because of a policy still exits nonzero.

| Policy | Contract read | Discharges | Status |
|--------|---------------|------------|--------|
| `typed-family` (`exactness=exact-up-to-allocation`) | The `exactness` field of the all-functions semantic receipt, on both routes. | "incomplete typing" for programs on the outcome floor, and for a typed program whose native route is only exact up to allocation | Adopted as opt-in, off by default |
| relational (`safe-typed-returns`) | `SafeTypedReturns` in [AutomaticRelational.lean](../../spec/HairyCairoSpec/Refine/AutomaticRelational.lean): no ill-typed invocation, and every return meets its summary. It promises no return and no uniqueness. | Nothing | Applied by `hc-check sierra-casm-safe`, with its own receipt format `hc-check/safe-typing/v1`. There is no gate flag, and the gate does not read this receipt. Arrays, boxes, dictionaries and circuit records claim only a cell count. |

A policy reads a receipt; it never creates one.
`SafeTypedReturns.of_total` shows that the deterministic contract implies
the relational one, so a relational acceptance is never the stronger claim.

#### The `exactness` receipt field

Every accepted `hc-check/semantic/v1` receipt carries `exactness` and
`exactness_theorem`. The checker computes both from the accepted proof with
`Accepted.contract` in
[Semantic.lean](../../checker/HairyCairoChecker/SierraCasm/Semantic.lean).
No caller supplies them. Each value has its own proposition, which holds for
every declared function and every admissible argument vector:

| `exactness` | `exactness_theorem` | Claim |
|-------------|---------------------|-------|
| `deterministic` | `Accepted.deterministic_returns` | No execution is ill-typed, and there is one raw return, the same in every context. |
| `exact-up-to-allocation` | `Accepted.returns_up_to_allocation` | No execution is ill-typed, and there is one typed outcome. The raw returns are exactly that outcome with every possible address for its terminal allocation. |

`Exact.not_deterministic` proves that an outcome with an allocation refutes
the deterministic claim. The labels cannot be exchanged. The gate reads the
field through `semantic.exactness`. A missing field, an unknown value, or a
value that does not match the policy and theorem makes the evidence invalid,
with or without a policy. The complete receipt is also compared with the
one expected for the program. The checker refuses an execution batch whose
bindings restate the field. The separate funded receipt has a restricted
entry domain and does not carry it.

The default gate requires `deterministic` on every proved route. Native
`u512_divmod` is only exact up to allocation although its reference is
deterministic, so the default gate lists the program as incomplete typing.

**What `typed-family` guarantees.** For each declared function and each
admissible input: the selected branch, all ordinary values, the enum
selector, the padding and the range-check pointer are unique. Only the
address of the terminal allocation is free. For the
[metered empty-return wrapper](metered-calls.md#exact-metered-return-family)
this can be an empty success span or the one-word panic span.

**What it does not guarantee.** It is not raw determinism. It says nothing
about the contents of the panic array, a panic reason, a fresh or
non-wrapping allocation, or the existence of a machine run. It discharges
only the "incomplete typing" row. The allocation, ownership, range-check and
operation rows of the same program stay open.

**Refused deterministic signatures.** The programs on the outcome floor also
have refused signatures: the deterministic domain decoder has no result
domain for the `(Panic, Array<felt252>)` tuple of their panic helpers. The
coverage report measures the two routes separately, each on its own Sierra:
`signature_refusals` for the reference and `native_signature_refusals` for
the native program. The policy clears these rows too. `Accepted.signatures`
proves why this is sound: under a family receipt every declared function,
including one with no deterministic result domain, has decoded parameters, an
admissible input, and a declared postcondition met by all its returns.

The gate does not infer this from the receipt alone. On a route that is exact
up to allocation, it accepts a refusal only when all of these hold:

- the entry is declared exactly once in that route's program;
- the function has one result, and that result is the only refused type of the
  signature, so no parameter is refused;
- the result is a `Struct` with the declared identity of `Tuple` and exactly
  two members. The first is the memberless `Struct` with the declared identity
  of `core::panics::Panic`. The second is `Array<felt252>`.

The gate compares the same two identities as `layoutOf` in
[AutomaticRegistry.lean](../../checker/HairyCairoChecker/SierraCasm/AutomaticRegistry.lean)
and never reads a debug name. A deterministic route admits no refusal at all.
Any other shape, a malformed refusal or an ambiguous type table keeps the row
open. A report without either route's refusals is invalid evidence.

**Naming assumption of the type-driven layout.** `corePanicResult` in
[AutomaticBook.lean](../../checker/HairyCairoChecker/SierraCasm/AutomaticBook.lean)
recognises a panic result by a debug name starting with
`core::panics::PanicResult::<`, whose Starknet Keccak must equal the declared
identifier. This assumes that no user crate can declare that path. The
checker does not prove it, because Sierra does not record which crate
declared a type. If it failed, a user enum could be labelled as a core panic
result. The structure and value claims would still hold, because no proof
reads the name. `Semantic.check` accepts
programs through this layout when no named policy describes them. The receipt
does not rely on the assumption: it claims an exact return family for the
declared types and never that a type is Cairo's own `PanicResult`. A reader who
draws that conclusion from the declared name relies on the assumption. The named
layouts compare fixed identifiers of the same core paths, so reading one of
their results as a core panic result rests on the same naming rule.

### Derived source programs (specification surface)

`source-check-metered` falls back to a generic policy, `Kind.derived`, for
any unit that is not one of the closed exact-source files and that the
field reader accepts. Its meaning is
[Core.Program](../../spec/HairyCairoSpec/Source/Core/Program.lean): every
declaration of the unit, in source order, is an entry over all field
arguments, and the observation is its one field result. That module and the
[field reader](../../spec/HairyCairoSpec/Source/FieldProgram.lean) it uses
are trusted **specification**, reviewed like the other source models. They
add no axiom, trusted assumption or opt-in policy. Everything else in the
derived path is checked: the cover search, the call plan search and the
declaration-to-function mapping only propose data, and
[Derived](../../checker/HairyCairoChecker/Source/Derived.lean) replays it.
The field policy admits no backend proof scope (`Kind.required` is the
empty list), takes AP alignments from the kernel-checked certificate and
refuses any gas statement (OBL-SRC-META). Receipts carry
`source_model: "derived-core/v1"`. See
[automatic proofs](automatic-proofs.md#metered-derived-programs).

### Integer-core source programs (specification surface)

Units the field reader refuses are tried by a second reader. Its model,
`derived-int/v1`, adds signed and unsigned words, Booleans, tuples and `Option`
to the field fragment. `i128_ops` and `sint_ops` are proved this way; they have no
closed kind, and the checker holds no text, literal or body of theirs. The meaning is
[Core.Int](../../spec/HairyCairoSpec/Source/Core/Int.lean) (types, evaluation
and range consumption),
[IntReader](../../spec/HairyCairoSpec/Source/Core/IntReader.lean) (lexing,
parsing, name resolution, typing, and the reading of `x += e;` as a new `let` of
a felt252 local declared `mut` in the same block) and
[IntProgram](../../spec/HairyCairoSpec/Source/Core/IntProgram.lean) (inputs,
argument layout and the complete observation). Its signed operations are those
of [SignedOps and SignedCast](../../spec/HairyCairoSpec/Source/SignedOps.lean).
These files are trusted **specification**. No axiom, trusted assumption or
opt-in policy is added.

The unsigned operations are part of the specification, but no machine law covers
them. A declaration that needs one is refused. They are tested, not proved,
against compiled Sierra by `tools/check_int_semantics.lean`.

The proofs are checked. Coverage is per operation, not per body:

* [IntPaths](../../checker/HairyCairoChecker/Source/IntPaths.lean) evaluates the
  body of a declaration with parameters on symbolic operands and lists its paths.
  `sym_sound` proves that for every input one listed path has true branch answers,
  the source value and the source range consumption.
  [SignedSplit](../../checker/HairyCairoChecker/Source/SignedSplit.lean) proves
  the range evidence of accepted and rejected conversions at every width;
* [IntFrames](../../checker/HairyCairoChecker/Source/IntFrames.lean) searches for
  the machine frame of each path. The search is not trusted. Every condition of
  the frame must follow from the proved conditions of the path, its results must
  equal the source terms, and `SymbolicTrace.verify` replays it;
* a closed caller has a frame that
  [Composite](../../checker/HairyCairoChecker/Source/Composite.lean) only
  proposes and `SymbolicTrace.verify` replays. Its result must equal the
  integer-core evaluation.

The admitted range sites are computed, not listed. `IntDerived.required` lists
the statements of covered declarations whose libfunc is named by an operation of
the declaration (theorem `justified_exact`). The names are written by hand, and
the theorem does not connect them to range evidence. That evidence is the replay
of every active range cell. The backend report must equal the list. Entry offsets are read from the certificate, and every range cursor is
the fixed cell 4096 on both producer routes. Like the field policy, this one
takes AP alignments from the kernel-checked certificate. The coverage gate
therefore changes the certificate and the cost row together at every aligned
statement and requires the installed checker to refuse each change.

### Cairo source semantics (specification surface)

[Chapter 20](20-cairo-source-semantics.md) defines a fragment of Cairo source.
Its values, operation table, core syntax, evaluator, input domain and outcome
relation are trusted **specification**: an error there changes what a source
claim means. They add no axiom, trusted assumption or opt-in policy.

The same holds for the reader that connects it to source bytes. Its lexer, the
rule that writes a tree as text (`toks`, with the precedence table) and its
elaborator are trusted specification. Its parser is not trusted, with one caveat:
the tree must write back exactly the tokens of the file, but no proof says that only
one tree does. Were there two that elaborate differently, the parser would choose.
A tree cannot use a keyword as a name, which excludes the pairs that were found, and
a tool checks small trees ([20.6](20-cairo-source-semantics.md)). The output of the elaborator is typed
a second time by `Program.check`. A proof shows that no admitted run of a program
that passes is stuck. The check does not find a wrong program of the right type.

`Ty.cells` and `Ending.fold`, the cells that a runner sees, are specification too.
Gas is not derived from the source: a `Tariff` is an input of each metered claim,
and no proof here says that a given tariff is the one of a real artifact.

The evidence for both is a differential run against the pinned 2.22.0 compiler,
which covers only the texts, inputs and budgets tested. No receipt uses this
semantics. The check of [chapter 24](24-source-to-sierra.md) does.

### From source bytes to Sierra (specification surface)

[Chapter 24](24-source-to-sierra.md) relates the bytes of a Cairo file to a Sierra program, and to the CASM compiled from it.
Its claims add no axiom, trusted assumption or opt-in policy. The definitions below are trusted **specification**,
because an error in them changes a claim. For the claims down to CASM, the lists were compared with the definitions that
the conclusions of the five theorems of 24.4 reach in these modules. The rows marked *Sierra only* are not among
those: in the claims down to CASM they are steps of the proof.

| File | Definitions | For |
| --- | --- | --- |
| [Claim.lean](../../checker/HairyCairoChecker/SourceSierra/Claim.lean) | `Call`, `declOf`, `userArgs`, `shown`, `source`, `Link` | Which calls there are, and the Sierra call of each |
| | `panics`, `panicResult`, `valueSize`, `results`, `selector` | Which results are panic results, and how their cells are read |
| | `panicForm`, `implicitsFirst`, `panicsRead`, `readable`, `PanicWords`, `Reads`, `Follows`, `Straight`, `Stops`, `Validated` | *Sierra only.* The relation, the results it can read, the words of a panic, and which runs stop |
| [Recorded.lean](../../checker/HairyCairoChecker/SourceSierra/Recorded.lean) | `recorded`, with `recordSem`, `recordStmt` and `isAppend` | *Sierra only.* The runs of the claim |
| [Length.lean](../../spec/HairyCairoSpec/SourceSierra/Length.lean) | `Runs` | *Sierra only.* The beginning of a run, for `Stops` |
| [ClaimMetered.lean](../../checker/HairyCairoChecker/SourceSierra/ClaimMetered.lean) | `MeteredCall`, `stopAt`, `EndsMetered`, `sourceMetered`, `MeteredLink` | The calls and endings with a gas counter |
| | `FollowsMetered`, `ValidatedMetered` | *Sierra only.* The relation with a gas counter |
| | `meteredLook`, `meteredView` | How a CASM run with gas is read, with and without the words |
| [WholeMetered.lean](../../checker/HairyCairoChecker/SourceSierra/WholeMetered.lean) | `Roomy`, `meteredCalls` | The headroom premise, and the calls of the claim down to CASM |
| [EndToEnd.lean](../../checker/HairyCairoChecker/SourceSierra/EndToEnd.lean) | `acomap`, `calls` | The machine calls of the source calls |

The claims down to CASM also use these definitions of [chapter 21](21-target-progress.md).

| File | Definitions |
| --- | --- |
| [Target/Artifact.lean](../../checker/HairyCairoChecker/Target/Artifact.lean) | `Artifact`, `Input`, `isRc`, `widths`, `abi` |
| [Target/Pass.lean](../../checker/HairyCairoChecker/Target/Pass.lean) | `isGas`, `wrapped`, `unwrap`, `returned`, `gasLeft`, `price`, `exactly`, `blurred`, `exactView`, `blurredView` |
| [Target/Words.lean](../../checker/HairyCairoChecker/Target/Words.lean) | `spoken` |
| [Target/Readout.lean](../../checker/HairyCairoChecker/Target/Readout.lean) | `readout` and what it uses: `Seen`, `group`, `admits`, `candidates`, `address`, `explains`, `decode` |
| [Target/Metered.lean](../../checker/HairyCairoChecker/Target/Metered.lean), [Target/Length.lean](../../checker/HairyCairoChecker/Target/Length.lean) | `headroom` with `goalOf`, and `stepBound` |
| [spec Target/Words.lean](../../spec/HairyCairoSpec/Target/Words.lean) | `Look`, `payload`, `lastWords`, `platformWith` |
| [spec Target/EndToEnd.lean](../../spec/HairyCairoSpec/Target/EndToEnd.lean) | `Blurred`, `blur`, `UpToPanicData`, `SoundOnly`, `honestly`, `anywhere`, `atMost` |
| [spec Target/Platform.lean](../../spec/HairyCairoSpec/Target/Platform.lean), [Semantics.lean](../../spec/HairyCairoSpec/Target/Semantics.lean) | `platform`, `Loading`, `Legal`, and the rules of an accepted run |

All of them rest on the source semantics above, the approved statement of [chapter 19](19-end-to-end.md), and the CASM step.
The claims without the CASM part rest on the accepted Sierra meaning (`strictMeaning`). `appendsPlaced`, `Whole`, `WholeMetered`
and the exploration are **not** trusted: they are checks, and theorems derive the claims from them. The same holds
for `withWords` and `wordsIn`, which only proofs use.

Four things stay with the reader of a claim.

- The table says which Sierra function belongs to which source function. The debug names that suggest it prove nothing.
- The words of a panic are compared in `Whole.exactWords` and `WholeMetered.wordsSoundOnly`. That compiled code writes
  them to memory is proved from the decided check `appendsPlaced`, and no claim assumes it. `Whole.upToPanicData` and
  `WholeMetered.soundOnly` hide the words. For a claim about Sierra alone, the words hold for runs that record their appends.
- Every claim down to CASM holds for every accepted run at every placement (`anywhere`). `EveryRun` and `WholeMetered` do not
  say that a run exists. `Whole` does, at honest placements only (`Abi.honestly`).
- With a gas counter no claim says that a run exists. A run is out of gas only below a bound that charges each gas site
  the greatest withdrawal of the program (24.5). A user panic with the
  word `Out of gas` is not told apart from it. If the source has a loop or recursion, no claim about Sierra
  says that a run ends.

**Entry points of contracts.** `hc-check contract-source` ([section 24.8](24-source-to-sierra.md#248-entry-points-of-contracts))
adds trusted text. No human has reviewed it yet, and no release count uses it. Four reviews by other agents found thirteen sources that the reader accepted with
the class of another contract, and we found two more. They are repaired, and there can be more: a mistake here is a wrong acceptance for someone who chooses the source and the class.
**With `--official` the official compiler is a cross-check**: an entry point is accepted only if the class that this compiler makes from the same files is accepted too. Then a mistake here is harmless
unless that class makes it too. That the second class was made in this way is not checked by `hc-check`, and `cross_check` in the answer says whether there was one.

| File | Definitions |
| --- | --- |
| [Contract/Action.lean](../../spec/HairyCairoSpec/Contract/Action.lean) | `Kind`, `slot`, `Arg`, `given`, `Act`, `Final` and `Act.Shows`: the system calls of an entry point, the addresses of map entries, and how it ends |
| [Contract/Surface.lean](../../spec/HairyCairoSpec/Contract/Surface.lean), [Reader.lean](../../spec/HairyCairoSpec/Contract/Reader.lean) | The tokens of a tree, `letters` and `readContract` |
| [Contract/Elaborate.lean](../../spec/HairyCairoSpec/Contract/Elaborate.lean) | What the Starknet plugin of the compiler generates, written again: wrappers, storage addresses and conversions, entries of maps and their keys, events, dispatcher calls, selectors, and which cells of the execution information are the caller and the contract. A function with `self` stands in the place of its call. `joined` gives what follows a choice one type (`joined_reads`). That it agrees with the plugin is tested, not proved |
| [Contract/Project.lean](../../spec/HairyCairoSpec/Contract/Project.lean) | `step`: the only way from a module to a module inside it. `items` and `placed`: the declarations of a module, and which file can stand for which module. `find` and `resolve`: the declaration that a path names, through the files of a project |
| [Contract/Scope.lean](../../spec/HairyCairoSpec/Contract/Scope.lean), [Corelib.lean](../../spec/HairyCairoSpec/Contract/Corelib.lean) | `meanings`, `Project.scope` and `Names.reads`: the names that a module can use, and the ones that nobody can give another meaning. `Scope.one_meaning` and `Names.reads_sound` prove what a scope and an accepted text have. That `meanings` has every name that matters is tested, not proved |
| [Contract/Unit.lean](../../spec/HairyCairoSpec/Contract/Unit.lean) | What a contract and its components declare: storage, events, constants, functions, the impls that a component gets from the contract, and which functions are entry points. Closed lists of attributes. Tested like `Elaborate`, not proved |
| [Contract/Rewrite.lean](../../spec/HairyCairoSpec/Contract/Rewrite.lean) | `Project.rewritten`, `restored` and `readSource`: conditions on `Drop`, traits of constants, class hashes, and methods of a component with the name of an entry point, written in a way that `Unit` reads. When this keeps the meaning is a list of conditions there. Tested like `Unit`, not proved |
| [Contract/Entry.lean](../../spec/HairyCairoSpec/Contract/Entry.lean), [Claim.lean](../../checker/HairyCairoChecker/Contract/Claim.lean) | `pedersen`, `Runs` and `Follows`, the claim |
| [Contract/Calls.lean](../../checker/HairyCairoChecker/Contract/Calls.lean) | `answerIn`, `exchangesIn` (with `exchangesBy` of [Improve/Calls.lean](../../checker/HairyCairoChecker/Improve/Calls.lean)), `readCall`, `hashIn`, `Small`, `Allows` and `Keeps`: a run and its source as a call, for properties of the source ([24.8.5](24-source-to-sierra.md#2485-from-the-source-to-optimized-casm)). `answerIn` drops ten of the eleven lists of the execution information, so a property cannot see block or transaction data |
| [Cairo/Elaborate.lean](../../spec/HairyCairoSpec/Cairo/Elaborate.lean) | `zero`: what `Zero::zero()`, `is_zero` and `is_non_zero` mean. Only contracts can use them |

The selectors and addresses come from the compiled Keccak function of the checker, as for the class theorem. The premises about Starknet are
those of [chapter 26](26-starknet-host.md), and none is new.

## 2.3 Source review inventory

The [reviewed file list](../../tools/trusted-sources.txt) and
[ADR 0046](../adr/0046-lean-trust-budget.md) define the source metric.
Its first integration reading was 41,862 physical lines in 226 files.
Including 60 implementation proof modules brings that reading to 53,187
lines. Neither count limits proof growth. Both
counts include the Sierra relations. Reproduce the current measurement
with `python3 -I tools/check_trusted_base.py`.

For historical context the following upstream counts were obtained on
17 December 2026 with
`find $R/cairo-lang-<crate>-2.19.6/src -name '*.rs' ! -name '*test*' -print0 | xargs -0 cat | wc -l`.
The inclusion rules and language differ from those of the Lean budget.

| Crate | Lines |
|-------|-------|
| cairo-lang-sierra-to-casm | 10,444 |
| cairo-lang-sierra | 15,291 |
| cairo-lang-casm | 3,425 |
| cairo-lang-sierra-gas | 3,010 |
| cairo-lang-sierra-ap-change | 1,249 |
| cairo-lang-sierra-type-size | 157 |

An independent producer can supply lowering evidence. Upstream remains
the fidelity reference and, when selected by the verifier, the authority
for the local price schedule. The upstream source front end and
contract runtime keep their own trust boundaries.

## 2.4 Assumptions that remain

### Parsing and execution

The parser maps bytes to the objects quantified over by the theorems.
Trust the UTF-8 and JSON handling, the current schema and profile checks,
the [reference and integer readers](../../checker/HairyCairoChecker/SierraCasm/Json.lean),
and the binding of raw input bytes to the
[receipt](../../checker/Main.lean). A matching digest authenticates no
external source by itself.

The toolchain pin identifies the Lean installation. The compiler and
runtime executing the checker, C toolchain and platform still matter.
The axiom audit permits `propext`, `Classical.choice` and `Quot.sound`.
It does not prove that the VM enforces the
[step model](../../spec/HairyCairoSpec/Casm/Step.lean) or that upstream
implements every [Sierra relation](../../spec/HairyCairoSpec/Sierra).
The [comparison tool](../../tools/check_sierra_sim.py) distinguishes
three-way observations from narrower comparisons and explicit simulator
gaps. The latter leave REQ-FID-3 open.

The [type permission rules](../../spec/HairyCairoSpec/Sierra/TypeInfo.lean)
restate upstream's `TypeInfo` for each generic type, in the same way as
the [type sizes](../../spec/HairyCairoSpec/Sierra/TypeSize.lean). The
layout domain of the [packet rules](mathematical-operations.md) uses them
to decide which stores, drops and copies it admits. Review that table
against upstream. The producer's `declared_type_info` grants nothing
there: it must equal the recomputed permissions or the operation is
refused. The packet law itself holds for every permission value.

### Runtime and host contracts

The checker derives counts in `proof_scopes` from the checked sites.
One site can contribute several counts. The
[policy test](../../tools/check_lean_policy.py) exercises rejection by
`hc --require-complete --reject-external` for each named external scope.

| Receipt scope | Additional runtime or semantic obligation |
|---------------|-------------------------------------------|
| `external_system`, `external_debug`, `external_cheatcode` | Handler replies and host effects, logging or test-host transcripts, buffer validity and freshness as applicable |
| `external_air`, `external_random` | Builtin equations for the addressed records, or the EC sampling and allocation contract |
| `external_rc96`, `external_circuit` | RangeCheck96, modular builtin segment equations, limb bounds and the applicable comparison contract |
| `external_arena`, `external_dictionary`, `external_squash` | Arena counters, segment starts (only an empty segment may share its start) and the link from each dictionary to its own arena entry (distinct starts alone are not enough, see [below](#honest-runs-and-accepted-executions)), contiguous consistent accesses, squash address, gas, registration and range-check bounds |
| `external_empty_enum` | Uninhabited input on the dead path |
| `external_boxed_guarantee` | Direct helper entry needs the canonical returned block contract. The checker follows the in-program consumers separately. |

See [ADR 0018](../adr/0018-system-records.md),
[ADR 0032](../adr/0032-dictionary-squash.md),
[ADR 0034](../adr/0034-returned-word-guarantees.md) and
[ADR 0035](../adr/0035-cheatcode.md). The filter rejects any
`external_` key. Even when that set is empty, the common execution
premises still apply. In particular `allocation` leaves freshness to
the allocator, `range_check` identifies the standard range-check
premise, and `deferred` and `comparison_token` describe obligations
that depend on their consumers.

### Direct calls

Neither field about direct calls adds a trusted assumption.

- `returned_calls` speaks only about a call that returns. The release gate
  checks this field and never counts it.
- `counted_calls` lists the calls whose callee is proved to return on
  arguments of the declared types, with no ill-typed execution
  (`CallCounted.Evidence.sound`). It exists only where a typing policy accepts
  the whole program. The release gate counts these calls by default, as the
  owner decided on 2026-12-22, and prints them as their own lines.

The proved return is that of a Sierra execution. No machine run is
constructed. Neither field speaks about the Cairo source, so the program's
missing paired source proof stays an open line. See
[What a direct call means](call-sites.md).

### Opt-in trusted contracts

A trusted external contract never counts by default.
[`tools/trust-policy.json`](../../tools/trust-policy.json)
(`hc-trust-policy/v2`) declares each contract by a dotted id, pins the
hash of every Lean module its premise depends on and enables none. The release
gate (`tools/check_release_coverage.py`) counts the rows a contract
discharges only under an explicit policy: `--assume ID[,ID]` or
`--assume-all` (`make production-preflight HC_ASSUME=ID,ID`). It always
prints the open lines and `range_check` rows with the policy off and with
the requested policy on, and a pass under a policy says `Coverage
preflight passed under trusted contracts: <ids>`. `make audit-axioms`
(`tools/check_trusted_base.py`) checks that the file enables nothing,
that each module hash matches and that every id and contract is named in
`tools/trusted-sources.txt`, this page and
[the assurance page](18-independent-assurance.md).

**What `--assume-all` enables.** Exactly the 18 production ids:

- AIR: `air.add_mod`, `air.bitwise`, `air.ec_op`, `air.mul_mod`,
  `air.pedersen`, `air.poseidon`, `air.range_check`, `air.range_check96`
- Allocator: `alloc.segments`, `alloc.provenance`
- Runner: `runtime.builtin_costs`, `runtime.dict_squash`,
  `runtime.ec_init_alloc`, `runtime.segment_arena`,
  `runtime.segment_arena_gas`
- Starknet OS: `starknet_os.program_tail`, `starknet_os.syscall_gas`,
  `starknet_os.syscall_io`

It never enables the test host (`host.cheatcode`), a caller
requirement (`host.returned_block`, `alloc.entry`, `arena.validated`) or the
weaker typing policy `typed-family`. A caller requirement counts only when
`--assume` names it. The gate lists the statements that rest on one in every run. `runtime.dict_squash` is in the set and closes no line,
because its rows also need a range-check interval that no row states.
Assuming all 18 together is a planning view, not a claim that one run
satisfies them. The pinned runner does not satisfy
`runtime.segment_arena_gas` in a run with adjacent dictionaries (below).
A test compares this list with the policy, so a new production id fails it
until the list is reviewed.

A line closed under `alloc.segments` or `alloc.provenance` is closed for
honest runs of the Cairo VM only: a proof does not enforce either contract
([Honest runs and accepted executions](#honest-runs-and-accepted-executions)).
`alloc.entry` counts only with both, so its lines carry the same limit.
The gate prints this whenever one of them is on.

Every other declared id (the AIR, Starknet OS, runtime and host
contracts) has its row and its premises in the tables under
[AIR, Starknet OS, runtime and host contracts](#air-starknet-os-runtime-and-host-contracts)
below. `make audit-axioms` also checks every id against its Lean label
(`Kind.contractId`, `HostId.label`, `RangeContractId.label`,
`AllocatorId.label`, `EntryContractId.label`, `ArenaContractId.label`,
`GasContractId.label`) and the cited theorem.

| Id | Scopes | Contract | Premises, all assumed together |
|----|--------|----------|--------------------------------|
| `starknet_os.syscall_gas` | `gas_metadata` | `Gas.SyscallGasHost` ([`Gas/Host.lean`](../../spec/HairyCairoSpec/Gas/Host.lean)), a hypothesis of `Gas.Compose.Composed.discharges`; the receipt names it `STARKNET-SYSCALL-GAS-HOST` | (1) At every syscall invocation reached from the entry, the record read at the System pointer it passes has response gas at most its request gas, the OS's own cost paid from the gas handed over. (2) Used only by receipts with status `conditional-on-contracts`. (3) The receipt's priced entry bound holds |
| `runtime.segment_arena_gas` | `gas_metadata` | `Gas.ArenaHost` ([`Gas/Arena.lean`](../../spec/HairyCairoSpec/Gas/Arena.lean)), a hypothesis of `Gas.Compose.Composed.discharges`; the receipt names it `SEGMENT-ARENA-VALIDATED` | (1) The segment arena's table is validated: each row's start is at most its end and the next row starts one cell after it. (2) Every `felt252_dict_new` and `felt252_dict_squash` reached from the entry uses a row of that table. A program that only accesses a dictionary parameter needs premise (1) as well. (3) Used only by receipts with status `conditional-on-contracts`. (4) The receipt's priced entry bound holds, including the credit of dictionaries passed in |
| `alloc.segments` | `allocation` | `Trust.AllocatorContract` ([`Trust/Allocator.lean`](../../spec/HairyCairoSpec/Trust/Allocator.lean)), consumed by `V1.Memory.writes_sound`; see the allocator contract below | The relocation, registers, bounded, allocations and heap clauses of the table below, assumed together for one trace |
| `alloc.provenance` | `array ownership` | `Trust.SegmentProvenance` ([`Trust/Provenance.lean`](../../spec/HairyCairoSpec/Trust/Provenance.lean)), consumed with `Trust.AllocatorContract` by `V1.Memory.memory_sound`; see segment provenance below | Counts only together with `alloc.segments`. A `[[p] + k]` operand whose pointer was derived by executed copies and immediate offsets from the base an `AllocSegment` hint returned reads a cell of that segment |
| `alloc.entry` | `array ownership` | `Trust.EntryContract` ([`Trust/Entry.lean`](../../spec/HairyCairoSpec/Trust/Entry.lean)), consumed with the two contracts above by `V1.Memory.calls_sound`; a caller requirement, not in `--assume-all`; see [arrays that cross calls](#arrays-that-cross-calls-allocentry-opt-in) | Counts only together with `alloc.segments` and `alloc.provenance`. The caller gives each owned array argument a segment of its own, made before the run, and every clause listed in the receipt's `calls.assumes` |
| `arena.validated` | `external_arena`, `external_dictionary`, `external_squash` | `Trust.ArenaCondition` ([`Trust/Arena.lean`](../../spec/HairyCairoSpec/Trust/Arena.lean)), consumed by `V1.Dictionaries.run_sound`; a caller requirement, not in `--assume-all`; see [whole runs with dictionaries](#whole-runs-with-dictionaries-arenavalidated-opt-in) | The caller opened the arena, and the wrapper's arena check accepted the returned pointer in the same memory, with every clause listed in the receipt's `arena.assumes`. The receipt field's `name` is `SEGMENT-ARENA-VALIDATED`, like the assumption of `runtime.segment_arena_gas`. The two premises differ, and neither id enables the other |
| `air.range_check` | `range_check` | `V1.RcAir` ([`RcSound.lean`](../../checker/HairyCairoChecker/SierraCasm/RcSound.lean)), consumed by `V1.check_rc` | (1) `RcAir`, on the received pointer `P` and the returned pointer `Q` of the entry function's `RangeCheck` cells (`rcAbi`): `P < 2^64`, `P <= Q`, `Q < 2^64`, and every cell of `[P, Q)` is below `2^128`. (2) The run has fewer than `2^64` steps (`hN`). (3) The code is loaded with `base + \|bytecode\| + 2^32 < 2^64` (`hbase`) |

**Scope of `air.range_check`.** The AIR constrains the range-check
builtin segment of the whole execution, from its base to the public
`stop_ptr`. That justifies `RcAir` in setting 1 below. Setting 2 needs more:

1. **Program entry.** The runner or bootloader calls the function as the
   **top-level entry function**, passes the segment base as the received
   pointer and ties the pointer it returns in its `RangeCheck` slot to the
   public `stop_ptr`. Then `[P, Q)` is the whole used segment.
2. **Contract entry point.** The Starknet OS calls the function with a
   pointer in the middle of the segment. The AIR alone does not give
   `P <= Q`, so this needs the OS conditions in
   [the next section](#contract-entry-points-receive-a-mid-segment-pointer),
   which are **pending human review**.

Instantiating `RcAir` for a function that the program itself calls, or for
a run in which the returned pointer has neither binding, is not covered by
the AIR or by this policy. `P <= Q` is an assumption about the run, not a
fact proved from the code: `check_rc` uses it to place every site's cells
inside `[P, Q)`. Premise (2) rests on the proof system's maximum trace
length, which is far below `2^64` steps. Premise (3) is a placement fact
that the loader must supply. The kernel's verdict and its open list are
the receipt field `range_segment` (`discharged`, `open_obligations`,
`theorem`, `receipt_theorem`, `assumption`, which names
`HairyCairoChecker.V1.RcAir`, and `runtime_return`, described next). With the policy off, every `range_check`
row stays open even when `discharged` is true.

[Chapter 21](21-target-progress.md) states accepted runs of whole
programs with the same rule, in the field `Accepts.checked` of
[`Target/Semantics.lean`](../../spec/HairyCairoSpec/Target/Semantics.lean),
and only for the top-level call. It adds no contract. Any claim built on
that definition relies on `air.range_check` and must name it. This
includes `Covered.reflect`, `Metered.reflect` and `Covered.whole`.

The same claims have these premises, which are fields of `Accepts` and
not axioms:

- **Trace length** (`Accepts.short`). A run of `n` steps satisfies
  `fp + n * 2^16 < 2^64`. This is stronger than premise (2) of
  `air.range_check`, which asks for fewer than `2^64` steps. Any trace of
  up to `2^47` steps satisfies it.
- **Placement** (`Accepts.ok`). The code ends at least `2^32` below
  `2^64`, `2 <= fp < 2^63`, and the caller's address is neither in the
  code nor the word after it. The loader or the public memory fixes these.
- **Public memory** (`loaded`, `params`, `ret`, `saved`). The code, the
  arguments and the saved frame are the claimed ones.
- **Metered programs only.** The gas counter plus the published headroom
  is below `2^64`.

`Target.accepts_iff` proves that these fields are a `Platform` of the
end-to-end statement, and `Target.direct_iff` compares them with the
platform `direct` ([chapter 21](21-target-progress.md), section 21.11).
Neither adds an assumption. The end-to-end claims for whole programs
(section 21.12) are conditional on the same fields, because they are the
rules of that platform. Two weaker claims have their own names.
`UpToPanicData` does not compare the words of a panic, and `SoundOnly`
does not say that an accepted run exists. `Passes.exactWords` compares
the words, for the programs of section 21.13, with no further premise
on the run.

These claims are also indexed by the gas cost table. The table fixes the
gas amounts of the source program, so the reader of a claim must supply
it, as for `hc-check --costs`. The amounts themselves are computed by the
checked solver (`Priced`). An artifact cannot propose them.

Claims about linked contracts take a host as an argument. [Chapter 26](26-starknet-host.md) defines
one that follows the test host of the 2.22.0 runner. It adds no axiom or contract, but it is a
definition that a reader must accept: a claim about it says nothing about a sequencer that behaves
differently (section 26.6).

`Starknet.Certified.sound` relates accepted runs of a contract class to its Sierra program. Its
platform states field addresses, `air.range_check` and `starknet_os.program_tail` as rules. If the class
uses them, it also states the segment contracts `air.pedersen`, `air.poseidon`, `air.bitwise`, `air.ec_op`
and `air.range_check96` for each entry point, and the price table. The table rule names the exact prices of
the 2.22.0 runner. This is more than `runtime.builtin_costs`, which only bounds them. The theorem takes the
host contract `starknet cap` as a premise (section 26.8). The receipt of `hc-check finished-calls` names these
premises for each entry point, and `hc certify` repeats them in its report. The opt-in policies keep their
defaults, and no release gate reads this theorem.

The end-to-end platform `direct` states clause (1) again as
[`EndToEnd.RangeRule`](../../spec/HairyCairoSpec/EndToEnd/Direct.lean), on the pointer cells named by
the entry convention. It is a clause of the platform's rules, so a claim on `direct` is conditional
on this contract, with all of its clauses. No release gate reads such a claim. The theorem for compiled
addition ([`Addition.endToEnd`](../../checker/HairyCairoChecker/EndToEnd/Addition.lean)) is one.

Such a claim also needs a premise about the machine ([chapter 19](19-end-to-end.md), section 19.7):

- `Correct` and `EndToEnd` assume that `Casm.Step` has every run that the AIR accepts. `Step` has no
  successor for a wrapped address or a malformed instruction, and the AIR may have one.
- `FieldCorrect` assumes that the AIR allows no transition beyond
  [`Air.Step`](../../spec/HairyCairoSpec/Air/Step.lean). This model is written from cited sources. It is not
  derived from constraints and needs independent review. For code that passes `Air.Layout.check`,
  `Layout.covers` proves that every run of the model is a run of `Casm.Step`. For code with calls or loops
  it assumes a trace of at most `2^64` steps. For a pointer from memory at a negative offset it has the
  premise `Deep`. For code with Blake2s or packed instructions it needs the arithmetic condition `Fits` on
  the entry `fp` and the trace length, because `Air.Step` allows any next state there once `ap` or `fp`
  reaches `2^29`.

`Air.Step` is not a second opinion on the opcode extensions. `Step.ext` takes `Casm.decode`,
`Casm.extUpdates`, `Packed.Holds` and `Blake.compress` from the machine model, so an error in one of them is
on both sides and no theorem of `Air/Bridge` can find it. Only `Step.cpu`, the original instruction set, is
written separately. The optional `make test-vm-agreement` ([chapter 23](23-machine-models.md)) compares
all of them with definitions from other projects. It also proves that every step of cairo-vm-lean is a step of
`Casm.Step`, except that `fp` can differ after a `ret`. The converse needs more conditions (23.5), so `Casm.Step` allows more. No gate depends on it.

The same optional build proves that an accepted row of the S-two components for packed arithmetic and Blake2s is
a step of `Air.Step` ([23.6](23-machine-models.md#236-airstepext-and-the-s-two-rows)). For these instructions the
following stays assumed:

- each lookup of the row finds its tuple in the table,
- for Blake2s, the ten rounds are linked and correct, and the output words are their XOR with the state,
- the Lean form of the constraints equals the Rust source, and a deployed verifier uses that version,
- a trace that mixes these rows with the original instructions is a run of `Air.Step`.

`Addition.fieldCorrect` has the second form. No receipt field, trust policy or release gate reads either
premise, so neither can reduce a count.

A claim about linked contracts ([`EndToEnd.Linked`](../../spec/HairyCairoSpec/EndToEnd/Link.lean)) is
about the `Host` it names: who runs a called contract, what the caller is told, and which writes
survive. That a real system behaves like this host is an assumption. No contract in this chapter covers
it, no such host is defined outside test data, and no receipt makes a linked claim.

### Called contracts return extra gas (`hc optimize --contract`)

[The improvement checker](25-improvement.md) compares gas across a request that hands over all the
gas that is left. Its theorems take the premise `HairyCairoSpec.Improve.Lossless`: a contract that
is called with more gas answers the same and returns the extra gas, unless it had run out. A callee
that reads its own gas can violate it. The premise is an argument of the theorems, so nothing
assumes it silently. It applies only to `hc optimize --contract`, which a user has to ask for, and
no release obligation counts the verdict. `--allow-dearer` drops the comparison and the premise.

A bundle of `hc optimize` has [one certificate](27-optimizer.md) for all its steps.
`Optimization.lean` is trusted to read it: which file each step starts from, the digests and the checker
of each rule. `check_improves` proves only that a comparison with prices is an accepted run of the
improvement checker on the first and the last program. The other steps mean what their checkers
mean, and `hc-check` has no theorem about the chain as a whole.

The verdict also trusts `Improve/Values.lean`, `Improve/Operations.lean` and `Improve/Read.lean`
for the meaning of Sierra, and the local costs of `hc-oracle gas-costs`. It says nothing about
CASM, which has
[a check of its own](#the-casm-against-the-original-sierra-hc-check-optimized-casm-and-hc-certify---original).
An operation without a meaning is assumed to leave the gas counter alone, so `Read.lean` has to model or refuse each libfunc that takes the counter. A test compares it with the signatures of
the pinned compiler. The gas that `felt252_dict_squash` returns is assumed to depend on its
operands alone. That code outside the compared entry points did not change is a test in
`Improve/Cover.lean`, without a theorem.

`Read.functions` lists libfuncs whose results depend on their operands alone: the Pedersen and
Poseidon builtins, constants, and the storage address functions. The checker does not know what they
compute, only that equal operands give equal results. This lets a program use a hash that it
already has. `Math/Address.determined` proves it for `storage_base_address_from_felt252`; for the
others it is an assumption about the builtins and about libfuncs that do not hint.
`Read.meaning` also takes the conversions of an address or a class hash to a felt, and of a storage
base address to an address, as copies of the value. The 2.22.0 compiler lowers each of them to no
instruction (`build_identity`).

### The CASM against the original Sierra (`hc-check optimized-casm` and `hc certify --original`)

[This receipt](25-improvement.md#the-receipt) stands for the claim `optimized-to-original`. `Optimized.Valid.sound` proves it
from the theorem `joined_typed`. The claim is about two programs, and the trust in their meaning is not the same:

- **The new program.** `Join.ok` compares each interpreted operation at each of its statements with raw Sierra, the
  meaning that the CASM theorems use.
- **The original.** No check compares its statements with raw Sierra. The verdict trusts `Improve/Values.lean`,
  `Improve/Operations.lean` and `Improve/Read.lean` for what the original does, as the verdict of `hc optimize` does. Both
  programs share one table of meanings. An operation that only the original uses, for example because the optimizer replaced
  it everywhere, has its meaning from these files alone.

The verdict also trusts the statements `Join.Replaces`, `Join.Supplied`, `Join.Hosted` and `Ty.Good`, the table of types from
`hc-oracle signatures` where no rule covers an operation, and the local costs of `hc-oracle gas-costs`. Its premises about a
run are in [the list for users](../assumptions.md#original), `Lossless` among them. No theorem covers the list of open types in the
receipt, the test that both cost tables agree, or what `hc` adds: decoding both classes and pairing their entry points. `hc`
refuses an original before Sierra 1.5, because the network compiles it with other settings. A user has to ask for the claim, and
no release obligation counts it.

### The same behaviour (`hc-check sierra-same` and `hc same`)

[This comparison](29-same-behaviour.md) of two Sierra programs trusts `Improve/Values.lean`,
`Improve/Operations.lean`, `Same/Functions.lean` and `Same/Meaning.lean` for the meaning of Sierra, and takes the premise
`World.Shaped` about replies to system calls. It needs no prices and not the premise `Lossless`. It
says nothing about gas or CASM. A user has to ask for it, and no receipt or release obligation counts it.
For contract classes, `hc same` also trusts the official library that decodes a class, and its own pairing of
entry points by kind and selector. Its answer `different` is a measurement and rests on no theorem.

### System calls that a function never makes (`hc-check sierra-effects` and `hc facts`)

[This check](29-same-behaviour.md#299-system-calls-that-a-function-never-makes) trusts the same files for the meaning of
Sierra. It has two premises. `Effects.Named`: a system call announces itself to the host with its own selector. And no system call
that the function can make shares its selector with the absent one, which holds for all kinds that `hc facts` prints. A
user has to ask for it, and no receipt or release obligation counts it. In `hc facts` only the lines `never … (proved)`
rest on it. That the entry point of the class is the function that was asked about rests on the decoder and the pairing in `hc`.

### Contract entry points receive a mid-segment pointer

> **The conditions O1 to O6 are assumptions, pending human review.** The step from
> them to `RcAir` and to the rules of the other builtins is a Lean theorem. The
> conditions themselves are **not proved for the deployed OS**. The
> [technical audit of #163](os-assumptions.md) links [local instruction proofs](os-assumptions.md#compiled-proofs-and-remaining-inputs)
> to both segment theorems. We matched the [outer loader and public inputs](os-binding.md) for
> one December registration. [Replayed mainnet blocks](os-replay.md) use an earlier OS.

Many contract calls share one range-check segment. Call number `i`
receives `P_i`, which is where an earlier call stopped, and returns `Q_i`.
Neither endpoint need be the segment base or `stop_ptr`. `RcAir` still needs
`P_i < 2^64`, `P_i <= Q_i`, `Q_i < 2^64` and `[P_i, Q_i)` below `2^128`.

Let `B` be the segment base, `T` where the contracts' part starts and `E`
the pointer the OS returns. We assume the AIR ensures that every present value in
`[B, stop_ptr)` is below `2^128`, and `stop_ptr` is an address below
`2^64`. These are the fields `whole_values` and `whole_address` of
[`Trust.OsChain`](../../spec/HairyCairoSpec/Trust/OsChain.lean). What is needed
from the OS are its other fields:

| | Condition | Fields of `OsChain` | Where the source read here does it |
|---|---|---|---|
| O1 | The received pointer is `B`, the returned `E` is `stop_ptr`, and `B <= E`. Bind these to the public interval for the outer program or the assigned task interval for a bootloader | `O1_received`, `O1_returned`, `O1_order` | `%builtins` line and closing comment of `os.cairo`. See "What is left to review" for the bootloader |
| O2 | `P_i` is the OS's current contract range-check pointer, passed in the cell that `rcAbi` names, and `Q_i` is read from the return slot that `rcAbi` names, on success and on failure alike. The class's builtin list and entry offset must therefore match the compiled function | `O2_cells` | `select_input_builtins` and `returned_builtin_ptrs_subset` in `execute_entry_point.cairo` |
| O3 | After every call, including calls to Cairo 0 classes, the OS asserts that `Q_i - P_i`, as a field element, equals a cell `c_i` of its own | `O3_checked` | `update_builtin_ptrs` in `builtins.cairo`, which calls `validate_builtins` |
| O4 | Between calls the OS only copies the contract pointer: the next call receives the last returned value, the first receives `T` and the last returned value is `E` | `O4_first`, `O4_next`, `O4_last` | the uses of `selectable.range_check` in `core/os` |
| O5 | The addresses of `c_i` lie in `[B, T)`. The net advance is `T = B + k` for `k < 2^64` | `O5_cells`, `O5_forward` | `txs_range_check_ptr` is separate from `range_check_ptr` in `os.cairo` and is relocated to start at `T` |
| O6 | The OS proves `T <= E` without using the cells it is trying to justify: it asserts `E != B` and that the first cell `[B]` equals `E - T` | `O6_moved`, `O6_first` | the last two assertions of `main` in `os.cairo` |

One more field, `calls`, requires `n ≤ 2^64`. Relating this to an accepted trace needs
a bound on the trace and a count of [actual invocations](os-assumptions.md#which-calls-count).
For an absent port O2 is vacuous. O3 to O5 still apply.

The proof, for every `i` below the number of calls `n`:

1. `split_le`: by O1 and `E != B` (O6), `B < E = stop_ptr`, so `[B]` is inside the
   checked segment and `E - T` is in `[0, 2^128)`. By `O5_forward`, `T` is `B` plus
   fewer than `2^64` range checks. So `B <= T <= E` as numbers.
2. `own_cells`: `[B, T)` is inside `[B, stop_ptr)`, so every `c_i` is below
   `2^128` (O5).
3. `no_wrap`: by O3 and O4, `T, Q_1, Q_2, ..., E` is a chain in which each step
   adds, in the field, some `c_i` in `[0, 2^128)`. At most `2^64` steps add up to at
   most `2^192`, which is below the field prime. No step wraps, so the
   chain is nondecreasing as integers.
4. `call_segment`: hence `T <= P_i <= Q_i <= E = stop_ptr < 2^64`. These are the pointer
   parts of `RcAir`, and `[P_i, Q_i)` is inside `[B, stop_ptr)`, which is
   the value part.

A nested call is a later call of the same chain, because in the source read here the OS
executes the system calls of a contract after the contract has returned. A class
without the builtin has no cell for it (`OsCall.range` is `none`). The OS checks the
advance also there, and the prover may choose it.

#### The other builtins

`Trust.OsSegmentChain` is the same for one of the segments of `air.pedersen`,
`air.poseidon`, `air.bitwise`, `air.ec_op` and `air.range_check96`. The conditions are not
those of the range checks:

| | Range checks | Other builtins |
|---|---|---|
| Whole segment | present values up to but excluding `stop_ptr`, with `stop_ptr < 2^64` | every whole prefix ending at or before `stop_ptr` (`whole`), and a base below `2^64` (`base_address`) |
| O1 | received pointer, returned pointer and their order | received and returned pointer. The order is proved. |
| O2 | the cells of `rcAbi` | the cells of the argument and result with the type of the builtin |
| O3 | the advance equals `c_i` | the advance equals `c_i` times the size of an instance (`O3_counted`) |
| O4 | the OS copies the pointer | the OS also uses whole instances itself, before, between and after the calls: hashes of transactions, addresses and state, and bit operations (`O4_first`, `O4_next`, `O4_last`). There are fewer than `2^64` in each place (`O4_short`). |
| O5 | the `c_i` lie in `[B, T)` | the `c_i` lie in the same part `[B, T)` **of the range-check segment** |
| O6 | the first cell checks `T <= E` | nothing. No cell of this segment justifies another one. |

The sizes of an instance are 3 cells for Pedersen, 6 for Poseidon, 5 for bitwise, 7 for EC-op and 1 for
RangeCheck96 (`Kind.width`). The theorem takes `OsChain` as a premise, because only the chain of range checks
shows that each `c_i` is below `2^128`. The proof (`OsSegmentChain.no_wrap`, `before_eq`, `order`, `call_segment`):
every pointer is a whole number of instances after the base, in the field. All instances together take fewer than
`7 * 2^193` cells, so nothing goes round the prime. So `B <= P_i <= Q_i <= stop_ptr` as numbers, and the
instances of the call are instances of the whole segment.

**AddMod and MulMod remain excluded.** The generic proof can transfer a supplied `whole` fact for
seven-cell headers. Alignment alone cannot establish `BatchContract` on rows that the header references
beyond the returned pointer. Four of eight standalone AddMod runs have no instance.
`segmentAt_circuit` excludes tracked uses. The class checker refuses `circuitEval` and `circuitFailure`.
A signature can still contain an unused modular pointer. For such a slot `Takes` still demands the
stronger chain premise and `inChain` refuses the witness.
See [the batch evidence and the limits of the claim](os-assumptions.md#why-addmod-and-mulmod-stay-excluded).

ECDSA, Keccak and the segment arena have no contract here and are not covered.

#### The link to contract classes

[`Starknet/OsCalls.lean`](../../checker/HairyCairoChecker/Starknet/OsCalls.lean) has `rcAir_of_chain`,
`builtinAir_of_chain`, `rules_of_chain` and `Certified.sound_in_chain`. They give `RcAir`, the rule `BuiltinAir`, all rules of
the platform, and the class theorem for each call of a chain ([chapter 26](26-starknet-host.md), section 26.8). The opt-in
contract `air.range_check` and its defaults do not change.

#### Controls

[`Starknet/OsControls.lean`](../../checker/HairyCairoChecker/Starknet/OsControls.lean) proves, on small memories made by hand:

- `range_needed`: for **each** field of `OsChain` there is a memory in which only this field fails, and `RcAir` is false for some
  call. For `calls` it is a chain of more than `2^124` calls that goes round the field.
- `segment_needed`: the same for each field of `OsSegmentChain` and each of the five builtins, while all of `OsChain` holds.
- `segment_misaligned`: a pointer that moves forward by one cell, which is no whole instance, breaks the next call.
- `segment_needs_range`: without O6 of the range checks, a hash of a contract can be wrong although every condition on the
  segment of the hash holds.
- `block_chain`, `block_segments`, `block_rules`: one memory with two calls of an entry point with six builtins meets all
  conditions together, so the structures are not empty. It is no recorded run of the OS, and the calls are only registers at
  both ends. No code runs.

These examples do not show that the other premises of `Certified.sound_in_chain` (a certified class, a placement, a halted
run, prices, replies) can hold together with the conditions. That is **tested, not proved**.
[`chain.rs`](../../bench/host/runner/src/chain.rs) runs six calls of the contract `balances.cairo` in one run of the VM.
Its calling program hands the pointers on and checks the advances and the first cell as O1 to O6 ask, but it
is not the Starknet OS, and it uses no instance of the other builtins itself. `chain` and `inChain`
([`Starknet/OsWitness.lean`](../../checker/HairyCairoChecker/Starknet/OsWitness.lean)) then compute a proof of **every** premise
for each of the six calls in that one memory. `make test-contract-class` runs this
([chapter 26](26-starknet-host.md#test)).

#### What is left to review

- **Every condition in the tables, for all accepted paths.** The original sources were the fork
  `86afb1a5` with cairo-lang 0.14.1a0 and public sequencer `4e8183bc`. Their OS hash fixtures
  differ from the historical Core getter. The [rebuild and comparison](os-assumptions.md#what-the-deployment-evidence-establishes)
  at `1e9fb7a3` identify matching program words. Prove that all accepted paths supply the
  [dispatch](../../spec/HairyCairoSpec/Trust/OsInvocation.lean) and [exit](../../spec/HairyCairoSpec/Trust/OsExit.lean)
  frames. Obtain exact-program block traces, including failures and Cairo 0.
- **O5 and O4.** [OsComposition](../../spec/HairyCairoSpec/Trust/OsComposition.lean) derives all count
  locations from the scheduled updates and a bound on the final cursor. Prove that execution
  supplies that schedule and the handoffs and budgets for each builtin, including the first
  and last gaps. `O5_forward` says nothing about intermediate writes or access control.
- **O1 for a task.** [OsTasks.lean](../../spec/HairyCairoSpec/Trust/OsTasks.lean) now derives the
  range segment and other whole-prefix facts for a task from outer facts and the simple loader's
  equations. [OsTaskRange](../../spec/HairyCairoSpec/Trust/OsTaskRange.lean) derives the count
  locations and bit check from executed frames. Verify their correspondence at each layer and
  the 64-bit outer stop for the other segments. The loader checks the total task advance in bits.
  The OS uses its first cell. [Bootloader composition](os-assumptions.md#bootloader-composition)
  separates these arguments.
- Identify the proof constraints, public bounds, actual hash and curve functions, and verifier
  configuration. The independent OS, proof-system and Lean reviews in
  [issue 111](https://github.com/teddyjfpender/hairy-cairo/issues/111) remain open.

The other premises are not affected. The run bound `N < 2^64` applies to
one call, which is part of a proved trace. `hbase` is about where the OS
loads the class bytecode. Calls executed outside a proof (a simulator or a
test runner) have no AIR behind them and no justification here.

### Helper calls and the runner's return word

Some libfuncs call a bare `ret` outside the Sierra code to read `pc` or
`fp`. The range-check pointer must be followed through that call.

| Libfunc | Word called | Where the check gets the `ret` |
|---|---|---|
| `redeposit_gas`, `withdraw_gas` and `get_builtin_costs` with runtime prices, `local_into_box` | right after the bytecode | the runner writes it: `V1.RcTail` |
| `const_as_box` | the first word of a constant segment | the bytecode |

The exit walk (`callW` in `Refine/RcExits.lean`) follows a relative call
by an immediate to a word at or past the end of the Sierra code that
`rcRetAt` finds to be `ret`. It resumes after the call with `ap` two
higher. It refuses a helper with any other word, a call into the Sierra
code, a call further than the word after the bytecode, and an exit into
the helpers' area. `tools/check_rc_plan.lean` holds a control for each.

The word after the bytecode is not in the artifact. The segment check
relies on it only when the receipt has a `runtime_return` row
(`Report.rcTail`, `V1.rcTail_iff`), and `V1.check_rc` then takes
`V1.RcTail` as a premise next to `V1.RcAir`. The receipt says so in
`range_segment.runtime_return` (`required`, `assumption`, `policy`), and
`inspect_range_segment` refuses a receipt whose `required` disagrees with
the `runtime_return` rows. The gate drops the `range_check` rows of such
an artifact only when both `air.range_check` and
`starknet_os.program_tail` are assumed.

One id covers both uses of that word. `starknet_os.program_tail` closes the
`runtime_return` rows from `Trust.ProgramTail`
(`program_tail_discharged`). It closes no `range_check` row by itself.
`Host.rcTail_iff_programTail` proves that `V1.RcTail` and
`Trust.ProgramTail` are the same statement for an artifact that calls the
word, so the second use adds no assumption. The policy file lists it under
`companions`, apart from `scopes`, so a contract row that names the id for
`range_check` is still refused.

**Jump tables stay refused.** `enum_match` and `enum_boxed_match` with
more than two variants jump by a selector read from memory. Its validity
is a typing fact. The simulation proves typing forward, from the range
checks of earlier sites, and those range checks come from the pointer the
whole run returns. A run with a bad selector could leave the table for
any statement and return a smaller pointer, which would leave earlier
windows outside the checked segment. The code alone does not exclude
this, so these programs keep their `range_check` rows. On 2.22.0 this
concerns `boxed_enum_gas`.

### Allocator contract (`alloc.segments`, opt-in)

Freshness of heap writes is a property of an honest runner, not of the
compiled code or of a proof: an allocation hint may return any pointer, and
a prover chooses its value. [Honest runs and accepted
executions](#honest-runs-and-accepted-executions) lists what is true without
this contract, and [Real runs](#real-runs-of-the-corpus) lists the runs on
which it was checked. The ownership
proofs therefore name one trusted premise,
[`Trust.AllocatorContract`](../../spec/HairyCairoSpec/Trust/Allocator.lean).
It is a Lean `Prop`, never postulated: every theorem that uses it takes
it as a hypothesis. It restates the Cairo VM segment model after
relocation for one trace:

| Clause | Statement |
|--------|-----------|
| relocation | Program, execution, builtin and prior segments are consecutive from the address where the image is loaded. `prior` lists the other segments made before the first step: the system segment, the segment arena, the builtin-cost table and the memory of the arguments. The image fits the program segment, the initial `fp` is in the execution segment, and the end of the runner segments (the floor) is below `2^64` |
| registers | Every cell a step addresses from `pc`, `ap` or `fp` is in the program or execution segment |
| bounded | Every cell a step reads, and the cell after it, is below `2^64` |
| allocations | Every step at an `AllocSegment` or immediate-size `AllocConstantSize` hint allocates a segment whose base is the value of the hint's destination (of exactly that size for `AllocConstantSize`). Every allocation is such a step, or a step at a *maker*: a dictionary, system-call or cheatcode hint of the artifact |
| heap | Allocated segments lie at or above the floor and below `2^64`, are pairwise disjoint, and no step before the allocation reads any of their cells. Every cell at or above the floor that a step reads is in an allocated segment |

The layout of the run is derived, not trusted: `Relocation.layout`
builds it from the relocation, the image and the entry `fp`, its floor
is the end of the runner segments, and `AllocatorContract.seg` proves
`SegHyp` for it. A relocation whose floor lies above a pointer the run
receives from an allocation hint, overlapping allocations, an
allocation over a cell an earlier step read and an allocation below the
floor are each rejected (`not_of_low_alloc`, `not_of_overlap`,
`not_of_early`, `not_of_below_floor`, and the concrete controls in
[`SierraCasm/Allocator.lean`](../../checker/HairyCairoChecker/SierraCasm/Allocator.lean)).

The allocation sites come from the artifact's hint table
(`Alloc.allocSites`). An allocation hint is accepted only when its exact
text re-renders from the parsed destination and size. Any hint that is
neither an allocation, a maker, nor on the explicit list of hints that
create no memory makes the derivation fail, because the heap clause would
not be known to hold. `AddRelocationRule` and `WriteRunParam` are refused
for this reason.

**Makers.** `AllocFelt252Dict`, `SystemCall` and `Cheatcode` may create
memory at a place the artifact does not name (a dictionary's base goes into
the segment arena, a system call's reply is behind a pointer in its
response). The artifact's maker words (`Alloc.makerSites`) are an input of
the contract, and the receipt lists them. The contract says of such memory
only what it says of every allocation: it is fresh when made, disjoint from
all other segments, at or above the floor and below `2^64`. It does not say
where the pointer is stored or what the memory holds. This follows the
Cairo 2.22.0 runner. Its `AllocFelt252Dict` may use a temporary segment that
relocation later places directly after an earlier dictionary's segment, and
the ranges stay disjoint. One case does not fit: when a dictionary made
before the entry step is extended this way, a new dictionary lands in memory
below the floor, and that run does not satisfy the contract.
`AddTrace` records a flag, and `EvalCircuit` and the dictionary access hints
create no memory.

For `AllocSegment` the clause is the VM's new-segment discipline. For
`AllocConstantSize`, which hands out chunks of one bump segment, the
freshness and heap clauses also say that no step reads past the end of
an earlier chunk. The VM makes the bump segment at the first such hint of the
whole execution. **Excluded case:** if that hint ran before the entry step,
for example in a caller whose callee is taken as the entry, the bump segment
is a prior segment below the floor. The run's own chunks then lie below the
floor, so that run does not satisfy the contract, and nothing proved under it
applies. The contract does not record which addresses a pointer
derived from an `AllocSegment` base may reach (the provenance of
relocatable values). That is a separate premise with its own id, below,
so that opting into `alloc.segments` never opts into it.

What the contract supports is proved at each write site, not read off
the ledger of first accesses
([`Refine/OwnershipFresh.lean`](../../spec/HairyCairoSpec/Refine/OwnershipFresh.lean),
[`SierraCasm/OwnershipFresh.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipFresh.lean)):

| Write site | Freshness (`HeapFirst` at the store) | Premises |
|------------|--------------------------------------|----------|
| `into_box<n>`, `n > 0` | Proved at every store step (`AllocatorContract.intoBox_fresh`, `Fresh.box_fresh`, `Write.program_write_fresh`) | The contract, and the decidable artifact check `Fresh.boxOk` (the `AllocConstantSize { size: n, dst: [ap + 0] }` hint at the statement's first word, and the registry's code at that word) and `Write.verifyWrite` (below) |
| `into_box<0>` | No store. Its code reads no heap cell (`Fresh.box_empty`) | The contract's floor, and `Fresh.boxOk` |
| `array_new` | No store (`arrayNew_no_claim`); every step at it allocates a fresh, disjoint segment (`Write.program_write_fresh`) | The contract, and `Write.newOk` (the `AllocSegment { dst: [ap + 0] }` site at the statement's first word) |
| `array_append` | Proved only under `AppendProvenance` (`AllocatorContract.append_fresh`) | Both contracts, and the decidable artifact check `Append.ownedOk` (below), which gives `AppendProvenance` at every store step (`Append.program_append_fresh`). For an artifact that fails the check it is **open** |
| `blake2s` | The eight output words are owned cells (`AllocatorContract.blake_owned`, `Write.program_write_fresh`) | The contract, and `Write.blakeOk` (one instruction with the `AllocConstantSize { size: 8, dst: [ap + 0] }` hint). Not stated: that the instruction's own state and message lie outside its output |

`AppendProvenance` states, at an `array_append` entry, that the end
pointer lies in one allocated segment with room for the stores, and that
no step since that allocation touched the segment at or beyond the end
pointer. The first part is the provenance of relocatable values, the
second the array's sole use of its tail. It fails as soon as an earlier step
read the cell the append stores (`AppendProvenance.not_of_read`). It is
never assumed for an artifact: the append check below proves it, or the
artifact's array-ownership row stays open.

`Fresh.box_fresh` quantifies over steps at a statement's first word. The
control-flow check `Flow.verifyFlow`
([`SierraCasm/OwnershipFlow.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipFlow.lean))
proves, without new trust, that every live step is at a listed
instruction start: relative jumps, `jnz` and `call` with immediate targets,
and a frame-chain invariant whose saved return addresses are return sites
of `call` entries. So no heap access is made by executing an immediate slot
(`Flow.program_flow_sound`). Two shapes need more than a `ret` at a return
statement:

- *Inner code.* `felt252_dict_squash` contains functions of its own. An
  untrusted search proposes the offsets that only a `call` inside a
  statement reaches, and `innerOk` checks that no function entry, jump or
  fallthrough enters them and that `ap` never decreases. `Depth` then proves
  that inner code never runs in the entry frame, so its `ret` returns to its
  own `call`. Controls: `demo_inner`, `demo_inner_refused`.
- *Constant segments.* The words after the last statement (a `ret` and its
  data) are runtime code, not statements. The checks run over the code up
  to the last statement (`Own.codeWords`), and a call past it returns at once.

`Write.verifyWrite`
([`SierraCasm/OwnershipWrite.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipWrite.lean))
adds the guard check `guardOk`: every instruction of an `into_box` block
but the first is guarded, may be entered only by falling through from
the previous instruction, and is no jump, `jnz` or `call` target, no
`call` return site and no function entry. `back_step` and `chain` then
show that every step at the `j`-th store is `j` steps after a step at
the block's first word, so `Write.program_write_fresh` states freshness
at every store step, not only at entry. Controls: `demo_guard`,
`demo_guard_jump`.

**One theorem for a run.**
[`SierraCasm/OwnershipMemory.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipMemory.lean)
states the result for one trace of any run of the backend theorem, with the
sites and makers of the artifact. An `OwnedCell`
([`Refine/OwnershipCell.lean`](../../spec/HairyCairoSpec/Refine/OwnershipCell.lean))
has no earlier reader, an address below `2^64`, exactly one owning
allocation, and no second first reader.

| Clause | Statement | `Memory.writes_sound` | `Memory.memory_sound` |
|--------|-----------|-----------------------|-----------------------|
| `Allocated` | Every allocation of the run, makers included, is fresh, below `2^64`, and disjoint from every other | yes | yes |
| `Located` | Every heap cell a step reads as an operand is in exactly one allocation, made no later than the read | yes | yes |
| `Written` | Every `into_box` store and `blake2s` output word is an owned cell, and every step at an `array_new` allocates | yes | yes |
| `Appended` | Every `array_append` store is an owned cell, at the end of an array the run allocated | no | yes |
| Premise | | `alloc.segments` | both contracts |
| Artifact check | | `Write.contractOk` | `Append.appendOk` |

`demo_owned` and `demo_not_owned` are the witness and the negative control.

**What the rows add to the premise.** The clauses are not equally informative.

- `Allocated` restates the contract's `fresh`, `disjoint`, `above` and `below`
  clauses, and `Located` restates `cover`.
- The `array_new` clause of `Written` is the contract's `complete` clause at
  that statement. The artifact check adds only that the statement carries the
  `AllocSegment` hint at its first word. So an `array_new` line, in the
  allocation rows and in the array-ownership rows, closes because its content
  is assumed.
- The `into_box`, `blake2s` and `array_append` clauses are proved for each
  store from the code: which cell is written, that control reaches the store
  only through its block and, for appends, that no earlier step read the cell.
  They still rest on the segment being new, which is the premise.

**Writes with no clause of their own.** `Written` has no per-store clause for
`ec_state_init`, whose `AllocConstantSize` hint opens a chunk for the state, or
for the cells that `felt252_dict` entries, circuit data and system-call buffers
write into segments made at run time. `Allocated` and `Located` cover those
segments as allocations: they are new, disjoint, and hold every heap cell read.
Neither says which statement writes a cell first. The scopes of these
statements (`external_dictionary`, `external_circuit`, `external_system`,
`external_random` and others) stay open under every policy here.

**What `verified` means at the other heap reads.** The ledger check
`Own.verifyProgram` requires every `[[c] + k]` operand to belong to a statement
whose footprint is classified (`Own.classify`). Builtin segments, circuits,
dictionaries and system requests are now classes of their own (`record`,
`dict`, `request`). They were previously reported as unmodeled. The class
is a label, not a claim about the statement's memory: `Located` is what is
proved of those reads. Only the `blake2s` row stays `unmodeled` there.

The id `alloc.segments` follows the opt-in vocabulary of the trusted
contracts policy ([`tools/trust-policy.json`](../../tools/trust-policy.json),
format `hc-trust-policy/v2`, which declares the id and enables nothing). The
policy names the premise of every contract and model as a root, with the two
functions that read the allocator's sites and makers from an artifact. It pins
by hash every module that the meaning of a root depends on.
[`check_trust_policy.lean`](../../tools/check_trust_policy.lean) derives that
list from the definitions and refuses a missing or an unneeded pin. The
ownership receipt
(`hc-check/ownership/v8`) keeps `open: ["write freshness"]` and records
the contract in a separate `contract` field: the id, the premise
`HairyCairoSpec.Trust.AllocatorContract`, its `status`, the theorem
`HairyCairoChecker.V1.Memory.writes_sound`, `verified`
(`Write.contractOk`: the artifact's sites derive and `verifyWrite`
holds), the allocation sites, the makers and the `fresh` statements (every
`into_box`, `array_new` and `blake2s`). It lists `array_append provenance` as
open under this contract alone. A second field, `append`, records
`alloc.provenance` (below), with the theorem
`HairyCairoChecker.V1.Memory.memory_sound`. The `status` of both fields, and of
both memory contracts in the policy, is `assumed for honest Cairo VM runs, not
enforced by a proof`. A third field, `arena`, records `arena.validated`
([below](#what-ties-a-dictionary-to-its-own-values)), whose status is `assumed of
the caller, not enforced by this program`. That field and the policy also carry
`assumes`, a line for each clause of `ArenaCondition`. The gate requires the text that
belongs to each id, and prints it whenever that id is on. A fourth field, `calls`,
records `alloc.entry` ([below](#arrays-that-cross-calls-allocentry-opt-in)), whose status is
`assumed of the caller and of honest Cairo VM runs, not enforced by this
program`. It also carries `assumes`, and `entries` lists the pointer arguments of
each function, which is what a caller of that function promises about.

The release gate (`tools/check_release_coverage.py`) closes an
allocation line under the contract only when it is run with
`--assume alloc.segments` (`make production-preflight
HC_ASSUME=alloc.segments`), the receipt is verified, pinned and its
`fresh` list matches the statements, the contract is verified, and its
sites and makers equal the hints recomputed from the CASM. For the reference
route that is the pinned artifact. For the native route the coverage carries
the CASM bytes, and their digest must be the one in the backend receipt.
A line closes only when every statement in it does. Array-ownership lines
never close under `alloc.segments` alone. The default is off. The gate
always prints the open-line count with the policy off and with the
selected policy on.

**Array reads.** The gate also lists every operation that reads through an
array descriptor in the program's array-ownership line. `Located` puts each
cell such a read touches in one allocation. It does not say that this is the
allocation of the array whose descriptor the operation was given, or that the
descriptor's bounds are those of that array. No contract closes a read, so a
line that lists one stays open under both ids.

The measured effect on the ownership branch is in the table under the append
check below.

### Segment provenance (`alloc.provenance`, opt-in)

[`Trust.SegmentProvenance`](../../spec/HairyCairoSpec/Trust/Provenance.lean)
is a second named premise, also a `Prop` that a theorem takes as a
hypothesis. The Cairo VM runs on relocatable values, so a pointer never
leaves the segment it was created in; flat relocated memory loses that
fact. The premise states only this: when a pointer cell is `Derived` from
the base an `AllocSegment` hint returned, by executed `[a] = [b]`,
`[a] = [[b] + k]` and `[a] = [b] + imm` instructions, a `[[p] + k]` operand
through it reads a cell of that segment. It says nothing about freshness,
about which pointer is an array's end, or about aliasing. It does not cover
`AllocConstantSize`, whose chunks share one VM segment. A read outside the
derived segment refutes it (`SegmentProvenance.not_of_escape`,
`demo_escape`). Like `alloc.segments`, it describes the memory of a run of
the Cairo VM. It is not a property of every flat memory a prover can
commit to ([counterexamples](#honest-runs-and-accepted-executions)).

The id is declared, pinned and not enabled in `tools/trust-policy.json`.
The receipt records it in its own `append` field. It closes nothing by
itself: the gate counts it only with `alloc.segments`, that is with
`--assume alloc.segments,alloc.provenance`.

**The append check.** `Append.ownedOk`
([`SierraCasm/OwnershipAppend.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipAppend.lean))
decides, for one artifact, that every store of every `array_append` is at
the end of an array the run alone may extend. It works on the instruction
table that `Flow.verifyFlow` validated, and it runs on both routes.

- An untrusted search proposes, for each offset, the append *rights* held
  there: the stack and frame cells that hold an array's end, each with its
  distance from the end.
- `rightsOk` checks the proposal. Function entries and `call` return sites
  claim no right. Along every other edge the target claims at most what
  the instruction leaves: an `AllocSegment` hint adds a right, a store at
  a right's end advances it, copies and immediate offsets add cells to it,
  and an access through any pointer that is not a held end drops every
  right
  ([`Refine/OwnershipAbstract.lean`](../../spec/HairyCairoSpec/Refine/OwnershipAbstract.lean)).
- `appendsOk` checks that each append store is at the end of a right
  claimed at its own offset.

A program with a `blake2s` instruction is refused, because the abstract
step does not model that opcode's memory.

`Append.program_append_fresh` then proves, for every run of the backend
theorem under the two contracts, that every step at any of these stores
satisfies `AppendProvenance` and is the first access of its cell, in any
branch, iteration or call depth. Exclusivity is proved from the executed
instructions. Neither the Sierra types nor a producer's linearity flag is a
premise. `demo_second_store` applies the theorem's core to a decided run
with a loop, and the `refuse_*` theorems and the source mutations are the
negative controls.

The check refuses, and the row stays open, when an append extends an array
that a function received or that a callee returned, or when a read through an unplaced
pointer (a range check, for example) comes between the allocation and the
append. A function that receives an owned array cannot be accepted under
these two contracts in any case: it may be the root of a run, and then no
allocation of the run backs its argument. [The next section](#arrays-that-cross-calls-allocentry-opt-in)
covers these programs under a third premise.

Historical: measured on the ownership branch alone (the totals of 23 December 2026 are in
[release status](release-status.md)) with
`hc-check/ownership/v8` receipts. The array-ownership
counts below are lower than the current gate's, which also counts array
reads (coverage regenerated with that checker, gate views from
`check_release_coverage.gaps_both`, without the policy-independent native
replay step). Line counts are totals, with the
reference and native routes in parentheses:

| Release | Policy | Allocation lines | Array-ownership lines | All open lines |
|---------|--------|------------------|-----------------------|----------------|
| 2.22.0 | off (default) | 161 (80, 81) | 157 (78, 79) | 1281 |
| 2.22.0 | `alloc.segments` | 0 | 157 (78, 79) | 1120 |
| 2.22.0 | `alloc.provenance` alone | 161 (80, 81) | 157 (78, 79) | 1281 |
| 2.22.0 | both | 0 | 22 (11, 11) | 985 |
| 2.22.0 | both and `alloc.entry` (below) | 0 | 0 | 963 |

The 11 programs left on each 2.22.0 route (`array_ops`, `byte_array`,
`enum_payloads`, `erc20_event_serde`, `insertion_sort`, `keccak_u256`,
`multicall_calldata`, `panic_message`, `serde_roundtrip`, `sha256_words`,
`sha512_block`) fail the append check. The check of the next section accepts
all 11, on both routes. In addition, `boxed_enum_gas` does not pass
`Write.contractOk`: it jumps through a register (a jump table), which
`flowOk` refuses. It has no write site, so no line depends on it.

**Append ownership of typed graphs.** Separately, under the two premises,
append provenance is proved as an invariant of composed runs of a typed
graph. The right to append is a ghost token: an
allocation and the array's exact end
([`Refine/OwnershipToken.lean`](../../spec/HairyCairoSpec/Refine/OwnershipToken.lean)).

| Step | Effect on tokens | Theorem |
|------|------------------|---------|
| `array_new` | Adds one, at the base of the new segment | `NewSite.owned` |
| `array_append` | Moves the array's token past the stored cells | `AppendSite.owned` |
| moves, boxes, structs, enums, `pop_front` | Carry the tokens of what they hold | `Flow.sound` |
| branch, join, loop back edge, call, return | Carry the tokens of the frame and of all suspended frames | `Good.step` |
| snapshot | Carries none | `Has.unowned` |
| `dup` of an array | Refused, for every element type | `Flow.no_array_dup`, `Flow.dup?_array` |

`Prog.check` decides that a typed control-flow graph uses every variable
exactly once and that all predecessors of a join agree. For a graph that
passes it, `Reach.append_provenance` and `Reach.append_fresh`
([`Refine/OwnershipComposed.lean`](../../spec/HairyCairoSpec/Refine/OwnershipComposed.lean))
prove `AppendProvenance` and the freshness of each store at every
`array_append` the run reaches.
[`SierraCasm/OwnershipComposed.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipComposed.lean)
applies them to a decided 21-step run with a loop and a call, and holds the
negative controls.

This typed route closes no obligation of an artifact. The check that does so for
arrays that cross calls works on the instruction table instead
([below](#arrays-that-cross-calls-allocentry-opt-in)). Still missing in the typed route:

- nothing builds the graph and its shapes from a program's checked Sierra
  declarations;
- `array_new` and `array_append` are proved from their code, but for every
  other statement the premises of `StmtStep` (it reads only runner cells and
  cells already read, and its outputs relate to its inputs as its `Flow`
  says) are hypotheses, not consequences of the libfunc certificates;
- a function that receives an owned array from outside the run has no start
  state, because no allocation of the run backs that array;
- runs with `blake2s` steps are excluded (`Heap.Valid.plain`).

### Arrays that cross calls (`alloc.entry`, opt-in)

The append check above lets no right cross a call. A second check,
`Memory.callsOk`, does: **an array parameter carries an append right that
every call site must supply, and rights come back with the return.** It runs
on both routes and leaves the first check, its field and its policy meaning as they were.

An untrusted search proposes a plan. For each function the plan has a claim: the rights and
pointers it wants from every caller, what it gives back in each way of returning
(a value or a panic, told apart by the cell that is zero in one of them), and whether it, and every
function it calls, can place all its reads. For each offset it has
the alternatives of which one holds. `Calls.planOk`
([`SierraCasm/OwnershipCalls.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipCalls.lean))
decides that the plan is an invariant of the code:

- at a `call`, each right the callee wants is taken from the caller, one for
  one, and the caller keeps only the others;
- at a `ret`, one of the claimed alternatives holds, and the caller's kept rights with
  the returned ones cover the return site;
- a read keeps the append rights when its target is bounded: it is through a
  pointer that reaches no owned array, a known distance before an array's end,
  or in the array at an unknown distance (that gives up this one right and keeps the others). A read
  that cannot be placed drops every right of the function and, through its claim, of
  every suspended caller;
- a function's first frame follows from its signature alone, because it may
  be the root of a run. `shapeOf` reads the signature. An array in a
  snapshot is not owned. An array in an enum or a box parameter gives no right;
- every store of every `array_append` is at the end of an owned right, in
  every alternative.

`Calls.at_all`
([`SierraCasm/OwnershipCallsSound.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipCallsSound.lean))
proves the plan at every state of a composed run by induction over its steps, with the
rights of all suspended callers, so at any call depth and through recursion.
`Memory.calls_sound` is the theorem of the receipt: for every certified entry and every
run of the backend theorem, one trace satisfies `Allocated`, `Located`,
`Written` and `StoresFresh`. The last says that every appended cell is unread
before, below `2^64`, and in an array the run owns: an allocation of the run, or an array
argument at or past the end that the caller passed.

**What the caller of the entry function guarantees.**
[`Trust.EntryContract`](../../spec/HairyCairoSpec/Trust/Entry.lean) is the third named
premise. It is a hypothesis of the theorem, for the arguments in the signature
of the function in which the run starts. It has two parts.

| Clause | About | Content |
|--------|-------|---------|
| `count`, `prior` | caller | Each owned array argument has one segment, made before the first step |
| `apart` | caller | No two array arguments share a cell |
| `ends` | caller | Each end is in its segment, a whole number of elements after the start |
| `held` | caller | The other pointer arguments are in the entry frame |
| `arrays`, `opened` | honest VM | A read through a pointer into an array argument, or into a segment the run allocated, stays in that segment |
| `others` | honest VM and caller | A read through any other pointer (another argument, a stored return address, the builtin-cost cell) stays in memory made before the run, and off the array arguments. So no other argument points into an array that the caller hands over |

A pointer flows by executed copies, immediate offsets and additions (`Flow`).
The clause `opened` implies `SegmentProvenance` (`EntryContract.provenance`). The premise
speaks of reads by the run. It cannot say that the caller wrote nothing past the end
before the call, and the theorem does not claim it.

The id is declared, pinned and not enabled. It counts only with both
other memory ids: `--assume alloc.segments,alloc.provenance,alloc.entry`.
**A line closed under it is closed for honest runs only**, as for the
other two, and only if the caller keeps its part. The accepted execution
`shared_run` [below](#honest-runs-and-accepted-executions) breaks it wherever
`alloc.segments` holds, because it breaks `alloc.provenance` there.

Controls, in
[`SierraCasm/OwnershipCallsControls.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipCallsControls.lean):

| Theorem | What it shows |
|---------|---------------|
| `demo_callee` | The callee's append in the decided run with a loop and a call is fresh. The first check refuses it (`Append.refuse_callee`) |
| `demo_entry`, `demo_recursive` | A recursive function that receives its array from outside the run: the entry contract is decided for that run, and the appends of both activations are fresh |
| `refuse_shared_entry` | The caller passes one array for two parameters: no choice of segments satisfies the contract |
| `refuse_two_wants` | A call site passes one array for two owned parameters: refused in every plan |
| `refuse_reuse`, `refuse_kept` | An array used after it was given away: refused in every plan, and for a plan that claims both the old and the returned array |
| `refuse_unsupplied`, `refuse_dropped_claim` | A call site without the right, and a callee that appends without asking for it |
| `refuse_entry_claim` | The entry's promise left out of its shape |
| `refuse_unclean` | A callee that may read anywhere, with a caller that keeps a right |

`tools/check_vm_contracts.py` decides the entry contract on each recorded
corpus run ([below](#real-runs-of-the-corpus)). The entry function of every corpus program
receives builtin pointers and gas, never an array. So those runs test the
clauses about pointers, and `demo_entry` alone tests the promise about arrays.

**Measured on the ownership branch alone**, where the gate did not yet list array
reads (the totals of 23 December 2026 are in [release status](release-status.md)). On 2.22.0 the 22 array-ownership lines that the two other memory
ids leave open (11 programs on each route) close under all three, and no
array-ownership line is left. No other line changes, and with any of the three
ids off the counts are those without `alloc.entry`.
The counts are in the tables
[above](#segment-provenance-allocprovenance-opt-in) and
[below](#whole-runs-with-dictionaries-arenavalidated-opt-in).

The check refuses programs with `blake2s`, and code that `verifyWrite` refuses
(`boxed_enum_gas`, which jumps through a register).

### Honest runs and accepted executions

The memory contracts are facts about a run of the honest Cairo VM. None
is a fact about every execution that a proof can show. `Casm.Step` reads one
fixed memory, and a prover chooses that whole memory, including every value a
hint returns. Nothing in the step relation says that two allocations differ.
A line that the gate closes under these ids is therefore closed for honest
runs only. The receipts, the policy file and the gate's output say so.

The evidence is kernel-checked. Both kinds of theorem are about `Casm.Step`:

- [`Refine/WriteOnce.lean`](../../spec/HairyCairoSpec/Refine/WriteOnce.lean)
  proves what holds in every memory. No theorem in it has a contract,
  freshness or disjointness as a premise.
- [`SierraCasm/OwnershipAdversary.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipAdversary.lean)
  gives complete executions of compiled 2.22.0 code in which allocations
  overlap. `tools/check_dishonest_memory.py` compiles the
  [sources](../../conformance/dishonest-memory) again on both routes. It
  requires the same bytecode and hint sites, a complete certificate, and that
  `Automatic.machineRun` accepts the same memory, so each run meets the
  premises of `V1.check_sound`. That theorem concludes that the Sierra
  program returns these values **or** reaches an ill-typed invocation
  (`IllTyped`). The typed theorem `Automatic.check_sound`, which has no such
  alternative, does not apply: the typed check refuses these programs.

| Accepted execution | `alloc.segments` | Both contracts | Returned values |
|--------------------|------------------|----------------|-----------------|
| Two arrays at one address (`shared_run`) | Holds: the second array gets an empty segment (`shared_segments`) | False for every layout (`shared_contracts`) | Right (`shared_result`) |
| Two arrays on the caller's frame cell (`framed_run`) | False for every layout (`framed_contract`) | False | Right (`framed_result`) |
| A box inside another box, and an array at the same cell (`boxed_run`) | False for every layout (`boxed_contract`) | False | Right (`boxed_result`) |
| A dictionary directly after another, with the arena indices swapped (`dict_read`) | Holds | Hold (`dict_contracts`) | **Wrong**: a new dictionary returns 42, stored in the other one. The source returns 0 |

**What each operation keeps when neither contract holds.** `Holds H n a b xs`
says that the pointers `[a, b]` denote the list `xs` of elements of `n` cells.
`Holds.len` covers one-cell elements only (`n = 1`). `Holds.length` covers any
positive width.

| Operation | Survives in every accepted execution | Lost |
|-----------|--------------------------------------|------|
| `array_new` | The result is the empty list, at any pointer (`Holds.new`) | That the pointer is new, unused, or outside the code, the frame and other arrays (`shared_run`, `framed_run`) |
| `array_append` | The element's value is at the old end (`append_stores`, if the end pointer does not wrap in the field), and the result is the old list and the element (`Holds.append`) | That the store is the first access of its cell. That an honest continuation exists: if the end cell holds another value, the code has no run (`append_stuck`) |
| `into_box<n>` | Unboxing returns the boxed value (`intoBox_unbox`) | That boxes are disjoint from each other and from arrays (`boxed_run`) |
| `array_pop_front`, `array_snapshot_pop_back`, `array_get`, `array_slice`, `array_len` | The elements, the length and the empty and out-of-bounds branches of the denoted list (`Holds.pop`, `Holds.popBack`, `Holds.get`, `Holds.slice`, `Holds.length`, with the size bounds they state) | Nothing about values. The address read may lie in any segment |
| `felt252_dict_new` | The arena record of its relation: counters, the table slot and the start it returns | **The dictionary's identity.** Its value is only an end pointer. The squash looks the start up at an index the prover supplies, so reads can come from another dictionary's history (`dict_read`) |

Overlap cannot change an array or box value, because memory is one fixed
function. Two arrays at one address are prefixes of one another
(`Holds.aliased`), and one pair of pointers denotes one list
(`Holds.unique`). For the two-array program this is proved for the whole
function: every run in every memory returns two arrays that denote `[x]`
(`twice_reflect`).

**Which direction needs freshness.** The two directions are those of
[`Source/Contract.lean`](../../spec/HairyCairoSpec/Source/Contract.lean).

- *Reflect* (each accepted target result is a source result). The Sierra
  relations need no freshness here. `array_new` relates to any pointer,
  `into_box` states the contents, and `V1.check_sound_typed` and
  `Automatic.check_sound` have no allocator premise. One gap has another
  cause: the `array_append` relation relates pointers and says nothing of the
  stored element, so `check_sound` still says nothing about what an array
  holds. `check_sound_recorded` does, for the same artifacts and runs. See
  [What the arrays of a run hold](#what-the-arrays-of-a-run-hold).
- *Realize* (each source result has a target run). This needs room: a fresh
  segment for each allocation and an unused cell for each append
  (`MathArray.new_owned`, `MathArray.append_owned`). The contracts describe
  the honest runs that provide it.

**The clauses, by who can break them.**

| Clause | Status |
|--------|--------|
| relocation and registers (origin, image, frame, sizes, floor) | A choice of layout for the trace. It restricts a run through the heap clause, because the floor must lie above the frame and every register-addressed cell |
| allocations: every `AllocSegment` step has an allocation at its value | Holds by the choice of the list. It carries no claim until the heap clause is added |
| bounded, below `2^64` | Not a matter of honesty if the proof system bounds addresses (see below). The model does not prove it |
| heap: at or above the floor, unread before, disjoint, covering, and the exact size of `AllocConstantSize` | Honest VM only (`framed_contract`, `boxed_contract`) |
| `alloc.provenance` | Honest VM only (`shared_contracts`) |
| `alloc.entry` | Honest VM only for the clauses about pointers, since it implies `alloc.provenance`. The rest is the caller's promise |

**Which theorem admits these runs.** `Automatic.machineRun` meets the premises
of `V1.check_sound`. That theorem ends in two alternatives: the values returned
are those of the Sierra meaning, or the Sierra execution is ill-typed
(`IllTyped`). The untyped check accepts all four runs. The typed check
(`Automatic.check`) refuses all three programs, on both routes, as
`tools/check_dishonest_memory.py` prints. So the runs refute no typed receipt.
`dict_read` is no counterexample to `check_sound` either: the `dictGet`
relation returns whatever the record holds.

**Dictionaries need another premise.** In `dict_read` the two starts, 560 and
563, are distinct and both contracts hold. What fails is
`Squash.Registered` for the dictionary's own start
(`dict_unregistered`): the squash finalized the slot of the other dictionary.
The two arena contracts of the runner further down do not exclude this run either.
`runtime.segment_arena` states counters and starts, which are right here.
`runtime.dict_squash` asks for *some* registered start, and the start 563
satisfies it, because the chosen slot is an empty segment
(`dict_registered_empty`). So an `external_arena` line closed under
`runtime.segment_arena` says nothing about which dictionary an access reads.
That is the scope `external_dictionary`. By default and under both memory
contracts `external_arena`, `external_dictionary` and `external_squash` stay
external. Only the opt-in `arena.validated`, which is off by default and not
part of `--assume-all`, closes all three, for runs that meet `ArenaCondition` (see
[below](#whole-runs-with-dictionaries-arenavalidated-opt-in)). The next section
says what establishes the link.

**The proof system.** That a proof shows one memory, and nothing about
segments, is an assumption about the prover's constraint system and not a
theorem here. The S-two documentation of the
[Cairo AIR](https://docs.starknet.io/learn/S-two-book/cairo-air/main-components/index)
gives each address one value and takes addresses from a bounded
preprocessed column. It describes no segment or freshness constraint. This is
a reading of the documentation and of one source checkout, not an audit, and
it needs independent verification before anyone relies on it.

**Not covered.** The `multi_pop` functions and `blake2s` have no theorem in
`WriteOnce.lean`. The
counterexamples show that the contracts can fail, not how often a real prover
could profit from it.

### What the arrays of a run hold

The relation of `array_append` relates pointers. It stays as it is in
`V1.check_sound`, in the receipts and in the gate. A stronger program stands
beside it, and theorems connect the two.

| Step | Theorem | Premises beyond the backend theorem |
|------|---------|-------------------------------------|
| Record the store | `check_sound_recorded`: each accepted run is an execution of `recordedStrict`, the strict meaning in which every `array_append` also says that its element is stored at the old end ([`SierraCasm/Recorded.lean`](../../checker/HairyCairoChecker/SierraCasm/Recorded.lean)) | none |
| Return to the original | `recorded_strict`: each execution of `recordedStrict` is one of `strictMeaning`, with the same values | none |
| Follow the lists | `Plan.contents`: in a program that passes `Plan.Ok`, each operation does to the lists what `Op.Effect` says, and the returned values hold the claimed lists ([`Refine/ArrayFlow.lean`](../../spec/HairyCairoSpec/Refine/ArrayFlow.lean)) | the two below |
| Apply it to an artifact | `ArrayContents.run_sound`, and `ArrayContents.outcome_sound` for artifacts that `AutomaticOutcome.check` accepts ([`SierraCasm/ArrayContents.lean`](../../checker/HairyCairoChecker/SierraCasm/ArrayContents.lean)) | the two below |

- Memory is indexed by field elements (`FieldMemory`). `Casm.Step` reads a
  function on natural numbers, so this is a premise here. The addresses of a
  Cairo memory are field elements.
- The run puts fewer than `2^128` cells into arrays (`World.bound`). This
  counts the cells of each append and each tuple viewed as a span, and a bound
  on each array the caller passed in.

Neither memory contract is a premise, so the result also holds where
allocations overlap. `run_sound` has the second outcome of `check_sound`, an
ill-typed execution. `outcome_sound` does not. If the caller passes arrays in,
it must say which lists they hold (`parameters`).

`Made` says how the run built a list. Each element is a value that some append
was given, a member of a tuple viewed as a span, or an element of a list the
caller passed in. Elements may have any width, and may contain arrays, boxes,
structs and enums. Snapshots are copies of the value, so they keep their list.
The panic data of a function is an array inside its result, and is covered in
the same way.

`demo_reads`
([`SierraCasm/ArrayControls.lean`](../../checker/HairyCairoChecker/SierraCasm/ArrayControls.lean))
applies the theorem to every run of a small program in every such memory.
`append_unrecorded` shows that the original relation alone does not suffice.

**What this does not say.**

- No receipt field and no gate line depends on it, and no obligation closes.
- The analysis follows no array that comes from a system call, execution info,
  a squashed dictionary, a nullable value or a `multi_pop`. It claims nothing
  of them, and `sites` marks the statements that read them.
- A claim about a returned array gives a list and its history. It does not
  compute the elements. A caller of the theorem gets them from the effects of
  the invocations, as `demo_reads` does.
- `realize` is untouched: nothing here shows that a run exists.

`tools/check_array_contents.py` runs the analysis on the compiled corpus for
Cairo 2.22.0. It accepts all 100 programs and knows the list at 656 of 664 array
statements. The other 8 are listed in the script.

### What ties a dictionary to its own values

A dictionary value is one cell, its end pointer. The squash finds the start in
the arena table, at an index the prover supplies. The link comes from a loop
that runs once after the program and compares the table's rows. Upstream's
executable wrapper has it (`validate_segment_arena` in `src/builder.rs` of
`cairo-lang-runnable-utils` 2.22.0).

[`Refine/ArenaCheck.lean`](../../spec/HairyCairoSpec/Refine/ArenaCheck.lean)
holds the CASM of that loop as `arenaCheck k`, 24 words.
`tools/check_arena_validation.py` has the pinned crate wrap two
[executables](../../conformance/arena-check) and requires that the emitted
header contains exactly these words, that the arena pointer is read from the
cell where the signature returns it, and that no other jump can bypass them.
`arenaCheck_sound` is about every run that enters the loop and leaves it, in
every memory.

| | What | Where |
|-|------|-------|
| The loop proves | The two counters of the last arena record are equal. Each table start but the first is the previous end plus one, in the field. The number of rows is bounded by the number of steps | `arenaCheck_sound` |
| It does not prove | That a row's end is not before its start. By itself it accepts two rows with one start | `alone_run`, `alone_starts` |
| It does not read | The third cell of a row, the first start, the last end, any earlier arena record, or any dictionary record | the code |
| With the history of the arena | As many squashes as allocations, one squash per row, disjoint rows, distinct starts, `Chained`, and `Registered` for the own start of each dictionary at its own squash | `Arena.Log.checked` |
| Then | The records of each dictionary are one consistent history from its own start | `Arena.Validated.squashed` |
| Controls | No memory with the arena record and the two compared table cells of `dict_read` has a run through the loop. All premises hold together for two dictionaries squashed in the opposite order | `dict_refused`, `pair_validated` |

`Log.checked` ([`Refine/ArenaLog.lean`](../../spec/HairyCairoSpec/Refine/ArenaLog.lean))
uses neither memory contract. The table indices and all hint values are
arbitrary, and the first start needs no bound. Its premises are:

- the wrapper's first arena record (`arenaInit_sound` proves it from the
  header's code) and then only records of the two libfuncs, whose relations
  the registry proves from their code, up to the pointer the check reads
  (`Log`), without wrapping in the field, and range-checked index cells;
- each dictionary is squashed by its own squash, with a pointer that moved
  forward from its own start by whole records (`Paired`);
- the table's address and the number of steps are below `2^64`.

`Log` and `Paired` are facts about the checked program, not about an honest
prover. The next section derives them from an artifact. The wrapper is not in
the certified artifact, so its check stays a premise. An executable assembled with the wrapper runs the loop. The wrapper
of upstream's test configuration (`EntryCodeConfig::testing`), which the
runs in this repository use, does not. A program run without the loop has no
such protection.

**Contracts under the Starknet OS** (read from sources, needs independent
verification). A contract class has no wrapper. The OS program does the check
itself. In `execute_entry_point.cairo` (starkware-libs/sequencer at
`690cc6a84045528a2285e74a9ec339bb02b58c9b`, under
`crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution`)
the OS starts each entry point with a record whose two counters are zero
(`prepare_builtin_ptrs_for_execute`). After the call, before it looks at the
failure flag, it asserts that the table pointer is unchanged and calls
`validate_segment_arena`. That function
(`starkware/starknet/builtins/segment_arena/segment_arena.cairo`, read in
starkware-libs/cairo-lang at `d435ed7003919b3842a48fc07bbb06a08ed9bbad`)
asserts equal counters and `infos[1].start == infos[0].end + 1` for each pair
of rows, which is the same condition. What was not done:

- the OS is Cairo 0 code. Its bytecode was not compared with `arenaCheck`, and
  `arenaCheck_sound` does not apply to it;
- the sequencer commit imports `segment_arena.cairo` but its tree does not
  contain it, so which version a built OS links was not established, nor which
  OS program the verifier on a given network accepts;
- a sequencer's own execution (blockifier) is no proof and was not read;
- deprecated Cairo 0 classes take another path and were not read.

### Whole runs with dictionaries (`arena.validated`, opt-in)

`Dictionaries.run_sound`
([`SierraCasm/Dictionaries.lean`](../../checker/HairyCairoChecker/SierraCasm/Dictionaries.lean))
is one statement about a whole returning run of an accepted artifact. The run is
a Sierra execution with some list of invocations. The machine does not name that
list, so the statement is about every one: for each list of invocations that
explains the run's memory (`Traced`), if the arena condition holds of it, then
for every dictionary:

- each read returns the last value written to that key in that dictionary, or
  zero if there was none (`Dict.Keeps`);
- each pointer belongs to one dictionary at one position, and its squash looked
  up that dictionary's own start (`Accounted`);
- every `felt252_dict` statement the run performed meets its relation at that
  dictionary, including `Squash.Correct` and the exact gas refund for the
  squash (`Explained`).

| Step | What is proved | Premise |
|------|----------------|---------|
| Follow the pointers | `Plan.track`: a program that passes `Plan.Ok` never loses, makes or copies a dictionary, entry or arena pointer, so each invocation acts on one known dictionary ([`Refine/DictFlow.lean`](../../spec/HairyCairoSpec/Refine/DictFlow.lean)) | none |
| Widths | The Sierra relations do not fix the width of every output. `Certified.sized` takes the widths from the certified code ([`Refine/Sized.lean`](../../spec/HairyCairoSpec/Refine/Sized.lean)) | none |
| Values | `Plan.consistent` ([`Refine/DictRun.lean`](../../spec/HairyCairoSpec/Refine/DictRun.lean)) | `ArenaCondition` |
| Every list | `Dictionaries.traced_sound`: the same for each `Traced` execution of the program, in any memory, whether or not a machine run stands behind it | `ArenaCondition` |

[`Trust.ArenaCondition`](../../spec/HairyCairoSpec/Trust/Arena.lean) is the
premise. It is a `Prop`, never postulated, and has four parts:

- `opened`: the caller passed an arena whose first record has a table and two
  zero counters;
- `accepted`: `arenaCheck` ran to its exit on the arena pointer the program
  returned, in the same memory;
- `field`: memory is indexed by field elements;
- `real`: the pointers the dictionary libfuncs take and give are below `2^64`,
  and the gas counter of each squash and the range-check cells it consumed are
  below `2^128`. The program's other checks may imply the gas bound, but
  nothing here derives it.

It says nothing about an honest prover. The table indices and all other hint
values stay arbitrary, and neither memory contract is used. The condition can
hold (`twice_enforced`, a run that reads back 5 after writing it), and the
dishonest run `dict_read` cannot meet it (`dict_not_enforced`).

What the statement does not cover:

- A program alone does not enforce the condition. The caller must run the check.
  For upstream's executable wrapper, the words are those of `arenaCheck`. For the
  Starknet OS nothing is proved (see above).
- The theorem has a second outcome, an ill-typed execution (`IllTyped`), which
  the gate counts on a line of its own.
- It covers runs that start at a function in the receipt's `entries`: one arena
  pointer in, one out, and no dictionary in its signature. It says nothing about
  a run that starts at an inner function that receives a dictionary.
- `Consistent` is about runs that return. Runs that do not return get nothing.

The receipt's `arena` field has the id, the premise, the theorem, `verified`
(`Dictionaries.verify`), `assumes`, `entries` and `sites`. The gate recomputes `entries`
from the signatures and `sites` from the statements. With
`--assume arena.validated` it closes the `external_arena`,
`external_dictionary` and `external_squash` lines of a program whose field is
verified. No other id closes the last two (`runtime.segment_arena` also closes
`external_arena`), and this id closes nothing else. It is off by default, and
`--assume-all` leaves it out.

The name `SEGMENT-ARENA-VALIDATED` says less than the premise. The wrapper's check
gives `accepted` and nothing else. The field `assumes` therefore lists every clause,
with the bounds of `real`, and `tools/check_trust_policy.lean` compares the names
with the fields of `ArenaCondition`. The gate prints the list whenever the id is on.

Gas receipts use the same name for another premise, `Gas.ArenaHost`, whose id is
`runtime.segment_arena_gas`. The ids `runtime.segment_arena` and
`runtime.dict_squash` stand for `Trust.ArenaFresh` and `Trust.SquashRuntime`. All
four are separate opt-ins, and the gate never takes one for another.

**Real runs that meet every premise.** `Dictionaries.enforced`
([`SierraCasm/DictionaryRun.lean`](../../checker/HairyCairoChecker/SierraCasm/DictionaryRun.lean))
takes a recorded run. If a list of named tests passes, then `Automatic.Run` and
`ArenaCondition` hold together and the run is `Consistent`. The ill-typed outcome
is excluded, because one test covers the arguments of every invocation at which
the run arrives. Nobody has to supply the list of invocations: `run_seen` says at
which states the arguments and results of each one are read, and the tests cover
those states.

[`tools/check_dictionary_runs.py`](../../tools/check_dictionary_runs.py) applies
it to the 7 dictionary programs of the Cairo 2.22.0 corpus, on both routes. Each
runs on the Cairo VM behind upstream's executable wrapper, with temporary
dictionary segments that the wrapper's check joins. A function with the
signature of an executable calls `main` and serializes its result, and the values are
compared with the pinned ones.

| Route | Runs that pass every test | Steps in the program | Dictionary reads | Forgeries refused |
|-------|---------------------------|----------------------|------------------|-------------------|
| reference | 7 of 7 | 8,007 | 125 | 107 of 107 |
| native | 7 of 7 | 8,007 | 125 | 107 of 107 |

[`conformance/dictionary-runs.json`](../../conformance/dictionary-runs.json) has the
row of each program. For 4 of the 7 programs both routes emit the same bytecode,
so there the second run adds nothing. Two programs make two dictionaries. For them one forgery
puts the second dictionary back into its own segment: every step of the program
still holds, and only the wrapper's check refuses the run. The other forgeries change
one cell, one register, one argument or one position, and most of them fail
because a step no longer holds. That each bound of `real` and `opened` is tested is
shown by single values in `check_dictionary_runs.lean`, not by a forged run.

This is evidence for these runs only. Each program runs once, from `main`
without arguments. The tests are proved sound, but Lean's compiled evaluator, not
its kernel, computes them. The wrapper's own code is not certified. The tool
compares its arena check with `arenaCheck` and leaves the rest of it to
upstream. A cell the VM left empty counts as zero.

Historical: measured on the ownership branch alone (the totals of 23 December 2026 are in
[release status](release-status.md)), on Cairo 2.22.0 (coverage regenerated with that checker, gate views
from `gaps_both`, so without the native replay step). The field is verified for
all 7 programs with dictionaries, on both routes:
`account_multisig`, `dict_entries`, `dict_entry`, `dict_felt`,
`erc20_allowance`, `erc20_transfer`, `tx_nonce_hash`. Totals have the reference
and native routes in parentheses. Dictionary lines are the three scopes above.

| Policy | 2.22.0 dictionary lines | 2.22.0 all open lines |
|--------|-------------------------|-----------------------|
| off (default) | 42 (21, 21) | 1281 (386, 388) |
| `alloc.segments` | 42 (21, 21) | 1120 (306, 307) |
| `alloc.provenance` | 42 (21, 21) | 1281 (386, 388) |
| `arena.validated` | 0 | 1239 (365, 367) |
| `alloc.segments`, `alloc.provenance` | 42 (21, 21) | 985 (239, 239) |
| `alloc.segments`, `arena.validated` | 0 | 1078 (285, 286) |
| `alloc.provenance`, `arena.validated` | 0 | 1239 (365, 367) |
| `alloc.segments`, `alloc.provenance`, `arena.validated` | 0 | 943 (218, 218) |
| `alloc.entry` | 42 (21, 21) | 1281 (386, 388) |
| `alloc.segments`, `alloc.entry` | 42 (21, 21) | 1120 (306, 307) |
| `alloc.provenance`, `alloc.entry` | 42 (21, 21) | 1281 (386, 388) |
| `alloc.segments`, `alloc.provenance`, `alloc.entry` | 42 (21, 21) | 963 (228, 228) |
| `alloc.entry`, `arena.validated` | 0 | 1239 (365, 367) |
| `alloc.segments`, `alloc.entry`, `arena.validated` | 0 | 1078 (285, 286) |
| `alloc.provenance`, `alloc.entry`, `arena.validated` | 0 | 1239 (365, 367) |
| all four | 0 | 921 (207, 207) |

The totals include lines of a program that belong to no route, such as a missing
paired source proof, and lines that the route figures leave out (uncovered
invocations, word settlement and whole-program semantic typing), so they exceed
the sum of the routes. `alloc.entry` changes a view only together with both
other memory ids. The gate prints 121
more lines without a release prefix, in every view: libfunc families whose
evidence is missing, for example `array_get: missing bridge`. They are not in
the table. They add 121 lines to each total, which gives 1402 open lines with every
policy off, 1360 under `arena.validated`, 1106 under the first two memory ids,
1084 with `alloc.entry` as well, and 1042 under all four.

These two tables were measured before the merge with the whole-program target branch. On 22 December 2026 the
merged tree gave, for 2.22.0 with the 109 lines without a release prefix and without the native replay
step, 1283 open lines with every policy off, 923 under all four memory ids, and 689 under all 21 contracts of
the policy file. On the older tree the first two were 1402 and 1042. The other views have not been measured
again, and 2.19.6 has not.

### Real runs of the corpus

[`tools/check_vm_contracts.py`](../../tools/check_vm_contracts.py) runs every
Cairo 2.22.0 corpus program on the Cairo VM, on both routes, and checks the three
memory contracts on the recorded run. `hc-oracle vm-run` writes the memory, registers
and segments as the VM held them, before relocation.
[`check_vm_contracts.lean`](../../tools/check_vm_contracts.lean) relocates them
in the VM's way, proposes the allocations, and applies `Traced.check`
([`SierraCasm/OwnershipTrace.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipTrace.lean)).
By `Traced.check_sound`, a pass gives the loaded image, a `Trace`,
`AllocatorContract` and `SegmentProvenance` for that run. `Entry.entryB_sound`
([`SierraCasm/OwnershipEntry.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipEntry.lean))
gives `EntryContract`, for the shape of the signature of `main` and a color for
each cell read off the VM's own pointers. The check covers
`blake2s` and QM31 steps, which `Alloc.contractB` does not read. The older
checks were compared on the 75 runs per route that are short enough and use only the
original opcodes, and they agree. The model's memory is total: a cell the VM
left unset is zero in the checked memory (`Automatic.memoryAt`).

| Route | Runs | Pass | Fail | Skip | Steps | Runs that allocate | `AllocSegment` | `AllocConstantSize` | Segments of makers |
|-------|------|------|------|------|-------|--------------------|----------------|---------------------|--------------------|
| reference | 100 | 100 | 0 | 0 | 106,665 | 42 | 103 | 13 | 24 |
| native | 100 | 100 | 0 | 0 | 106,768 | 42 | 103 | 13 | 24 |

[`conformance/vm-contracts.json`](../../conformance/vm-contracts.json) pins the
row of each program. The other 58 programs of a route make no segment in the
run, so there the heap clauses hold trivially and only the layout is tested.

Every forgery was refused:

| Forgery | Runs that admit it (reference, native) |
|---------|----------------------------------------|
| A heap segment relocated onto another, with every step still valid | 11, 11 |
| The same, with the moved segment declared empty | 9, 9 |
| of which `alloc.segments` holds and only `alloc.provenance` fails | 2, 2 |
| A heap segment relocated onto the stack, with every step still valid | 24, 25 |
| The same, with the moved segment declared empty | 23, 24 |
| Late allocation; segment one cell short; allocation listed twice; floor above an allocation | 42, 42 each |
| Empty pointer map | 36, 36 |
| Entry contract: a pointer argument without a color; one argument claimed as two owned arrays | 88, 89 each |
| Execution segment one cell short; one register changed | 100, 100 each |

The first and fourth rows are executions of the corpus programs that the step
relation accepts, made by a dishonest relocation alone.

What this does not show:

- It is evidence for these runs, not a proof about the VM. Each program runs
  once, from `main` without arguments, so branches that the run does not take
  are not covered.
- No entry function of the corpus receives an array, so no run tests what
  `alloc.entry` asks of a caller about arrays.
- The test runner gives each dictionary its own segment
  (`no_temporary_segments`). Both contracts were not tested with a runner that
  merges dictionaries through temporary segments. The runs behind the
  executable wrapper [above](#whole-runs-with-dictionaries-arenavalidated-opt-in)
  use one, and test the arena condition instead.
- The check does not build an `Automatic.Run`. It ties the trace to the
  certified bytecode and hints, not to the typed input of the backend theorem.
- A refusal means that the check refuses the proposed allocations. That no
  other choice works is proved only for the executions of
  `OwnershipAdversary.lean`.

#### In-model discharges

The operation report keeps `obligations` and `proof_scopes` unchanged
and adds `discharges` (`[statement, scope, id]`) and
`discharge_theorems`. Each row is computed by
[`Discharge.discharges`](../../checker/HairyCairoChecker/SierraCasm/Discharge.lean)
over the `checkComplete` report, and `discharges_sound` proves the named
Prop at that statement. These ids add no trusted assumption and are
counted by the release gate without a policy, one whole
(version, case, route, scope) line at a time.

| Id | Scope | Theorem | What is proved |
|----|-------|---------|----------------|
| `proved.deferred_paired` | `deferred` | `deferred_discharged` | For a producer that does not export its words, `strictMeaning` (the semantics of `check_sound`) is the strong relation, and the kernel proved `Strengthens meaning strictMeaning` |
| `proved.diagnostic` | `external_debug` | `diagnostic_discharged` | `strictMeaning` is `Diagnostic.meaning`: one branch, no outputs, deterministic. Hints have no semantics in the step model, so host output is the only external part and is not claimed |

An exported word group keeps `deferred` and `external_boxed_guarantee`.

#### AIR, Starknet OS, runtime and host contracts

Some scopes depend on behaviour outside the compiled program. Each such
interface has one named contract, stated as a `Prop` in
[`Trust/Contracts.lean`](../../spec/HairyCairoSpec/Trust/Contracts.lean)
and never postulated. The operation report lists the sites that the
contract would discharge in a separate receipt field,
`contract_discharges` (`[statement, scope, [ids]]`), with
`contract_theorems`, `assumed_contracts` (rows per id) and `assurance`
(`conditional-on-contracts` whenever a row is present). `discharges`,
`obligations` and `proof_scopes` are unchanged.

The release gate (`tools/check_release_coverage.py`) counts a contract
row only under an explicit policy: `--assume ID[,ID]`, `--assume-all`
(every production id) or `--view NAME` (`make … HC_ASSUME=ID,ID`). The
default is off. The gate always prints the open lines with the policy
off and with the requested policy on, and per-scope counts for four
views (issue #44): `no contracts` (the default exit criterion),
`qualified only`, `all contracts (production)` and `test host`
(informational). A pass under a policy says `Coverage preflight passed
under trusted contracts: <ids>`. A line closes only when every statement of that
scope on that (version, case, route) is discharged, and a statement
counts only when all of its ids are assumed.
[`tools/trust-policy.json`](../../tools/trust-policy.json)
(`hc-trust-policy/v2`, validated by
[`tools/trust_policy.py`](../../tools/trust_policy.py)) declares the
ids and enables none. `make audit-axioms` checks it against the Lean
labels, the cited theorems, the hash of the contract module and the
table below. Each id also records its qualification: `route` (`none`,
`proved-reduction`, `air-derived`, `runtime-checked`, `audited`,
`test-only` or `caller-requirement`), `production`, `reduces_to`, sha256-pinned `evidence`
(`{repo, rev, file, sha256, theorem | check}`) and `audit` (`status`,
`os_rev`). An id enters the `qualified only` view only if it is
production, its route qualifies, every evidence pin validates (the file
is available, its sha256 matches and a cited theorem is declared in it)
and, for `runtime-checked`, the blocking runtime report
(`contract-qualification.json`, `hc-contract-qualification/v1`, bound to
the coverage file by sha256) shows every program passed with zero
failures and no unexplained skips. The gate validates that report again
(`check_contracts.review`): it must cover exactly the coverage file's
2.22.0 executions and artifacts, use the same `hc-check` and the same
`o2-run` binary (`--o2-run`, which `make production-preflight` passes),
summarise its own records correctly and hold every negative control. A report with a
defect qualifies nothing. A broken or unverifiable pin leaves
the id unqualified; a missing report leaves `qualified only` equal to
`no contracts`; a runtime failure in the report blocks every view.
`host.cheatcode` is `production: false` (route `test-only`): it never
counts in `--assume`, `--assume-all`, `qualified only` or
`all contracts (production)`, only in the informational `test host`
view. `host.returned_block`, `alloc.entry` and `arena.validated` are
`production: false` with route `caller-requirement`: whoever calls the
entry must meet them. They are in no view but `test host`, `--assume-all`
leaves them out, and each counts only when `--assume` names it. The gate
lists every program route whose lines rest on one in each run
(`caller_requirements` in the `--summary` file).

Every AIR row rests on
[`Provenance.contract_discharged`](../../checker/HairyCairoChecker/Trust/Provenance.lean).
A decidable dataflow (`Provenance.check`) decides, for each statement and
builtin kind, which variable holds the segment pointer. Only
`store_temp`, `rename`, `store_local`, `init_circuit_data` and the builtin
libfuncs may move it, by a whole number of instances, and calls and
returns move it through the signature. `check_sound_under` lifts every
returning execution of `strictMeaning` (the semantics of `check_sound`)
from a function entry whose builtin parameters hold the segment bases.
The lifted execution returns its builtin pointers at instance indices
`c` determined by the run, and it is an execution of `contractMeaning`
once each segment's contract holds for its first `c` instances. In
`contractMeaning`, every builtin site also has the per-pointer premise
of the instances it consumed: `Builtin.Contract`,
`ByteReverseContract`, `Contract96` or `BatchContract`. Those are the
premises of `builtin_result`, `byteReverse_result`, `addMul_result`,
`verify_bound`, `Strict.lt`, `evaluated` and `Failure.invalid`. A
pointer that does not come from the entry base through these moves is
refused. Executions that end in an ill-typed invocation are not lifted.

| Id | Scopes | Interface | Contract (`Kind.Instance` for every instance below the returned pointer) |
|----|--------|-----------|----------------------------------------------------------------------------|
| `air.pedersen` | `external_air` | Pedersen builtin segment | Each record's output is `F.pedersen` of its two inputs, for one fixed uninterpreted function |
| `air.poseidon` | `external_air` | Poseidon builtin segment | Each record's three output lanes are `F.poseidon` of its three input lanes, for one fixed uninterpreted function |
| `air.bitwise` | `external_air` | Bitwise builtin segment | Each record's outputs are `x & y`, `x ^ y`, `x \| y` of its inputs (`bitwiseOutputs`) |
| `air.ec_op` | `external_air` | EC-op builtin segment | Each record's two outputs are `F.ecOp` of its five inputs, for one fixed uninterpreted function |
| `air.range_check96` | `external_rc96`, `external_circuit` | RangeCheck96 segment | Every addressed cell is below `2^96` (`Contract96`) |
| `air.add_mod` | `external_circuit` | AddMod builtin segment | Each batch instance satisfies its modular addition equations (`BatchContract (· + ·)`) |
| `air.mul_mod` | `external_circuit` | MulMod builtin segment | Each batch instance satisfies its modular multiplication equations (`BatchContract (· * ·)`) |

Caveats that apply to the AIR rows. Each makes the assumption stronger,
never the conclusion:

* Rows cover returning executions only. Executions that end in an
  ill-typed invocation are not lifted.
* The instance count `c` is identified with the AIR's stop index only
  modulo the field, so it assumes `c · width < PRIME`.
* Pedersen, Poseidon and EC-op stay uninterpreted, so a discharge proves
  that every site computes the same fixed function of its actual input
  cells. It does not prove a particular hash.
* Circuit rows always list `air.add_mod` (and `air.mul_mod`,
  `air.range_check96`), even for a circuit with no add gates.
* The existing `Builtin.Record` decomposition of an address as `base + k`
  lets the contract speak about addresses at or above `PRIME` when
  `ptr.val < 2^15`.

Runner and host contracts are stated in
[`Trust/Host.lean`](../../spec/HairyCairoSpec/Trust/Host.lean) and
evaluated by
[`Host.hostRows`](../../checker/HairyCairoChecker/Trust/Host.lean). The
certified image does not bind the runtime RET: `Automatic.Run.loaded`
loads only the bytecode, and a runtime helper (`get_builtin_costs`,
priced withdrawals and refunds, `local_into_box`) calls exactly the word
after it. `program_tail_discharged` proves that under `ProgramTail` the
helper's return address is an admitted program counter of a run with
helpers enabled (`programPc mem true …`, which `check_sound` accepts
through its `∃ enabled` trace) and holds the RET that `helperPc` needs.
For `syscall_io` and `cheatcode`, `host_discharged` rests on `Host.guard_lift`,
proved by induction on `Returns` with no checker test: every returning
execution of `strictMeaning` logs exactly the host invocations it
performed, with their actual inputs and outputs, and is an execution of
`hostMeaning` once those invocations satisfy their contract. The
contracts therefore never constrain memory the run did not use as a
request. Executions that end in an ill-typed invocation are not lifted,
and the System pointer itself is not tracked by provenance: the contract
is applied to every syscall the run issues.

`SyscallIo` and `CheatcodeAnswered` are stated over opaque host data
(`HostAnswers`: a transcript indexed by System pointer, gas and
arguments, and a cheatcode relation) that the row quantifies over. The
in-model frame already reads each reply from memory, so these contracts
add little beyond "the reply is a function of the request". They become
a substantive guarantee only once `HostAnswers` is tied to a model of
the Starknet OS or of the test host, which no contract here is.

`runtime.ec_init_alloc` is about all boxes of one run together, so it is
not a per-site guard. `Host.ec_init_holds` (cited through
`host_discharged`, row predicate `Host.EcHolds`) uses `Host.Traced`, the
**exact** log of a run's `ec_state_init` invocations in execution order
(none omitted), and proves that each returned an on-curve point stored at
its box and that, under `EcInitAlloc` for exactly those boxes
(`Host.ecBoxes`), any two different invocations returned disjoint boxes
below `2^64`.

| Id | Scopes | Interface | Contract |
|----|--------|-----------|----------|
| `starknet_os.program_tail` | `runtime_return`; `range_check` only together with `air.range_check` | Runner footer, RET half only | The word after the loaded bytecode is RET (`ProgramTail`; for `range_check` the equivalent `V1.RcTail`, asked only for artifacts with a `runtime_return` row). The builtin-costs pointer after it is not stated |
| `starknet_os.syscall_io` | `external_system` | Starknet OS syscall handler, gas excluded | Each logged request of `op` at System pointer `ptr` is answered with the transcript's flag and data, `io op ptr gas args`, for one opaque transcript per run (`SyscallIo`). The returned gas is free |
| `runtime.ec_init_alloc` | `external_random` | Runner allocation of `ec_state_init` boxes | The boxes the run's `ec_state_init` invocations returned, taken from the exact log `Host.Traced`, are below `2^64` and pairwise disjoint (`EcInitAlloc` over `Host.ecBoxes`, applied in `Host.EcHolds`). The sampled point is constrained in-model; its distribution is not claimed. Allocation freshness against other allocations belongs to the allocator contract of the ownership work |
| `host.cheatcode` | `external_cheatcode` | Test host | Each logged cheatcode record is a successful invocation of one fixed host relation (`CheatcodeAnswered`, the lift of `Cheatcode.Contract`) |

#### Qualification status (issue #44)

**A qualified id is checked on the tested runs, not proved for all
runs.** The `qualified only` view closes a line because the contract was
checked on one run of that program (`::main`, no arguments, one gas
budget) with the pinned VM. The seven AIR ids have route
`proved-reduction` to the model premise below, which is
`runtime-checked`. Such an id counts only when the premise is itself
qualified (`trust_policy.qualified`) and the id's own report row is
clean, which needs every program that uses it to reach an instance of
that builtin.

**The evidence is per program, not per statement.** A closed line lists
Sierra statements, and the view closes it once the program's one run
reaches some instance of the builtin. Nothing checks or records that each
listed statement was executed. Statements in branches not taken and in
functions not called are counted without any evidence that they ran.

The report counts only for the version it ran, 2.22.0
(`check_release_coverage.qualified_policy`). Without `HC_CAIRO_VM_LEAN` the model pins cannot be
checked, so no id qualifies and `qualified only` equals `no contracts`.
`starknet_os.syscall_io` and `host.cheatcode` have no host model that
gives their statement content: `trust_policy.NOT_MODELLED` refuses every
qualifying route for them, and their runtime checks only look for
failures. No id has been moved out of opt-in:
the reduction still assumes the actual run is valid in the model, so
retiring an id is left to the maintainer.

**Model premise.** [`Trust/Model.lean`](../../spec/HairyCairoSpec/Trust/Model.lean)
restates, Mathlib-free over the flat relocated heap, the builtin
validity rules of cairo-vm-lean at `3872c12d1f53dc989317445f3b208240f1d177c3`
(`Builtins/Contract.lean`, `RangeCheck.lean`, `Bitwise.lean`,
`Pedersen.lean`, `Poseidon.lean`, `EcOp.lean`,
`Modulo/Validation.lean`, `Modulo/Arithmetic.lean`; each file's sha256
is an evidence pin of the model, checked when `HC_CAIRO_VM_LEAN` names
the checkout). One `Rule` per family with `check_iff`: fixed-function
rows over an uninterpreted function (Pedersen, Poseidon, EC-op) or
`bitwiseOutputs` (Bitwise), `rangeRule` (RangeCheck96, and 128 bits for
the `RcSegment` mirror), and `modRule` (seven-cell headers, offsets
table, congruence and the `ValidFinal` chain). Every rule is implied by
the model's rule after relocation and is weaker where no contract needs
more (a hole is valid; no felt/relocatable typing; no bitwise input
bound, which `bitwise_canonical` relates to the model's canonical
`embed`; no `Valid64` on modulo pointers).
[`Trust/Qualify.lean`](../../spec/HairyCairoSpec/Trust/Qualify.lean)
proves `contracts_of_valid`: a `ModelValid` run (bounded heap, each
segment below `2^64` and valid under its rule) satisfies `Contracts` for
every instance below returned indices `c K ≤ n K`, by one theorem per
family (`fixed_of_valid`, `range96_of_valid`, `batch_of_valid`, the last
carrying the modulus, values pointer, offsets `+3` and `n − 1` along the
model's final chain to every gate of a batch). In the checker,
[`Trust/Qualify.lean`](../../checker/HairyCairoChecker/Trust/Qualify.lean)
composes it with `check_sound_under` (`lifted_of_model`,
`lifted_of_image`) and proves the runtime decision procedure
`segmentValidB_sound`. The uninterpreted functions are read off the
run's own segments (`fnsOf`), so a pass establishes functional
consistency per segment, never a hash identity. `hc-check qualify
<casm> <execution> <segments> --json` evaluates it on one witnessed
image and segment table (`hc-builtin-segments/v1`, bound by sha256) and
writes the receipt field `contract_qualification` (`scope:
this-execution`, `discharges: []`): it never removes an obligation
stated for all runs. `QualifyTests` holds kernel-checked positive and
negative controls.

| Id | Kind | Statement | Reduction | Qualification |
|----|------|-----------|-----------|---------------|
| `model.builtin_segments` | model premise (policy `models`) | `ModelValid F H b n` | `contracts_of_valid` ⇒ every `air.*` id (`implies`, checked by `make audit-axioms` against the Kind labels and the kernel type of the theorem, which must conclude `Contracts`) | `runtime-checked`: `segmentValidB_sound`; qualified only with a clean, bound `contract-qualification.json` for every 2.22.0 program that uses it. Evidence for those runs, not for all runs |

**Runtime checks** (`make contract-qualification`, run by
`make production-preflight`).
[`tools/check_contracts.py`](../../tools/check_contracts.py) runs every
2.22.0 execution of the coverage file once, on both routes, and writes
`contract-qualification.json` (`scope: tested-runs`).

1. `o2-run check-contracts`
   ([`checks.rs`](../../bench/o2/runner/src/checks.rs)) runs the bound
   CASM on cairo-vm 3.2.0, calls `verify_secure_runner`, recomputes every
   builtin instance outside the VM and writes the relocated memory and
   the segment table (`hc-builtin-segments/v1`).
2. The driver derives the table and the memory again from the
   unrelocated store and refuses any difference. This is needed:
   `hc-check qualify` accepts a table that omits a segment or a row,
   since it judges only the rows it is given.
3. `hc-check qualify` evaluates `segmentValidB` on both files.
4. With `HC_CAIRO_VM_LEAN`, the pinned cairo-vm-lean evaluates its own
   builtin validity on the same store. That is the builtin clause of its
   `validateEnd`. Hint-free programs also run through
   `Dispatch.runProgram`, which ends in the complete `validateEnd`.
   Programs with hints have only the builtin clause.

The memory extends each builtin segment to whole instances, as a prover
lays it out. The VM ends a segment at its last accessed cell, so when a
program never reads the last instance's final outputs, that row would
overlap the next segment in the VM's own relocation. The checked image is
therefore the run's memory in that layout, with the unread outputs
recomputed. Other unwritten cells are 0.

Limits. All of `o2-run`'s output is an untrusted witness from one VM, and
the store has no second producer for programs with hints. The dictionary
checks compare the arena with the executed hints of the same run.
`segmentValidB` accepts a wrong but consistent Pedersen, Poseidon or
EC-op output (hash identity is not claimed). The recomputation in step 1
and cairo-vm-lean refuse it. Each run also repeats negative controls:
wrong values per builtin, forged tables, changed memory and a cheatcode
under the production profile. One positive control must pass: the
empty-dictionary program below.

Measured with the pinned cairo-vm-lean on the 200 executions of 100
programs: no check failed. `air.pedersen`, `air.poseidon`,
`air.bitwise`, `air.ec_op`, `air.range_check96` and `air.mul_mod` qualify
for 2.22.0. `air.add_mod` does not: `circuit_failure` and
`circuit_inverse` use it but their runs end before any AddMod instance.
Every `external_circuit` line needs it, so all eight stay open. The
complete `validateEnd` covered 16 executions; the other 184 have hints.

#### Evidence level of each id

Three levels are kept apart. **Proved** is a kernel-checked theorem that
holds for every run. **Checked per run** is an executable check on the
200 tested 2.22.0 executions (100 programs, two routes) and says nothing
about any other run. **Assumed** is what remains a hypothesis for a run
that was not tested. For every id, what is proved is conditional: the
theorem turns the contract into the discharge, never the contract
itself. No id is proved outright, so none counts by default.
`tools/test_contract_report.py` checks that this table has one row per
declared id and names the checks the driver uses.

| Id | Proved for all runs | Checked per run | Still assumed | In `qualified only` |
|----|---------------------|-----------------|---------------|---------------------|
| `model.builtin_segments` | `ModelValid` implies every `air.*` contract (`contracts_of_valid`); the run checker is sound (`segmentValidB_sound`) | `final_stack`, `secure_runner`, `builtin_recompute`, `segment_table`, `qualify`, and the pinned cairo-vm-lean | An untested run is valid in the model | premise, not a scope |
| `air.pedersen` | Follows from the model premise (`instance_of_valid`); closes its rows (`contract_discharged`) | as the model premise | the model premise; which hash the function is | yes |
| `air.poseidon` | as `air.pedersen` | as the model premise | the model premise; which hash the function is | yes |
| `air.bitwise` | as `air.pedersen` | as the model premise | the model premise | yes |
| `air.ec_op` | as `air.pedersen` | as the model premise | the model premise; which curve operation the function is | yes |
| `air.range_check96` | as `air.pedersen` | as the model premise | the model premise | yes |
| `air.add_mod` | as `air.pedersen` | as the model premise, but 4 of its 8 runs reach no instance | the model premise | no: those runs are no evidence |
| `air.mul_mod` | as `air.pedersen` | as the model premise | the model premise | yes, but every line that needs it also needs `air.add_mod` |
| `starknet_os.program_tail` | `ProgramTail` closes the row (`program_tail_discharged`) | `artifact_binding`, `cost_table` | `ProgramTail` | no: route `none` |
| `starknet_os.syscall_io` | `SyscallIo` on the logged requests gives `hostMeaning` (`host_discharged`) | `syscall_shape` only: record shape, not the reply's meaning | `SyscallIo`, over an opaque transcript | never: no host model |
| `runtime.ec_init_alloc` | Without any contract: the exact log, and an on-curve point stored at each box (`ec_init_holds`, `ec_init_discharged`). Under `EcInitAlloc`: disjoint boxes | `segments_disjoint`, `const_allocations` | `EcInitAlloc` | no: route `none` |
| `runtime.builtin_costs` | `BuiltinCosts` gives the runtime table and every price below `2^32` (`guarded_prices`) | `cost_table`: the whole statement, and equality with the pinned 2.22.0 prices | `BuiltinCosts` | no: route `none` |
| `runtime.segment_arena` | `ArenaFresh` gives a fresh start and exact counters (`guarded_dict_new`). An earlier slot with the same start is an empty segment | `dictionary_arena`, `segments_disjoint` | `ArenaFresh` | no: route `none` |
| `runtime.dict_squash` | `SquashRuntime` with the range-check interval and counter bound gives the squash result on the slot whose index it stored (`guarded_squash`) | `dictionary_squash`, `segments_disjoint`. The check also compares VM segments, which the contract cannot state | `SquashRuntime`, and that the stored slot is the squashed dictionary's when it is empty | no: route `none` |
| `host.returned_block` | `ReturnedBlock` settles the exported words (`returned_discharged`) | none | the external recipient checks the sixteen words | no: no check |
| `host.cheatcode` | `CheatcodeAnswered` on the logged records gives `hostMeaning` (`host_discharged`) | `cheatcodes`: which cheatcodes ran, under the test profile | `CheatcodeAnswered`, over an opaque relation | never: test host only |
| `air.range_check` | `RcAir` with its two companion premises closes the range rows of a passing range-segment verdict (`check_rc`) | `final_stack`, `secure_runner`, `range_check_recompute`, on every run that uses the builtin | `RcAir` with its companion premises, for the top-level entry only | no: route `none` |
| `alloc.segments` | `AllocatorContract` gives freshness at every `into_box`, `array_new` and `blake2s` output write (`Memory.writes_sound`) | `segments_disjoint`, `segment_allocations`, on every run. The relocation, register and read-coverage clauses are not checked | `AllocatorContract` | no: route `none` |
| `alloc.provenance` | `SegmentProvenance` with `AllocatorContract` gives freshness at every `array_append` store of a program that passes the append check (`Memory.memory_sound`) | none | `SegmentProvenance`. No check follows the pointers derived from an allocation | no: no check |
| `alloc.entry` | `EntryContract` with the two memory contracts gives freshness at every `array_append` store of a program that passes the calls check (`Memory.calls_sound`) | none | `EntryContract`. A separate test decides it on the recorded corpus runs, whose entries receive no array | no: no check |
| `arena.validated` | `ArenaCondition` gives one ledger that explains every dictionary statement of a returning run, or an ill-typed execution (`Dictionaries.run_sound`) | none | `ArenaCondition`: the caller runs the arena check. A separate test decides it on the seven dictionary programs' runs behind the wrapper | no: no check |
| `starknet_os.syscall_gas` | `SyscallGasHost` with the entry bound gives the gas composition of programs with syscalls (`Composed.discharges`) | `syscall_gas`, on every run with a logged syscall | `SyscallGasHost` | no: route `none` |
| `runtime.segment_arena_gas` | `ArenaHost` with the entry bound gives the gas composition of programs with dictionaries (`Composed.discharges`) | none | `ArenaHost`. It describes the validated table, which the pinned runner does not produce: its runs with adjacent dictionaries do not satisfy it | no: no check |

An id with no check is listed in the report as skipped on every execution
that uses it (`no-runtime-check`), so it cannot qualify. `external_dictionary`
has no production contract: `runtime.dict_access` was retired because a
per-access premise does not give read-after-write consistency. Its lines
close only when `--assume` names `arena.validated`, a premise about the
whole run that the caller must meet. `host.returned_block` is an obligation on
whoever calls the entry, not a property of the Cairo runtime, and no run
of the program can check it. It is therefore a caller requirement and
not a production contract. The lines that rest on it (`word settlement`,
`deferred` and `external_boxed_guarantee` of a word-exporting entry) stay
open in the all-contracts view, and the gate names the program routes.

Historical: open lines of the contract branch alone, before the merges that
added the later discharges. The totals of 23 December 2026 are in
[release status](release-status.md). Only the first column is the release
criterion:

| Version | No contracts (default) | Qualified only | All contracts (production) | Test host |
|---------|------------------------|----------------|----------------------------|-----------|
| 2.22.0 | 1,253 | 1,201 | 1,087 | 1,085 |

The four ids that branch added lower the production view by 48 lines
and change neither the default nor the qualified view. The
121 `missing bridge` lines belong to no version and are open in every
view.

**Cross-branch mirrors.** While the contracts lived on separate branches,
`Trust/Qualify/` restated them. The restatements are gone: each theorem
below is about the declared contract itself.

| Contract | File | Proved |
|---|---|---|
| `Refine.RcSegment` (premise of the range-check theorems) | [`Qualify/RangeCheck.lean`](../../spec/HairyCairoSpec/Trust/Qualify/RangeCheck.lean) | `rc_of_valid`: the 128-bit model rule over `n` rows below `2^64` gives the segment to `start + n`; `le` is free |
| `starknet_os.syscall_gas` (`Gas.SyscallGasHost`) | [`Qualify/Syscall.lean`](../../spec/HairyCairoSpec/Trust/Qualify/Syscall.lean) | `syscallGasHost_of_gas`: `Trust.SyscallGas` at the System pointer of every reached invocation gives the host contract. An implication, not an equivalence |
| `runtime.builtin_costs` (`Trust.BuiltinCosts`) | [`Qualify/Footer.lean`](../../spec/HairyCairoSpec/Trust/Qualify/Footer.lean) | `tokenSum_le_cap`: the run's priced token wallet is at most the sum the gas composition checks. `costs_iff`: the contract is the price bound and the presence of the pointer word. With `ProgramTail`: `price_lt`, `footer_pointer`, `footer_ret` |
| `alloc.segments` (`Trust.AllocatorContract`) | [`Qualify/Alloc.lean`](../../spec/HairyCairoSpec/Trust/Qualify/Alloc.lean) | `allocMinimal_of_contract`: the contract implies its eight allocation fields over an abstract trace, makers included. The model has no `AllocSegment` hint, so no model theorem implies them |
| `runtime.segment_arena_gas` (`Gas.ArenaHost`) | [`Qualify/Arena.lean`](../../spec/HairyCairoSpec/Trust/Qualify/Arena.lean) | `arenaFresh_of_valid`: with the counter bounds, a validated table gives `Trust.ArenaFresh` |

Minimisation findings:

* `runtime.ec_init_alloc`. An earlier row rested on a guard that was
  `True` and did not use `EcInitAlloc`. The row now asserts
  `Host.EcHolds`, whose last part uses both conjuncts of the contract.
  Everything about a single invocation is proved without it:
  `Host.ec_init_discharged` shows that at an `ec_state_init` statement
  `strictMeaning` is the registry relation and `hostMeaning` is the same
  statement for every host answer. Only the disjointness of the boxes of
  different invocations is conditional. No later theorem uses that part
  yet. The id stays opt-in: an unconditional discharge of
  `external_random` would have to drop the disjointness claim, which is
  for the maintainer to decide.
* `air.add_mod`, `air.mul_mod`. `Circuit.Equation` no longer requires
  the output operand to be `Small` (`LimbCells` instead of `LimbValue`):
  no consumer used it. The left operand keeps `Small`
  (`Failure.invalid` needs it for `Strict.lt`), and so does the right
  operand, which `Failure.invalid` and `failed_gate` return.
* `runtime.builtin_costs`. `guarded_prices` uses only the bound. The
  first conjunct, that the pointer word is present, has no consumer yet.
* `starknet_os.program_tail`, `starknet_os.syscall_io`, `host.cheatcode`
  are already minimal: each conjunct is consumed by its discharge.
  `AirContract` is unchanged. Two statements remain hypotheses, not
  proved: that `SyscallIo` reduces to the response shape, and the
  `c · width < PRIME` caveat above.

`SyscallGas` (`starknet_os.syscall_gas`) is defined in the same module
as shared vocabulary. `syscall_contract` proves
`SyscallIo ∧ SyscallGas → SystemCall.Contract` for the handler
`syscallHandler`, so `syscall_result` and `Host.guarded_syscall_gas` apply
once both are assumed. In the merged policy the id
`starknet_os.syscall_gas` is declared once, bound to the gas composition's
`Gas.SyscallGasHost` (see the opt-in table above and
STARKNET-SYSCALL-GAS-HOST below); `syscallGasHost_of_gas` relates the
two.

Dictionary, price and returned-block contracts are stated in
[`Trust/Runtime.lean`](../../spec/HairyCairoSpec/Trust/Runtime.lean). The
first three reuse `Host.guard_lift` and `host_discharged`: each
`felt252_dict_new`, `felt252_dict_squash` and `get_builtin_costs`
invocation the run performed is strengthened with its contract over that
record's actual inputs and outputs. The per-site consequences are proved:
`guarded_dict_new` (`Allocation.fresh`), `guarded_squash`
(`dict_squash_correct`, given the range-check interval and the counter
bound) and `guarded_prices`. A row asserts only the guarded semantics at
its site (`Host.SiteHolds`); the per-site consequences are separate
theorems, so a row is exactly as meaningful as its guard.
`host.returned_block` rests on `returned_discharged`, which applies
`check_settles` on the `checkComplete` acceptance: at an exported word
producer, a returning run whose direct recipient checks the returned box
is an execution of `arithmeticMeaning`, where the producer has the
canonical word relation.

| Id | Scopes | Interface | Contract |
|----|--------|-----------|----------|
| `runtime.segment_arena` | `external_arena` | Segment arena at `felt252_dict_new` | At each logged allocation, the arena's counts and next info slot fit without wrapping, finalization does not exceed allocation, and a slot whose start a later slot shares is an empty segment (`ArenaFresh`, the lift of `ArenaContract`) |
| `runtime.dict_squash` | `external_squash` | Runner pointers at `felt252_dict_squash` | At each logged squash, the range-check, arena, input and output pointers are below `2^64`, the input is the arena slot whose index the squash stored, and no other nonempty slot ends at the squashed pointer unless that slot is empty (`SquashRuntime`). The range-check interval is not stated here and has no `range_check` row, so the gate keeps the `external_squash` line open under every policy (below). Squash gas, its refund and the counter bound are part of the gas composition |
| `runtime.builtin_costs` | `runtime_table` | Runner `BuiltinCosts` table | The runner stores the price pointer after its RET and every price slot is below `Price.cap = 2^32` (`BuiltinCosts`), the bound the gas composition checks entries against. Table contents beyond the bound, priced withdrawals and refunds are not stated |
| `host.returned_block` | `deferred`, `external_boxed_guarantee` | Direct recipient of a returned word block | The recipient of the box a word-exporting entry returns checks its sixteen words below `2^32` (`ReturnedBlock`, `Boxed.Checked`). Callers inside the program discharge it from their BLAKE consumer. The release gate also closes that producer's `word settlement` line under this id only. A caller requirement: `--assume-all` does not include it |

**Empty dictionaries.** Both dictionary contracts are stated over the
relocated heap, where an empty segment has the base of the next one.
A run that creates four dictionaries and uses only the third has the
slots `(758, 758)`, `(758, 758)`, `(758, 764)` and `(764, 764)`. The
first versions of these contracts required distinct starts and one start
per end. Ordinary runs like this one refute both
(`HostTests.empties_refute_distinct_starts`), so their rows said nothing
about such runs. No corpus program showed it. The current statements hold
in that heap (`HostTests.empties_arena`, `HostTests.empties_squash`), and
overlapping nonempty segments still refute them
(`HostTests.arena_refutes_aliases`, `HostTests.squash_refutes_overlap`).
Every contract run repeats the program
[`empty-dictionaries`](../../conformance/regressions/empty-dictionaries/program.cairo)
on the pinned VM and requires both checks to pass.

The corrected squash contract is weaker in one respect. A relocated heap
does not record which segment a pointer came from. If the stored index
selects an empty slot, a nonempty dictionary may end at the same address,
and the contract does not exclude that this one was meant
(`HostTests.empties_do_not_identify`). The check `dictionary_squash`
compares the segments before relocation and refuses it on the tested
runs. For other runs it is assumed, and closing it in the model needs the
same link from access to segment as `external_dictionary`.

No contract is declared for `external_dictionary`, so those lines stay
open under every policy. A per-access premise (`∃ before after,
Dictionary.Contract …` at each entry get or finalize) lets every access
choose its own history start, so a read that ignores an earlier write to
its key still satisfies it (`HostTests.per_access_admits_stale_read`).
Closing the scope needs one history per dictionary segment, anchored at
the arena start and linked to the segment later squashed, from which
`Squash.core_summary` and `Squash.contract_at` already give the history.

The price bound has one definition, `Sierra.Price.cap = 2^32`. The
contract and the gas composition's entry check both use it.
`Trust.tokenSum_le_cap` proves that under `BuiltinCosts` a token wallet
priced from the runner's table costs no more than the checked sum, and
`HostTests.price_cap_agrees` applies it to every entry of a composed
program.
`REFERENCE_CONTRACTS` and `NATIVE_CONTRACTS` are recorded by
`tools/check_automatic_coverage.py --record-contract-pins`.

The Lean contract each id declares in `tools/trust-policy.json`:
`Trust.AirContract` for the seven `air.*` ids above, `Trust.ProgramTail`,
`Trust.SyscallIo`, `Trust.EcInitAlloc`, `Trust.CheatcodeAnswered`,
`Trust.ArenaFresh`, `Trust.SquashRuntime`,
`Trust.BuiltinCosts` and `Trust.ReturnedBlock`, in table order.

Not in any contract of this table: syscall gas (`starknet_os.syscall_gas`,
declared with the gas composition above, which composes with
`starknet_os.syscall_io`), the
squash gas loop, priced withdrawals and refunds, and the contents of the
runtime price table beyond the bound in `runtime.builtin_costs`.

### Range-check cells per path

The builtin checks the cells below the pointer an execution returns and
nothing above it. A branch that hands on fewer cells than another branch
of the same libfunc therefore must not rely on the extra ones.
`Compiled.rcUses` is a path-dependent count (`RcUses`): fixed, or selected
by whether one entry-frame cell is zero. `RcHyp`, the premise of every
libfunc refinement theorem, covers only the cells of the path the memory
selects, so each theorem below is proved without the cells of the other
arm. No assumption is added: the premise of `check_sound` became weaker.

| Libfunc | Tested cell | Zero | Nonzero |
|---|---|---|---|
| `u128s_from_felt252` | `[ap + 0]` | 3 (split) | 1 (fits) |
| `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64` `_try_from_felt252` | `[ap + 0]` | 3 (rejected) | 2 (accepted) |
| `i128_try_from_felt252` | `[ap + 0]` | 3 (rejected) | 1 (accepted) |
| `downcast` from felt252 | `[ap + 0]` | 3 (rejected) | 2 (accepted) |
| `downcast` with both bounds checked | `[ap + 0]` | 1 (rejected) | 2 (accepted) |
| `i8` to `i64` `_overflowing_add_impl`, `_overflowing_sub_impl` | `[ap + 1]` | 1 (overflow) | 2 (in range) |
| `u256_guarantee_inv_mod_n` | `[ap + 0]` | 9 (inverse) | 7 (no inverse) |
| `ec_point_from_x_nz` | `[ap + 6]` | 3 (point) | 0 (no point) |

In every row the count equals the advance of the pointer on that branch.
The segment check does not trust the table. `exitsOf` walks the code and
records the outcome of each conditional jump, `usesOn_sound` bounds the
run's count by the count of its path, and `rcCarOk` refuses an exit whose
pointer does not cover that count. An exit that does not settle the test
counts the larger arm. The walk ends only at an assertion
`[a] = [a] + n` with `n ≠ 0`, which no memory satisfies (`stuck_sound`).

### Range-check cells of a dictionary squash

`felt252_dict_squash` loops over the accesses of each key and recurses
over the distinct keys, so its pointer advance and its `ap` change depend
on the data. `exitsOf` refuses its code. The segment check follows it by a
separate law in [`RcLoop.lean`](../../spec/HairyCairoSpec/Refine/RcLoop.lean).

- `squashOf` compares the code, instruction by instruction, with the four
  pushes and the checked 180-word body. The libfunc's name plays no part.
- `squash_pointer` holds for every run through that code: it leaves at the
  end of the code in the same frame, and the pointer in `[ap - 5]` has
  advanced by at least two cells and by at most one per VM step. The proof
  assumes no range check, no hint and nothing about the dictionary.
- `rcSquashOk` requires the carrier to enter in the squash's own
  range-check buffer and to leave in `[ap - 5]`. The next statement may
  claim no `ap - fp` offset.

The squash is not a range-check site: it has no `range_check` row, and the
`external_squash` row stays open under every policy. That row covers its
range checks together with the arena, address and gas conditions. The
range checks it needs are those between the received and the returned
pointer (`Conditions.valid`), so it relies on no cell past the pointer it
hands on. `squash_checked` derives them from the segment, but no theorem
yet applies it at each squash a run reaches. The row of
`runtime.dict_squash` states only `SquashRuntime`, so it leaves these
range checks out. The receipt still shows that row, but the release gate
does not count it (`UNCOMPOSED` in `tools/check_release_coverage.py`).

The proof reads the loops off the run, so `V1.check_rc` now takes memory
to be total. `check_sound` already assumed this.

### Price authority

The verifier selects a local cost table, builtin token counts and,
where required, a constrained entry map for the intended release.
[Gas.solveMeta](../../checker/HairyCairoChecker/Gas/Solve.lean)
recomputes the wallet. A metered receipt also requires agreement with
the supplied metadata. The schedule, builtin prices and protocol rules
remain external authorities. The `gas_metadata`, `runtime_table` and
`runtime_return` scopes describe counter updates, runner-supplied tables
and runtime return steps. See [ADR 0021](../adr/0021-priced-gas.md).
Checking the wallet alone leaves OBL-LF-COST for actual branch resources.
Where an operation report's `gas_composition` receipt is discharged,
[Gas/Compose.lean](../../checker/HairyCairoChecker/Gas/Compose.lean)
discharges `gas_metadata` for the whole program. Its counters never wrap
and its modelled cost is paid for, under the priced entry precondition
`counter + wallet(entry) + Σ price · token_wallet(entry) < 2^64`, where
the builtin token prices are whatever the runtime `BuiltinCosts` table
holds ([Gas/Tokens.lean](../../spec/HairyCairoSpec/Gas/Tokens.lean)).
That bound is a premise about the run, not an assumption about the
table: the theorem holds for any prices, and the checker only verifies
that every entry satisfies it for all prices below `price_cap` (2^32,
`Sierra.Price.cap`).
Functions with a `BuiltinCosts` parameter also need that parameter to
hold the runner's table pointer at entry; inside the program the checker
tracks such variables itself. The theorem is stated at the Sierra
level (`strictMeaning`): it is not lifted through `Automatic.Run` to the
CASM entry state, so the receipt's precondition stays a premise about
the run, applied to the counter value the Sierra entry receives. A
discharged receipt also requires
[Gas/Tariff.lean](../../checker/HairyCairoChecker/Gas/Tariff.lean)
(`lf_cost` `ok`). It cites `Tariffed.total`: for every returning
execution from a function entry, `100 · steps + 70 · range checks +
Σ price · records + out` is at most the entry counter plus the priced
wallet, where each quantity is summed over the branches the execution
takes, callees included. Nothing about the program is assumed:

* **Range checks and builtin records are pointer advances.**
  [Gas/Pointers.lean](../../checker/HairyCairoChecker/Gas/Pointers.lean)
  follows the pointers of RangeCheck, Pedersen, Poseidon, Bitwise and
  EcOp from the function parameters of those declared Sierra types.
  `ptrMove_sound` proves from each implementation's Sierra relation how
  far it advances the pointer. The count charged must equal that advance.
  A pointer handed to any other implementation is refused, so a fragment
  without a range-check base, or a libfunc outside the token model, never
  receives one. A function returns its pointer advanced by exactly the
  cells counted (`Cursors.Sound.advance`). No other declared type may
  contain such a pointer, apart from an unwritten local (`barePointers`).
* **Holes.** Every stored local cell was reserved in its own frame
  (`Holes.Sound.balance`), so the bound carries no hole credit.
* **Calls.** `Tariffed.call` proves that the artifact's `call rel` and
  `ret` take one step each and that the call's row pays for both.

What remains external: the `Const` weights 100, 70 and 10 are upstream's
`ConstCost::cost`, and the builtin prices are the runtime table's. What
the theorem does not state is named in `lf_cost_scope`. It covers
returning executions, not prefixes or runs that never return. It sums a
proved step bound per branch (`Tariffed.within`) over a Sierra execution;
no Lean statement equates that sum with the step count of one whole CASM
run. Programs that declare builtins whose tokens are not priced here
(RangeCheck96, AddMod, MulMod) are refused. `System` and `SegmentArena`
are refused too, unless the receipt relies on their contracts below.

**STARKNET-SYSCALL-GAS-HOST (opt-in, off by default).** A syscall hands
the gas counter to the Starknet OS and reads back the gas the OS wrote.
Nothing in the VM proof bounds that value. The named host contract
`HairyCairoSpec.Gas.SyscallGasHost`
([Gas/Host.lean](../../spec/HairyCairoSpec/Gas/Host.lean)) states that,
at every syscall invocation that an execution reaches from the entry,
the record that invocation reads at the System pointer it passes has
response gas at most its request gas. Cells elsewhere in memory that
merely look like a request and a response are not constrained: the
predicate `SyscallGasHost P H entry V` quantifies over the reached
syscall statements of `P` and their own argument values, and the
ledger's `Sound` is indexed by the states reached from the entry so the
syscall's counter move is needed only there. The OS's execution of the syscall (steps,
builtins, protocol fee) is therefore paid out of the gas handed over,
and the counter never goes negative or grows. This is the only fact
about the handler the ledger uses. Replies, effects and the
`external_system` scope are unaffected and stay separate obligations.
The contract is a hypothesis of `Composed.discharges`, not an axiom. It
is required only when the composition domain contains a syscall. Such
a receipt has status `conditional-on-contracts` and names the
assumption in `host_assumption`, together with `host_predicate`,
`host_contract` and `host_sites`. The release gate does not count it
unless the trust policy names its id `starknet_os.syscall_gas`
(`--assume starknet_os.syscall_gas`, `HC_ASSUME=starknet_os.syscall_gas`;
see the opt-in contracts above). The gate reports those rows separately
whether or not the owner opts in. Rejecting the assumption needs no
rework: leave the id out.

**Gas reserves need no assumption.** The ledger keeps a live
`GasReserve` as a second account and bounds the counter plus the
reserve; `gas_reserve_create` and `gas_reserve_utilize` conserve that
total by their Sierra relations alone
([Gas/Reserve.lean](../../spec/HairyCairoSpec/Gas/Reserve.lean)).

**SEGMENT-ARENA-VALIDATED (opt-in, off by default).** Each
`felt252_dict_entry_get` prepays the squash of one record (5020: 46
steps and 6 range checks). `felt252_dict_squash` pays its work out of
that and refunds 4050 per repeated key. Which segment-arena row a squash
finalizes is the prover's choice, and the program checks only that the
row ends at the dictionary. A row with an earlier start would summarize,
and refund, records nobody paid for. The segment arena's validation,
which runs outside the program, excludes this. The named contract
`HairyCairoSpec.Gas.ArenaHost`
([Gas/Arena.lean](../../spec/HairyCairoSpec/Gas/Arena.lean)) states what
is relied on: there is a table whose rows each have a start at most
their end, with the next row starting one cell after, and every
`felt252_dict_new` and `felt252_dict_squash` that an execution reaches
from the entry uses a row of that table. Nothing else about the arena,
the dictionary's contents or its values is assumed. The scopes
`external_arena`, `external_squash` and `external_dictionary` are
unaffected and stay separate obligations. The contract is a hypothesis
of `Composed.discharges` and `Tariffed.total`, not an axiom, and is
required only when the composition domain has a dictionary statement
(allocation, entry access or squash). A program that only accesses a
dictionary parameter needs it too (`Composed.arena_of_access`): the
credit in its entry bound and in its returned value is read off the
table. Such a receipt has status `conditional-on-contracts` and
names the assumption in `arena_assumption`, with `arena_predicate`,
`arena_contract` and `arena_sites`, which the gate checks against the
program. The gate does not count it unless the trust policy names its id
`runtime.segment_arena_gas` (`--assume runtime.segment_arena_gas`,
`HC_ASSUME=runtime.segment_arena_gas`). A receipt that names both
contracts counts only when both ids are assumed. This id is separate
from `runtime.segment_arena` (`Trust.ArenaFresh`), which closes only
`external_arena` rows, and assuming one never counts the other's rows.
[`Trust/Qualify/Arena.lean`](../../spec/HairyCairoSpec/Trust/Qualify/Arena.lean)
relates them. A validated table gives the slot condition of `ArenaFresh`,
because its starts strictly increase. The counter bounds are not part of
`ArenaHost`, so `arenaFresh_of_valid` takes them as a premise. The
converse fails (`HostTests.empties_refute_gas_arena`).

**Which runs satisfy it.** `Arena.Valid` requires the next segment to
start one cell after the previous one ends. The segment arena's
validation arranges that. The pinned `cairo-lang-runner` does not run
it and lays segments out end to end, so the four-dictionary program of
the contract runs does not satisfy `ArenaHost`. A `gas_metadata` row
counted under this id says nothing about such a run. The id has no
runtime check and cannot qualify.

At a function that takes a `Felt252Dict` parameter, the entry bound also
contains the credit of that dictionary (`credit(entry)`: 5020 for each
record it already holds). That is a premise about the caller, stated in
the receipt's `precondition`.

### Upper limits for gas

`hc-check gas-limit` accepts proposed limits on top of an accepted composition. Its theorem
`HairyCairoChecker.Gas.Limit.Capped.sound`
([Gas/Limit.lean](../../checker/HairyCairoChecker/Gas/Limit.lean)) adds no contract. It uses the
two above, `STARKNET-SYSCALL-GAS-HOST` and `SEGMENT-ARENA-VALIDATED`, where the composition needs
them, and it holds for a run with exactly the listed builtin prices. It is about `strictMeaning`
and not about CASM, and no other receipt uses it. How often a loop repeats, how long an event is,
and what the protocol charges are not part of it. [`hc bound`](../bound.md) computes them, and its
report marks them so.

## 2.5 Hint constraints

Hairy found that a prover could change hint-supplied bits that no
constraint read. Here the refinement quantifies over the chosen memory.
An asserted arithmetic result must meet the proved relation for **every**
successful run satisfying its hypotheses. Some hints intentionally permit
multiple witnesses or involve the host contracts above. A hint citation
alone cannot establish uniqueness. The
[certificate obligations](04-certificates.md) and F-HINT negative
controls check that the submitted hint sites match their implementations.
