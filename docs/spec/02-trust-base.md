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
| `external_arena`, `external_dictionary`, `external_squash` | Arena counters and distinct starts, contiguous consistent accesses, squash address, gas, registration and range-check bounds |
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

## 2.5 Hint constraints

Hairy found that a prover could change hint-supplied bits that no
constraint read. Here the refinement quantifies over the chosen memory.
An asserted arithmetic result must meet the proved relation for **every**
successful run satisfying its hypotheses. Some hints intentionally permit
multiple witnesses or involve the host contracts above. A hint citation
alone cannot establish uniqueness. The
[certificate obligations](04-certificates.md) and F-HINT negative
controls check that the submitted hint sites match their implementations.
