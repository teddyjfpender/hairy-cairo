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
`--policy NAME` enables it. A switch that accepts trusted external
contracts, including one that accepts all of them, must not enable a weaker
contract: it changes what is claimed, not what is assumed. When a policy is
enabled, the rows it discharges are printed apart from the remaining issues.
A run that passes only because of a policy still exits nonzero.

| Policy | Contract read | Discharges | Status |
|--------|---------------|------------|--------|
| `typed-family` (`exactness=exact-up-to-allocation`) | The `exactness` field of the all-functions semantic receipt, on both routes. | "incomplete typing" for programs on the outcome floor, and for a typed program whose native route is only exact up to allocation | Adopted as opt-in, off by default |
| relational (`safe-typed-returns`) | `SafeTypedReturns` in [AutomaticRelational.lean](../../spec/HairyCairoSpec/Refine/AutomaticRelational.lean): no ill-typed invocation, and every return meets its summary. It promises no return and no uniqueness. | Nothing yet | Specification only. The checker does not apply it, and there is no gate flag. |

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
address of the terminal panic allocation is free.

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
[AutomaticOutcome.lean](../../checker/HairyCairoChecker/SierraCasm/AutomaticOutcome.lean)
recognises a panic result by a debug name starting with
`core::panics::PanicResult::<`, whose Starknet Keccak must equal the declared
identifier. This assumes that no user crate can declare that path. The
checker does not prove it, because Sierra does not record which crate
declared a type. If it failed, a user enum could be labelled as a core panic
result. The structure and value claims would still hold, because no proof
reads the name. The layout is diagnostic only: `Semantic.check` never accepts
through it, so no `exactness` value depends on this today. The named layouts
used for acceptance compare fixed identifiers of the same core paths, so
their nominal reading of a panic result rests on the same naming rule.
Admitting the type-driven layout as a policy must restate this assumption.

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
