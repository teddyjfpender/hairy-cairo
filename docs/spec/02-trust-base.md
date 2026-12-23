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

These are weaker contracts, not trusted assumptions. Each one is off by
default, and the default gate in
[check_release_coverage.py](../../tools/check_release_coverage.py) does not change.
When a policy is enabled with `--policy NAME`, the rows it discharges are
printed apart from the remaining issues. A run that passes only because of
a policy still exits nonzero.

| Policy | Contract read | Discharges | Status |
|--------|---------------|------------|--------|
| `typed-family` (`sierra=exact-up-to-allocation`) | The all-functions `exact-family` receipt of `Semantic.Accepted.sound`, on both routes. `semantic.verify` has already recomputed it. Every function has exactly one typed outcome, exact up to the address of its terminal allocation. | "incomplete typing" for programs on the outcome floor | Opt-in, needs an explicit release decision |
| relational (`safe-typed-returns`) | `SafeTypedReturns` in [AutomaticRelational.lean](../../spec/HairyCairoSpec/Refine/AutomaticRelational.lean): no ill-typed invocation, and every return meets its summary. It promises no return and no uniqueness. | Nothing yet | Specification only. The checker does not apply it, and there is no gate flag. |

A policy reads a receipt; it never creates one. `typed-family` refuses a
row unless the program has the family policy and neither route has a
refusal. A deterministic or unknown receipt does not count.
`SafeTypedReturns.of_total` shows that the deterministic contract implies
the relational one, so a relational acceptance is never the stronger claim.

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
The derived policy admits no backend proof scope (`Kind.required` is the
empty list), takes AP alignments from the kernel-checked certificate and
refuses any gas statement (OBL-SRC-META). Receipts carry
`source_model: "derived-core/v1"`. See
[automatic proofs](automatic-proofs.md#metered-derived-programs).

### Signed programs from generic laws (specification surface)

`i128_ops` is registered on 2.22.0 only, as the closed exact-source kind
`Kind.signed128`. Its meaning is
[SignedPrograms](../../spec/HairyCairoSpec/Source/SignedPrograms.lean): the
exact text, the closed caller's literals and their values under the existing
[SignedOps and SignedCast](../../spec/HairyCairoSpec/Source/SignedOps.lean)
semantics. These are trusted **specification**. No axiom, trusted assumption
or opt-in policy is added. The proofs are checked:
[SignedPair](../../checker/HairyCairoChecker/Source/SignedPair.lean) (all
ordered pairs of i128),
[SignedConv](../../checker/HairyCairoChecker/Source/SignedConv.lean) (every
field element, with the failure path's linear split supplied as witness atoms
and its facts proved) and a closed caller whose frame
[Composite](../../checker/HairyCairoChecker/Source/Composite.lean) only
proposes and `SymbolicTrace.verify` replays. Entry offsets are read from the
certificate and every range cursor is the fixed cell 4096 on both producer
routes. The policy, like the derived one, takes AP alignments from the
kernel-checked certificate; its permitted scopes are the five range-check
sites of each route, compared exactly with the receipt.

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

[Chapter 24](24-source-to-sierra.md) relates the bytes of a Cairo file to a Sierra program. Its claim
`Validated` adds no axiom, trusted assumption or opt-in policy. These definitions are trusted
**specification**, because an error in them changes the claim: `Call`, `declOf`, `userArgs`, `shown`,
`source`, `Link`, `selector`, `PanicWords`, `Reads`, `Follows`, `readable`, `Straight` and `Stops` in
[Claim.lean](../../checker/HairyCairoChecker/SourceSierra/Claim.lean), and `recorded` in
[Recorded.lean](../../checker/HairyCairoChecker/SourceSierra/Recorded.lean). `Stops` uses `Runs` in
[Length.lean](../../spec/HairyCairoSpec/SourceSierra/Length.lean). The claim also uses the
source semantics above and the accepted Sierra meaning (`strictMeaning`). For programs with a gas counter
every definition in [ClaimMetered.lean](../../checker/HairyCairoChecker/SourceSierra/ClaimMetered.lean) is
specification too, first of all `EndsMetered`. That claim does not say when a run is out of gas. If the
source has a loop or recursion, neither claim says that a Sierra run ends.

Two things stay with the reader of a claim. The table says which Sierra function belongs to which
source function, and the debug names that suggest it prove nothing. The exact words of a panic hold for
runs that record their array appends, and no theorem says yet that compiled code does. The composed
claims down to CASM hide the words.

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

### Opt-in trusted contracts

A trusted external contract never counts by default.
[`tools/trust-policy.json`](../../tools/trust-policy.json)
(`hc-trust-policy/v1`) declares each contract by a dotted id, pins the
hash of the Lean module that states it and enables none. The release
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

Every other declared id (the AIR, Starknet OS, runtime and host
contracts) has its row and its premises in the tables under
[AIR, Starknet OS, runtime and host contracts](#air-starknet-os-runtime-and-host-contracts)
below. `make audit-axioms` also checks every id against its Lean label
(`Kind.contractId`, `HostId.label`, `RangeContractId.label`,
`AllocatorId.label`, `GasContractId.label`) and the cited theorem.

| Id | Scopes | Contract | Premises, all assumed together |
|----|--------|----------|--------------------------------|
| `starknet_os.syscall_gas` | `gas_metadata` | `Gas.SyscallGasHost` ([`Gas/Host.lean`](../../spec/HairyCairoSpec/Gas/Host.lean)), a hypothesis of `Gas.Compose.Composed.discharges`; the receipt names it `STARKNET-SYSCALL-GAS-HOST` | (1) At every syscall invocation reached from the entry, the record read at the System pointer it passes has response gas at most its request gas, the OS's own cost paid from the gas handed over. (2) Used only by receipts with status `discharged-assuming-host`. (3) The receipt's priced entry bound holds |
| `alloc.segments` | `allocation` | `Trust.AllocatorContract` ([`Trust/Allocator.lean`](../../spec/HairyCairoSpec/Trust/Allocator.lean)), consumed by `V1.Write.program_write_fresh`; see the allocator contract below | The relocation, registers, bounded, allocations and heap clauses of the table below, assumed together for one trace |
| `air.range_check` | `range_check` | `V1.RcAir` ([`RcSound.lean`](../../checker/HairyCairoChecker/SierraCasm/RcSound.lean)), consumed by `V1.check_rc` | (1) `RcAir`: the received `RangeCheck` pointer `P` is below `2^64`; the returned `RangeCheck` pointer `Q` satisfies `P ≤ Q` and `Q < 2^64`; and every cell from `P` up to but excluding `Q` is below `2^128`. (2) The run has fewer than `2^64` steps (`hN`). (3) The code is loaded with `base + \|bytecode\| + 2^32 < 2^64` (`hbase`) |

**Scope of `air.range_check`.** The AIR constrains the range-check
builtin segment of the whole execution, from its base to the public
`stop_ptr`. That justifies `RcAir` only for the **top-level entry
function**, and only when the runner, Starknet OS or bootloader passes the
segment base as the received pointer and ties the pointer the entry
function returns in its `RangeCheck` slot to the public `stop_ptr`.
Instantiating `RcAir` for a non-entry function, or for a run in which the
returned pointer is not bound to `stop_ptr`, is not covered by the AIR or
by this policy. Premise (2) rests on the proof system's maximum trace
length, which is far below `2^64` steps. Premise (3) is a placement fact
that the loader must supply. The kernel's verdict and its open list are
the receipt field `range_segment` (`discharged`, `open_obligations`,
`theorem`, `receipt_theorem` and `assumption`, which names
`HairyCairoChecker.V1.RcAir`). With the policy off, every `range_check`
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
does not say that an accepted run exists.

These claims are also indexed by the gas cost table. The table fixes the
gas amounts of the source program, so the reader of a claim must supply
it, as for `hc-check --costs`. The amounts themselves are computed by the
checked solver (`Priced`). An artifact cannot propose them.

The end-to-end platform `direct` states clause (1) again as
[`EndToEnd.RangeRule`](../../spec/HairyCairoSpec/EndToEnd/Direct.lean), on the pointer cells named by
the entry convention. It is a clause of the platform's rules, so a claim on `direct` is conditional
on this contract, with all of its clauses. No release gate reads such a claim. The theorem for compiled
addition ([`Addition.endToEnd`](../../checker/HairyCairoChecker/EndToEnd/Addition.lean)) is one.

Such a claim also assumes that `Casm.Step` has every run that the AIR accepts. This is not proved: `Step`
has no successor for a wrapped address or a malformed instruction, and the AIR may have one
([chapter 19](19-end-to-end.md), section 19.7).

A claim about linked contracts ([`EndToEnd.Linked`](../../spec/HairyCairoSpec/EndToEnd/Link.lean)) is
about the `Host` it names: who runs a called contract, what the caller is told, and which writes
survive. That a real system behaves like this host is an assumption. No contract in this chapter covers
it, no such host is defined outside test data, and no receipt makes a linked claim.

### Allocator contract (`alloc.segments`, opt-in)

Freshness of heap writes is a property of the runner, not of the
compiled code: an allocation hint may return any pointer. The ownership
proofs therefore name one trusted premise,
[`Trust.AllocatorContract`](../../spec/HairyCairoSpec/Trust/Allocator.lean).
It is a Lean `Prop`, never postulated: every theorem that uses it takes
it as a hypothesis. It restates the Cairo VM segment model after
relocation for one trace:

| Clause | Statement |
|--------|-----------|
| relocation | Program, execution and builtin segments are consecutive from the address where the image is loaded. The image fits the program segment, the initial `fp` is in the execution segment, and the end of the runner segments (the floor) is below `2^64` |
| registers | Every cell a step addresses from `pc`, `ap` or `fp` is in the program or execution segment |
| bounded | Every cell a step reads, and the cell after it, is below `2^64` |
| allocations | Every step at an `AllocSegment` or immediate-size `AllocConstantSize` hint allocates a segment whose base is the value of the hint's destination (of exactly that size for `AllocConstantSize`), and every allocation is such a step |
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
neither an allocation nor on the explicit list of hints that create no
memory (dictionary allocation, system calls, cheatcodes, unknown text)
makes the derivation fail, because the heap clause would not hold for
memory such a hint creates.

For `AllocSegment` the clause is the VM's new-segment discipline. For
`AllocConstantSize`, which hands out chunks of one bump segment, the
freshness and heap clauses also say that no step reads past the end of
an earlier chunk. The contract does not record which addresses a pointer
derived from an `AllocSegment` base may reach (the provenance of
relocatable values); a proof that needs it must add it to this contract
under the same id.

What the contract supports is proved at each write site, not read off
the ledger of first accesses
([`Refine/OwnershipFresh.lean`](../../spec/HairyCairoSpec/Refine/OwnershipFresh.lean),
[`SierraCasm/OwnershipFresh.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipFresh.lean)):

| Write site | Freshness (`HeapFirst` at the store) | Premises |
|------------|--------------------------------------|----------|
| `into_box<n>`, `n > 0` | Proved at every store step (`AllocatorContract.intoBox_fresh`, `Fresh.box_fresh`, `Write.program_write_fresh`) | The contract, and the decidable artifact check `Fresh.boxOk` (the `AllocConstantSize { size: n, dst: [ap + 0] }` hint at the statement's first word, and the registry's code at that word) and `Write.verifyWrite` (below) |
| `array_new` | No store (`arrayNew_no_claim`); every step at it allocates a fresh, disjoint segment (`Write.program_write_fresh`) | The contract, and `Write.newOk` (the `AllocSegment { dst: [ap + 0] }` site at the statement's first word) |
| `array_append` | Proved only under `AppendProvenance` (`AllocatorContract.append_fresh`) | The contract and `AppendProvenance`, which is **open**: it is neither proved nor part of this contract |
| `blake2s` | Open | Its opcode extension reads and writes memory outside `Accesses` |

`AppendProvenance` states, at an `array_append` entry, that the end
pointer lies in one allocated segment with room for the stores, and that
no step since that allocation touched the segment at or beyond the end
pointer. The first part is the provenance of relocatable values, the
second Sierra's linear use of arrays. It fails as soon as an earlier step
read the cell the append stores (`AppendProvenance.not_of_read`). Until it
is discharged, array-ownership rows stay open.

`Fresh.box_fresh` quantifies over steps at a statement's first word. The
control-flow check `Flow.verifyFlow`
([`SierraCasm/OwnershipFlow.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipFlow.lean))
proves, without new trust, that every live step is at a listed
instruction start (relative jumps, `jnz` and `call` with immediate
targets, `ret` only at return statements, with a frame-chain invariant
whose saved return addresses are return sites of `call` entries). So no
heap access is made by executing an immediate slot
(`Flow.program_flow_sound`).

`Write.verifyWrite`
([`SierraCasm/OwnershipWrite.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipWrite.lean))
adds the guard check `guardOk`: every instruction of an `into_box` block
but the first is guarded, may be entered only by falling through from
the previous instruction, and is no jump, `jnz` or `call` target, no
`call` return site and no function entry. `back_step` and `chain` then
show that every step at the `j`-th store is `j` steps after a step at
the block's first word, so `Write.program_write_fresh` states freshness
at every store step, not only at entry. `verifyWrite` also refuses any
program with a `blake2s` instruction (`noBlake`), because `Accesses`
does not model the memory of that opcode extension. Controls:
`demo_guard`, `demo_guard_jump`, `demo_blake`.

The id `alloc.segments` follows the opt-in vocabulary of the trusted
contracts policy ([`tools/trust-policy.json`](../../tools/trust-policy.json),
format `hc-trust-policy/v1`, which declares the id, pins the contract
module by hash and enables nothing). The ownership receipt
(`hc-check/ownership/v2`) keeps `open: ["write freshness"]` and records
the contract in a separate `contract` field: the id, the premise
`HairyCairoSpec.Trust.AllocatorContract`, the theorem
`HairyCairoChecker.V1.Write.program_write_fresh`, `verified`
(`Write.contractOk`: the artifact's sites derive and `verifyWrite`
holds), the allocation sites and the `fresh` statements (every
`into_box` and `array_new`). It still lists `array_append provenance`
and `blake2s accesses` as open.

The release gate (`tools/check_release_coverage.py`) closes an
allocation line under the contract only when it is run with
`--assume alloc.segments` (`make production-preflight
HC_ASSUME=alloc.segments`), the receipt is verified, pinned and its
`fresh` list matches the statements, the contract is verified, its
sites equal the allocation hints recomputed from the reference CASM, and
the program has no `blake2s` statement. A line closes only when every
statement in it does. Array-ownership lines are never closed, because
`array_append` freshness depends on `AppendProvenance`. The default is
off. The gate always prints the open-line count with the policy off and
with the selected policy on.

Measured effect on Cairo 2.22.0 (coverage regenerated at c433e9c0, gate
views from `check_release_coverage.main` with the native replay step
omitted, since it is policy-independent): with the policy off, 161
allocation lines (reference 80, native 81) and 157 array-ownership lines
(78, 79), the same as before the contract. With `alloc.segments` on, 68
allocation lines (34, 34) and 157 array-ownership lines. Each route
still has 34 open allocation programs. 33 fail the ownership receipt
because they have unmodeled `[[c]+k]` sites (builtins, dictionaries,
syscalls, circuits, EC, blake2s) or data words after `ret`.
`debug_branch` stays open because its `AddTrace` and `DebugPrint` hints
are not on the allocator's list of hints that create no memory, so its
sites do not derive. Both refusals are deliberate and conservative.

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
row only under an explicit policy: `--assume ID[,ID]` or `--assume-all`
(`make … HC_ASSUME=ID,ID`). The default is off. The gate always prints
the open lines with the policy off and with the requested policy on. A
pass under a policy says `Coverage preflight passed under trusted
contracts: <ids>`. A line closes only when every statement of that
scope on that (version, case, route) is discharged, and a statement
counts only when all of its ids are assumed.
[`tools/trust-policy.json`](../../tools/trust-policy.json) declares the
ids and enables none. `make audit-axioms` checks it against the Lean
labels, the cited theorems, the hash of the contract module and the
table below.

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
the Starknet OS or of the test host, which is outside this branch.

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
| `starknet_os.program_tail` | `runtime_return` | Runner footer, RET half only | The word after the loaded bytecode is RET (`ProgramTail`). The builtin-costs pointer after it is not stated |
| `starknet_os.syscall_io` | `external_system` | Starknet OS syscall handler, gas excluded | Each logged request of `op` at System pointer `ptr` is answered with the transcript's flag and data, `io op ptr gas args`, for one opaque transcript per run (`SyscallIo`). The returned gas is free |
| `runtime.ec_init_alloc` | `external_random` | Runner allocation of `ec_state_init` boxes | The boxes the run's `ec_state_init` invocations returned, taken from the exact log `Host.Traced`, are below `2^64` and pairwise disjoint (`EcInitAlloc` over `Host.ecBoxes`, applied in `Host.EcHolds`). The sampled point is constrained in-model; its distribution is not claimed. Allocation freshness against other allocations belongs to the allocator contract of the ownership work |
| `host.cheatcode` | `external_cheatcode` | Test host | Each logged cheatcode record is a successful invocation of one fixed host relation (`CheatcodeAnswered`, the lift of `Cheatcode.Contract`) |

`SyscallGas` (`starknet_os.syscall_gas`) is defined in the same module
as shared vocabulary. `syscall_contract` proves
`SyscallIo ∧ SyscallGas → SystemCall.Contract` for the handler
`syscallHandler`, so `syscall_result` and `Host.guarded_syscall_gas` apply
once both are assumed. In the merged policy the id
`starknet_os.syscall_gas` is declared once, bound to the gas composition's
`Gas.SyscallGasHost` (see the opt-in table above and
STARKNET-SYSCALL-GAS-HOST below); no lemma relating `Trust.SyscallGas`
to `Gas.SyscallGasHost` is proved yet.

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
| `runtime.segment_arena` | `external_arena` | Segment arena at `felt252_dict_new` | At each logged allocation, the arena's counts and next info slot fit without wrapping, finalization does not exceed allocation, and allocated starts are distinct (`ArenaFresh`, the lift of `ArenaContract`) |
| `runtime.dict_squash` | `external_squash` | Runner pointers at `felt252_dict_squash` | At each logged squash, the range-check, arena, input and output pointers are below `2^64` and the input is the registered arena segment ending at the squashed pointer (`SquashRuntime`). The range-check interval stays in scope `range_check`, and squash gas, its refund and the counter bound belong to the gas branch |
| `runtime.builtin_costs` | `runtime_table` | Runner `BuiltinCosts` table | The runner stores the price pointer after its RET and every price slot is below `priceCap = 2^32` (`BuiltinCosts`), the same `price_cap` the gas branch checks entries against. Table contents beyond the bound, priced withdrawals and refunds are not stated |
| `host.returned_block` | `deferred`, `external_boxed_guarantee` | Direct recipient of a returned word block | The recipient of the box a word-exporting entry returns checks its sixteen words below `2^32` (`ReturnedBlock`, `Boxed.Checked`). Callers inside the program discharge it from their BLAKE consumer. The release gate also closes that producer's `word settlement` line under this id only |

No contract is declared for `external_dictionary`, so those lines stay
open under every policy. A per-access premise (`∃ before after,
Dictionary.Contract …` at each entry get or finalize) lets every access
choose its own history start, so a read that ignores an earlier write to
its key still satisfies it (`HostTests.per_access_admits_stale_read`).
Closing the scope needs one history per dictionary segment, anchored at
the arena start and linked to the segment later squashed, from which
`Squash.core_summary` and `Squash.contract_at` already give the history.

`priceCap = 2^32` in `Trust/Runtime.lean` and the gas composition's
`Gas.Compose.priceCap` are the same bound;
`HostTests.price_cap_agrees` fails the build if they diverge.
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
runtime price table (`runtime.builtin_costs`, whose bound is shared with
the gas branch).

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
that every entry satisfies it for all prices below `price_cap` (2^32).
Functions with a `BuiltinCosts` parameter also need that parameter to
hold the runner's table pointer at entry; inside the program the checker
tracks such variables itself. The theorem is stated at the Sierra
level (`strictMeaning`): it is not lifted through `Automatic.Run` to the
CASM entry state, so the receipt's precondition stays a premise about
the run, applied to the counter value the Sierra entry receives. A
discharged receipt also requires
[Gas/Tariff.lean](../../checker/HairyCairoChecker/Gas/Tariff.lean)
(`lf_cost` `ok`). Every branch of the domain, as compiled by the kernel,
fits the tariff in steps and in the advance of its declared range-check
pointer. Four residual inputs remain external. The `Const` weights 100,
70 and 10 are upstream's `ConstCost::cost`. A fragment that declares no
range-check base (and no range-check uses) is counted as consuming no
range checks; that it advances no range-check pointer it receives is
assumed, not proved (`lf_cost_scope`: "no range-check base: 0
assumed"). Every fragment whose soundness relies on range-check cells
declares a base. The next is the cost model's hole balance: holes
are charged at `alloc_local` and credited at `store_local`. The last is
the **token classification**. The composition charges one builtin token
instance for each builtin record libfunc (`pedersen`,
`hades_permutation`, `bitwise`, `u*_bitwise`, `ec_op`), and
`Tariffed.records` proves that each of these writes exactly one record.
That no *other* registry implementation writes Pedersen, Poseidon,
Bitwise or EcOp records is assumed from upstream's libfunc signatures,
not proved. The two implementations known to write such records outside
the model (`u128_byte_reverse`, `ec_state_add_mul`) are refused by a
fixed denylist, not by a generic check of which builtin pointers a
fragment advances. `TokAgree` only checks that the composition's token
fee and the kernel instance's token fee come from the same
implementation. The receipt names the range-check base, the hole balance
and the classification in `lf_cost_scope`.

How the pieces fit: `Tariffed.within` (a fragment branch's machine cost
is at most its ledger fee) and `Composed.discharges` (the ledger fees of
an execution are paid from the entry counter plus the wallet) are two
separate kernel-checked theorems that the receipt cites side by side.
No single Lean statement says that the total machine cost of an
execution is at most the entry counter plus the wallet. The
`function_call` row's charge of 200 (its `call` and the callee's `ret`)
is a decided condition on the solver's row, not a theorem. Programs that declare builtins whose tokens are not
priced here (RangeCheck96, AddMod, MulMod, SegmentArena) are refused.
`System` is refused too, unless the receipt relies on the host contract
below.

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
a receipt has status `discharged-assuming-host` and names the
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
Dictionary squashes remain refused: the refund bound by entry count in
[Gas/Squash.lean](../../spec/HairyCairoSpec/Gas/Squash.lean) is proved
but not yet composed.

## 2.5 Hint constraints

Hairy found that a prover could change hint-supplied bits that no
constraint read. Here the refinement quantifies over the chosen memory.
An asserted arithmetic result must meet the proved relation for **every**
successful run satisfying its hypotheses. Some hints intentionally permit
multiple witnesses or involve the host contracts above. A hint citation
alone cannot establish uniqueness. The
[certificate obligations](04-certificates.md) and F-HINT negative
controls check that the submitted hint sites match their implementations.
