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
| `external_arena`, `external_dictionary`, `external_squash` | Arena counters, distinct starts and the link from each dictionary to its own arena entry (distinct starts alone are not enough, see [below](#honest-runs-and-accepted-executions)), contiguous consistent accesses, squash address, gas, registration and range-check bounds |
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
| `alloc.segments` | `allocation` | `Trust.AllocatorContract` ([`Trust/Allocator.lean`](../../spec/HairyCairoSpec/Trust/Allocator.lean)), consumed by `V1.Memory.writes_sound` ([`OwnershipMemory.lean`](../../checker/HairyCairoChecker/SierraCasm/OwnershipMemory.lean)); see the allocator contract below | The relocation, registers, bounded, allocations and heap clauses of the table below, assumed together for one trace |
| `alloc.provenance` | `array ownership` | `Trust.SegmentProvenance` ([`Trust/Provenance.lean`](../../spec/HairyCairoSpec/Trust/Provenance.lean)), consumed by `V1.Memory.memory_sound`; counts only with `alloc.segments` | Every cell a step reads through a pointer derived from an `AllocSegment` base lies in that segment |
| `alloc.entry` | `array ownership` | `Trust.EntryContract` ([`Trust/Entry.lean`](../../spec/HairyCairoSpec/Trust/Entry.lean)), consumed by `V1.Memory.calls_sound`; counts only with both ids above | The clauses `count`, `prior`, `apart`, `ends`, `held`, `arrays`, `opened` and `others` of [the entry contract](#arrays-that-cross-calls-allocentry-opt-in) |
| `arena.validated` | `external_arena`, `external_dictionary`, `external_squash` | `Trust.ArenaCondition` ([`Trust/Arena.lean`](../../spec/HairyCairoSpec/Trust/Arena.lean)), consumed by `V1.Dictionaries.run_sound` | The clauses `field`, `opened`, `accepted` and `real` of [the arena condition](#whole-runs-with-dictionaries-arenavalidated-opt-in) |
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
does not say that an accepted run exists. `Passes.exactWords` compares
the words, for the programs of section 21.13, with no further premise
on the run.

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
format `hc-trust-policy/v1`, which declares the id and enables nothing). The
policy pins by hash all 26 modules that fix the meaning of the declared premises and
of the functions that read their sites and makers from an artifact.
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

The measured effect is in the table under the append check below.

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

Measured on both releases with `hc-check/ownership/v8` receipts (coverage regenerated with this checker, gate
views from `check_release_coverage.gaps_both`, so without the
policy-independent native replay step). Line counts are totals, with the
reference and native routes in parentheses:

| Release | Policy | Allocation lines | Array-ownership lines | All open lines |
|---------|--------|------------------|-----------------------|----------------|
| 2.22.0 | off (default) | 161 (80, 81) | 157 (78, 79) | 1281 |
| 2.22.0 | `alloc.segments` | 0 | 157 (78, 79) | 1120 |
| 2.22.0 | `alloc.provenance` alone | 161 (80, 81) | 157 (78, 79) | 1281 |
| 2.22.0 | both | 0 | 22 (11, 11) | 985 |
| 2.22.0 | both and `alloc.entry` (below) | 0 | 0 | 963 |
| 2.19.6 | off (default) | 161 (80, 81) | 157 (78, 79) | 1289 |
| 2.19.6 | `alloc.segments` | 16 (8, 8) | 157 (78, 79) | 1144 |
| 2.19.6 | `alloc.provenance` alone | 161 (80, 81) | 157 (78, 79) | 1289 |
| 2.19.6 | both | 16 (8, 8) | 30 (15, 15) | 1017 |
| 2.19.6 | both and `alloc.entry` (below) | 16 (8, 8) | 16 (8, 8) | 1003 |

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

**Measured.** On 2.22.0 the 22 array-ownership lines that the two other memory
ids leave open (11 programs on each route) close under all three, and no
array-ownership line is left. No other line changes, and with any of the three
ids off the counts are those without `alloc.entry`. On 2.19.6 the 30 lines become 16:
8 programs on each route (`boxes_spans`, `byte_array`, `bytes31_ops`,
`enum_payloads`, `match_enum`, `panic_message`, `sha512_block`,
`snapshots_bytes31`) already fail `Write.contractOk`, so their allocation
lines stay open too. The counts are in the tables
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
  premises of the backend theorem.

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
`Squash.Registered`, the link from a dictionary to its own arena entry
(`dict_unregistered`). It is part of the scopes `external_arena`,
`external_dictionary` and `external_squash`. They stay external by default and
under both memory contracts. Only the opt-in `arena.validated`, which is off by
default, closes them, for runs that meet `ArenaCondition` (see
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
verified. No other id closes them, and this id closes nothing else. It is off
by default.

The name `SEGMENT-ARENA-VALIDATED` says less than the premise. The wrapper's check
gives `accepted` and nothing else. The field `assumes` therefore lists every clause,
with the bounds of `real`, and `tools/check_trust_policy.lean` compares the names
with the fields of `ArenaCondition`. The gate prints the list whenever the id is on.

The name is that of the condition on the
`codex/gas-composition` branch. The id differs from `runtime.segment_arena` and
`runtime.dict_squash` of `codex/contract-qualification` on purpose: those
premises assume more, for example that each squash uses a row of a validated
table. When the branches meet, one id must not stand for both.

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

Measured on both releases (coverage regenerated with this checker, gate views
from `gaps_both`, so without the native replay step). The field is verified for
all 7 programs with dictionaries, on both routes and both releases:
`account_multisig`, `dict_entries`, `dict_entry`, `dict_felt`,
`erc20_allowance`, `erc20_transfer`, `tx_nonce_hash`. Totals have the reference
and native routes in parentheses. Dictionary lines are the three scopes above.

| Policy | 2.22.0 dictionary lines | 2.22.0 all open lines | 2.19.6 dictionary lines | 2.19.6 all open lines |
|--------|-------------------------|-----------------------|-------------------------|-----------------------|
| off (default) | 42 (21, 21) | 1281 (386, 388) | 42 (21, 21) | 1289 (390, 392) |
| `alloc.segments` | 42 (21, 21) | 1120 (306, 307) | 42 (21, 21) | 1144 (318, 319) |
| `alloc.provenance` | 42 (21, 21) | 1281 (386, 388) | 42 (21, 21) | 1289 (390, 392) |
| `arena.validated` | 0 | 1239 (365, 367) | 0 | 1247 (369, 371) |
| `alloc.segments`, `alloc.provenance` | 42 (21, 21) | 985 (239, 239) | 42 (21, 21) | 1017 (255, 255) |
| `alloc.segments`, `arena.validated` | 0 | 1078 (285, 286) | 0 | 1102 (297, 298) |
| `alloc.provenance`, `arena.validated` | 0 | 1239 (365, 367) | 0 | 1247 (369, 371) |
| `alloc.segments`, `alloc.provenance`, `arena.validated` | 0 | 943 (218, 218) | 0 | 975 (234, 234) |
| `alloc.entry` | 42 (21, 21) | 1281 (386, 388) | 42 (21, 21) | 1289 (390, 392) |
| `alloc.segments`, `alloc.entry` | 42 (21, 21) | 1120 (306, 307) | 42 (21, 21) | 1144 (318, 319) |
| `alloc.provenance`, `alloc.entry` | 42 (21, 21) | 1281 (386, 388) | 42 (21, 21) | 1289 (390, 392) |
| `alloc.segments`, `alloc.provenance`, `alloc.entry` | 42 (21, 21) | 963 (228, 228) | 42 (21, 21) | 1003 (248, 248) |
| `alloc.entry`, `arena.validated` | 0 | 1239 (365, 367) | 0 | 1247 (369, 371) |
| `alloc.segments`, `alloc.entry`, `arena.validated` | 0 | 1078 (285, 286) | 0 | 1102 (297, 298) |
| `alloc.provenance`, `alloc.entry`, `arena.validated` | 0 | 1239 (365, 367) | 0 | 1247 (369, 371) |
| all four | 0 | 921 (207, 207) | 0 | 961 (227, 227) |

The totals include lines of a program that belong to no route, such as a missing
paired source proof, and lines that the route figures leave out (uncovered
invocations, word settlement and whole-program semantic typing), so they exceed
the sum of the routes. `alloc.entry` changes a view only together with both
other memory ids. The gate prints 121
more lines without a release prefix, in every view: libfunc families whose
evidence is missing, for example `array_get: missing bridge`. They are in
neither release's column. With them the gate has 2691 open lines with every
policy off, 2607 under `arena.validated`, 2123 under the first two memory ids,
2087 with `alloc.entry` as well, and 2003 under all four.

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
