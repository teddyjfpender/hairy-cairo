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

| Id | Scopes | Contract | Premises, all assumed together |
|----|--------|----------|--------------------------------|
| `starknet_os.syscall_gas` | `gas_metadata` | `Gas.SyscallGasHost` ([`Gas/Host.lean`](../../spec/HairyCairoSpec/Gas/Host.lean)), a hypothesis of `Gas.Compose.Composed.discharges`; the receipt names it `STARKNET-SYSCALL-GAS-HOST` | (1) At every System record the caller wrote, the handler's response gas is at most its request gas, the OS's own cost paid from the gas handed over. (2) Used only by receipts with status `discharged-assuming-host`. (3) The receipt's priced entry bound holds |
| `alloc.segments` | `allocation` | `Trust.AllocatorContract` ([`Trust/Allocator.lean`](../../spec/HairyCairoSpec/Trust/Allocator.lean)), consumed by `V1.Write.program_write_fresh`; see the allocator contract below | The relocation, registers, bounded, allocations and heap clauses of the table below, assumed together for one trace |
| `air.range_check` | `range_check` | `V1.RcAir` ([`RcSound.lean`](../../checker/HairyCairoChecker/SierraCasm/RcSound.lean)), consumed by `V1.check_rc` | (1) `RcAir`: the received `RangeCheck` pointer `P` is below `2^64` and every cell from `P` to the returned `RangeCheck` pointer is below `2^128`. (2) The run has fewer than `2^64` steps (`hN`). (3) The code is loaded with `base + \|bytecode\| + 2^32 < 2^64` (`hbase`) |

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
tracks such variables itself. A discharged receipt also requires
[Gas/Tariff.lean](../../checker/HairyCairoChecker/Gas/Tariff.lean)
(`lf_cost` `ok`). Every branch of the domain, as compiled by the kernel,
fits the tariff in steps and range checks. Three residual inputs remain
external. The `Const` weights 100, 70 and 10 are upstream's
`ConstCost::cost`. The second is the cost model's hole balance: holes
are charged at `alloc_local` and credited at `store_local`. The third is
the **token classification**. The composition charges one builtin token
instance for each builtin record libfunc (`pedersen`,
`hades_permutation`, `bitwise`, `u*_bitwise`, `ec_op`), and
`Tariffed.records` proves that each of these writes exactly one record.
That no *other* registry implementation writes Pedersen, Poseidon,
Bitwise or EcOp records is assumed from upstream's libfunc signatures,
not proved. The two implementations known to write such records outside
the model (`u128_byte_reverse`, `ec_state_add_mul`) are refused. The
receipt names the hole balance and the classification in
`lf_cost_scope`. Programs that declare builtins whose tokens are not
priced here (RangeCheck96, AddMod, MulMod, SegmentArena) are refused.
`System` is refused too, unless the receipt relies on the host contract
below.

**STARKNET-SYSCALL-GAS-HOST (opt-in, off by default).** A syscall hands
the gas counter to the Starknet OS and reads back the gas the OS wrote.
Nothing in the VM proof bounds that value. The named host contract
`HairyCairoSpec.Gas.SyscallGasHost`
([Gas/Host.lean](../../spec/HairyCairoSpec/Gas/Host.lean)) states that,
at every System record the caller wrote, the response gas does not
exceed the request gas. The OS's execution of the syscall (steps,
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
