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
a receipt has status `discharged-assuming-host` and names the
assumption in `host_assumption`, together with `host_predicate`,
`host_contract` and `host_sites`. The release gate does not count it
unless the owner passes `--accept-syscall-host`
(`HC_ACCEPT_SYSCALL_HOST=1`). The gate reports those rows separately
whether or not the owner opts in. Rejecting the assumption needs no
rework: leave the flag off.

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
required only when the composition domain allocates or squashes a
dictionary. Such a receipt has status `discharged-assuming-host` and
names the assumption in `arena_assumption`, with `arena_predicate`,
`arena_contract` and `arena_sites`, which the gate checks against the
program. The gate does not count it unless the owner passes
`--accept-segment-arena` (`HC_ACCEPT_SEGMENT_ARENA=1`). A receipt that
names both contracts counts only when both are accepted.

At a function that takes a `Felt252Dict` parameter, the entry bound also
contains the credit of that dictionary (`credit(entry)`: 5020 for each
record it already holds). That is a premise about the caller, stated in
the receipt's `precondition`.

## 2.5 Hint constraints

Hairy found that a prover could change hint-supplied bits that no
constraint read. Here the refinement quantifies over the chosen memory.
An asserted arithmetic result must meet the proved relation for **every**
successful run satisfying its hypotheses. Some hints intentionally permit
multiple witnesses or involve the host contracts above. A hint citation
alone cannot establish uniqueness. The
[certificate obligations](04-certificates.md) and F-HINT negative
controls check that the submitted hint sites match their implementations.
