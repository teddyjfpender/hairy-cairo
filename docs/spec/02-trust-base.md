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
