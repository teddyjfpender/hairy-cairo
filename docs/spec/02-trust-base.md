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

#### Opt-in trusted contracts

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

Two caveats apply to all AIR rows. The instance count `c` is identified
with the AIR's stop index only modulo the field, so it assumes
`c · width < PRIME`. Pedersen, Poseidon and EC-op stay uninterpreted, so
a discharge proves that every site computes the same fixed function of
its actual input cells. It does not prove a particular hash.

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
For the other three ids, `host_discharged` rests on `Host.guard_lift`,
proved by induction on `Returns` with no checker test: every returning
execution of `strictMeaning` logs exactly the host invocations it
performed, with their actual inputs and outputs, and is an execution of
`hostMeaning` once those invocations satisfy their contract. The
contracts therefore never constrain memory the run did not use as a
request. Executions that end in an ill-typed invocation are not lifted,
and the System pointer itself is not tracked by provenance: the contract
is applied to every syscall the run issues.

| Id | Scopes | Interface | Contract |
|----|--------|-----------|----------|
| `starknet_os.program_tail` | `runtime_return` | Runner footer, RET half only | The word after the loaded bytecode is RET (`ProgramTail`). The builtin-costs pointer after it is not stated |
| `starknet_os.syscall_io` | `external_system` | Starknet OS syscall handler, gas excluded | Each logged request of `op` at System pointer `ptr` is answered with the transcript's flag and data, `io op ptr gas args`, for one opaque transcript per run (`SyscallIo`). The returned gas is free |
| `runtime.ec_init_alloc` | `external_random` | Runner allocation of `ec_state_init` boxes | The boxes the run's `ec_state_init` invocations returned are below `2^64` and pairwise disjoint (`EcInitAlloc` over `Host.ecBoxes`). The sampled point is constrained in-model; its distribution is not claimed. Allocation freshness against other allocations belongs to the allocator contract of the ownership work |
| `host.cheatcode` | `external_cheatcode` | Test host | Each logged cheatcode record is a successful invocation of one fixed host relation (`CheatcodeAnswered`, the lift of `Cheatcode.Contract`) |

`SyscallGas` (`starknet_os.syscall_gas`) is defined in the same module
as shared vocabulary but is not declared here: the gas branch owns it.
`syscall_contract` proves `SyscallIo ∧ SyscallGas → SystemCall.Contract`
for the handler `syscallHandler`, so `syscall_result` and
`Host.guarded_syscall_gas` apply once both are assumed.

Dictionary, price and returned-block contracts are stated in
[`Trust/Runtime.lean`](../../spec/HairyCairoSpec/Trust/Runtime.lean). The
first four reuse `Host.guard_lift` and `host_discharged`: each
`felt252_dict_new`, `felt252_dict_entry_get`, `felt252_dict_entry_finalize`,
`felt252_dict_squash` and `get_builtin_costs` invocation the run performed
is strengthened with its contract over that record's actual inputs and
outputs. The per-site consequences are proved: `guarded_dict_new`
(`Allocation.fresh`), `guarded_dict_get` and `guarded_dict_finalize`
(`Contract.lookup`), `guarded_squash` (`dict_squash_correct`, given the
range-check interval and the counter bound) and `guarded_prices`.
`host.returned_block` rests on `returned_discharged`, which applies
`check_settles` on the `checkComplete` acceptance: at an exported word
producer, a returning run whose direct recipient checks the returned box
is an execution of `arithmeticMeaning`, where the producer has the
canonical word relation.

| Id | Scopes | Interface | Contract |
|----|--------|-----------|----------|
| `runtime.segment_arena` | `external_arena` | Segment arena at `felt252_dict_new` | At each logged allocation, the arena's counts and next info slot fit without wrapping, finalization does not exceed allocation, and allocated starts are distinct (`ArenaFresh`, the lift of `ArenaContract`) |
| `runtime.dict_access` | `external_dictionary` | Dictionary access history | Each logged entry get or finalize record is one step of a contiguous, consistent access history from zero (`DictAccessGet`, `DictAccessFinalize`, over `Dictionary.Contract`). Fallback contract: retiring it needs a whole-path dictionary ghost state linking each access to the segment later squashed, from which `Squash.core_summary` and `Squash.contract_at` already give the history |
| `runtime.dict_squash` | `external_squash` | Runner pointers at `felt252_dict_squash` | At each logged squash, the range-check, arena, input and output pointers are below `2^64` and the input is the registered arena segment ending at the squashed pointer (`SquashRuntime`). The range-check interval stays in scope `range_check`, and squash gas, its refund and the counter bound belong to the gas branch |
| `runtime.builtin_costs` | `runtime_table` | Runner `BuiltinCosts` table | The runner stores the price pointer after its RET and every price slot is below `priceCap = 2^32` (`BuiltinCosts`), the same `price_cap` the gas branch checks entries against. Table contents beyond the bound, priced withdrawals and refunds are not stated |
| `host.returned_block` | `deferred`, `external_boxed_guarantee` | Direct recipient of a returned word block | The recipient of the box a word-exporting entry returns checks its sixteen words below `2^32` (`ReturnedBlock`, `Boxed.Checked`). Callers inside the program discharge it from their BLAKE consumer. The release gate also closes that producer's `word settlement` line under this id only |

Not in any contract here: syscall gas (`starknet_os.syscall_gas`, owned
by the gas branch, which composes with `starknet_os.syscall_io`), the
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

## 2.5 Hint constraints

Hairy found that a prover could change hint-supplied bits that no
constraint read. Here the refinement quantifies over the chosen memory.
An asserted arithmetic result must meet the proved relation for **every**
successful run satisfying its hypotheses. Some hints intentionally permit
multiple witnesses or involve the host contracts above. A hint citation
alone cannot establish uniqueness. The
[certificate obligations](04-certificates.md) and F-HINT negative
controls check that the submitted hint sites match their implementations.
