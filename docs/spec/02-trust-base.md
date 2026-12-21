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
`proved-reduction`, `air-derived`, `runtime-checked`, `audited` or
`test-only`), `production`, `reduces_to`, sha256-pinned `evidence`
(`{repo, rev, file, sha256, theorem | check}`) and `audit` (`status`,
`os_rev`). An id enters the `qualified only` view only if it is
production, its route qualifies, every evidence pin validates (the file
is available, its sha256 matches and a cited theorem is declared in it)
and, for `runtime-checked`, the blocking runtime report
(`contract-qualification.json`, `hc-contract-qualification/v1`, bound to
the coverage file by sha256) shows every program passed with zero
failures and no unexplained skips. The gate validates that report again
(`check_contracts.review`): it must cover exactly the coverage file's
2.22.0 executions and artifacts, use the same `hc-check`, summarise its
own records correctly and hold every negative control. A report with a
defect qualifies nothing. A broken or unverifiable pin leaves
the id unqualified; a missing report leaves `qualified only` equal to
`no contracts`; a runtime failure in the report blocks every view.
`host.cheatcode` is `production: false` (route `test-only`): it never
counts in `--assume`, `--assume-all`, `qualified only` or
`all contracts (production)`, only in the informational `test host`
view.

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
failures. No remaining id is moved out of opt-in on this branch:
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

An id with no check is listed in the report as skipped on every execution
that uses it (`no-runtime-check`), so it cannot qualify. `external_dictionary`
has no contract and no id: `runtime.dict_access` was retired because a
per-access premise does not give read-after-write consistency. Its lines
stay open in every view. `host.returned_block` is an obligation on
whoever calls the entry, not a property of the Cairo runtime, and no run
of the program can check it. It is `production: true` because a deployed
caller must meet it, and it closes 12 lines per version in the
all-contracts view (8 `word settlement`, 2 `deferred`, 2
`external_boxed_guarantee`). Whether it belongs in that view is an open
decision for the maintainer.

Open lines after merging the two contract branches, measured on the
regenerated coverage file. Only the first column is the release criterion:

| Version | No contracts (default) | Qualified only | All contracts (production) | Test host |
|---------|------------------------|----------------|----------------------------|-----------|
| 2.22.0 | 1,253 | 1,201 | 1,087 | 1,085 |
| 2.19.6 | 1,261 | 1,261 | 1,095 | 1,093 |

The four ids added by the merge lower the production view by 48 lines
per version and change neither the default nor the qualified view. The
121 `missing bridge` lines belong to no version and are open in every
view.

**Cross-branch mirrors.** Contracts owned by unmerged branches are
restated field for field in self-contained files with the source sha256,
so the qualification can be wired in after the merge. The gas branch and
this one both name `runtime.builtin_costs`; the id declared here is
`BuiltinCosts`:

| Contract (branch, file, sha256 prefix) | Mirror | Proved here |
|---|---|---|
| `RcSegment` (`codex/range-check-invariant`, `Refine/RcSegment.lean`, `5a9eb8bd`) | [`Qualify/RangeCheck.lean`](../../spec/HairyCairoSpec/Trust/Qualify/RangeCheck.lean) `RcSegmentMirror` | `rc_of_valid`: the 128-bit model rule over `n` rows below `2^64` gives the segment to `start + n`; `le` is free |
| `STARKNET-SYSCALL-GAS-HOST` (`codex/gas-composition`, `Gas/Host.lean`, `10a02409`) | [`Qualify/Syscall.lean`](../../spec/HairyCairoSpec/Trust/Qualify/Syscall.lean) `SyscallGasHostMirror` | `host_of_gas_on`, `host_of_gas`: `SyscallGas` implies the host contract on the logged requests (implication, not equivalence) |
| `runtime.builtin_costs` (`codex/gas-composition`, `Gas/Compose.lean`, `ba81c9b1`) | [`Qualify/Footer.lean`](../../spec/HairyCairoSpec/Trust/Qualify/Footer.lean) `BuiltinCostsPinned`, `Footer` | `pinned_of_costs`: the declared `BuiltinCosts` implies the gas branch's statement; `costs_iff`: the difference is only that the pointer word is present. With `ProgramTail`: `price_lt`, `footer_pointer`, `footer_ret` |
| `alloc.segments` (`codex/segment-ownership`, `Trust/Allocator.lean`, `55fcb4ed`) | [`Qualify/Alloc.lean`](../../spec/HairyCairoSpec/Trust/Qualify/Alloc.lean) `AllocMinimal` | statement only (the eight allocation fields of the 13); the model has no `AllocSegment` hint, so nothing is claimed |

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
as shared vocabulary but is not declared here: the gas branch owns it.
`syscall_contract` proves `SyscallIo ∧ SyscallGas → SystemCall.Contract`
for the handler `syscallHandler`, so `syscall_result` and
`Host.guarded_syscall_gas` apply once both are assumed.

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
| `runtime.dict_squash` | `external_squash` | Runner pointers at `felt252_dict_squash` | At each logged squash, the range-check, arena, input and output pointers are below `2^64`, the input is the arena slot whose index the squash stored, and no other nonempty slot ends at the squashed pointer unless that slot is empty (`SquashRuntime`). The range-check interval stays in scope `range_check`, and squash gas, its refund and the counter bound belong to the gas branch |
| `runtime.builtin_costs` | `runtime_table` | Runner `BuiltinCosts` table | The runner stores the price pointer after its RET and every price slot is below `priceCap = 2^32` (`BuiltinCosts`), the same `price_cap` the gas branch checks entries against. Table contents beyond the bound, priced withdrawals and refunds are not stated |
| `host.returned_block` | `deferred`, `external_boxed_guarantee` | Direct recipient of a returned word block | The recipient of the box a word-exporting entry returns checks its sixteen words below `2^32` (`ReturnedBlock`, `Boxed.Checked`). Callers inside the program discharge it from their BLAKE consumer. The release gate also closes that producer's `word settlement` line under this id only |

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

`priceCap = 2^32` is defined once here, in `Trust/Runtime.lean`, and
restates the gas branch's `Gas.Compose.priceCap`; those two must be
merged into one when the branches meet. `REFERENCE_CONTRACTS` and `NATIVE_CONTRACTS` are
recorded by `tools/check_automatic_coverage.py --record-contract-pins`.

Not in any contract here: syscall gas (`starknet_os.syscall_gas`, owned
by the gas branch, which composes with `starknet_os.syscall_io`), the
squash gas loop, priced withdrawals and refunds, and the contents of the
runtime price table beyond the bound in `runtime.builtin_costs`.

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
