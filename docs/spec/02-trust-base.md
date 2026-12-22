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
| `air.range_check` | `range_check` | `V1.RcAir` ([`RcSound.lean`](../../checker/HairyCairoChecker/SierraCasm/RcSound.lean)), consumed by `V1.check_rc` | (1) `RcAir`, on the received pointer `P` and the returned pointer `Q` of the entry function's `RangeCheck` cells (`rcAbi`): `P < 2^64`, `P <= Q`, `Q < 2^64`, and every cell of `[P, Q)` is below `2^128`. (2) The run has fewer than `2^64` steps (`hN`). (3) The code is loaded with `base + \|bytecode\| + 2^32 < 2^64` (`hbase`) |
| `starknet_os.program_tail` | `range_check`, only together with `air.range_check` | `V1.RcTail` ([`RcSound.lean`](../../checker/HairyCairoChecker/SierraCasm/RcSound.lean)), consumed by `V1.check_rc` | The word right after the loaded bytecode is `ret`. Asked only for artifacts with a `runtime_return` row |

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

### Contract entry points receive a mid-segment pointer

> **Pending human review.** This argument is informal. No Lean theorem
> states or checks it. It was written from one checkout of the OS source
> (below), not from the deployed OS program. A reviewer must confirm
> conditions O1 to O6 against the OS version that proves the block before
> anyone relies on `air.range_check` for a contract.

Many contract calls share one range-check segment. Call number `i`
receives `P_i`, which is where an earlier call stopped, and returns `Q_i`.
Neither end is the segment base or `stop_ptr`. `RcAir` still needs
`P_i < 2^64`, `P_i <= Q_i`, `Q_i < 2^64` and `[P_i, Q_i)` below `2^128`.

Let `B` be the segment base, `T` where the contracts' part starts and `E`
the pointer the OS returns. The AIR gives one fact: every cell of
`[B, stop_ptr)` is below `2^128`, and `stop_ptr` is an address below
`2^64`. What is needed from the OS:

| | Condition | Where the source read here does it |
|---|---|---|
| O1 | The OS is itself run as a program entry: its received pointer is `B`, the pointer `E` it returns is `stop_ptr`, and the runner or bootloader checks `B <= E` | `%builtins` line and closing comment of `os.cairo` (the bootloader check is only stated there) |
| O2 | `P_i` is the OS's current contract range-check pointer, passed in the cell that `rcAbi` names, and `Q_i` is read from the return slot that `rcAbi` names, on success and on failure alike. The class's builtin list and entry offset must therefore match the compiled function | `select_input_builtins` and `returned_builtin_ptrs_subset` in `execute_entry_point.cairo` |
| O3 | After every call, including calls to Cairo 0 classes, the OS asserts that `Q_i - P_i`, as a field element, equals a cell `c_i` of its own | `update_builtin_ptrs` in `builtins.cairo`, which calls `validate_builtins` |
| O4 | Between calls the OS only copies the contract pointer: the next call receives the last returned value, the first receives `T` and the last returned value is `E` | the uses of `selectable.range_check` in `core/os` |
| O5 | The cells `c_i` lie in `[B, T)`, a part that only OS code advances | `txs_range_check_ptr` is separate from `range_check_ptr` in `os.cairo` and is relocated to start at `T` |
| O6 | The OS proves `T <= E` without using the cells it is trying to justify: it asserts `E != B` and that the first cell `[B]` equals `E - T` | the last two assertions of `main` in `os.cairo` |

The argument:

1. By O1 and `E != B` (O6), `B < E = stop_ptr`, so `[B]` is inside the
   checked segment and `E - T` is in `[0, 2^128)`. `B <= T` holds because
   only OS code advances the pointer from `B` to `T` (O5). Both `T` and `E`
   are addresses, so `T <= E`.
2. So `[B, T)` is inside `[B, stop_ptr)`, and every `c_i` is below
   `2^128` (O5).
3. By O3 and O4, `T, Q_1, Q_2, ..., E` is a chain in which each step
   adds, in the field, some `c_i` in `[0, 2^128)`. A proved trace has far
   fewer than `2^64` calls, so the steps add up to less than `2^192`,
   which is below the field prime. No step wraps, so the
   chain is nondecreasing as integers.
4. Hence `T <= P_i <= Q_i <= E = stop_ptr < 2^64`. These are the pointer
   parts of `RcAir`, and `[P_i, Q_i)` is inside `[B, stop_ptr)`, which is
   the value part.

What can go wrong if a condition fails. Without O3 a contract that
returns a smaller pointer makes the OS hand checked cells to the next
call, and `RcAir` is false for it. Without O5 the check in O3 could rest
on cells that no one range-checked, which is circular. If O2 fails, the
theorem speaks about a different cell from the one the OS validates.

Three points the reviewer should settle:

- The source read is the `starkware/starknet/core/os` tree of a
  fork of the Starknet sequencer repository (workspace version
  `0.18.0-rc.1`, commit `86afb1a5`), plus `validate_builtins.cairo` from the
  `cairo-lang` 0.14.1a0 package. Neither is pinned by this repository, and
  neither was compared with a deployed OS program hash.
- `B <= T` in step 1 relies on the OS's own Cairo 0 code never moving
  its pointer backwards. This page does not prove it.
- The bootloader's `B <= E` check (O1) was not read. It is taken from the
  comment in `os.cairo`.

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
`starknet_os.program_tail` are assumed. The `runtime_return` rows stay
open under both.

**Jump tables stay refused.** `enum_match` and `enum_boxed_match` with
more than two variants jump by a selector read from memory. Its validity
is a typing fact. The simulation proves typing forward, from the range
checks of earlier sites, and those range checks come from the pointer the
whole run returns. A run with a bad selector could leave the table for
any statement and return a smaller pointer, which would leave earlier
windows outside the checked segment. The code alone does not exclude
this, so these programs keep their `range_check` rows. On 2.22.0 this
concerns `boxed_enum_gas`.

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
hands on. `squash_checked` derives them from the segment, but the gate
does not use that theorem.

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

## 2.5 Hint constraints

Hairy found that a prover could change hint-supplied bits that no
constraint read. Here the refinement quantifies over the chosen memory.
An asserted arithmetic result must meet the proved relation for **every**
successful run satisfying its hypotheses. Some hints intentionally permit
multiple witnesses or involve the host contracts above. A hint citation
alone cannot establish uniqueness. The
[certificate obligations](04-certificates.md) and F-HINT negative
controls check that the submitted hint sites match their implementations.
