# Independent mathematical operation proofs

The [coverage report](mathematical-operations-coverage.json) records the
versioned rules, witnesses and remaining gaps for the pinned
[Cairo 2.22.0 catalog](../../libfuncs/index.json). **284 of the 288 generic Sierra IDs**
have at least one specialization with an exact Sierra result or result
family, conditional CASM soundness and a constructive execution proof for
the standalone CASM fragment. Each ID appears once across the four
disjoint groups below.

| Evidence in this version | IDs |
| --- | ---: |
| Exact result or family, conditional CASM soundness and a standalone VM witness | 284 |
| Exact result or family and conditional CASM soundness, VM existence open | 0 |
| Local families without this mathematical bridge | 1 |
| Whole-program calls outside this operation model | 3 |

An ID counts once even when several widths use one implementation.
Coverage of one declaration leaves other specializations open. The
4 IDs outside these rules can have other proofs, including existing
CASM refinement theorems. The catalog determines the denominator only.
The version and counts above apply to the pinned 2.22.0 catalog. A corpus
case from a different release does not establish coverage of that release.

## Packed arithmetic and representation changes

[Packed arithmetic](../../spec/HairyCairoSpec/Refine/MathPacked.lean) proves a
one-instruction execution for each of the four binary operations on M31
and QM31. The scalar domain requires three zero upper coefficients.
The subtraction and division proofs recover the answer by adding or
multiplying the second operand back in. Division requires a nonzero
divisor. The [declaration checker](../../checker/HairyCairoChecker/Math/Packed.lean)
resolves its nominal wrapper and rejects duplicate, malformed or missing
types. The witness constructs code, operand cells, result and registers.
The separate conditional theorem applies to arbitrary accepted placements.

[Representation changes](../../spec/HairyCairoSpec/Refine/MathReinterpret.lean)
use a zero-step execution. The [resolver](../../checker/HairyCairoChecker/Math/Reinterpret.lean)
checks the concrete types and permissions before reusing an input cell
or pair. These rules cover the following specializations.

* Bytes31 and storage address projections, storage base conversion, M31
  embedding and a linear U96 token from the exact unsigned 96-bit interval.
* Noncopyable box and nullable snapshots, non-null boxes as nullable
  pointers, and squashed felt252 dictionary entries as a slice of triples.
* Wrapping and recovering pointers to eight 32-bit or eight 64-bit state
  words. Compression and the ownership of the underlying storage remain
  separate obligations.

The local theorem preserves the physical value. It cannot prove the
allocator supplied fresh storage, that a dictionary was properly squashed,
or that the U96 consumer discharged its token. The inventory tests require
the verifier to specialize every new rule on an actual Sierra declaration.
Only the test driver reads the pinned corpus. Production dispatch uses
declarations and the actual implementation selected by the registry.

## Checking concrete invocations

To measure a particular translation, run the following with its own
metadata, local costs and registry certificate.

```sh
hc-check sierra-casm-math-report program.sierra.json program.casm.json cert.json \
  --meta meta.json --costs costs.json --json
```

This command requires complete kernel acceptance and returns a **diagnostic
report**. A successful command can report gaps. Every statement has a row
at its original index. A return has a null row. Each invocation carries
the libfunc ID, generic name and either a rules version or null. A null
version means no proof was found for that specialization. The report
includes the backend receipt and sets `production` to false.

[Coverage.supported](../../checker/HairyCairoChecker/Math/Coverage.lean)
binds each positive row to the exact declaration, generic parameters and
statement context used by the builder. The proof requires a nonempty input
domain and standalone execution for each admissible input in the rule's
layout. When `every_invocation` is true, `all_supported` supplies that
evidence at every invocation, including unexecuted branches. Whole-program
typing, frame composition and end-to-end execution remain separate checks.

The [controls](../../tools/check_operation_coverage.lean) keep a second
invocation after a return, vary token endpoints under the same generic
name and reject out-of-range literals and field-zero divisors. Unknown
declarations and a missing producer proof count as gaps.

`make assurance-coverage` checks all 100 reference programs and all 100
native compilations of the 2.22.0 release profile. 2.19.6 figures in this
chapter are legacy measurements (`make legacy-2.19.6`); 2.19.6 is no longer
part of the release gate and is pending removal. The per-program `operations` entries
in `build/conform/metered-coverage.json` retain the rows and the full
backend bindings. The report retains the exact native Sierra text because
native declaration IDs can differ from the reference. For the pinned
reference files, the gate compares the digest of all rows in case-name
order against `REFERENCE_OPERATIONS` in
[the measurement driver](../../tools/check_automatic_coverage.py).
A paired run also checks `NATIVE_OPERATIONS` independently for each release.
The digest includes the release, all 100 case names, exact native Sierra
digests and every native row. Preserving totals, generic names or local
IDs while changing a specialization fails the gate. Review individual
invocations and the declarations they reference before changing these pins.

| Profile | Reference invocations covered across 100 programs | Native invocations covered across 100 programs |
| --- | ---: | ---: |
| 2.19.6 | 23,767 of 25,086 | 24,213 of 25,540 |
| 2.22.0 | 23,869 of 24,915 | 24,355 of 25,397 |

A covered invocation need not complete its program. On 2.22.0, 98 of
the 100 programs still have an uncovered `function_call` in this measurement. Apart from
`function_call`, 13 of the 100 programs have an uncovered invocation on
each route. The remaining generic IDs are `redeposit_gas`, `withdraw_gas`
and `get_unspent_gas`, which need token accounting of gas, and one
`unsafe_panic`, which never returns.

An invocation counts once per static Sierra statement. Returns are
excluded. The denominator includes control flow, storage operations and
calls. The numerator measures standalone proofs. A raw producer counts
when its whole result family is proved. Settlement of its output tokens
requires separate evidence from the program that consumes them.

The separate [whole-program theorem](18-independent-assurance.md#complete-invocation-coverage)
covers all 307 sites in the ten paired programs for each producer and
release. Its 20 additional proofs use the actual nested calls and
returns. They count only in the source receipt. A `function_call`
elsewhere needs its own proof in context. [What a direct call means](call-sites.md)
gives two general statements, in the separate fields `returned_calls` and `counted_calls`.
Neither is counted here. The release gate counts the calls of the second field, whose
callees are proved to return.

For `legacy_constants`, both releases and both routes have evidence at
every invocation. Its two literals, product construction and stack store
all qualify. A separate [source proof](18-independent-assurance.md#constant-pair)
checks the actual layout and full tuple through RET. The semantics of
the external declarations are fixed by the verifier for this file.

## Statement-level proof obligations

The `hc-check/operation-coverage/v5` diagnostic includes an ordered list
of `[statement, label]` pairs under `obligations`. A statement may need
several premises. For example, the runtime return, gas computation and
range check on a single invocation have different meanings. Statements
at the same PC retain their distinct Sierra indices.

[Obligations.lean](../../checker/HairyCairoChecker/SierraCasm/Obligations.lean)
classifies every registry constructor explicitly. Adding a constructor
requires choosing its static scope. The kernel separately checks for
exported word guarantees, runtime returns and positive range usage in the
built code. [`check_obligations_at`](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean)
recovers each statement's ordered list from any successful complete check.
`check_range_site` proves the range tag is present exactly where the
compiled fragment uses range checks. `check_static_site` retains the
registered requirement at every selected implementation. The v1 backend
receipt still exposes counts. `Report.scope_count` proves each count
from the ordered list.

The measurement gate checks the list against those counts and the actual
Sierra statements. `REFERENCE_OBLIGATIONS` and `NATIVE_OBLIGATIONS` separately bind the
release, case, Sierra digest and every obligation in order. Per-source lists govern
both producer routes. Equal totals after moving a use, leaving an old
unindexed report, or silently adding a new premise all fail the gate.

| Release and route | Obligations | Statements with obligations | Statements with multiple obligations |
| --- | ---: | ---: | ---: |
| 2.19.6 reference | 1,829 | 1,645 | 171 |
| 2.19.6 native | 1,865 | 1,679 | 173 |
| 2.22.0 reference | 1,798 | 1,614 | 171 |
| 2.22.0 native | 1,833 | 1,647 | 173 |

These counts describe proof requirements. The [release preflight](../../tools/check_release_coverage.py)
reports every premise outside a checked paired policy and separately lists
array operations without compositional ownership evidence. In particular,
a complete backend receipt may still require a host transition or a
fresh allocation.

The diagnostic also carries an `ownership` receipt (`hc-check/ownership/v8`).
`verified` is the result of [`Own.verifyProgram`](../../checker/HairyCairoChecker/SierraCasm/OwnershipRun.lean)
on the accepted program. When it is true, `Own.program_sound` gives every
live run of `Automatic.Run` a placed ledger of its first heap accesses:
each claimed cell is claimed once, does not wrap, lies above every runner
segment and is never addressed from a register, and every claim is made at
a listed site of a modeled statement or at an immediate slot. The receipt
names its two premises, `segment layout` (the layout of the run's trace
satisfies `SegHyp`) and `bounded addresses` (`Bounded`). `writes` lists
the `array_new`, `into_box` and `array_append` statements
(`Own.mem_writeStatements`); the gate recomputes this list from the Sierra
rows. The receipt pins `write freshness` as open: that each store at a
write site is the first access to its cell is not proved. The receipt
therefore discharges neither `allocation` nor array ownership, and the
preflight keeps every such row by default. The opt-in contracts of the
[trust base](02-trust-base.md) can close them, for honest runs of the Cairo VM
only: the receipt's `contract` and `append` fields carry that `status`, and its
`calls` field also names what the caller of the entry function must guarantee. On the 2.22.0 corpus
`verifyProgram` accepts all 100 programs on each route. A `[[c] + k]` word
of a builtin, dictionary, circuit or system statement is accepted under a
class that names its kind; the ledger makes no claim about such a
statement beyond the listed access.

## Local allocation and reservation

The [frame specification](../../spec/HairyCairoSpec/Math/Frame.lean)
requires a unique function entry and positive-width slots in declaration
order. The [checker](../../checker/HairyCairoChecker/Math/Frame.lean)
checks a contiguous prefix of `alloc_local` statements followed by one
`finalize_locals`. It checks the nominal types, exact FP offsets,
disjoint ranges, fallthrough, absence of re-entry and the two encoded
reservation words. Starting at AP = FP with loaded code, total memory
and a fitting frame, the [machine proof](../../spec/HairyCairoSpec/Refine/MathFrame.lean)
executes the reservation in one step. Every future tuple of the right
width can occupy each slot. Zeroes used by the evaluator stand for the
uninitialized token. A later read or store needs its own proof.

`hc-math/frame/v1` covers 137 allocations and 46 finalizations per
release. Statements that share a PC keep separate allocation indices.
The controls vary slot order, type, size, origin, targets and machine
words, including a backward branch into the prefix.

## Initializing a local

A reservation alone does not authorize a write.
[`Coverage.local_store_at`](../../checker/HairyCairoChecker/Math/Coverage.lean)
recovers the complete kernel receipt, the allocation and the exact
compiled fragment for each `store_local` credited under
`hc-math/local-store/v1`. For that rule the [token
check](../../checker/HairyCairoChecker/Math/LocalToken.lean) conserves
the uninitialized slot across every incoming branch. It checks the
identity and multiplicity of the consumed variable. The
[source proof](../../checker/HairyCairoChecker/Math/LocalSource.lean)
follows the producer slot and its physical reference across AP changes.

The [single-cell law](../../spec/HairyCairoSpec/Math/LocalStore.lean)
takes an AP-relative value. The immutable FP cell has to equal that
value, even though the Sierra evaluator ignores the uninitialized
filler. The [boxed law](../../spec/HairyCairoSpec/Math/LocalBox.lean)
takes a whole positive-width unboxed value from a separate heap
region. It preserves the cell order and checks the FP-relative pointer,
slot extent, every instruction and final registers. Both rules require
typed input and valid placement. On each route per release, 27 direct
and five boxed stores qualify out of 137. The reference controls keep
53 other multi-cell, 30 opaque and 21 deferred sources and a join outside
this rule. A [layout rule at the statement](#layout-rules-at-a-checked-statement)
covers the other 105 under `hc-math/local-cells/v1`, without the token
accounting.

## Builtin pointer stores

The [cursor rule](../../spec/HairyCairoSpec/Math/StoreCursor.lean) covers
`store_temp` for System, SegmentArena, Poseidon, Pedersen, Bitwise,
RangeCheck96, AddMod, MulMod and EcOp. A direct cell, a bounded
immediate addition or the admitted FP and AP indexed addition must
fit without wrapping. The [checker](../../checker/HairyCairoChecker/Math/StoreCursor.lean)
requires a complete receipt and a unique first consuming slot of the
same nominal type. Failure cannot fall back to an ordinary scalar store.
[CursorOrigin](../../checker/HairyCairoChecker/Math/CursorOrigin.lean)
checks all incoming branches back to the unique matching entry parameter.
It verifies the producer slot and physical reference or a stable AP shift.
With an unknown AP change only an unchanged AP-independent reference can
survive. These are facts about nominal identities and references in this
function. They leave the physical address contract of a callee open.
The [ledger](../../tools/check_cursor_coverage.py) reconstructs the
consumer from the original program and pins the site, operands, result
and artifact digests. It checks 693 reference sites on 2.19.6, 671 on
2.22.0 and 669 native sites on each. The physical rule requires valid
input addresses. It leaves the builtin's own behavior and state separate.

## Gas observations

[`hc-math/gas-read/v1`](../../spec/HairyCairoSpec/Math/GasRead.lean)
preserves the linear gas token and returns a separate unsigned 128-bit
value. For every 64-bit counter `g`, the available value is `g`. The
unspent value is `g + reserve`. The rule requires the exact statement's
solved wallet, seven zero builtin token counts and the bound
`reserve + 2^64 ≤ 2^128`. The
[placement proof](../../checker/HairyCairoChecker/Math/GasRead.lean)
ties this relation to the actual input reference, both outputs, the
automatic evaluator and the zero-instruction machine fragment.

Four of five read sites qualify on each release and route. They are
both reads in `gas_balance`, the available reading in `gas_with_builtins`
and the unspent reading in `boxes_spans`. The runtime-priced unspent
reading in `gas_with_builtins` remains open. The local theorem leaves
`gas_metadata` in the obligation list for whole-program checking.

## Fixed gas refunds

[`hc-math/redeposit/v1`](../../spec/HairyCairoSpec/Math/Redeposit.lean)
proves a constant credit `k` on a direct counter cell. The unique
answer is `g + k` exactly when `g + k < 2^64`. The zero credit is the
only case admitted by the unrestricted gas typing rule. The
[local proof](../../checker/HairyCairoChecker/Math/Redeposit.lean)
binds the credit to the solved wallet, original metadata and complete
kernel environment. It checks the zero-instruction physical result
and [tracks the owner](../../checker/HairyCairoChecker/Math/GasFlow.lean)
from the function's gas parameter through every finite control-flow
path. Calls use their checked parameter and return slots.
`funded_headroom` requires an initial counter and reserve within
budget, nonnegative aggregate modeled fees and a bound on runtime
counter evolution. The proof does not infer these facts from the
presence of a charge in a table.

Per release, the reference route covers 549 of 587 refunds (246 zero
and 303 positive). The native route covers 546 of 586 (245 zero and
301 positive). Runtime-priced sites remain open. Every original
`gas_metadata` premise stays visible to release preflight.

## Whole-program gas composition

The local gas theorems above leave `gas_metadata` open. Nothing in them
ties the charges at different statements into one execution.
[Gas/Compose.lean](../../checker/HairyCairoChecker/Gas/Compose.lean)
discharges that premise for whole programs with the ledger in
[Gas/Ledger.lean](../../spec/HairyCairoSpec/Gas/Ledger.lean).

The checker computes which variable owns the gas counter at every
statement reachable from a function entry. It then decides the ledger's
local conditions at each such statement. It checks them against the
Sierra meaning `strictMeaning p md`, and against the solver's graph and
solution retained by `Math.Redeposit.Pricing`. The conditions are:

* An invocation either leaves the owner untouched and fits its fee into
  the wallet difference, or moves the counter through one of
  `store_temp`, `rename`, `store_local`, `get_available_gas`,
  `get_unspent_gas`, `withdraw_gas` or `redeposit_gas` (constant or
  runtime-priced), or `withdraw_gas_all`. Each of these has a `Delta`
  lemma in [Gas/Deltas.lean](../../spec/HairyCairoSpec/Gas/Deltas.lean).
* A call passes the owner through the callee's single gas parameter and
  return slot, or leaves it untouched for a callee without gas.
* A return returns the owner in the function's gas slot.

`Gas.Sound.costed` composes these conditions over every returning
execution, including recursive ones. The returned counter plus the
modelled cost `s` does not exceed the entry counter plus the entry
wallet, and `s ≥ 0`. Here `s` is the sum of the solver's fees along the
branches taken, callees included. It is an index of the `Costed`
derivation, not a free witness. `Gas.Sound.reach` covers every finite
prefix, including runs that panic or never return. At every
`gas_metadata` site that a prefix reaches, the counter `g` satisfies
`g + wallet < 2^64`. So a refund cannot wrap, an unspent reading fits,
and a withdrawal meets its typing precondition `g < 2^128`. The
precondition is `counter + wallet(entry) < 2^64`. Every entry wallet is
checked to be below `2^64`, so the precondition can be satisfied.

**Builtin tokens.** Upstream also charges builtins in their own cost
tokens (Pedersen, Poseidon, Bitwise, EcOp, AddMod, MulMod, RangeCheck96).
A runtime-priced withdrawal or refund moves the counter by
`k + Σ count · price`, with the counts from the solver and the prices
read at run time from the `BuiltinCosts` table, whose pointer the runner
stores after its `ret`
([Gas/Tokens.lean](../../spec/HairyCairoSpec/Gas/Tokens.lean),
`charge_eq`). The ledger is priced accordingly. The checker computes a
token wallet `tw(i, j)` for every statement and token (proposed by
relaxation, then decided). For a run context, the ledger's wallet is
`w(i) + Σ price_j · tw(i, j)` and a branch's fee is
`base + Σ price_j · tokFee(i, b, j)`. A builtin record libfunc's token
fee is one instance of its token; every other libfunc's is zero. The
decided token conditions are componentwise. A branch's token fee plus
its token transfer plus its target's token wallet fits the statement's
token wallet. A priced withdrawal credits its counts on success, and a
priced refund debits them. A call fits the callee's and the
continuation's token wallets, and token wallets are nonnegative. A loop
that writes builtin records its withdrawals do not pay for has no
finite token wallet and is refused. A priced refund or unspent reading
must have its counts within the site's token wallet, which makes the
refunded amount fit the priced wallet.

`withdraw_gas_all` reads the price table from its third argument. Its
`Delta` lemma needs that argument to hold the runner's table pointer.
The ledger carries *pinned* variables for this, an invariant alongside
the counter. They are produced by `get_builtin_costs`, copied by
`store_temp`, `rename` and `dup`, and passed to a callee's `BuiltinCosts`
parameter only from pinned arguments. A `withdraw_gas_all` whose table
is not pinned is refused.

The operation report carries the outcome under `gas_composition`. A
discharged receipt cites `HairyCairoChecker.Gas.Compose.Composed.discharges`.
It also lists the program's `gas_metadata` obligations in order, the
Sierra, metadata and tariff digests, and every entry as
`[entry, Const wallet, seven token wallets]`. It states the priced
precondition and `price_cap`, the price below which every entry bound
is checked to be satisfiable. Release
preflight removes a program's `gas_metadata` row only when such a
receipt validates and covers every one of that program's sites. The
`obligations` list itself is unchanged. An open receipt records its
refusal.

**Gas reserves (a second ledger account).** `gas_reserve_create` sets a
runtime amount aside from the counter into a `GasReserve` value and
`gas_reserve_utilize`, which lowers to a field addition, adds it back.
The ledger (`Layout.res`, `Gas.resVal`) keeps the live reserve as a
second account: every bound is on the counter plus the reserve.
[Gas/Reserve.lean](../../spec/HairyCairoSpec/Gas/Reserve.lean) proves
the conservation law: a successful create moves the amount from the
counter to the reserve (`delta_reserve_ok`), a failed one moves nothing
(`delta_reserve_fail`), and utilize returns at most the reserve to the
counter (`delta_reserve_utilize`). `Gas.resFlow` carries the account
across steps. The checker tracks at most one live reserve per statement,
none at function and callee entries. A reserve passed anywhere else, or
across a call, leaves the account, which only lowers the total. A
utilize whose second argument is not the live reserve is refused. The
amount needs no static wallet and no assumption. A discharged receipt
for a program that creates a reserve lists the statements holding one
in `reserve_sites`; the gate requires the field exactly when the program
invokes `gas_reserve_create`, and requires it to contain each creation's
success target. F-GAS-COMPOSE also runs on `boxed_enum_gas`.

**Dictionaries (a third ledger account, opt-in arena contract).**
`felt252_dict_entry_get` prepays the squash of one record (5020: 46
steps and 6 range checks). `felt252_dict_squash` takes a number of steps
that depends on the records and refunds `4050` per repeated access. The
ledger keeps the prepaid credit as a third account (`Layout.cred`) and
bounds the counter plus the reserve plus the credit.

* *The credit is a function of the pointer.* A dictionary is one cell,
  its end pointer. Its credit is `5020` per record between it and the
  start of its segment, read from the segment arena's table
  (`Arena.credit`). A new dictionary has none (`Arena.credit_new`) and an
  access adds at most one record's worth (`Arena.credit_next`).
* *It is followed through the program.*
  [Gas/Credits.lean](../../checker/HairyCairoChecker/Gas/Credits.lean)
  tracks which cells hold a dictionary, through moves, locals, structs,
  two-variant enums (`PanicResult` included), dictionary libfuncs, calls,
  joins and loops. Every tracked cell must come from a distinct tracked
  cell, so a duplicated pointer earns nothing twice. A statement outside
  the table drops the credit, and the squash that needed it is refused.
* *The squash spends it.* `squash_paid` proves, by induction over the
  squash loop, that `n` records with `r` repeats take at most
  `43 + 46 (n - r) + 9 r` steps and `2 + 6 (n - r) + r` range checks, and
  that the credit plus the statement's constant covers both and the
  refund. `Tariffed.squashed` connects this to every machine run of the
  kernel's squash fragment. No static step count is claimed for it.
* *An allocation* must leave `800` of its constant unspent. Upstream
  prepays this for the runner's finalization of the segment, which runs
  outside the program.

Which arena row a squash finalizes is the prover's choice, so the proof
relies on the named contract **SEGMENT-ARENA-VALIDATED**
(`HairyCairoSpec.Gas.ArenaHost`,
[02-trust-base.md](02-trust-base.md)): the table is validated, and every
allocation and squash reached from the entry uses a row of it. It is a
hypothesis of the theorem, vacuous for a program without dictionary
statements. A program that only accesses a dictionary parameter needs it
too, because the parameter's credit is read off that table.
A receipt that needs it has status `conditional-on-contracts` and
carries `arena_assumption`, `arena_predicate`, `arena_contract` and
`arena_sites`. The gate counts it only with the trust-policy id
`runtime.segment_arena_gas` (`--assume`, `HC_ASSUME`), and with
`starknet_os.syscall_gas` too when the program also has syscalls. A function with a dictionary parameter
adds that dictionary's credit to its entry bound (`credit(entry)` in the
precondition). Functions with more than one gas parameter are refused.

**Syscalls (opaque calls, opt-in host contract).** A Starknet syscall
hands the counter to the OS and reads back whatever gas the OS wrote
into the System segment (`Sierra.syscallFrame`, slot 0 to slot 0 on
both branches). The VM proof does not bound that value. The ledger
treats the syscall as an opaque call: its static fee is charged from the
wallet, as for any statement, and its counter must not increase. The
last fact is the named host contract **STARKNET-SYSCALL-GAS-HOST**
(`HairyCairoSpec.Gas.SyscallGasHost` in
[Gas/Host.lean](../../spec/HairyCairoSpec/Gas/Host.lean)): at every
syscall invocation an execution reaches from the entry, the record it
reads at the System pointer it passes has response gas at most the
request gas, so the OS's own cost is paid from the gas handed over.
Look-alike cells elsewhere in memory are not constrained. The ledger's
`Sound L H R` is indexed by a prefix-closed set `R` of states
(`Gas.Closed`), and a counter-moving relation need only satisfy its
`Delta` on inputs read at a state of `R` (`Gas.Seen`);
`Composed.discharges` takes `R` to be the states reached from the entry.
`Gas.delta_syscall` derives the syscall's `Delta` from its
per-invocation form `HostBound`. It is a hypothesis, not an axiom:
`Composed.discharges` takes
`c.host = true → SyscallGasHost (strictMeaning p md) H f.entry V` and
`Composed.sound` the same bound at the states of `R`, where `c.host` says the
composition domain contains a syscall (`hostSites`). For a program
without syscalls the hypothesis is vacuous and the receipt is
unchanged. A program with syscalls gets the distinct status
`conditional-on-contracts`, with `host_assumption`
`STARKNET-SYSCALL-GAS-HOST`, `host_predicate`, `host_contract` and
`host_sites`, the syscall statements, which the gate checks against the
program. Release preflight counts such a row only when the owner opts in
with the trust-policy id `starknet_os.syscall_gas`
(`--assume starknet_os.syscall_gas`, `HC_ASSUME=starknet_os.syscall_gas` for
`make production-preflight`). It reports these rows separately either
way. An unconditional receipt for a program with syscalls is malformed.

The composition theorem is about the solver's modelled costs. A receipt
is discharged only when the machine does not outrun that model
(OBL-LF-COST), decided by
[Gas/Tariff.lean](../../checker/HairyCairoChecker/Gas/Tariff.lean) for
every statement of the composition domain and every branch of it:

* The CASM is the fragment the kernel checked (`compAt`). Its worst-case
  step count, including a helper's `call` and `ret`, bounds every run
  through that branch (`Impl.build_sound`, `Compiled.Realizes.outcome`).
* The range checks are the branch's advance of the declared range-check
  pointer, which `Tariff.Tariffed.within` proves on the run's output. The
  same number must be the advance of the function's range-check pointer
  in the statement's Sierra relation.
  [Gas/Pointers.lean](../../checker/HairyCairoChecker/Gas/Pointers.lean)
  follows that pointer from the function parameter of type `RangeCheck`.
  A fragment with no declared base therefore cannot be handed it.
* `100 · steps + 70 · range checks + 10 · holes` must not exceed the
  solver's constant for that branch. The hole term comes from Sierra, not
  from the tariff: `alloc_local` adds its type's size, `store_local`
  subtracts it and `branch_align` adds its `ap` padding.
* The check tracks the local cells reserved and not yet stored in each
  frame. A `store_local` may not store more than its frame holds, so the
  hole terms of an execution sum to at least zero
  (`Gas.Holes.Sound.balance`).
* A `function_call` row must charge at least the two steps of `call` and
  the callee's `ret`, and both instructions must be the artifact's.
  `Tariff.Tariffed.call` proves that they take one step each.
* The composition's token fee at each statement must equal the token fee
  of the implementation the kernel checked (`TokAgree`) and, times the
  record's width, the advance of the matching builtin pointer
  (`RecordsAgree`). The four record builtins are followed like the
  range-check pointer. `u128_byte_reverse` is charged its four Bitwise
  records and `ec_state_add_mul` its one EcOp record.
* Fragments with a dynamic step account other than the squash's,
  statements without a kernel fragment and programs that declare builtins
  whose tokens are not priced here (RangeCheck96, AddMod, MulMod) are
  refused. `SegmentArena` is admitted only when the composition already
  relies on SEGMENT-ARENA-VALIDATED, and `System` only when it relies on
  STARKNET-SYSCALL-GAS-HOST. The caller's CASM for a syscall is measured
  like any fragment, and the OS's side is covered by that contract.

`Tariffed.total` composes these with the ledger. For every returning
execution from a function entry there is a list of the branches it takes
(`Gas.Traced`, callees included) such that `100 · steps + 70 · range
checks + Σ price · records + 800 · dictionaries + out ≤ counter +
credit(entry) + priced wallet(entry)`, and
each builtin pointer comes back advanced by exactly the cells counted.
The theorem sums a proved step bound per branch over a Sierra execution
(for a squash, a bound on the values it relates).
It does not cover prefixes, and it does not state the step count of one
whole CASM run. The receipt names both limits in `lf_cost_scope`.

A discharged receipt carries `lf_cost` `ok`, `lf_cost_theorem`
`HairyCairoChecker.Gas.Tariff.Tariffed.total` and that scope. Where a
branch exceeds its tariff the receipt is open with an `OBL-LF-COST`
reason, and the release gate requires `lf_cost` `ok` for discharge.
`tools/check_registry_forgeries.py` (F-GAS-COMPOSE) lowers each regular
branch constant of six programs by one hole, with a pinned number of
edits per program. Every edit the metadata check
cannot see must leave the receipt open with `OBL-LF-COST`.

Measured on Cairo 2.22.0 through the release gate's `premise_gaps`, on
the reference and native routes with the same results, 54 programs have
gas sites (53 `gas_metadata` rows per route before composition). 38
discharge unconditionally: 29 under the constant cost model, eight more
with the priced ledger (`bitwise_u256`, `gas_with_builtins`, `hash_mix`,
`merkle_claim`, `pedersen_hash`, `poseidon_hash`, `shifts_pow2`,
`u256_checked_math`) and `boxed_enum_gas` with the reserve account. The
count includes `gas_balance`, which its paired source proof already
accounts for. Ten syscall programs are `conditional-on-contracts` under
STARKNET-SYSCALL-GAS-HOST, `keccak_u256` among them, and six dictionary
programs (`account_multisig`, `dict_entry`, `dict_felt`,
`erc20_allowance`, `erc20_transfer`, `tx_nonce_hash`) under
SEGMENT-ARENA-VALIDATED. No corpus program needs both. `gas_metadata`
rows that remain open, per route:

| Trust policy | Open rows |
| --- | --- |
| none (the default) | 16 |
| `--assume starknet_os.syscall_gas` | 6 |
| `--assume runtime.segment_arena_gas` | 10 |
| both | 0 |

## Felt array descriptors and ownership

The [array specification](../../spec/HairyCairoSpec/Math/Array.lean)
defines two levels of evidence. `hc-math/array/v1` checks the raw
`Array<felt252>` operations. Allocation yields two copies of the chosen
field element. Append constrains the element at the old endpoint and
advances the endpoint modulo the field. These operations admit aliasing
and wraparound. The [execution proofs](../../spec/HairyCairoSpec/Refine/MathArray.lean)
construct standalone machine runs even for those boundary cases.

The stronger `Owned` and `Ready` hypotheses require a disjoint,
nonwrapping reservation, an exact initialized prefix, and free capacity
at the write. `Owned.append` preserves every previously assigned cell.
The standalone owned layout keeps the first 16 addresses free for code
and the frame. `one_owned` composes allocation and append on one image.
The controls reject a stale descriptor, a collision in the unused suffix
and a wrapped endpoint. The raw rule alone provides no program-wide
ownership guarantee.

[Trace.establish](../../spec/HairyCairoSpec/Refine/MathArrayTrace.lean)
composes an allocation and an arbitrary contiguous sequence of single-cell
appends on one immutable VM assignment. The caller supplies the prior heap,
competing reservations and scan budget. Each executed append must use the
previous endpoint and exit registers, with an unwrapped destination. From
one finite reservation check the theorem derives the combined run, contents
in order, preservation of the prior heap and exclusion of every shorter
descriptor. `Trace.one` constructs an instance from the real instruction
encodings. These results leave the program-level ownership obligations open
until the compiler establishes the heap, reservations and execution links
for each reachable path.

Per release, the [declaration checks](../../checker/HairyCairoChecker/Math/Array.lean)
cover 116 of 155 `array_new` statements and 213 of 379 `array_append`
statements. The [width-generic rule](#arrays-of-any-element) covers the
others under a separate version.

## AP tracking controls

[The model](../../spec/HairyCairoSpec/Math/Tracking.lean) separates the
machine allocation pointer from the change reported to the compiler.
Enabling and disabling report a known zero change. Revoking reports an
unknown change. All three operations consume and produce empty tuples.

[The local theorem](../../spec/HairyCairoSpec/Refine/MathTracking.lean)
constructs a zero-step run and proves that every admitted exit preserves
PC, AP and FP. The [checker](../../checker/HairyCairoChecker/Math/Tracking.lean)
also checks the exact Sierra and certificate rows, including the sole
fallthrough, its successor PC, output references, AP marker, alignment
and hints. Matching by PC alone would conflate adjacent zero-width rows.

[Controls](../../tools/check_tracking_math.lean) cover 295 disables, 34
enables and one revocation on each reference release. Tracking the
liveness of saved references across these operations remains a
whole-program obligation.

## Branch alignment

The [arithmetic rule](../../spec/HairyCairoSpec/Math/Align.lean) takes a
padding distance below 2^32. Zero leaves the registers unchanged and costs
zero steps. Positive padding advances AP by exactly that distance and PC
by two words in one step. FP stays fixed. Two paths padded by the difference
from their respective APs to a common upper bound reach that same AP.

[The machine proof](../../spec/HairyCairoSpec/Refine/MathAlign.lean)
constructs both paths with immutable memory and proves the same effect and
empty Sierra result for every permitted exiting run. The
[checker](../../checker/HairyCairoChecker/Math/Align.lean) requires no
generic arguments, one empty output tuple, and the exact instruction and
immediate for a positive adjustment. The padding comes from the checked
statement context. Correct choice of a common target on arbitrary program
paths is a separate obligation. Step count alone does not determine gas.

## Checked narrowing and Starknet addresses

[`hc-math/downcast/v1`](../../spec/HairyCairoSpec/Math/Narrowing.lean)
treats the source and destination as unsigned intervals with cardinalities
`0 < dst < src ≤ 2^128`. For `x < dst`, success retains the integer and
requires the range word `x + (2^128 - dst)`. For `dst ≤ x < src`, failure
drops it and requires `x - dst`. A permitted range word forces both the
branch and the exact integer. The [site checker](../../checker/HairyCairoChecker/Math/Downcast.lean)
checks actual nominal declarations and incoming slots, the range-check
pointer, both ordered exits, placement and the hint. The three sites in
[`conversions`](18-independent-assurance.md#unsigned-narrowing) narrow
the same u128 input to u8, u32 and u64.

[`hc-math/address/v1`](../../spec/HairyCairoSpec/Math/Address.lean)
gives `ContractAddress` and `ClassHash` the same exclusive bound `2^251`.
The [checker](../../checker/HairyCairoChecker/Math/Address.lean) keeps
the nominal families distinct for both checked conversions and both
projections. A checked conversion proves membership or membership in
the complementary interval using three bounded range words. The
[refinement](../../spec/HairyCairoSpec/Refine/MathAddress.lean) admits
every valid split, including different splits of one integer. The
branch and projected value are fixed. In `sn_addresses` the four
operations cover statements 0, 2, 11, 13, 23 and 25 on both routes.
They give no permission to access storage or any external state.

## Integer conversions without a representation change

[The cast model](../../spec/HairyCairoSpec/Math/Cast.lean) checks both
ends of the entire input interval before admitting an upcast. The
mathematical integer must fit the declared target. A field result is its
residue. Removing a nonzero wrapper requires the same nominal base type
and a nonzero input. The two-limb case checks both limbs in order, so a
zero low limb can be legal.

[The resolver](../../checker/HairyCairoChecker/Math/Cast.lean) requires
the actual source, target and wrapper declarations, their permissions
and a nonempty domain. [The refinement proof](../../spec/HairyCairoSpec/Refine/MathCast.lean)
checks all exiting runs, preserves the original cells and constructs a
standalone execution of the deferred reference with zero steps.

[The controls](../../tools/check_cast_math.lean) cover 89 upcast
declarations at 128 sites and four nonzero unwrappings at five sites
in each release. The three elliptic-curve point unwrappings remain
outside this arithmetic rule. Agreement with automatic typing is checked
separately on 49 declarations at 68 sites.

## Relative jumps

[The mathematical definition](../../spec/HairyCairoSpec/Math/Jump.lean)
adds the signed displacement to the address of the jump header modulo
the field prime. Every admitted forward or backward jump lands at its
designated statement, costs one instruction and leaves AP and FP unchanged.

[The checker](../../checker/HairyCairoChecker/Math/Jump.lean) requires a
single explicit Sierra edge with empty data, the exact two words and an
external target. The signed immediate must match the target offset before
field reduction. An alias differing by a multiple of the prime fails.
[The report theorem](../../checker/HairyCairoChecker/Math/Coverage.lean)
recovers the target statement, certificate addresses and kernel offset at
the reported index.

[The machine proof](../../spec/HairyCairoSpec/Refine/MathJump.lean)
constructs the step at those word addresses. It also proves the step is
possible on any loaded, total memory satisfying the setup with positive
FP, including after relocating the image within the address bounds.
Every exiting run reaches the same target with the same registers and
step count. The proof covers this edge only. It implies no termination
claim about a loop that takes it.

The [tests](../../tools/check_jump_math.lean) exercise both signs,
targets at zero and the address boundary, forged certificates and full
instruction decoding. The report checks 439 jumps on 2.19.6 and 414 on
2.22.0.

## Composite values and snapshots

The [mathematical model](../../spec/HairyCairoSpec/Math/Composite.lean)
records each nominal type ID, its width and the ordered cells it carries.
It covers stores, moves, copies, drops, product assembly and projection,
explicit snapshot views and unboxed constructors with 1 through 127 arms.
The constructor sets the selector, right-aligns the payload and zeros
the padding. A move preserves all cells, including existing padding.
`hc-math/snapshot/v1` requires both the unchanged original and its
correct read-only view. A view alone conveys no heap ownership.

The [layout check](../../checker/HairyCairoChecker/Math/CompositeShape.lean)
recomputes member widths, copyability and zero size. All nodes must
agree with the declaration and explicit storage and drop flags. A box
and an array have opaque one-cell and two-cell descriptors respectively.
The [source check](../../checker/HairyCairoChecker/Math/CompositeSource.lean)
traces the actual incoming slots through every predecessor, including
joins. Its proof stops at a matching parameter or a checked producer
signature. A producer's behavior still needs its own proof.

When the exact tree refuses a type, the packet route tries the layout
domain (`opaqueShape`, `layoutRule`). It decomposes only `Struct` and
`Enum` nodes, the only nodes that `record` and `inject` read. Every other
declared type is an opaque leaf. Its width comes from the checker's own
upstream size table. Its permissions are recomputed from the type
declarations with upstream's 2.22.0 type rules
([`declInfo`](../../spec/HairyCairoSpec/Sierra/TypeInfo.lean), a
restatement of each generic type's `TypeInfo` in
`cairo-lang-sierra/src/extensions/modules`; the rules are unchanged from
2.19.6). The producer's `declared_type_info` is only cross-checked: a
disagreement is refused, and so is a type the rules cannot derive: a
cycle, a misplaced argument kind, `Const`, or a circuit component or
instance type. A decomposed node recomputes its width,
storability, droppability, copy flag and zero size from its members, and
must agree with both tables. Each operation checks its own permission at
the root:
[`layoutRule_upstream`](../../checker/HairyCairoChecker/Math/CompositeShape.lean)
proves that a store, drop or copy needs the permission that upstream's
type info (`HasInfo`, a derivation from the concrete declarations alone)
grants the operand, and `HasInfo.unique` that this info is unique.
[`layout_law`](../../checker/HairyCairoChecker/Math/Composite.lean)
proves that `Fits` is the only guard the packet law needs, so the exact
tree's nonzero-width and linear-snapshot guards are not required there.
The permissions only decide which specializations are admitted; the
packet law is the same for every flag value. The
[type-info control](../../tools/check_type_info.lean) refuses a linear
leaf falsely declared duplicatable and a non-droppable leaf falsely
declared droppable, and checks the recomputation against every declared
vector in the 2.22.0 corpus (1,986 equal, none different).
This domain does not remove anything else. Layout-domain rows still need
the complete receipt, the physical placement and the nominal source
closure, so they cover `Uninitialized`, dictionary, builtin-cost and
handle operands only as raw cells.

The nominal types of a producer come from
[ProducerSignature.lean](../../checker/HairyCairoChecker/Math/ProducerSignature.lean):
the signatures of 160 generic operations, transcribed from upstream and
resolved against the program's own type table. A table entry counts only if
the registry selects an implementation and the permissions of every type it
names are recomputed. It types an operand's origin and makes no claim about
its value. The [comparison](../../tools/check_producer_types.lean) checks
every row against the types that the pinned compiler computes for each
declaration of the 2.22.0 corpus, requires that each row occurs there, and
refuses renamed, duplicated and falsely permitted types.
The older producer inventory also names
`alloc_local`, `store_local`, `get_builtin_costs`, `hades_permutation`,
`felt252_dict_new` and `felt252_dict_entry_finalize` as typed boundaries,
each with its exact builder. An unboxed `enum_match_v2` whose arms are
outside the exact tree uses the same domain for its arm slots.

The domain is not receipt-free. A declaration-only layout family for
packet operations would accept the producer and parameter substitutions
that the [controls](../../tools/check_composite.lean) must refuse. The
[held-out test](../../tools/check_generic_packets.lean) withholds the
independent store rules and recovers every single-field result store
through the packet route under `hc-math/packet-store/v1`, never without a
receipt.
It also covers `store_temp<Felt252Dict<u128>>` and
`drop<Uninitialized<felt252>>` only through the layout domain, and
refuses revoked or falsely granted permissions, widened sizes, empty
permission tables and the same operation on another opaque type of the
same width.

The [bridge](../../spec/HairyCairoSpec/Refine/MathComposite.lean)
proves the grouped Sierra result, all exit effects for the actual
compiled fragment under its setting, and a standalone execution on
a canonical frame. [`packet_at`](../../checker/HairyCairoChecker/Math/Coverage.lean)
recovers the receipt, position and derivation used to award coverage.
The [controls](../../tools/check_composite.lean) check 459 reference and
460 native sites in six programs on 2.22.0. Ten one-cell `store_temp`
sites that a packet once covered now have a direct movement rule over
the opaque Box domain. They also change nominal
inputs without changing the physical layout. Across all 100 programs
these rules add 2,937 reference and 2,950 native sites for 2.19.6 and
2,930 reference and 2,947 native sites for 2.22.0. The new
`snapshot_take` rule covers 91 of 109 reference and 94 of 107 native
sites on each release. Heap validity, contents and allocation stay open.

## Moving, copying and discarding values

[Structural.lean](../../spec/HairyCairoSpec/Math/Structural.lean) specifies
`hc-math/structural/v1` over a whole typed value of arbitrary width.
`drop` returns no values, `dup` returns the same value twice and `rename`
returns it once. An empty value is still a value. The
[resolver](../../checker/HairyCairoChecker/Math/Structural.lean) checks
type identity, layout, permissions and every nested member. In this
domain, copying and dropping require an unrestricted type tree.
`preserve_linear` proves that any linear member forces a rename and one
unchanged result. It applies to nested members as well as top-level
range-check and gas values. Aliases such as `snapshot_take` have separate
obligations.

[MathStructural.lean](../../spec/HairyCairoSpec/Refine/MathStructural.lean)
proves the reference effects for arbitrary valid inputs and a concrete
FP-relative execution with zero steps. The
[controls](../../tools/check_structural_math.lean) check signed endpoints,
a nonzero high limb, zero-width products, changes to nominal IDs and
forged token permissions. Including the [composite rules](#composite-values-and-snapshots),
the two reference profiles admit 3,867 of 4,447 sites and 3,871 of
4,451 sites respectively.

[Movement.lean](../../checker/HairyCairoChecker/Math/Movement.lean)
separately proves the raw single-cell cases of all three operations and
`store_temp` for every field residue. Its
[independent specification](../../spec/HairyCairoSpec/Math/Movement.lean)
and FP-relative witnesses remain checked under `hc-math/move/v1`.
Each invocation needs a whole-value, [composite](#composite-values-and-snapshots)
or [storage](#stack-materialization) proof, including at width one.
The single-cell proofs add no second count and provide no fallback.

## Unsigned arithmetic laws

[Unsigned.lean](../../spec/HairyCairoSpec/Math/Unsigned.lean) has no imports.
It uses Lean natural numbers, booleans and options. For a width `w`, put
`m = 2^w`. Inputs satisfy `a < m` and `b < m`. The mathematical definitions
work for arbitrary widths, including the singleton domain at width zero.
Widths used in a Sierra declaration are checked separately.

* Addition returns `(a + b) % m` and a carry exactly when `m ≤ a + b`.
  The independent relation `Sum` requires `r < m` and
  `a + b = r + carry × m`.
* Subtraction returns `(a + m - b) % m` and a borrow exactly when `a < b`.
  The relation `Difference` requires `r < m` and `a + borrow × m = b + r`.
* `equalNat` checks both natural order inequalities. The proof
  `equalNat_iff` relates this test to equality, and `equalNat_eq_beq`
  connects it to ordinary boolean equality.
* `divmod_iff` characterizes an answer by `a = q × b + r` and `r < b`.
  A zero divisor has no answer. The same reconstruction law fixes the
  order and values of the two limbs in a large field conversion.
* `mul_bound` proves the full product fits twice the width.
  `product_split` proves that `mulMod` returns the low limb and reports
  overflow exactly when the high limb is nonzero. `split_product_exact`
  relates a wide product that fits the field to both ordinary and
  constant-divisor Sierra splits by the word modulus. This composition
  counts no additional generic IDs.
* For a square root,
  `sqrt_iff` characterizes the floor by `r² ≤ x < (r + 1)²`.
  `narrow_iff` allows a successful cast exactly when the input fits
  and is preserved in full.

Theorems `add_spec`, `sub_spec`, `carry` and `borrow` check the executable
definitions. `Sum.unique`, `Difference.unique`, `add_total` and `sub_total`
prove uniqueness and existence. For example, 255 plus 1 at width 8 must
give value 0 and carry 1. Changing the carry to 0 breaks reconstruction
even if every compiler returns that same wrong answer.

## Declaration and branch contracts

[The refinement bridges](../../spec/HairyCairoSpec/Refine/MathUnsigned.lean)
connect ordinary arithmetic to the existing Sierra relations. An `Exact`
proof supplies the input precondition, a declared branch, an actual result
and determinism. Its `iff` theorem characterizes every allowed result by
the complete branch and output tuple. The bridge establishes bounds before
recovering natural results from field cells.

The following table uses `N` in `8, 16, 32, 64, 128` and `S` in
`8, 16, 32, 64`. Each returned value occupies a separate cell. An indicated
range-check advance returns the new pointer first, using Sierra field
addition. The checker accepts only the declared operand shapes and widths.

| Generic ID | Branch and data outputs | Range-check advance | Standalone run |
| --- | --- | --- | --- |
| `uN_overflowing_add` | 0 ordinary, 1 carry, both return the residue | 1 | Proved |
| `uN_overflowing_sub` | 0 ordinary, 1 borrow, both return the residue | 1 | Proved |
| `uN_eq` | 1 equal, 0 unequal, no data outputs | None | Proved |
| `uN_is_zero` | 0 zero with no data, 1 nonzero with the original value | None | Proved |
| `uS_wide_mul` | 0 with the full product | None | Proved |
| `uN_safe_divmod` | 0 with quotient then remainder, divisor positive | 3, or 4 for u128 | Proved |
| `uN_sqrt` | 0 with the floor root | 4 | Proved |
| `uN_to_felt252` | 0 with the preserved value | None | Proved |
| `uS_try_from_felt252` | 0 with the preserved value, 1 without data | 2 or 3 respectively | Proved |
| `u128s_from_felt252` | 0 with the single limb, 1 with the nonzero high limb then low limb | 1 or 3 respectively | Proved |

## Field arithmetic

[Field.lean](../../spec/HairyCairoSpec/Math/Field.lean) defines the modulus
`p = 2^251 + 17 × 2^192 + 1` and arithmetic on canonical representatives
without importing the VM, Sierra relations or compiler. Each arithmetic
operation returns branch 0 and one field cell. The zero test selects one
of two branches.

| Sierra declaration | Result for canonical inputs in [0, p) |
| --- | --- |
| `felt252_add` | `(x + y) % p` |
| `felt252_sub` | `(x + p - y) % p` |
| `felt252_mul` | `(x × y) % p` |
| `felt252_div` | For `y ≠ 0`, the unique `q < p` with `(q × y) % p = x` |
| `felt252_is_zero` | Branch 0 with no data if `x = 0`, branch 1 with the unchanged nonzero cell otherwise |
| `felt252_add_const<k>` | `(x + k) % p` |
| `felt252_sub_const<k>` | `(x − k) % p` |
| `felt252_mul_const<k>` | `(x × k) % p` |
| `felt252_div_const<k>` | For `p ∤ k`, the unique `q < p` with `(q × k) % p = x` |

The [field bridge](../../spec/HairyCairoSpec/Refine/MathField.lean)
uses the bound on each result to encode it directly. `TypedFlow.binary`
computes `MathField.answer` for addition, subtraction and multiplication
and uses `binary_exact` for its proof.

For division the independent calculation uses Lean's `Nat.powMod`.
The kernel-checked prime and Fermat proofs justify reconstruction.
`divide_iff` proves both directions for arbitrary natural inputs and
proposed quotients, excluding noncanonical values and zero denominators.
For example, every quotient satisfies the multiplication equation at
0/0. The mathematical and typed domains both reject that input.
`TypedFlow.fieldDivision` requires a nonzero second operand. The
[zero test](../../spec/HairyCairoSpec/Refine/MathUnsigned.lean) uses
the existing independent natural equality test and `zero_exact`.

An immediate declaration has one signed integer `k` and one runtime field
input `x`. Its generic argument uses a sign and little-endian limbs in
`[0, 2^32)`. A nonzero magnitude needs a nonzero high limb and sign ±1.
Zero uses sign 0 and an empty magnitude. The parser checks these constraints
before normalization. The four Sierra specializations impose no fixed
magnitude limit on `k`. `literal_lt` proves that Euclidean reduction of any
signed integer lies in `[0, p)`. `literal_zero` proves the result is zero
exactly for multiples of `p`. `immediate_exact` specializes the binary proofs
at this representative, including the nonzero premise for division.

The upstream specializers differ for immediate division. At
[Cairo 2.19.6](https://github.com/starkware-libs/cairo/blob/v2.19.6/crates/cairo-lang-sierra/src/extensions/modules/felt252.rs#L180-L215)
they check the signed integer against zero. At
[Cairo 2.22.0](https://github.com/starkware-libs/cairo/blob/v2.22.0/crates/cairo-lang-sierra/src/extensions/modules/felt252.rs#L182-L217)
they check divisibility by the field modulus. The mathematical checker
requires a nonzero residue on both profiles, so it rejects constants
`0`, `p`, `−p` and every other multiple of `p`. This comparison concerns
Sierra specialization only.

## Boolean operations

The [truth table](../../spec/HairyCairoSpec/Math/Boolean.lean) has no imports.
It defines conjunction, disjunction, exclusive OR, negation and conversion to
a field element on the tags 0 and 1. The [declaration check](../../checker/HairyCairoChecker/Math/Boolean.lean)
requires the nominal `core::bool` enumeration with two unit variants and
an exact signature. Field conversion also requires the field declaration.
A passthrough that copies a non-Boolean value fails the input check.

[The bridge](../../spec/HairyCairoSpec/Refine/MathBoolean.lean) proves both
directions of the Sierra relation on the typed domain. `check_sound` connects
an accepted result to both evaluators and a concrete execution. `check_total`
covers every legal argument tuple. In the standalone layout OR takes two
instructions, XOR and NOT take one each, and AND and conversion return
deferred expressions. The proof checks the values read from those expressions.
As for arithmetic, the universal CASM result requires the machine premises.

The [executable controls](../../tools/check_boolean_math.lean) use
`boolean_ops` and the NOT declaration in `i128_math`. They exercise all
16 rows, invalid tags, altered nominal identities and wrong output branches.
The inventory additionally needs a valid declaration with an executable
witness for each of the five operators. Sixteen proof mutations change the
truth table, VM frames, typed signatures and registry selections.

## Bounded integers

[The independent model](../../spec/HairyCairoSpec/Math/Bounded.lean)
uses closed intervals with `−P < L ≤ H < P` and `H − L < P`. For a
canonical residue `r`, it chooses `r` if `r ≤ H` and `r − P` otherwise.
Membership is checked on the signed integer. The round-trip and uniqueness
proofs apply within the declared interval. They allow different intervals
to interpret the same residue differently.

[The declaration checker](../../checker/HairyCairoChecker/Math/Bounded.lean)
matches `BoundedInt<L,H>` with its own `NonZero` type. The zero test requires
an interval containing zero. Wrapping requires the entire interval to exclude
zero. These rules cover singleton and negative-only intervals as applicable.
Automatic whole-program typing has its own narrower domain check.

For `bounded_int_guarantee_verify`, the only covered payload is
`BoundedIntGuarantee<0, 2^32 − 1>`. The two range cells hold `x` and
`x + 2^128 − 2^32`. Their joint bounds are equivalent to `x < 2^32`.
[The refinement proof](../../spec/HairyCairoSpec/Refine/MathBounded.lean)
checks the physical reads and constructs a three-instruction verifier run
in the standalone frame. The separate
[split proof](18-independent-assurance.md#deferred-guarantees) requires
all four consumers and derives all eight cells for every input.

The [control driver](../../tools/check_bounded_math.lean) checks all 153
closed intervals with endpoints in `[−8, 8]`, extreme endpoints near
the field modulus, malformed declarations and the two pinned corpus profiles.

## Deferred word decomposition

[The word model](../../spec/HairyCairoSpec/Math/WordWitness.lean) gives
the complete set of possible four-cell results of
`u128_to_u32_guarantees`. Given any three upper residues, exactly one
low residue satisfies the equation modulo the Cairo prime. The evaluator
chooses the usual little-endian split. The raw constraint permits other
answers.

[The machine proof](../../spec/HairyCairoSpec/Refine/MathWordWitness.lean)
constructs a local execution for **every** member of that family. In every
admitted exit the four cells start at the original AP plus five. Seven
steps advance PC by eleven words and AP by nine cells, preserving FP.
The [declaration checker](../../checker/HairyCairoChecker/Math/WordWitness.lean)
requires a unique `u128` and four linear tokens of the same nominal
`BoundedIntGuarantee<0, 2^32 − 1>` type.

Four successful verifications are equivalent to the unique unsigned split.
The theorem `each_required` supplies a returning raw execution on input
zero for each omitted check. Exactly the other three tokens can be verified,
yet the result differs from the split. The local theorem concerns possible
verifier executions in isolation. A program must also connect each token
to its consuming verifier in the same execution.

The [controls](../../tools/check_word_witness.lean) find five producers on
each reference profile. Only `bounded_guarantees` has the paired proof of
the complete chain. The release gate checks the producer, all four token
IDs, the interval and the range pointer between successive verifiers on
both routes. It reports the four exported producers in `blake_guarantees`
individually as unresolved for each release.

## Interval arithmetic

The [mathematical rules](../../spec/HairyCairoSpec/Math/BoundedArithmetic.lean)
use ordinary integers. Given `[a,b]` and `[c,d]`, the sum lies in
`[a+c,b+d]` and the difference in `[a−d,b−c]`. The product interval
uses the minimum and maximum of `ac`, `ad`, `bc` and `bd`. The proof
shows that both bounds are attained, even for intervals crossing zero.
All three intervals must admit unique representatives. The
[declaration checker](../../checker/HairyCairoChecker/Math/BoundedArithmetic.lean)
accepts operands of type `BoundedInt` or a nominal signed or unsigned
integer of 8, 16, 32, 64 or 128 bits. It requires the exact result interval
as a `BoundedInt`. The previous direct-only rules version is rejected.

The [refinement proof](../../spec/HairyCairoSpec/Refine/MathBoundedArithmetic.lean)
recovers the integer result from the output field cell. The builder emits
a deferred reference, so standalone execution has zero steps. The proof
requires the correct evaluated reference and unchanged registers. A later
store has its own physical execution obligation.

The [controls](../../tools/check_bounded_arithmetic.lean) exercise 675
small interval specializations and 3,675 ordered operand pairs. Both
releases contain 71 declarations with two interval operands and 12 with
a fixed-width operand. They occur at 75 additions, 13 subtractions and
22 multiplications per release.
The automatic typing check has a narrower domain. It admits carry and
increment cases and the decrement `[1, 65535] - [1, 1]` with output
`[0, 65534]`. Signed negation requires a right operand in `[−1, −1]`.
The five admitted left intervals are `[−127, 127]`, `[−128, −1]`,
`[0, 128]`, `[0, 126]` and `[1 − 2^63, 2^63 − 1]`. Each automatic
rule must match the independent operation's input and output types and
return the mathematical result on every admitted tuple.

## Stack materialization

[Store.lean](../../spec/HairyCairoSpec/Math/Store.lean) defines
`hc-math/store/v1` over an arbitrary cell type. A legal `store_temp<T>`
consumes one value and returns one value of the same nominal type.
It writes every input cell in order at the entry allocation pointer,
advances that pointer by the width and takes one step per cell.
The [resolver](../../checker/HairyCairoChecker/Math/Store.lean) checks
the automatic value domain, nested permissions, size and declaration
uniqueness. Unresolved types, ambiguous declarations and inputs outside
the admitted domain receive no evidence.

[MathStore.lean](../../spec/HairyCairoSpec/Refine/MathStore.lean) proves
the final registers, cells and result of every exiting execution under
the builder premises, including deferred input expressions. For existence,
it constructs a standalone stack frame and executes the encoded stores
for every admitted input, including width zero. The signed instruction
offset can reach −32,768. Sierra layouts are bounded at 32,767 cells.
[The tests](../../tools/check_store_math.lean) change each destination
cell independently at twelve widths and check same-width type substitution.

A separate [resolver](../../checker/HairyCairoChecker/Math/StoreResult.lean)
checks the exact nominal `PanicResult<(felt252,)>` including the empty
panic marker, tuple tags, array element and storage permissions.
[The physical proof](../../spec/HairyCairoSpec/Refine/MathStoreResult.lean)
transports all three cells of both arms. A newly constructed success has
zero padding. A move preserves any existing padding in `[0, pad, x]`.
For `[1, start, past]`, it preserves the two opaque pointers. This
establishes neither array contents nor reachability of either arm. The
result remains excluded from ordinary input and structural permissions.

[The result controls](../../tools/check_store_result.lean) include the
store at statement 20 of `felt_arith`. Each release gains 146 invocations
across 21 declarations. Counting all admitted storage rules,
7,525 of 7,931 reference stores qualify on 2.19.6 and 7,496 of 7,870
on 2.22.0.

## Ordered products

[Struct.lean](../../spec/HairyCairoSpec/Math/Struct.lean) defines
`hc-math/struct/v1`. The input of `struct_construct` must contain the
declared field IDs and widths in order. `struct_deconstruct` cuts the
aggregate back into those fields. The two directions determine each
other, including empty fields. A missing or extra cell invalidates the
product. The [checker](../../checker/HairyCairoChecker/Math/Struct.lean)
checks nominal identity, nested permissions, and flat member domains.
It refuses a layout that would erase an unproved relation between cells.

[MathStruct.lean](../../spec/HairyCairoSpec/Refine/MathStruct.lean)
proves reference order and exact results for every admissible exit and
constructs a zero-step stack execution with no writes or register changes.
The [controls](../../tools/check_struct_math.lean) include reordered fields,
forged permissions, missing empty results and malformed products.
Including the composite rules, construction and deconstruction cover
1,270 and 443 reference sites on 2.19.6, then 1,266 and 435 on 2.22.0.
A copyable product may use its own fields as snapshots. The composite
rule can also check explicit snapshot views. Five of six reference
`struct_snapshot_deconstruct` sites qualify on both releases.
The positive snapshot witness is a constructed example.

## Type-level constants

The `hc-math/const-immediate/v2` classification counts one generic ID
with two independently checked specializations.

[ScalarConstant.lean](../../spec/HairyCairoSpec/Math/ScalarConstant.lean)
defines `hc-math/scalar-constant/v1` for `const_as_immediate`. It checks the
original integer against the declared interval before computing the field
residue. Field representatives must lie strictly between −p and p.
The other admitted intervals allow the checker to recover the original
integer from the result. A `NonZero` wrapper must name the inner constant's
exact base type and produce a nonzero cell. The
[resolver](../../checker/HairyCairoChecker/Math/ScalarConstant.lean)
checks unique nominal IDs, type permissions and dispatch. The
[execution proof](../../spec/HairyCairoSpec/Refine/MathScalarConstant.lean)
constructs the deferred single-cell reference and checks every permitted
exit from its zero-step fragment.

[The controls](../../tools/check_scalar_constants.lean) cover 15 base
kinds, 13 wrapped kinds, out-of-range literals and mismatched type IDs.
The pinned references have 981 and 990 scalar declarations, accounting
for 1,248 and 1,261 invocations. All these scalar declarations also have
automatic typing rules, including nine per release involving nonpositive
or wrapped carry intervals. Aggregate constants use separate proofs.

[PairConstant.lean](../../spec/HairyCairoSpec/Math/PairConstant.lean)
defines `hc-math/u256-constant/v1`. Two original `u128` limbs represent
`low + 2^128 × high`. Decomposition is unique, and every legal `u256`
has such a decomposition. For `NonZero<u256>`, at least one limb must be
nonzero. The [resolver](../../checker/HairyCairoChecker/Math/PairConstant.lean)
checks the actual `core::integer::u256` tag, the unique limb type,
nested declarations and limb order. It proves the scalar and pair domains
disjoint. [The execution proof](../../spec/HairyCairoSpec/Refine/MathPairConstant.lean)
establishes the exact deferred output on the selected builder.

The [paired controls](../../tools/check_pair_constants.lean) check 61 direct
and eight wrapped pairs on 2.19.6, then 55 direct and eight wrapped pairs
on 2.22.0. All 132 pair declarations also have automatic typing rules.
Together the two specializations cover all 1,324 and 1,330 pinned
`const_as_immediate` invocations. Other aggregate layouts remain open.

## Two-way enums

[Enumeration.lean](../../spec/HairyCairoSpec/Math/Enumeration.lean)
defines `hc-math/enum/v1`. A constructor places the selector first,
right-aligns the payload and fills any padding with zeros. In an ordinary
unboxed enum with an empty second variant, either match encoding returns
the first payload on branch zero or the nominal empty value on branch
one. Matching accounts for every typed inactive tail, including nonzero
cells. Both selectors have witnesses.

The [resolver](../../checker/HairyCairoChecker/Math/Enumeration.lean)
requires an exact type, variant order, permissions and interpreter rule.
A function's success-only return layout can justify its first constructor.
It cannot authorize a match, the error constructor or an array operand.
[MathEnumeration.lean](../../spec/HairyCairoSpec/Refine/MathEnumeration.lean)
proves exact exit effects and constructs an encoded run for each legal
input. Construction is deferred and matching executes one instruction.
[The tests](../../tools/check_enumeration_math.lean) check both encodings,
padding, selector and type substitutions. Including general composite
constructors, the reference reports cover 1,096 constructors on 2.19.6
and 1,093 on 2.22.0, plus 111 matches on each release.
Boxed and legacy snapshot matches remain open.

## Evidence strength

A rules version also says what kind of evidence stands behind a row.
Receipt-bound rules hold the complete kernel receipt of the measured
program: `packet-store`, `packet-move`, `packet-struct`, `packet-enum`,
`snapshot`, `cursor-store`, `local-store`, `redeposit`, `gas-read`,
`downcast` and `address`. Every other version, including every layout
family, is receipt-free: it rests on the declaration and the builder
context and claims no operand provenance.

The packet and cursor rules used to report `hc-math/store/v1`,
`hc-math/structural/v1`, `hc-math/struct/v1` and `hc-math/enum/v1`, the
strings of the declaration-only rules for the same generic IDs, and the
dispatch family reported `hc-math/enum/v1` as well. A reader could not tell
which evidence a row had. They now have their own strings. This changed
labels only: no invocation gained or lost coverage.

[`Coverage.receiptBound`](../../checker/HairyCairoChecker/Math/Coverage.lean)
lists the receipt-bound versions. `strength_at` proves, for every program
and row, that the reported version is in that list exactly when the same
program without a receipt has no rule at that statement. `receiptless`
follows: without a receipt no row reports a receipt-bound version.
`families_free` proves that no layout family can report one on any
declaration. The gate pins the same list in
[check_math_coverage.py](../../tools/check_math_coverage.py) and accepts for
each generic ID only its reviewed versions. The per-statement digests bind
each row to its version, so relabelling a row fails the gate. The summary's
`by_evidence` field counts both kinds.

## Receipt-free layout families

[Layout.lean](../../checker/HairyCairoChecker/Math/Layout.lean) adds a
third route to `Coverage.classify`, after the independent rules and before
the packet route. A `Family` names its generic IDs, its rules version, a
layout type recovered from the declaration, a decidable admission and a
meaning. The family's `agree` theorem proves the meaning once for every
layout. At an invocation the checker only evaluates admission, and
`Layout.complete` turns an admitted layout into the meaning. Admission
uses the program, the declaration and the builder context. It never uses
the kernel report, the producer graph or a source proof, so a family row
makes no claim about the provenance of its operands.

[Dispatch.lean](../../checker/HairyCairoChecker/Math/Dispatch.lean) is
the first family. It covers `enum_match_v2` on any unboxed enum, or the
modern snapshot spelling, whose whole type tree `Composite.shape`
recomputes, with any number of arms. An unboxed enum outside the exact
tree uses the layout domain (`Composite.opaqueShape`) for its arm slots;
a snapshot input still needs the exact tree. The layout is the ordered list of arm
types and widths. Payloads are opaque raw cells, the inactive prefix is
arbitrary, and no payload validity, heap ownership or typing follows. The
standalone frame uses jump offset 1000 for the one- and two-arm builders
and the program's own table words for the binary tree. One sparse trace
per arm is replayed and lifted to every body by `InspectTrace.construct`.
The row reports `hc-math/enum-dispatch/v1`. The typed two-way rule keeps
`hc-math/enum/v1`, and no receipt-bound rule uses either string
([evidence strength](#evidence-strength)).

`Coverage.classifyWith` withholds named independent rules or family keys
for tests, and `Coverage.classify_eq` proves the production classifier
is the empty withholding by `rfl`. The [held-out control](../../tools/check_generic_ops.lean)
withholds the typed Option-like enumeration rule and the dispatch family:
the Option-like `enum_match_v2` declarations in `struct_option` and
`tuple_struct` become uncovered. Restoring only the dispatch family covers
them again under its own version, never the typed one, and mutated size, permission and
type tables are refused. [test_generic_ops.py](../../tools/test_generic_ops.py)
pins the counts. The same file exercises the family template from
[Construct.lean](../../checker/HairyCairoChecker/Source/Construct.lean):
`derive_family` follows a builder's code and discharges each side
condition with `hc_side`, and `Construct.repeat` names width-indexed blocks.

## Fixed-layout families

[Direct.lean](../../checker/HairyCairoChecker/Math/Direct.lean) is the
template for builders with a direct lowering. A `Direct.Rule` gives the
names, version, layout, a decidable nominal check, an arithmetic side
condition, the registry implementation and its relation, and five small
facts: determinism (only for `exact` rules), the input domain, an
inhabitant, totality of the executable evaluator and a law in integers.
`Direct.agree` is proved once for every rule. The refinement of every
built fragment comes from `Impl.direct_sound`, which quantifies over every
input reference list and relative target, so FP/AP offsets, range-check
cells and buffer offsets and displacements are all covered. Per site the
checker evaluates only the nominal check, the side condition and agreement
with the real registry. [DirectRun.lean](../../checker/HairyCairoChecker/Math/DirectRun.lean)
turns one concrete frame into a standalone execution: `derive_family`
follows the builder output and the generic theorem supplies the outcome
and the law. The inventory counts a generic ID only with an execution at
the layout its own fixture declaration admits, so an execution of one
operation cannot stand in for another of the same family. Both pop modes
run on the nonempty and the empty descriptor, `array_get` in and out of
range, and `into_box` on a two-cell payload. `array_pop_front` and
`array_snapshot_pop_front` select the same builder at the same layout and
share their executions.

| Family | Generic IDs | Version | Admitted layouts | Law |
| --- | --- | --- | --- | --- |
| [Trim](../../checker/HairyCairoChecker/Math/Trim.lean) | `bounded_int_trim_max`, `bounded_int_trim_min` | `hc-math/bounded-trim/v1` | range `[lo, hi)`, `-2^128 ≤ lo < hi ≤ 2^128` | branch 0 exactly at the trimmed end, otherwise the operand in the remaining interval |
| [Withdraw](../../checker/HairyCairoChecker/Math/Withdraw.lean) | `withdraw_gas` | `hc-math/withdraw/v1` | constant metadata charge `k < 2^128`, no token counts | branch 0 exactly when `k ≤ g`, remainder `g - k` |
| [MulVerify](../../checker/HairyCairoChecker/Math/MulVerify.lean) | `u128_mul_guarantee_verify` | `hc-math/mul-guarantee/v1` | ordinary verifier | exactly the guarantees with `a * b = hi * 2^128 + lo`, pointer + 9 |
| [MulWitness](../../checker/HairyCairoChecker/Math/MulWitness.lean) | `u128_guarantee_mul` | `hc-math/mul-witness/v1` | ordinary producer, raw (`exact := false`) | output shape only; the limbs are hint cells until verification |
| [ArrayRead](../../checker/HairyCairoChecker/Math/ArrayRead.lean) | `array_pop_front`, `array_snapshot_pop_front`, `array_pop_front_consume`, `array_get`, `array_len` | `hc-math/array-read/v1` | any element width `n` from the size table; `array_len` for `0 < n < PRIME` | the Sierra descriptor relation: pop branch 0 exactly when `a ≠ b` with `[a + n, b]` and a box at `a`; get advances RC by one and boxes `a + i * n` in range; len is the only `q` with `q * n = b - a` in the field |

[HeapDirect.lean](../../checker/HairyCairoChecker/Math/HeapDirect.lean) is
the same template for direct builders whose relation reads the run's
write-once memory. The domain, totality (for some allocation choice) and
law are stated per heap and `HeapDirect.agree` is proved once; the
refinement is `Compiled.ImplementsH` from `Impl.direct_sound`.

| Family | Generic IDs | Version | Admitted layouts | Law |
| --- | --- | --- | --- | --- |
| [Box](../../checker/HairyCairoChecker/Math/Box.lean) | `unbox`, `into_box` | `hc-math/box/v1` | any payload width `n` from the size table; raw (`exact := false`, the `into_box` pointer is the allocation hint's choice) | `unbox` returns exactly the `n` cells at the pointer; `into_box` returns a pointer addressing exactly the `n` input cells (address one when empty) |

### Operations read as their own relation

[Relation.lean](../../checker/HairyCairoChecker/Math/Relation.lean) and
[HeapRelation.lean](../../checker/HairyCairoChecker/Math/HeapRelation.lean)
build the two templates above for operations whose mathematical reading is
the Sierra relation itself. An entry names the operation, the registry
implementation, a determinism proof (for heap-independent operations) and
an evaluator that answers every admitted input with an outcome. The domain
is defined by the relation, so an evaluator that gives up on an input fails
the proof instead of narrowing the claim. Admission fixes the exact name
and number of arguments, which separates operations that share a builder.

| Family | Generic IDs | Version | Open premises |
| --- | --- | --- | --- |
| [ArraySpan](../../checker/HairyCairoChecker/Math/ArraySpan.lean) | `array_slice`, `array_snapshot_pop_back`, `array_snapshot_multi_pop_front`, `array_snapshot_multi_pop_back`, `span_from_tuple`, `tuple_from_span`, `struct_boxed_deconstruct` | `hc-math/array-span/v1` | descriptor ownership and contents |
| [Interval](../../checker/HairyCairoChecker/Math/Interval.lean) | `int_range_try_new`, `int_range_pop_front`, `bounded_int_constrain`, `enum_from_bounded_int` | `hc-math/integer-interval/v1` | operand ranges |
| [Division](../../checker/HairyCairoChecker/Math/Division.lean) | `bounded_int_div_rem` (three lowerings) | `hc-math/bounded-division/v1` | dividend below `N`, divisor in `(0, D)` |
| [WordPair](../../checker/HairyCairoChecker/Math/WordPair.lean) | `u256_is_zero`, `u256_sqrt` | `hc-math/word-pair/v1` | limbs below `2^128` for the root |
| [CurvePoint](../../checker/HairyCairoChecker/Math/CurvePoint.lean) | `ec_point_zero`, `ec_neg`, `ec_neg_nz`, `ec_point_is_zero`, `ec_point_unwrap`, `ec_point_try_new_nz`, `ec_state_add` | `hc-math/curve-point/v1` | operands on the curve; the secant formula is not proved to be the group law |
| [Token](../../checker/HairyCairoChecker/Math/Token.lean) | `null`, `match_nullable`, `qm31_is_zero`, `qm31_const`, `coupon_buy`, `coupon_refund` | `hc-math/cell-token/v1` | box validity, coupon prices |
| [StorageKey](../../checker/HairyCairoChecker/Math/StorageKey.lean) | `storage_address_try_from_felt252`, `bytes31_try_from_felt252`, `storage_base_address_from_felt252`, `storage_address_from_base_and_offset` | `hc-math/storage-key/v1` | bounds of base and offset |
| [Reserve](../../checker/HairyCairoChecker/Math/Reserve.lean) | `gas_reserve_create`, `gas_reserve_utilize` | `hc-math/gas-reserve/v1` | counters below `2^128`, gas balance |
| [SnapshotMatch](../../checker/HairyCairoChecker/Math/SnapshotMatch.lean) | `enum_snapshot_match` | `hc-math/snapshot-match/v1` | payload validity |
| [BuiltinRecord](../../checker/HairyCairoChecker/Math/BuiltinRecord.lean) | `bitwise`, `u8_bitwise` to `u64_bitwise`, `pedersen`, `hades_permutation` | `hc-math/builtin-record/v1` | `Builtin.Contract` (`external_air`) |
| [DictAccess](../../checker/HairyCairoChecker/Math/DictAccess.lean) | `felt252_dict_new`, `felt252_dict_entry_get`, `felt252_dict_entry_finalize` | `hc-math/dictionary-record/v1` | access history and arena (`external_dictionary`, `external_arena`) |
| [BoxedMatch](../../checker/HairyCairoChecker/Math/BoxedMatch.lean) | `enum_boxed_match` | `hc-math/boxed-match/v1` | payload validity and ownership |
| [Accumulator](../../checker/HairyCairoChecker/Math/Accumulator.lean) | `ec_state_init`, `ec_state_add_mul`, `ec_state_try_finalize_nz` | `hc-math/curve-accumulator/v1` | builtin arithmetic, random start (`external_air`, `external_random`) |
| [CircuitData](../../checker/HairyCairoChecker/Math/CircuitData.lean) | `u96_single_limb_less_than_guarantee_verify`, `u96_limbs_less_than_guarantee_verify`, `u96_limbs_less_than_guarantee_verify_v2`, `u96_guarantee_verify`, `try_into_circuit_modulus`, `init_circuit_data`, `add_circuit_input`, `get_circuit_output` | `hc-math/circuit-data/v1` | `Contract96`, bounded limbs, the evaluated buffer (`external_circuit` at `eval_circuit`) |
| [Coefficients](../../checker/HairyCairoChecker/Math/Coefficients.lean) | `qm31_pack`, `qm31_unpack` | `hc-math/qm31-coefficients/v1` | reduced operands |
| [HostRequest](../../checker/HairyCairoChecker/Math/HostRequest.lean) | `print`, `trace` | `hc-math/host-request/v1` | what the host does |
| [WideDivision](../../checker/HairyCairoChecker/Math/WideDivision.lean) | `u256_safe_divmod`, `u512_safe_divmod_by_u256` | `hc-math/wide-division/v1` | the returned product guarantees |
| [BlakeRound](../../checker/HairyCairoChecker/Math/BlakeRound.lean) | `blake2s_compress`, `blake2s_finalize` and both `_guarantees` variants | `hc-math/blake-round/v1` | box validity |
| [ByteOrder](../../checker/HairyCairoChecker/Math/ByteOrder.lean) | `u128_byte_reverse` | `hc-math/byte-order/v1` | the bitwise contract at four records (`external_air`) |
| [PricedGas](../../checker/HairyCairoChecker/Math/PricedGas.lean) | `withdraw_gas_all` | `hc-math/priced-withdraw/v1` | the declared charge (`gas_metadata`), the price table |
| [SyscallRecord](../../checker/HairyCairoChecker/Math/SyscallRecord.lean) | the 27 `*_syscall` IDs | `hc-math/syscall-record/v1` | `SystemCall.Contract`: what the handler does (the external syscall obligation) |
| [CircuitRun](../../checker/HairyCairoChecker/Math/CircuitRun.lean) | `eval_circuit`, `circuit_failure_guarantee_verify` | `hc-math/circuit-run/v1` | `BatchContract` of both modular builtins, strictness of the nullifier (`external_circuit`) |
| [CurveRoot](../../checker/HairyCairoChecker/Math/CurveRoot.lean) | `ec_point_from_x_nz` | `hc-math/curve-root/v1` | none beyond the range-check builtin |
| [ModularInverse](../../checker/HairyCairoChecker/Math/ModularInverse.lean) | `u256_guarantee_inv_mod_n` | `hc-math/modular-inverse/v1` | the eight or two returned product guarantees |
| [HostReply](../../checker/HairyCairoChecker/Math/HostReply.lean) | `cheatcode` | `hc-math/host-reply/v1` | what the host writes (`external_cheatcode`) |

The families from BuiltinRecord on use `HeapRelation`. They state equations
between operands, results and cells of the run's memory. They discharge no external obligation: the checker
derives those from the selected implementation (`ProofScope.classify`), not
from the rule that covers the row, and lists them at the same statement.
A covered syscall therefore says that the request cells hold the caller's own
gas and arguments and that the results are the response cells of the branch
the error flag selects. It says nothing about the state transition.

The curve root is computed by Tonelli and Shanks, and `CurveRoot.unique`
proves that no hint can choose the branch or the ordinate. The inverse comes
from the extended Euclidean algorithm. `ModularInverse.reading` states the
number-theoretic result under the products that the verifiers still owe.

`Unwrap` (`hc-math/unwrap/v1`) covers `unwrap_non_zero<EcPoint>`. It proves
only that the two cells are unchanged. The numeric types stay with
`hc-math/cast/v1`, and a wrapper without values has no rule.

### Squashing a dictionary

[DictSquash.lean](../../checker/HairyCairoChecker/Math/DictSquash.lean)
covers `felt252_dict_squash` with `hc-math/dict-squash/v1`. The fragment
loops, so the contract is `Compiled.Dynamic`: a completed run satisfies the
squash protocol of its own memory, with exactly the steps and stack growth of
the protocol's usage record. `Meaning.reading` gives the result on maps, each
key once with its last value, under `Squash.Conditions`. Those conditions
stay external (`external_squash`, `external_arena`, `range_check`). The two
standalone executions squash an empty dictionary and two accesses of one key.

### Pointers obtained through a return

[ProgramPointer.lean](../../checker/HairyCairoChecker/Math/ProgramPointer.lean)
covers the four builders that `call` a `ret` at a fixed distance and compute a
pointer from what the call saved. Their local run leaves the statement's own
words, so their contract is `Compiled.Realizes` with the return as part of
the run. For a constant or a circuit it includes that the declared words are
in the loaded bytecode at the distance the registry computed.

| Generic ID | Result | Open premises |
| --- | --- | --- |
| `get_builtin_costs` | the word after the runner's `ret` | the contents of the price table (`runtime_table`) |
| `local_into_box` | the address of the `n > 0` local cells, from the saved frame pointer | ownership of the box |
| `const_as_box` | an address whose cells are the declared constant | none about the cells |
| `get_circuit_descriptor` | the address of the gate table and both gate counts | the circuit itself (`external_circuit` at `eval_circuit`) |

All four report `hc-math/program-pointer/v1`, and each has a standalone
execution that includes the call and the return.

### Arrays of any element

[ArrayBuild.lean](../../checker/HairyCairoChecker/Math/ArrayBuild.lean)
covers `array_new<T>` and `array_append<T>` for every element type whose
permissions the checker recomputes from upstream's rules and whose width is
in the size table (`hc-math/array-build/v1`). An append advances the end by
the declared width, and `ArrayBuild.stored` proves that every completed run
finds the element's cells in memory from the old end on. The felt252 rule
`hc-math/array/v1` keeps its rows.

### What a missing bridge line means

The release gate prints `<ID>: missing bridge` when the generic ID is not in
the group with both an exact reading and a standalone execution. The line
makes no statement about soundness of the compiled fragment: every local
family already has a refinement theorem in the registry. It is closed only
by a rule that `Coverage.classify` applies, with the ID in its inventory
and a constructive execution at a layout admitted for that ID.

| Kind of proof missing | IDs |
| --- | --- |
| No exiting execution exists | `unsafe_panic` |
| Whole-program calls | `function_call`, `coupon_call`, `dummy_function_call` |

`unsafe_panic` asserts that a cell equals its own successor. No run leaves
it, so the exiting witness this criterion asks for cannot exist. Its rows stay
uncovered.

The array family states pointer arithmetic on the two-cell descriptor
only. It makes no claim about segment contents, descriptor well-formedness
or ownership. `tools/check_array_math.lean` requires that a felt252
`array_new` or `array_append` keeps `hc-math/array/v1` and that every other
one reports exactly `hc-math/array-build/v1`, disappears when that family is
withheld, and is refused under a forged width, permission or type table.

[Narrowed](../../checker/HairyCairoChecker/Math/Narrowed.lean) proves the
same template for `downcast` (any `Impl.downcast F T` with
`0 < T < F ≤ 2^128`, branch `x < T`, pointer + 1) but is deliberately not
in `Coverage.families`: `downcast` rows still require the checked receipt,
and `tools/check_narrowing.lean` keeps rejecting a receipt-free downcast
row. The receipt-bound version is a [site rule](#layout-rules-at-a-checked-statement).

### Layout rules at a checked statement

`store_local`, `downcast` and the four address conversions need evidence from
the statement itself. Their exact rules recognize fixed shapes of the
surrounding program. When none applies,
[Sited.lean](../../checker/HairyCairoChecker/Math/Sited.lean) admits a layout
rule under a separate, receipt-bound version. A row then requires the complete
receipt, the unique declaration with operand and result types resolved from
the program, the kernel's own references, fragment and words at this
statement, widths equal to those types, the consumption of every operand, and
a finite typed derivation of every operand over all incoming edges.
`Coverage.local_store_at`, `downcast_at` and `address_at` recover this
evidence from a reported row.

| Rule in [SiteRules.lean](../../checker/HairyCairoChecker/Math/SiteRules.lean) | Generic IDs | Version | Law |
| --- | --- | --- | --- |
| LocalCells | `store_local` | `hc-math/local-cells/v1` | the local reads back as every cell of the source value |
| ShortCast | `downcast` between ranges with one check at each nontrivial end | `hc-math/short-cast/v1` | branch 0 exactly for a value in the target range, value unchanged |
| AddressSite | both address conversions and both projections | `hc-math/address-site/v1` | branch 0 exactly below `2^251`; a projection keeps the cell |

A derivation fixes the nominal type of an operand and not its numerical
range. That the source value of a cast lies in its declared range is a
premise of the relation, not a result of the row. The `hc-math/local-store/v1`
rule also proves the token accounting of the slot; a LocalCells row does not.

### What a family row does not claim

A covered row of a layout family does not claim that a CASM execution
exists at its own layout. It carries refinement of every run of the built
fragment, the domain, a total evaluator and the law. The constructed
executions are the single layouts above, one or two per generic ID. The
integer, cast, store, constant and dispatch rows do carry an execution.

The release gate reports `array ownership` at every array descriptor
operation, reads included, since no rule here establishes a well-formed
or owned descriptor.

No receipt-free family row claims operand provenance, a value for cells outside
the Sierra outputs, deferred or external settlement, or, for
`withdraw_gas`, that the charge is the right one (`gas_metadata`).
Runtime-priced `withdraw_gas` remains open. [check_generic_ops.lean](../../tools/check_generic_ops.lean)
also withholds the trim and withdrawal families: the trim declarations
in `small_checks` and `mutual_recursion` and the withdrawal in `loop_sum`
become uncovered and return with the same version, while an empty type
table, a wrong name, a missing metadata charge or token counts are refused.

## What the checker establishes

[The checker](../../checker/HairyCairoChecker/Math/Integer.lean) takes
a rule version, a Sierra program, a declaration, an implementation context,
a list of inputs and a proposed answer. It operates on canonical field
cells. Callers decoding raw integers must check the external encoding
before any field reduction. The inputs to this API are already decoded.

1. `resolve` requires an exact name, matching generic arguments and agreement
   with the implementation selected by the real registry. For arbitrary
   programs and layouts, `resolve_of_mem` covers 83 declarations without
   generic arguments. `resolve_immediate` covers four families with one
   decoded signed integer and binds its raw value to the selected
   implementation. The coverage driver checks all 87 names for duplicates.
   The checker derives the integer or field rule version from the declaration and
   rejects any mismatch, including substitution of a signed rule for an
   unsigned rule.
2. `Domain` checks each input width, including equality, zero and square
   root where implementations are shared. `check_total` supplies an answer
   for every admissible tuple of a declaration without generic arguments. The
   `immediate_proved` theorem in the controls establishes acceptance of
   the precise answer for every valid immediate and rejects every answer
   for a forbidden divisor. `check_iff` gives the exact condition for
   acceptance, including the version, resolution, domain and Sierra result.
   Unknown operations, invalid shapes and zero divisors fail closed.
3. `agreement` shows that two independently accepted proposals coincide.
   `agrees` relates predictions to successful ordinary Sierra interpreter
   steps. A missing answer cannot pass the check.
4. For declarations without generic arguments, `builds` exhibits a registry
   build on distinct frame cells. `standalone_selected` supplies the actual assembled words
   and output references to registry dispatch and proves that the selected
   implementation is exactly the one which built the fragment. This includes
   the second signed jump, whose relative displacement lives at word 14.
   For immediate operations `immediate_proved` verifies selection in
   every context, including the one derived from the assembled words.
   `check_casm` quantifies over every matching build and every
   exiting VM run satisfying `Compiled.Setting`. It fixes the mathematical
   branch and outputs, including the range-check pointer. The conclusion
   retains the verified exit, register change, step count and output
   references. Arbitrary witness cells are permitted under the VM and
   setting hypotheses. These include code loading, register bounds,
   readable inputs, range-check validity, exit placement and total memory.
5. `check_realized` constructs a matching local execution for every
   accepted tuple satisfying `Placed`. `complete_at_frame` supplies both a
   checked answer and a run from the operand domain and placement alone.
   For declarations without generic arguments, `frame_inhabited` excludes
   empty domains.
   Each immediate row also requires a concrete decodable nonzero literal
   and a standalone run for every admitted literal and input. The memory, exit
   registers and step count satisfy `Setting` and the exact `Outcome`
   for every runtime limit in these primitive semantics.

## Signed integers

[Signed.lean](../../spec/HairyCairoSpec/Math/Signed.lean) defines
`hc-math/sint/v1` with no imports. For a width `b`, put `h = 2^(b-1)`.
Each operand is in `[-h,h)`. Given the unreduced integer result `z`, the
mathematical answer to overflowing addition or subtraction is
`((z + h) % (2*h)) - h` with Euclidean remainder. The side of the interval
crossed is a separate observation. A signed difference compares the
mathematical inputs and returns the unsigned residue modulo `2*h`.

[The signed bridge](../../spec/HairyCairoSpec/Refine/MathSigned.lean)
fixes each Sierra branch, output cell and range-check advance. Its exactness
theorems include preconditions, existence of the mathematical Sierra step,
a declared branch and determinism. The table uses `iN` for each of the five
widths 8, 16, 32, 64 and 128. A wide product is available through 64 bits.

| Operation | Successful result and other outcomes | Range-check advance |
| --- | --- | --- |
| `iN_overflowing_add_impl`, `iN_overflowing_sub_impl` | 0 in range, 1 below, 2 above. Each returns the signed residue. | 2 in range below 128 bits, 1 otherwise |
| `iN_diff` | 0 when the left operand is at least the right, 1 otherwise. Both return an unsigned word. | 1 |
| `iN_wide_mul` | 0 with the full signed product at twice the input width | None |
| `iN_try_from_felt252` | 0 with the preserved cell if representable, 1 without data otherwise | 2 on success below 128 bits, 1 on success at 128 bits, 3 on failure |
| `iN_eq` | 1 for equal balanced integer representatives, 0 otherwise | None |
| `iN_to_felt252` | 0 with the same signed value encoded as a field element | None |

Both signed equality operands must be in the declared interval. For
example, 255 and the field encoding of −1 are distinct, and 255 is outside
the signed byte domain. The separate automatic typing checker also checks
the declared types of the variables.

## The two standalone layouts

Both layouts start at PC 0. The first external target is 1000. Signed
overflow uses 2000 for the second external target. The 42
operations without range checks start at AP 12 and FP 10. Equality writes
a subtraction witness and decodes two or three instructions. A zero test
takes one instruction. The division witness puts the quotient at AP 12,
executes the multiplication assertion against the original input cells
and exits at PC 1 with AP 13. For immediate division the VM reads the
signed divisor at PC 1 and exits at PC 2 with AP 13. Widening products,
embeddings, field addition, subtraction and multiplication, including
their immediate forms, use deferred output references with zero
local instructions. The output proof evaluates the references in the original
frame. `equality_natural` also starts from bounded naturals and proves
acceptance and execution after field encoding.

For the other 45 operations, `Placed` fixes the initial range-check pointer
to 128. The [frame construction](../../spec/HairyCairoSpec/Refine/LocalWitness.lean)
places code below 64, the pointer and inputs at FP 64, temporaries from
AP 67 and range-check cells from 128. The data operands vary over their
entire declared domains. Lean proves the actual instruction steps,
bounds on the populated range-check cells, and exit from the code.

* Unsigned addition constructs a carry or ordinary path. Below 128 bits the
  ordinary path checks the sum biased by `2^128 - m`. A subtraction
  checks the ordinary difference or adds `2^128` to the field difference
  on borrow. The declared outputs still wrap at `m`.
* Signed overflow constructs both external paths and the in-range path.
  The in-range path takes four instructions at 128 bits and six at smaller
  widths. Each overflow path takes six. A signed difference reuses the
  subtraction trace after proving the two compiled fragments equal,
  including the width-specific output references.
* Division supplies the remainder, gap `b - r - 1` and quotient.
  The 128-bit path selects a small factor and checks a fourth biased cell.
* The nine square-root instructions use four checks, including the gaps
  `x - r²` and `2r - (x - r²)` that certify the two bounds on the root.
* Narrowing proves both branches against the actual width-dependent
  immediate words. The 128-bit conversion also handles the largest
  possible high limb of a canonical field element. Successful signed casts
  take three instructions at 128 bits or five at smaller widths. The failure
  path takes ten instructions and checks three cells.

These standalone witnesses leave whole-program placement,
memory compatibility between invocations, resource assumptions and
execution of a particular serialized artifact open. Local operation
acceptance alone cannot justify a production or source-level verdict.

## Running and reviewing controls

Run the following commands from the repository root.

```sh
make lean
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_signed_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_boolean_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_bounded_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_bounded_arithmetic.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_store_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_store_result.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_struct_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_structural_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_scalar_constants.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_pair_constants.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_enumeration_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_jump_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_cast_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_word_witness.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_tracking_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_frame_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_array_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_local_store_math.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_store_cursor.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_operation_coverage.lean)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_signed.lean ../conformance/corpus)
(cd checker && lake env lean -DwarningAsError=true --run ../tools/check_math.lean)
python3 -I tools/check_math_coverage.py
python3 -I tools/check_math_mutations.py
```

[The Lean controls](../../tools/check_math.lean) compare the proof-carrying
inventory with an independently pinned list of literal IDs. They exercise
all 65,536 ordered u8 pairs for addition, subtraction, equality, product
splitting and division. They compare 5,189 boundary cases (2,114 unsigned,
2,059 signed and 1,016 field) against executable Sierra steps. They resolve
four real declarations from `u32_math` and seven immediate declarations
from `int_consts`, also replaying the latter on the 2.22.0 corpus when
that generated fixture is present. Negative cases include malformed inputs,
changed pointer advances, changed branch or data cells, and identical
wrong carry proposals from two hypothetical producers.

The [typed field controls](../../tools/check_automatic.lean) check 68
combinations of declaration, operator and immediate argument. The math
controls also check the selected typed rule on every field replay. The
field cases include 56 ordinary divisions, eight zero tests and separate
refusals for each zero denominator. The 760 accepted immediate cases
compare against signed integer congruences on the original literal, up
to magnitude `2^256 + 5`. The controls also require 40 refusals at the
five divisors `0`, `±p` and `±2p`. They reject malformed signs and limbs
and require the typed checker to reject another integer with the same
residue. A separate proof checks the raw argument count and value of
every successfully resolved declaration.

[The signed controls](../../tools/check_signed_math.lean) compare the
centered formula with independently constructed piecewise answers for
all 65,536 signed byte pairs and 324 wider pairs, plus field boundaries.
They check 263,424 results, including pointer wrap. [Registry probes](../../tools/check_signed.lean)
exercise the real implementation selected by each signed declaration, the
extreme signed inputs, malformed widths, changed operand types and the
observed result cells of `sint_ops` and `i128_ops` in both pinned profiles.

[The coverage gate](../../tools/check_math_coverage.py) reads the actual
Lean inventory, constructive evidence, registry families and call classifier.
It rejects an unclassified ID, coordinated rename, unsupported witness,
overstated coverage or duplicate. Use `--print` to inspect a proposed
updated report. Changes to the catalog, literal sets and proof coverage
require review together.

[The mutation controls](../../tools/check_math_mutations.py) use Lean's
dependency parser to restrict the independent definitions to the prelude
or explicitly named mathematical modules. An injected Sierra import must
fail that comparison. The controls compile the unmodified files and submit
changes to Lean over standard input. Each edit must break the named proof. These include
a relaxed carry threshold, division by zero, a nonunique residue, reversed
equality branches, a widened range-check bound, an incorrect VM witness,
a changed immediate, a relocated upper jump read from the wrong word,
a renamed declaration, stale version acceptance,
reversed signed operations, incorrect endpoint inclusions and interchanged
overflow branches. Field trials change the modulus, replace modular
subtraction with saturating subtraction, substitute another operator
and make the typed evaluator read the second operand twice. Other trials
remove a nonzero premise, change the asserted quotient cell and exchange
the zero-test targets. Immediate trials change the divisibility law,
truncate negative literals, reverse the subtraction operands, weaken the
division domain, alter the decoded argument, rename an operation and
substitute a different immediate in instruction memory.
For changes to signed and field formulas the controls recompile the
Sierra bridge against the edited definitions in the same Lean input.
The checks do not edit the checkout. They test
specific failure modes and cannot establish that all possible future
specification errors will be detected.

## Scalar literal proofs

[Literal.lean](../../checker/HairyCairoChecker/Math/Literal.lean) checks
standalone declarations for unsigned and signed integers at all five widths,
`bytes31`, `class_hash`, `contract_address`, `storage_base_address` and `felt252`.
A storage base must lie in `[0, 2^251 − 256)`. The checker applies that bound
to the generic operation and to the wrapped type-level literal. This rule
covers the deferred scalar in `sn_storage`. It leaves the conversion from
an arbitrary field element and the storage syscall separate. The table specifies
half-open intervals before reduction. The field case accepts signed integers
and computes their residues. The checker requires exactly one generic value
and zero runtime operands.

The kernel checks every registry family against the independent interval
table. `total` covers every legal literal for every registry layout, and
`binding` ties a successful prediction to the raw decoded integer. The exact
Sierra result, conditional CASM theorem and constructed local run use that
same value. A deferred immediate exits the fragment with zero instructions.
This does not prove a later store or its gas charge.
