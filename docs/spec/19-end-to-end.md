# 19 The end-to-end statement

This chapter defines one claim about a source program and its compiled artifact:

> Against every host that respects a printed interface, every **accepted run** of the artifact shows a
> behaviour of the source at an allowed cost. At every input and placement such a run exists, and it
> ends in a return, a panic, an exhaustion reported by the host or a refusal.

An accepted run is a run of [`Casm.Step`](../../spec/HairyCairoSpec/Casm/Step.lean) in a total memory
with the public cells, which also satisfies the listed `rules` (`Accepts`). It is **not** the same as a
proof that the AIR accepts. `Casm.Step` has no successor for a wrapped address or a malformed
instruction, and the AIR may have one. For checked code `FieldCorrect` closes this gap up to a cited
model of the AIR step, `Air.Step`. That the deployed AIR allows no more than this model is not proved (19.7).

The Lean definition is `Correct` in
[Statement.lean](../../spec/HairyCairoSpec/EndToEnd/Statement.lean). It answers section 1 of
[issue #46](https://github.com/teddyjfpender/hairy-cairo/issues/46).

**Status.** The definitions, the theorems in 19.5, the linking theorem in 19.8 and the controls in
19.9 are proved. One concrete platform exists: `direct` observes one call of one function, without gas
or system calls (19.7). The first compiler receipt is an instance: unsigned addition at five widths,
compiled by Cairo 2.22.0. It covers one program with fixed words, not a class. Linking is proved for any host and exercised on test contracts of one
instruction. A model of the AIR step is in 19.7, with a theorem that every run it allows in checked code is a
run of `Casm.Step`. The instance is also stated over that model (`Addition.fieldCorrect`). Not done: a
Starknet platform or host, end-to-end claims for programs with calls or loops, and an independent review
of the model. The instance is conditional on `air.range_check` and on `Air.Step` as a model of the AIR. No
release count changes, and no artifact is “end-to-end validated”.

## 19.1 Modules

| Module | Contents |
| --- | --- |
| [`Source/Contract`](../../spec/HairyCairoSpec/Source/Contract.lean) | `Preserves`, extended here with `comap` (other inputs) and `map` (a common reader) |
| [`EndToEnd/Open`](../../spec/HairyCairoSpec/EndToEnd/Open.lean) | Programs that talk to a host, interfaces, `Refines`, meters, executable trees |
| [`EndToEnd/Observation`](../../spec/HairyCairoSpec/EndToEnd/Observation.lean) | Outcomes, Starknet requests and replies, the host contract, resource relations |
| [`EndToEnd/Statement`](../../spec/HairyCairoSpec/EndToEnd/Statement.lean) | `Platform`, `Accepts`, `Shows`, `EndToEnd`, `Correct` |
| [`EndToEnd/Arrival`](../../spec/HairyCairoSpec/EndToEnd/Arrival.lean) | From a padded trace and a partial memory to an accepted run |
| [`EndToEnd/Closed`](../../spec/HairyCairoSpec/EndToEnd/Closed.lean) | Existing receipts for programs without requests, seen as open programs, and printed tariffs |
| [`EndToEnd/Forward`](../../spec/HairyCairoSpec/EndToEnd/Forward.lean) | A control-flow check for code without calls and backward jumps, proved for every memory |
| [`EndToEnd/Enabled`](../../spec/HairyCairoSpec/EndToEnd/Enabled.lean) | From the meaning of an instruction to a step of the machine, at any address |
| [`EndToEnd/Direct`](../../spec/HairyCairoSpec/EndToEnd/Direct.lean) | The platform for one call of one function, and the claim from local facts |
| [`EndToEnd/Link`](../../spec/HairyCairoSpec/EndToEnd/Link.lean) | Contracts that call each other behind one host, and the claim about the whole system |
| [`Air/Step`](../../spec/HairyCairoSpec/Air/Step.lean) | A model of what a Cairo AIR allows in one step, over field elements. **For review**, not derived from constraints |
| [`Air/Bridge`](../../spec/HairyCairoSpec/Air/Bridge.lean), [`Air/Controls`](../../spec/HairyCairoSpec/Air/Controls.lean) | Its exact relation to `Casm.Step` for one step, and a counterexample for each condition |
| [`Air/Run`](../../spec/HairyCairoSpec/Air/Run.lean), [`Air/Code`](../../spec/HairyCairoSpec/Air/Code.lean) | Runs of the model, a check of bytecode with calls and loops, and the theorem that every allowed run of checked code is a run of `Casm.Step` |
| [`EndToEnd/Field`](../../spec/HairyCairoSpec/EndToEnd/Field.lean) | `FieldCorrect`, the claim over runs of the model, and how `Correct` implies it on `direct` |
| [`EndToEnd/Controls`](../../spec/HairyCairoSpec/EndToEnd/Controls.lean), [`EndToEnd/DirectControls`](../../spec/HairyCairoSpec/EndToEnd/DirectControls.lean), [`EndToEnd/LinkControls`](../../spec/HairyCairoSpec/EndToEnd/LinkControls.lean) | Positive and negative examples, checked by `make lean` |
| [`checker/EndToEnd/Receipt`](../../checker/HairyCairoChecker/EndToEnd/Receipt.lean) | From an artifact that the receipt checker accepts to the claim |
| [`checker/EndToEnd/Addition`](../../checker/HairyCairoChecker/EndToEnd/Addition.lean), [`AdditionRun`](../../checker/HairyCairoChecker/EndToEnd/AdditionRun.lean), [`AdditionControls`](../../checker/HairyCairoChecker/EndToEnd/AdditionControls.lean), [`FieldControls`](../../checker/HairyCairoChecker/EndToEnd/FieldControls.lean) | The instance for compiled unsigned addition, its accepted runs, and refusals |

## 19.2 What is observed

A behaviour is a `Trace` and an `Outcome`.

- An `Event` is a `Request` with its `Reply`, in execution order. A request has a selector, the gas
  handed over and the contents of its arguments. A reply has the gas handed back and either result
  data, revert data or `garbled`. Pointers are never observed. The selector is data, so a new system
  call needs no new case.
- An `Outcome` is an `Ending` and the gas left.

| Ending | Meaning | Settled |
| --- | --- | --- |
| `returned data` | Normal return | yes |
| `panicked data` | Panic with this data | yes |
| `exhausted` | The host stopped the run for lack of gas | yes |
| `refused reason` | The host turned the invocation away before its first step | yes |
| `diverged` | The source runs for ever | no |
| `malformed` | The final memory holds no result of the declared shape | no |

A stuck state is not in this table, because it is not an outcome. A source tree has a separate
`stuck` leaf. On the target, an input without any accepted memory violates `provable`.

## 19.3 Decisions

| Question in issue #46 | Decision | Reason |
| --- | --- | --- |
| Observable behaviour | The ordered requests and replies, the ending with its data, and the gas left | A caller or callee can see all of them. |
| Refinement order | Equality of behaviours. Every target behaviour is a source behaviour, and every source behaviour is realised. | CompCert weakens equality for two reasons: a nondeterministic source, and source programs that “go wrong” (Leroy, section 2.1). Neither applies. Once the host is fixed the source has one behaviour, and `Defined` excludes stuck programs. |
| May the target panic where the source does not? | No. Panic data is compared exactly. | Callers branch on it. |
| May the target run out of gas earlier? Later? | Neither, relative to the tariff the source meaning is indexed by | Cairo source fixes no cost, so its meaning needs a tariff. A cheaper build has another tariff. A looser relation does not help: at a budget where one side has run out and the other returns, the endings differ. |
| Out of gas | Three separate events. A failed `withdraw_gas` is handled by the program and is not visible as such. A system call without enough gas is a failed reply. `exhausted` is for a host that stops the run. | See 19.6 for the 2.22.0 runner. |
| “Or out of gas” as an escape | Not allowed | The CakeML theorem permits early exit at a resource limit, and its authors note that a compiler whose output always runs out of memory satisfies it (Tan et al., section 2.3). Cairo does not need this: the prover supplies the memory. |
| Range-check failure | Never an outcome | Such a run is not accepted. If every memory fails at some input, `provable` is false. |
| Divergence | Can be written in the source, can never be certified | `settles` excludes it, and no accepted run is infinite. An unmetered program therefore needs a termination proof. |
| Resources | Gas is exact, inside the observation. Every other counter is `exact` or `atMost` per invocation (`within`), target first. | A program can read gas and branch on it. It cannot read its step or builtin counts. A bound with slack is a larger printed source count. |
| Admissible inputs | One type for the whole profile. Malformed calldata, an unknown entry point and a zero budget are inputs. | An input that is not in the type cannot be checked. A compiler that drops an entry point is caught by `Correct.refusal`. |
| Initial state | `Platform.start` and `Platform.cells`, for every placement in `fits` | They are public, and the theorem does not depend on where the loader puts things. |
| Who answers system calls | Any host that respects the interface `A` | It is the only premise about the outside world, and it appears in the statement. |

**Inflated tariffs.** A compiler could print a very large tariff, or a source meaning that always
runs out of gas, and refine it exactly (`Controls.useless`). A receipt must therefore print two more
facts: a comparison of its tariff with a reference the verifier owns, and `Reaches`, which says that
each entry point can reach a return. `EndToEnd.reaches` carries the second to the artifact. The
comparison is not defined yet.

If the two compiler routes use different tariffs, their source meanings differ and
`Preserves.parallel` does not relate them.

## 19.4 The host contract

`Interface` says which replies a program may assume. It must give every request an allowed reply, so
it cannot be empty. `Interface.cover` proves that quantifying over host strategies loses no allowed
trace. A strategy sees the whole history, which includes the effects of re-entrant calls.

`hosted shape limit` is the Starknet instance. A profile chooses the shape of successful data and the
maximum length of revert data. The rest is fixed:

| Clause | Why | Control |
| --- | --- | --- |
| A reply holds at most the gas of its request. | Otherwise a metered loop need not end, and its source is not defined. | `endless`, `ends` |
| Revert data has a bounded length. | Otherwise some allowed reply fits in no memory, and a correct program cannot be certified. | `unlimited` |
| Every request may fail. | A profile must not assume that callees succeed. | `hosted_may_fail` |
| A garbled reply never occurs. | The host writes the record. | `host_refuses` |

The bound on successful data belongs in `shape`. The gas clause speaks about the same fact as the
opt-in contract `starknet_os.syscall_gas`, and the assumption that replies come from the host as
`starknet_os.syscall_io` in [chapter 2](02-trust-base.md). A receipt that uses `hosted` must name them.

## 19.5 The statement

`Platform` describes the execution system. The verifier's profile fixes it. A compiler cannot.

| Field | What it is | Who enforces it |
| --- | --- | --- |
| `admissible` | Static rules for artifacts | Checked by the validator |
| `refuses` | Invocations the host turns away, with the reported outcome | Host contract |
| `fits` | Allowed placements | Loader, as public input |
| `start` | Entry registers | Public input of the proof |
| `cells` | Code, arguments and the saved frame. A Starknet platform also needs the return instruction after the code and the price pointer. | Public memory of the proof |
| `halt` | Final program counter | Public input of the proof |
| `rules` | Facts that hold for **every** prover, such as range checks and the bound on trace length | AIR and builtin contracts. Each clause needs its own row in [chapter 2](02-trust-base.md). |
| `read` | The trace, outcome and counters shown by a finished run | A definition. It needs differential tests against 2.22.0. |

Programs that call the runtime helper execute the word after the code. A platform for them must put it
into `cells`, or the prover would choose it (`starknet_os.program_tail`).

`Accepts` requires a total memory with the public cells, a run of `Casm.Step` up to the first arrival
at `halt`, and `rules`. `Shows` is what the reader reports for such a run, or the refusal. The three
clauses of the claim are:

```lean
structure Correct A rel fine (src : Meter s K) (m : Platform P' I Q R O K L) a b : Prop where
  real     : s.admissible a ∧ m.admissible b ∧ Nonempty I ∧ ∀ i, ∃ l, m.fits b i l
  sound    : ∀ {i l mem tr o k}, A.Conforms i [] tr → m.fits b i l →
    Shows m b i l mem tr o k → fine o ∧ ∃ j, src.cost a i tr o j ∧ rel i k j
  provable : ∀ {i l e}, A.Meets i e → m.fits b i l →
    ∃ mem tr o k, Shows m b i l mem tr o k ∧ Follows e [] tr
```

- `sound` covers every memory, so it assumes no honest prover and no hint. `rel i k j` relates the
  target cost `k` to a source cost `j`.
- `provable` says that an accepted memory **exists**. That the 2.22.0 VM finds it is an operational
  claim, which needs tests.
- For a release, `O` is `Outcome` and `fine` is `Outcome.Settled`. Another `fine` weakens the claim,
  so a receipt must print it.

`EndToEnd` is the form that a receipt proves and that composes. It states `Refines` (which is
`Preserves` against every allowed host) for some prover, the resource bound, and that the source
settles.

It is meant for sources with **one behaviour against each host**. It asks for one prover that realises
every source behaviour, and a prover fixes one memory per input, host and placement. A source with more
behaviours at one input than there are placements has no `EndToEnd` (`EndToEnd.one_behaviour`), even
where `Correct` holds (`two_behaviours`). Use `Correct` and `Correct.compose` for such sources.

| Theorem | Content |
| --- | --- |
| `EndToEnd.correct` | A receipt implies the readable claim. |
| `EndToEnd.one_behaviour` | The restriction above, for a single placement. |
| `Correct.endToEnd` | The converse, for a defined source with one behaviour against each host. `trees_unique` supplies this for trees. |
| `Pass.trans` | Passes compose. A `Pass` is `Refines` (behaviour, both directions, progress) and `Bounded` (costs). |
| `EndToEnd.compose`, `Correct.compose` | A pass followed by a receipt is a receipt, and the same for the readable claim. The stages may relate costs differently, as long as the relations chain. `Correct.compose` needs no determinism. |
| `EndToEnd.weaken` | A receipt also holds for a stricter host, a looser cost relation and more endings. |
| `closed_iff`, `closed_pass` | For a program without requests, `Refines` is exactly `Preserves`, so existing receipts are passes. |
| `Correct.ends` | At every input, allowed host and placement an accepted run exists, and it is settled. |
| `Correct.refusal` | What the host turns away, the source turns away with the same outcome. |
| `EndToEnd.reaches` | If the source can return, so can the artifact. |

## 19.6 Facts about Cairo 2.22.0

Read from `cairo-lang-runner` 2.22.0, `src/casm_run/mod.rs`:

- A system call with too little gas gets a failed reply with `Syscall out of gas` and keeps the gas
  (`deduct_gas`, `fail_syscall`).
- A panic of a called contract becomes a failed reply with `ENTRYPOINT_FAILED` appended to its data.
  The caller continues with the gas the callee left. The callee's state changes are dropped
  (`call_contract`, `call_entry_point`).
- The callee starts with the counter of the caller after the price of the call, plus the initial budget
  that this price contains (`call_entry_point`).

So exhaustion inside a system call can be handled by the caller.
[`Host.V1`](host-assurance.md) treats it as uncatchable and must not be used as the host of this
statement. The runner is a test host. Which sequencer version is authoritative for deployment is not
decided.

## 19.7 From the proof system to `Accepts`

### The direct platform

`direct` covers the extent of one call: from the entry point to the first arrival at the return address.
Who calls does not matter. The entry code of the 2.22.0 runner uses a frame like this one: a `call`
wrote the caller's `fp` and the return address, and the return address lies before the function's code.

The artifact is the list of words **and the table of entry points**, both compiler output. Receipts read
the table from the certificate (`artifact`). A claim is therefore about the entry points that the
certificate reports, and nothing compares them with those of a deployed class. `Entry` is
the calling convention, which the verifier fixes: the position of the function in the program, argument
cells, result width, cells of the range-check pointer, stack space, and the reading of the result. The
reader and the counters see the invocation and the received range-check pointer.

| Field | Value |
| --- | --- |
| `fits` | `Placement.Legal`: code, frame and range-check segment in this order, below `2^63`, and a return address outside the code. The saved `fp` and the return address are independent and otherwise free. The claim covers **every** legal placement. |
| `cells` | Code, arguments, the caller's `fp` and the return address |
| `rules` | `RangeRule` only |
| `read` | Result cells below the final `ap`, the step count, and the range-check cells between both pointers. An unexpected shape is `malformed`. |
| `refuses` | A function that is not in the entry table, or for which the compiler reports no entry point. The source must refuse it too (`dropped_entry`). |

`Accepts.returns` shows that every accepted run is the body followed by one `ret` of its own frame.
`direct_part` connects this to a longer execution: any trace that enters the function in such a frame
and later is outside the code returned to its caller at a first arrival `t`. If `RangeRule` holds
between the entry state and `t`, the trace up to `t` is an accepted run of the call. The rule is needed at
this one state. At another final `ap` it would read some other cell of the frame as the returned
pointer, and be false (`other_ap`). `caller_run` applies the theorem to the compiled `u8` addition inside
a run that starts with the `call` and ends after the `ret` of the caller. `Addition.part` states it for
every accepted addition receipt, with the sum and the flag that the caller finds.

Limits of this platform:

- The caller is not verified. That it passes the right arguments and reads the result correctly is a fact
  about the caller's code.
- `RangeRule` holds for an entry function whose range-check pointers are the public bounds of the
  segment. It is not justified for an inner call.
- The order of the segments is fixed. A frame below the code is not covered.
- The word after the code is not public. Programs that call the runtime helper there are out of scope,
  and `forward` refuses them.
- Steps are bounded, not exact. The printed bound is the longest path. Steps of the caller are not
  counted.
- No gas, system calls or Starknet entry points.

### The first instance

`Addition.endToEnd` states the claim for the source
`fn main(x: uN, y: uN) -> (uN, bool) { x.overflowing_add(y) }` with N in 8, 16, 32, 64 and 128.
This is an instance for **one program**. `AddTranslation.Verified` accepts exactly this source text and
one fixed list of bytecode words per width (`CompiledAdd.words`, see `compiled_eq` for `u8`). The proof
that a run exists follows these words by hand for two code shapes (`AdditionRun`). Another program, or
other words for this one, needs its own receipt. The general part is `receipt` in
[Receipt.lean](../../checker/HairyCairoChecker/EndToEnd/Receipt.lean): it applies to every artifact that
`Automatic.check` accepts, but its side conditions `Fit` must be shown for each program. One of them,
`honest`, needs a proof that a run exists.

`Addition.runs` gives the claim in plain words. `through_sierra` and `through_lir` obtain it by
composition with the existing passes. Its premises are:

| Premise | Kind |
| --- | --- |
| `AddTranslation.Verified`: the receipt for these source bytes, Sierra, CASM and certificate | Decided by `verify` |
| `Extra`: the range-check segment check passed, and the signature puts the pointer in the expected cell | Decided from the artifacts |
| `RangeRule`, inside `direct` | Assumed for every prover, contract `air.range_check` |
| `Casm.Step` has every run of the machine, inside `Accepts` | Premise of `Addition.endToEnd` only. `Addition.fieldCorrect` replaces it by the next row. |
| The deployed AIR allows no more than `Air.Step` | Assumed for every prover, not proved. `Air.Step` is a model for independent review (below). |

No premise holds only for an honest run. `Automatic.Run` assumes where a run goes, how far `ap` moves
and that range checks hold. `backend` derives these facts from the public cells, `forward` and
`RangeRule`. Existence is proved by building a memory at each placement (`image`).
The obligation `honest` of `receipt` asks for one accepted run with the expected cells. For addition it is
discharged.

### Comparison with the 2.22.0 VM

[check_end_to_end.py](../../tools/check_end_to_end.py) compiles the five programs with upstream and
runs them. Lean decides the conditions of `Accepts` and evaluates `Platform.read` on a memory in the
frame of the runner. Values, steps, range checks and program counters must agree. Wrong branches, wrong
placements, changed cells, a changed word and a changed entry point must be refused. The runner's
report contains no memory, so the script lays out its own: the test does not show that the memory of the
VM is accepted. `make test-assurance` runs it. The
[source mutations](../../tools/check_source_mutations.py) change the contract, the acceptance conditions,
the reader, the counters, the entry table, the range rule, the model of the AIR step, the code check and
the claim over field elements. Each change must break a theorem or a
guard.

### Parts of the bridge

The AIR theorem of Avigad et al. (their Figure 1) yields a total memory `F → F` and a register trace
of fixed length with a given initial state, final `pc` and final `ap`. The step from there to
`Accepts` has these parts:

| Part | Status |
| --- | --- |
| Total memory | Required by `Accepts`. `RunS.fill` proves that every partial run extends to one. A partial memory could otherwise leave the result cell unset (`partial_memory`). |
| Fixed trace length | `direct_part` cuts one call out of a longer trace, given the range rule at its return. For a platform whose `halt` holds `jmp rel 0`, `Run.arrives` turns a trace that ends there into a run up to its first arrival. |
| Range checks | `RangeRule`, in `rules`. This is the opt-in contract `air.range_check` of [chapter 2](02-trust-base.md), stated on the cells of the entry convention, with all four clauses. |
| Control flow | `Layout.check` settles where a run can go, also with calls, recursion and loops. For forward code `Accepts.returns` says more: every accepted run is the body followed by one `ret` of its own frame. Jumps to a target read from memory are **open**. |
| Field addresses | Proved for checked code (`Layout.covers`). **Open** for a pointer from memory that is used at a negative offset: the premise `Deep` remains. |
| Malformed instructions | Proved for checked code. Every allowed run stays at the listed instructions, and each of them decodes and is `Determined`. |

### A model of the AIR step

[`Air.Step`](../../spec/HairyCairoSpec/Air/Step.lean) states which transitions a Cairo AIR allows.
Registers, addresses and values are field elements, and memory is a total function `F → F`. **It is a
model that needs independent review.** It is not derived from constraints, and no deployed AIR or
verifier has been verified here. It was written by hand from these sources. For the first three rows
`VMAgreement.next_iff` proves that it was copied correctly:

| Clause in `Air/Step` | Source |
| --- | --- |
| `Memory`, `State`, `Word.size`, `op0`, `op1`, `resAux`, `res`, `dst`, `nextPc`, `nextApAux`, `nextAp`, `nextFp`, `Asserts`, `Next`, `Step.cpu` | [`Verification/Semantics/Cpu.lean`](https://github.com/starkware-libs/formal-proofs/blob/d0dd8279612a248cbc6bf6d286030bf0bb2a37ff/Verification/Semantics/Cpu.lean), same names. Avigad et al., section 3. |
| `Word`, `flags`, `toNat` | `Instruction.lean` in the same folder |
| `Agrees`, `offset` | `Option.Agrees` and `BitVec.toBiased16` in `Util.lean` in the same folder |
| `Words`, `Blake`, `Extension`, `extended`, `Step.ext`, `State.Narrow`, `Step.wide` | [stwo-cairo](https://github.com/starkware-libs/stwo-cairo/tree/2b1fb4ded5496fb2db4e8261cd5ee5ef6b710839/crates/cairo-air/src/components): `blake_compress_opcode.rs`, `qm_31_add_mul_opcode.rs` and their subroutines |

What the sources cover:

- Avigad et al. prove that the **Stone** constraints imply `NextState`, the source of `Step.cpu`
  (`final_correctness`). Their theorem also has public-data conditions and excludes a small set of
  verifier challenges.
- The same repository now has a Lean proof for the **S-two** opcode components with the same `NextState`
  (`Stwo/Verification/AirInfra/Soundness/FinalSoundness.lean`, `trace_sound`). It assumes at most `2^29`
  steps and bounded initial registers. Its list of opcodes has no Blake2s and no packed arithmetic.
- We read the statements of both theorems. We did not build or check either proof, nor compare their
  constraints with a deployed verifier.
- The main build does not connect `Step.ext` to the two extension components. The optional build
  [does](23-machine-models.md#236-airstepext-and-the-s-two-rows), under listed premises. For Blake2s one of them is
  that the ten rounds are correct. S-two computes with registers modulo `2^31 - 1`, so an address can wrap. Therefore
  `Step.wide` allows every next state if `ap` or `fp` is `2^29` or more at an extended instruction.
- The Cairo whitepaper (ePrint 2021/1063) is the source that Avigad et al. formalise. Its text was not
  available for this comparison, so no clause is cited from it directly.

**`Step.ext` shares definitions with `Casm.Step`**: `Casm.decode`, `Casm.extUpdates`, `Packed.Holds` and
`Blake.compress`. For the extensions the theorems below therefore compare how operands are addressed, how
memory is read and how registers move. They say nothing about the flag table, the packed arithmetic or the
compression function. An error there is on both sides. `Step.cpu` shares no such definition, except the field
arithmetic of `Felt`.

An optional build with Mathlib closes part of this gap ([chapter 23](23-machine-models.md)). There `Step.cpu` is
**proved equal** to the published `NextState`, and the flag table, the packed arithmetic and the
compression function are compared with the separate definitions of cairo-vm-lean. `make check` does not
run it.

An instruction of the model is any combination of fifteen flags. Where the flags contradict each other,
the source leaves a register undefined, and then **every** value is allowed (`free_pc`, `free_ap`, `free_fp`).

`Casm.Step` counts in natural numbers. `State.of` reduces its registers to the field, and `Memory.lower`
repeats a field memory with period `PRIME`. The relation for one step is proved:

| Theorem | Content |
| --- | --- |
| `Step.of_casm` | Every `Casm.Step` in a memory that agrees with the field memory is an `Air.Step`. No conditions. |
| `Step.to_casm` | An `Air.Step` from registers `s` is the reduction of a `Casm.Step` from `s`, under the four conditions below. |
| `Step.casm_iff` | Given the last condition, the first three are also necessary. |
| `Step.det` | Under them the next state is unique. |

| Condition | Meaning | Counterexample without it |
| --- | --- | --- |
| The word decodes | At most one flag per group, no result logic on a conditional jump, and no `ap` flag on a call | `two_jumps`: any next `pc`. `call_ret`: any `ap` and `fp`, and no return address is checked. |
| `Determined` | A conditional jump neither compares nor adds its result to `ap`. **`Casm.decode` accepts such words.** | `jnz_assert`: a comparison that asserts nothing. `jnz_add`: any next `ap`. |
| `Above` | No operand address is below zero, also for operands the instruction does not use | `below_dst`, `below_op0`, `below_op1`, and `below_pointer`, where all registers are large and the pointer is a cell |
| `Near` | At a Blake2s or packed instruction, `ap` and `fp` are below `2^29` | `wide`: any next state |

Passing `PRIME` upwards needs no condition, because the lowered memory repeats. `Accepts` quantifies over
every memory, so this one is included. The registers of `Casm.Step` may then exceed `PRIME`: between
canonical registers there need not be a step (`past_prime`, `Step.to_casm_canonical`).

Decoding is sufficient for a unique next state, not necessary: `jnz_sum` has one next state in the model
and is still refused by `Casm.decode`.

### From one step to a run

`Layout.check` reads the bytecode and an untrusted proposal: the reachable instructions (`starts`), the
largest offset below a register (`low`), and the uses of pointers at negative offsets (`deep`).
`Layout.covers` holds for every field memory with the code and the two saved words of the entry frame.
A run of the model from an instruction in `starts`, of at most `2^64` steps up to the first arrival at the
return address, is a run of `Casm.Step`. Before the end it is always in the loaded code, and no register
wraps.

| Fact | Source |
| --- | --- |
| Code, frame, saved `fp` and return address are canonical addresses, and the return address is outside the code | Placement (`Placement.Legal`) |
| No register offset leads below zero | Placement and code: `low` is at most the entry `fp`. `Legal` ensures this if `low` is at most the number of words and arguments plus two. |
| Every reachable word decodes and is `Determined`. Static jumps and calls lead to listed instructions. | Code |
| `ap` never decreases and grows by less than `2^32` per step | Code |
| `ap` stays below `PRIME` | Code and trace length. **`n ≤ 2^64` is a premise** about public data of the proof. Forward code does not need it (`FieldAccepts.casm_forward`). |
| `ap` and `fp` are below `2^29` at each Blake2s or packed instruction | Code, or placement and trace length: `Fits` holds if the code has none (`plain`), or if the entry `fp` plus the number of steps times the largest growth of `ap` (`rise`) is below `2^29`. |
| Each `ret` goes back to its caller with the caller's `fp` | The run: `call` asserts both saved words, and memory is fixed. |
| A pointer used at offset zero or more does not lead below zero | Arithmetic, for every value of the cell |
| A pointer used at a negative offset does not lead below zero | **Cannot be derived.** The cell may hold any value that the constraints of the run permit. `Deep` asks for it at the listed instructions only. |
| The target of a jump through memory | **Cannot be derived** from this check. The check refuses such code. |

`needs_deep` shows that `Deep` cannot be dropped. For `[fp + 1] = [[fp] - 1]; ret` all other premises hold, the
prover stores zero in the pointer cell, and the model allows a run to the return address. `Casm.Step` has
no such run. Only pointers below `2^15` can cause this. A proof that a pointer lies in a segment would
exclude them, and we have none here.

`Layout.returns` treats a longer trace: if it enters the code in a frame of a caller and ends outside the
code, it has a first arrival at the return address, with the saved `fp`.

### The claim over field elements

`FieldAccepts` is `Accepts` with a run of `Air.Step` in a field memory. The rules and the reader see the
same memory at natural addresses and the canonical registers. `FieldCorrect` has the three clauses of
`Correct`, with `FieldAccepts` in place of `Accepts`. `Correct`, `EndToEnd` and `direct` are unchanged.

`FieldAccepts` and `FieldCorrect` quote `Air.Step`, so they include its clause `wide`. For code without Blake2s and
packed instructions (`plain`) the clause never applies, because it needs such an instruction. Every proved instance
is of this kind. For other code it would change both halves of a claim: `sound` must also cover the wide steps, and an accepted
run in `provable` may contain one, although no S-two row need exist for it. `EndToEnd.field` does not accept such code.

| Theorem | Content |
| --- | --- |
| `FieldAccepts.casm`, `casm_forward` | On `direct`, a run that the model allows is accepted in the old sense. |
| `Accepts.field` | The converse for forward code, needed for provability |
| `Correct.field` | `Correct` implies `FieldCorrect`, given both directions |
| `field_part` | An accepted call inside a longer trace of the model, as `direct_part` |
| `EndToEnd.field` | For every artifact with `Fit` whose code passes the check without `deep` and has no extended instruction (`plain`) |
| `Addition.fieldCorrect`, `Addition.fieldRuns` | **The instance**, as a claim and in plain words. The premise about `Casm.Step` is gone. `RangeRule` remains. |

### How much code the check covers

[check_air_coverage.py](../../tools/check_air_coverage.py) runs the check on the 100 programs of the 2.22.0
corpus, from every entry point in the certificate, and pins the class of each. This counts code to which
`Layout.covers` applies. It is **not** an end-to-end claim about these programs, and no release count uses it.

| Class | Programs |
| --- | --- |
| Covered, with only the placement and the trace length as premises | 76 |
| The same, but the entry `fp` must be at least 794, more than `Placement.Legal` ensures (`u256_muldiv`) | 1 |
| Also needs the return word behind the code, which `direct` does not make public (`starknet_os.program_tail`) | 12 |
| Has packed instructions, so it also needs `Fits` (`qm31_ops`) | 1 |
| Has Blake2s instructions: needs `Fits` and the return word (`blake_blocks`, `blake_guarantees`) | 2 |
| Needs `Deep` | 4 |
| Needs `Deep` and the return word | 3 |
| Refused: a jump through memory (`boxed_enum_gas`) | 1 |

`Layout.covers` speaks about a list of loaded words, so for the classes with the return word it applies to the code with that word
appended. That the word is there is then a premise.

## 19.8 Linking

A claim about one contract is conditional on its interface. This section puts proved contracts
behind one host and removes that condition.

### The host

`Host` owns a world `W`, which holds everything that outlives a frame: storage, and the table of
deployed classes. An invocation `I` names a frame: contract, entry point, arguments, budget, depth.

| Field | What it says |
| --- | --- |
| `child` | The frame that a request starts **and the world it starts in**, or none if the host answers by itself |
| `serve` | The host's own answer and the new world |
| `reply` | What the caller is told about a finished callee |
| `commit` | The world after a frame. For a failed call it must give back the world at its entry, and then `Runs.rollback` applies. For a failed deployment it must also remove what `child` added, such as the new address, so the result is **not** the entry world and `Runs.rollback` does not apply. |

`Runs` relates a frame and a world to an outcome, a world and the total cost of the frame and all
frames below it. A callee sees the writes of its caller, and the caller goes on in the world the callee
leaves. Re-entrant calls are therefore included.

`child` returns a world because a request can change it before the callee runs. In the 2.22.0 runner,
`deploy` registers the address before the constructor starts and removes it if the constructor fails.
`deploys` shows that the order is observable: a constructor that is called back succeeds only
if its address is already known.

The host is a **definition to review and test**, not a consequence. A wrong host gives a true theorem
about a wrong system (`trusts_commit`).

### The theorem

Each contract `j` has its own invocation type `X j` and its own claim. `cls` and `arg` say which contract a
frame runs and with which invocation, so no contract has to prove anything about the frames of another.
`Correct.link` has these premises, where `A j` is the interface of contract `j`:

| Premise | Meaning | What happens without it |
| --- | --- | --- |
| `each` | `Correct` for each contract, under its own interface | `needs_live_callee`: a callee without accepted runs leaves its caller without accepted runs. `needs_exact_gas`: an artifact that hands over one unit of gas less makes the callee refuse. |
| `closed` | Every reply of this host, with these **source** contracts behind it, is allowed by the caller's interface | `needs_closed`: the caller relies on success, and the callee panics. `needs_gas_bound`: the callee returns more gas than it got. |
| `wf`, `less` | Calls get smaller in a well-founded order, such as the remaining depth | `needs_measure`: two contracts that call each other for ever. Every other premise holds. |
| `le`, `zero`, `add` | The relation on totals contains the relation on frames and is closed under addition. `within_total` proves the last two for `within`. | Not a semantic condition |

Each control refutes the **conclusion**, not only the premise. The result is `Linked`:

- `sound`: whatever the provers of all frames do, the outcome and the final world are those of a linked
  source run, the total cost is allowed, and the outcome is settled.
- `provable`: every frame in every world has a complete run in which all frames are accepted.

Two runs of the same frame may have different placements. `sound` covers any allowed placement of each
run, and `provable` holds for every choice of one placement per frame.

`link_preserves` states the same without costs as `Preserves` between two linked systems, so it composes
with other passes. There a system is stuck if some frame is stuck against an allowed host or if no
honest run ends, which covers endless nesting. `EndToEnd.link` derives it from receipts. Contracts may
differ in language, platform and prover.

### Discharging `closed`

`Contracts.closed` reduces `closed` to separate obligations. Each contract must keep a guarantee `G`
under allowed replies, such as “returns at most the gas it got”. For each caller, a reply built from a
callee that keeps `G` must be allowed. A frame invariant `Inv` can relate the world to the history of
the frame. Callers and callees may rely on each other, because every linked run is finite.

`Closed` ranges over all requests that a caller could make, not only those it does make. An
interface should therefore promise nothing for requests its contract never makes. The callee of the
example does this (`sure`).

### The example

`caller` hands 50 units of gas to `callee`. The callee writes 9 to storage and panics with 42. The caller
catches the panic and returns the data. Each artifact is a real `ret` step whose reader takes the reply
from unconstrained memory, and each has its own interface: the caller expects failures, and the callee
relies on its write.

`certain` states what every accepted linked run shows: return data `[0, 42, 'ENTRYPOINT_FAILED']`, 40
units of gas left, storage as before the call, and two steps in total. It also states that such a run
exists.

### What is missing

- **No Starknet host.** `chain` in the example is test data. A real host needs differential tests against
  the runner and a decision about the authoritative sequencer (19.11).
- **One run per frame.** `Runs` gives every frame its own accepted run. That one proof of a block contains
  such a run for each frame, with replies as `Host` says, is an assumption about the Starknet OS.
- **Inner traces.** The linked claim shows the outcome, the final world and the total cost. Events of inner
  frames are visible only if the world records them.
- **Aborted runs.** If the host stops a transaction inside a call, no theorem speaks about the frames that
  were cut off.
- **Host costs.** Totals count the frames, not the work of the host.
- **Mixed counters.** `within_total` needs one mode per counter for the whole system. A counter that is
  exact in one frame and bounded in another has a bounded total.

## 19.9 Controls

The test platforms execute one encoded `ret`. The source of each is a tree. All rows are theorems in
[Controls.lean](../../spec/HairyCairoSpec/EndToEnd/Controls.lean).

| Theorem | Expected result |
| --- | --- |
| `identity`, `identity_receipt`, `identity_reaches` | Holds for every argument and memory, with an exact step count, in both forms |
| `conversation` | Holds for an open program against every allowed host |
| `cheaper` | One step fewer passes `atMost` and fails `exact` |
| `hint_hole` | Refused: the answer comes from a cell that no instruction constrains |
| `dearer` | Refused: one step too many |
| `always_exhausted`, `always_refused` | Refused: nothing useful is ever shown |
| `no_rules`, `no_room`, `undecodable` | Refused: contradictory rules, no placement, a stuck first instruction. `sound` alone would hold. |
| `wrong_panic` | Refused: changed panic data, and a panic reported as a return |
| `wrong_gas_left`, `wrong_gas_passed`, `kept_gas` | Refused: any change in observed gas |
| `dropped_event`, `reordered` | Refused: a missing request, and two in the wrong order |
| `stuck_source` | Refused, even against itself |
| `unsettled`, `unsettled_endings` | Refused: a malformed result or divergence, even if the source has the same |
| `deaf` | Refused: every shown run is right, but some allowed host cannot be answered |
| `relies_on_host`, `relies_on_bound` | An artifact that depends on a clause of the interface holds under it and is refused without it |
| `two_behaviours` | A source with two behaviours: `Correct` holds and `EndToEnd` is refused |
| `partial_memory`, `padded` | The two bridges in 19.7 apply to a real run |
| `endless`, `ends`, `unlimited`, `host_refuses` | The clauses of the host contract are needed |
| `useless` | Accepted, and exposed only by the failure of `Reaches` |

These are in [DirectControls.lean](../../spec/HairyCairoSpec/EndToEnd/DirectControls.lean).

| Theorem | Expected result |
| --- | --- |
| `composed` | Two passes and a receipt compose, with an exact last stage below bounded ones |
| `behaviour_alone` | Refused: behaviour is preserved, but the upper program prints a smaller cost |
| `stuck_pass`, `wrong_pass` | Refused: the lower program is stuck, or returns another word, on one input |
| `fork_forward`, `fork_refused` | The control-flow check accepts a branch, and refuses each wrong entry of its table |
| `shapes_refused` | Refused: an endless loop, a call, a jump through memory and a jump out of the code |
| `pair_receipt` | The whole claim holds on `direct` for a program with two functions, at every legal placement |
| `caller_frame`, `caller_trace` | The claim covers a frame with a return address below the code and another saved `fp`, also inside a longer trace |
| `pair_dearer`, `inner_return` | Refused: a printed bound one step too low, and a return address inside the code |
| `swapped_entries`, `dropped_entry` | Refused: the right code with a wrong entry table, or one that reports no entry point |

These are in [LinkControls.lean](../../spec/HairyCairoSpec/EndToEnd/LinkControls.lean). Section 19.8
explains the `needs_` theorems.

| Theorem | Expected result |
| --- | --- |
| `linked`, `linked_receipts` | Two separate claims under two interfaces give the claim about the system, in both forms |
| `certain` | Outcome, gas, storage and total steps of every accepted linked run, and that one exists |
| `needs_closed`, `needs_gas_bound`, `needs_exact_gas`, `needs_live_callee`, `needs_measure` | Refused: one premise is dropped, and the linked claim is false |
| `trusts_commit` | Accepted with a host that keeps the writes of a failed frame. The final storage is wrong. |
| `reentrant` | Refused: an interface that promises two equal reads around a call. The callee re-enters and writes. |
| `deploys` | A constructor that is called back succeeds exactly if its address is registered before it runs |

These are in [Air/Controls.lean](../../spec/HairyCairoSpec/Air/Controls.lean), next to the counterexamples in
19.7.

| Theorem | Expected result |
| --- | --- |
| `applies`, `packed_applies` | All conditions hold together on an ordinary and on an extended instruction |
| `refuted` | A false equality has no next state in the model |
| `no_instruction` | A cell from `2^65` has no next state in the model |

These are in [FieldControls.lean](../../checker/HairyCairoChecker/EndToEnd/FieldControls.lean).

| Theorem | Expected result |
| --- | --- |
| `loop_covered` | A program with a call and a loop passes the check, the model allows a run of eight steps, and it is a run of `Casm.Step` |
| `needs_deep` | Without `Deep` the conclusion is false, with every other premise true |
| `refused` | One ordinary conditional jump is accepted. Refused: the same jump with a comparison or with `ap += res`, two jump flags, a jump and a call through memory, a jump out of the code, an operand below the allowance, a missing start |

These use the words of the accepted `u8` artifact and are in
[AdditionControls.lean](../../checker/HairyCairoChecker/EndToEnd/AdditionControls.lean).

| Theorem | Expected result |
| --- | --- |
| `needs_rule` | Refused: without `RangeRule` the prover reports an overflow for `255 + 0` |
| `caller_run` | A whole run of a caller contains the accepted call of `255 + 1`, and the rule holds at its return |
| `part_applies` | For every accepted receipt, input and legal placement, a trace meets every premise of `Addition.part`, and its conclusion follows |
| `other_ap` | Refused: the range rule at a final `ap` that the run does not reach |
| `wrong_word`, `dropped_entry` | Refused: one changed immediate, and a missing or unreported entry point |
| `wrong_shape`, `tight` | Refused: a reader of two cells, and a bound of eight steps |

## 19.10 Relation to other work

- **Vertical composition.** Passes that already prove `Preserves` compose by `Preserves.trans`.
  Passes between open programs prove `Refines`, which is an instance of `Preserves`. `Pass` adds
  the costs. A pass that prints the same tariff on both sides says nothing about the cost of an
  execution. Only the last stage does.
- **Simulation.** Forward simulation with a deterministic target gives the backward direction only
  within one fixed memory, because `Casm.Step.det` fixes the memory and the prover chooses it. The
  pattern suggested in section 3 of the issue therefore needs a separate argument for every accepted
  memory.
- **Other definitions of accepted runs.** `Target.platform` states the accepted runs of
  [chapter 21](21-target-progress.md) as a `Platform`, and `accepts_iff` proves that they are the same.
  `direct_iff` compares them with `direct` (section 21.11). Section 21.12 has
  `EndToEnd` instances for `Target.platform`, and two weaker claims with their own names:
  `UpToPanicData` and `SoundOnly`.
- **Linking.** The claim for a contract that calls others is conditional on its interface. Section
  19.8 discharges the interface, for a given host and given callees.

Not covered: runs that a host aborts between two instructions, and infinite source traces as
observations.

## 19.11 Open decisions

These need the repository owner. The statement works with either answer, except where noted.

1. Which reference tariff bounds the printed one? Proposed: the prices of upstream 2.22.0.
2. Which sequencer version is the authority for calls between contracts?
3. Is `Host.V1` corrected, or kept as a model of one workload?
4. The first instance relies on the opt-in contract `air.range_check`. May a release claim do the same? If
   not, it has to wait for a proof of that contract.
5. `Correct` assumes that `Casm.Step` has each run that the proof system accepts. May a release claim
   rest on that premise? Proposed: no. Use `FieldCorrect`, which is proved for the first instance. The
   owner then decides whether `Air.Step` is an acceptable model of the deployed AIR, after an independent
   review against the sources in 19.7.
6. The theorem for code with loops or calls assumes a trace of at most `2^64` steps. Which bound of the
   deployed verifier justifies this?

## 19.12 Reproduce

```sh
make lean rs
make audit-axioms
make lint-structure
python3 tools/check_end_to_end.py rs/target/release/hc-oracle
python3 tools/check_air_coverage.py rs/target/release/hc-oracle build/targets/2.22.0/corpus
```

## References

- X. Leroy, [Formal verification of a realistic compiler](https://doi.org/10.1145/1538788.1538814),
  CACM 2009, section 2.1.
- Y. K. Tan et al., [The verified CakeML compiler backend](https://doi.org/10.1017/S0956796818000229),
  JFP 2019, section 2.3.
- J. Avigad et al., [A verified algebraic representation of Cairo program execution](https://arxiv.org/abs/2109.14534),
  CPP 2022, section 3 and Figure 1. Lean source: [starkware-libs/formal-proofs](https://github.com/starkware-libs/formal-proofs).
