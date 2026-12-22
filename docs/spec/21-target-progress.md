# 21 Whole programs from Sierra to the Cairo machine

This chapter states what it means for one CASM artifact to implement its Sierra program as a whole:

> Every run that the proof system accepts, on any memory a prover writes, shows an outcome of the
> Sierra call. Every Sierra outcome is reached by the reference prover, whose run always returns and
> is always accepted.

The claim is `Whole` in [Artifact.lean](../../checker/HairyCairoChecker/Target/Artifact.lean). It is
`Preserves` from [chapter 17](17-source-assurance.md) between two instances of `Source.Semantics`.

**Status.** Defined, with controls. The Sierra side is proved for every program that the semantic
gate accepts and whose signatures read. **No compiled program has `Whole` yet.** The adversarial
direction and the honest direction for CASM are open. No receipt uses this chapter and no release
count changes.

## 21.1 Modules

| Module | Contents |
| --- | --- |
| [`Target/Prover`](../../spec/HairyCairoSpec/Target/Prover.lean) | A prover that writes memory during the run, and the three ways its run can go |
| [`Target/Steps`](../../spec/HairyCairoSpec/Target/Steps.lean) | From assembly facts to a VM step, for assertions and `ret` |
| [`Target/Semantics`](../../spec/HairyCairoSpec/Target/Semantics.lean) | `Accepts`, the instances `casm` and `sierra`, the meaning of failure, `assemble` |
| [`Target/Controls`](../../spec/HairyCairoSpec/Target/Controls.lean), [`ControlsRange`](../../spec/HairyCairoSpec/Target/ControlsRange.lean) | Examples and counterexamples on encoded instructions |
| [`Target/Artifact`](../../checker/HairyCairoChecker/Target/Artifact.lean) | Artifacts, inputs, `Whole`, and the link to `air.range_check` |
| [`Target/Readout`](../../checker/HairyCairoChecker/Target/Readout.lean) | From returned cells to an outcome |
| [`Target/Sierra`](../../checker/HairyCairoChecker/Target/Sierra.lean) | What the semantic gate gives for the Sierra side |

## 21.2 Inputs and observations

Both levels take the same `Input`: a declared function, arguments of the declared types, and the
first cell of the range-check segment. Every range-check argument must be that cell. The base is part
of the input because it is public memory and Sierra programs return pointers into the segment.
Making results independent of it would need a separate theorem.

`Admitted.callable` proves that every function of an admitted program has an input, at every base
below `2^63`. The field `Defined.inhabited` alone would hold if a single function could be called.

The observation is `Seen`, computed by `readout` from the returned cells:

| Value | Meaning |
| --- | --- |
| `outcome o` | The declared result types allow `o`, and `o` has exactly these cells (`readout_sound`) |
| `malformed cells` | No allowed outcome has these cells |
| `absent` | Some result cell has no address |

`readout_render` is the converse: every allowed outcome is read back, whatever address a panic payload
has. The reader is total, so an accepted run with a strange result is an observation and must be
refuted. It is not dropped.

**Panic contents are not observed.** `outcome` says that a panic occurred, with its range-check
pointer and padding. The payload is in memory, and the present Sierra meaning of `array_append` says
nothing about the cells it writes.

A view can hide a difference, so a claim must name its view. `blind_accepts` proves `Preserves` for a
broken program under a constant view.

## 21.3 Accepted runs

`Accepts` lists everything assumed about a run. None of it says who produced the memory.

| Field | Enforced by |
| --- | --- |
| `ok`, `loaded`, `params`, `ret`, `saved` | Public memory: placement, code, arguments and the saved frame |
| `run`, `done` | The proved trace, up to the first arrival at the return address |
| `checked` | The range-check builtin. This is `air.range_check` from [chapter 2](02-trust-base.md), for the top-level call only. `rcAir` derives the form used by `V1.check_rc`. |
| `short` | The trace length: `fp + n * 2^16 < 2^64` for `n` steps. As `fp < 2^63`, up to `2^47` steps always fit. |

`casm.possible` ranges over every **total** memory and every placement that satisfies these. That a
run stays in the code, keeps its frame and bounds `ap` is not assumed. Those are conclusions for the
next stage. `Accepts.fill` shows that a partial accepted memory extends to a total one, so totality
drops nothing.

`sierra.possible` ranges over every context, allocation address and permitted result. The Sierra
meaning depends on the program and the verifier's gas amounts, not on CASM or a certificate.

## 21.4 The reference prover

**Everything in this section holds for an honest run only.**

- A `Prover` maps the artifact and its load address to a `Plan`. A plan maps the memory so far and
  the registers to the cells to write next. It is not told the input or the answer. The type also
  admits plans that no program computes, so a released claim must use a defined, executable plan.
- Memory is write-once. A plan that contradicts a cell has failed (`no_overwrite`).
- `Plays.run` proves that an honest run is one execution of the VM on the final memory.
- `Tight` states a rule of cairo-vm 3.2.0, `final_stack` in
  `src/vm/runners/builtin_runner/mod.rs`: the returned pointer must be the end of the used cells
  (`InvalidStopPointer`).
- `Layout.Honest` keeps the code, the stack and the range-check segment apart, in any order, and gives
  the last two `2^60` cells each. `Layout.Honest.exists` proves that such a placement exists for every
  input of ordinary size.

`Layout.Honest` stands for the segments of the reference runner. Before a proof the runner relocates
its segments and packs them from address 1 (`relocate_segments`). `Accepts` covers packed images. That
a run in separate segments gives the same run in the packed image is not proved.

A run fails if it does not complete. `failure` proves that this means exactly one of the following.
The first two and an arrival exclude each other (`Arrives.not_stuck`, `Arrives.not_diverges`,
`Stuck.not_diverges`).

| Case | Meaning |
| --- | --- |
| `stuck` | The plan fails, contradicts a cell, or the VM has no step |
| `diverges` | The run never returns |
| `refused` | It returns, but the verifier or the runner rejects the final state |

`casm.honest … none` holds if this happens under **some** honest placement and entry, so one good
placement cannot hide a bad one. On the Sierra side, `honest … none` covers ill-typed calls, missing
outcomes and runs without end (`sierra_stuck`, `sierra_diverges`).

## 21.5 What is proved for real programs

`Admitted` means that `Semantic.check` accepts and `signaturesOk` holds. The second check compares the
declared sizes with the decoded types and reads no CASM.

| Theorem | Content |
| --- | --- |
| `Admitted.defined` | Every call has an outcome. None is ill-typed, stuck or endless. |
| `Admitted.answer` | Under `readout` each call has exactly one outcome, for every context and address. |
| `Whole.of` | `Whole` follows from three facts about CASM: soundness for every accepted memory, one completed honest run per input, and no failing honest run. |

`assemble` is the generic form of the last one. Its premise about accepted memories does not follow
from the honest run and `Step.det`, because determinism holds for one memory at a time.
`hole_refused` is the counterexample.

## 21.6 Controls

| Theorem | What it shows |
| --- | --- |
| `copy_preserved` | A two-instruction program satisfies the whole contract for every field element, honest placement and accepted memory |
| `wrong_hint`, `wrong_hint_refused` | A wrong hint is stuck. The claim fails although the code is right. |
| `missing_hint` | A plan that writes nothing is stuck |
| `hole_shows`, `hole_refused` | An unconstrained cell can show any result, and the claim fails for every prover |
| `blind_accepts` | A constant view accepts that same program |
| `spin_diverges`, `spin_shows_nothing`, `spin_refused` | A jump to itself never returns, is never accepted, and is refused |
| `guard_sound`, `guard_completes` | An accepted memory proves the range. In range the honest run completes. |
| `guard_refused` | Out of range the run returns and is refused, so it is not reported as stuck |
| `stale_unsound`, `stale_refused` | A pointer that is not advanced proves nothing about the value, and the runner rejects it |
| `no_overlap` | A range-check segment that begins in the code is not honest |
| `illTyped_refused`, `noOutcome_refused`, `forever_refused` | Three undefined Sierra programs |

## 21.7 Test on the corpus

`tools/check_target.lean` takes one program, reads the outcome of its recorded 2.22.0 run through the
view, and alters each result. Run on 100 corpus programs and both compiler routes, with the artifacts
left by `make conform`, on 21 December 2026. The two routes gave the same counts.

| Result per route | Programs |
| --- | --- |
| Accepted by the semantic gate, and signatures read | 29 |
| of these, the recorded values are the end of the cells of `o` | 27 |
| of these, the runner and the outcome both report a panic (contents not compared) | 1 (`panic_path`) |
| of these, not compared, because the entry takes a gas argument | 1 (`gas_balance`) |
| Refused by the semantic gate | 71 |

Every altered result was read as something else. The compared outcome comes from the Sierra evaluator.
This test does not run CASM and says nothing about a `Prover`.

```sh
make lean audit-axioms lint-structure
cd checker
C=../build/targets/2.22.0/corpus/felt_arith; D=../build/conform/differential
lake env lean --run ../tools/check_target.lean $C/program.sierra.json \
  $D/felt_arith.rust.casm.json $D/felt_arith.rust.cert.json $D/felt_arith.costs.json $C/run.json
```

## 21.8 Limits

- Programs outside the semantic gate are not covered. Metered programs need a second instance with the
  premises of `Funded.Checked.sound`.
- Exhaustion inside a program is an ordinary return here. Refusal of an entry belongs to
  [issue #46](https://github.com/teddyjfpender/hairy-cairo/issues/46), section 1.
- The entry offset comes from the certificate, where the kernel checks it against the program.
- The word after the code is not public here. Programs that execute it need
  `starknet_os.program_tail`.
- `Step` uses natural numbers as addresses. The proof system computes them in the field. Runs that wrap
  around are not covered.
- Dictionaries, system calls, boxes and elliptic curve operations are outside.
- “Honest” means that a defined plan completes. Agreement of its memory with the 2.22.0 runner has not
  been tested, so no statement here says that the real prover completes.

## 21.9 Next

1. **Soundness for accepted memories.** Prove that an accepted run stays in the code and returns in its
   frame, then apply `Accepted.sound`.
2. **Completion.** A plan for compiled code, starting with programs that need no range checks, and one
   decidable check from which `Whole` follows.
