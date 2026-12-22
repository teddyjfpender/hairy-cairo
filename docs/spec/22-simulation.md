# 22 Simulation library

The library in [`spec/HairyCairoSpec/Simulation/`](../../spec/HairyCairoSpec/Simulation/) turns
local matching facts about one pass into `Preserves` from the
[source contract](17-source-assurance.md) for a whole program. It knows nothing about Cairo. CASM
and Sierra are instances.

**Status.** The transition systems, both directions, composition, the CASM and Sierra instances and
the controls are proved. No existing validator has been moved to the library, no receipt depends on
it, and it changes no release count. Witness formats, local checks at a program point and rules for
calls are later stages.

This is unrelated to the test interpreter `HairyCairoChecker.Simulation`, which runs Sierra to
compare results.

## 22.1 Definitions

| Definition | Meaning |
| --- | --- |
| `Behaviour E R` | `List E × R`: the events in order and one outcome. This is the observation type. |
| `Lts` | Moves with events, final states with outcomes. A final state does not move. |
| `Completes`, `Stuck`, `Safe`, `Terminates` | A finished run. Neither final nor able to move. No stuck state reachable. No infinite run. |
| `Determinate` | At most one move, with its events, and at most one outcome per state. |
| `Machine` | A language level: `accepts` and `honest` predicates on the prover's `Choice`, start states, and one `Lts` per program, input and choice. |
| `Machine.semantics` | The induced `Source.Semantics`. |

`possible` ranges over every accepted choice. `honest … none` holds if an honest choice cannot
start, can reach a stuck state, or can run for ever.

| Case | Treatment |
| --- | --- |
| Return, panic with data, out of gas, refused entry | Different values of `R`, chosen by the user of the library, which never maps one to another. |
| Stuck or ill-typed | `Stuck`. Never an outcome. |
| Honest divergence | `honest … none`. |
| Run of a dishonest prover that is stuck or does not finish | Not an accepted run, so not an observation. |

## 22.2 Evidence for a pass

`Matches driver follower rel lt` follows a finished run of the driver from cut point to cut point.
At each one the follower emits the same events and either the driver's remaining run is shorter or
the index is smaller in `lt`. `Matches.transfer` concludes that the follower has a finished run with
the same behaviour. It needs `lt` to be well founded and uses no determinism.

| Goal | Evidence | Further premises |
| --- | --- | --- |
| `realize` | `Realization`, a measured forward matching from an honest source run, with a target choice constructed by the proof | The order is well founded. The source is `Settled`. |
| `safe` | The field `Realization.settles` | None. Prove the field by `settles_of_determinate` or `settle_of_progress`. |
| `reflect`, target driven | `Reflection`, a matching that follows any accepted target run | The order is well founded. The source is `Defined`. |
| `reflect`, source driven | `Coverage`, a forward matching for every accepted choice that finishes | The same, and the target is `Determinate` for every accepted choice. |

`preserves` combines these into `Preserves`. `Settled` says that accepted source choices show no
more than honest ones. It is immediate for a level without an adversary
(`settled_of_closed`). Otherwise it is a conclusion of the previous pass (`settled_of_preserves`).
Sierra is an adversarial level, because its heap is the prover's memory.

`Realization.comp` and `Reflection.comp` compose evidence. Whole passes compose by the existing
`Preserves.trans`.

## 22.3 Forward simulation and determinism

[Issue #46](https://github.com/teddyjfpender/hairy-cairo/issues/46) section 3 proposes “forward
simulation plus target determinism gives backward simulation” as the default pattern. In CompCert
this is `forward_to_backward_simulation`, whose hypotheses are a forward simulation, a receptive
source and a determinate target
([Smallstep](https://compcert.org/doc/html/compcert.common.Smallstep.html), opened for this
chapter). For Cairo the pattern needs three corrections.

1. **Determinism holds for one memory at a time.** `Casm.Step.det` fixes the memory, and the memory
   is chosen by the prover. A forward simulation usually constructs the honest memory. Determinism
   then says that this memory gives one result. It says nothing about another accepted memory.
   `Coverage` therefore has to relate every accepted choice that finishes to a source run.
   `honest_evidence_insufficient` shows the pattern without this premise accepting a compiler that
   forgot a hint check.
2. **Some levels are not deterministic.** `array_new` allows any address. `sierra_not_determinate`
   proves this for the actual relation. There, use `Reflection` for the adversarial direction and
   `settle_of_progress` for honest progress.
3. **The VM does not stop by itself.** A Cairo program commonly halts by jumping to itself, so a
   finished state can still step. `casm` cuts the run at the states that `final` accepts.

`Reflection` is the more general route. `Coverage` helps when a source-driven proof already exists.
In it the pass may assume that the target run finishes, which is what supplies the emitted checks.

## 22.4 Choices made during a run

`Machine.guided` moves every internal choice into the prover's choice, as a function from time and
state to the next move. The guided machine is deterministic for each choice
(`guided_determinate`). `guided_semantics` proves that its semantics is **equal** to the original.
Results, stuck states and divergence are all kept.

## 22.5 What an instance must justify

The library cannot check these points. Review them for each `Machine`.

- **`accepts` states what the verifier enforces, and no more.** If only honest hints are accepted, a
  missing check becomes invisible: `narrowed_accepts_passes` proves `Preserves` for the broken
  compiler of `unchecked_refuted`. List each conjunct, such as the loaded program, total memory,
  bounds on `ap` and the range-check contract, as an assumption in
  [chapter 2](02-trust-base.md). The library itself adds no assumption.
- **`honest` lists every choice the reference runner can make.** This is an honest-only premise. If
  it is too narrow, a stuck honest run is overlooked.
- **Runs are not confined to a region.** A run that leaves a narrower region never finishes there and
  disappears from claims about accepted runs (`narrow_region_hides`). `casmMachine` therefore has no
  such parameter. `casm_contained` recovers a confined run from a proof that runs stay inside.
- **Host responses belong to the input.** A response left as a prover choice makes preservation of
  any deterministic source impossible (`free_response`).
- **`final`, `emit` and `decode` are definitions, not theorems.** They need differential tests. A
  Sierra reply that `decode` does not accept is stuck.
- **Inputs must be realizable.** With a bound on `ap` in `honest`, a program needing unbounded steps
  over the input domain has no honest run for some inputs, and `realize` is false. Bound the inputs
  or meter the program.

Fields and predicates marked HONEST ONLY in the source hold for reference-prover runs only.

The library does not express infinite behaviour as an observation, bounds such as “at most this
much gas”, results that may legally vary between runs, or linking of separately compiled programs.
These belong to the end-to-end statement.

## 22.6 Controls

All are theorems in [`Controls`](../../spec/HairyCairoSpec/Simulation/Controls.lean) or
[`ControlsCasm`](../../spec/HairyCairoSpec/Simulation/ControlsCasm.lean).

| Theorem | What it shows |
| --- | --- |
| `preserved`, `preserved_by_determinism`, `composed` | The same metered loop, for all inputs, budgets and hints, by both `reflect` routes and by composition |
| `all_outcomes` | Return, panic with data and out of gas are each reached |
| `unchecked_refuted`, `honest_evidence_insufficient` | Honest evidence and determinism together miss a forgotten check |
| `overchecked_refuted` | A check that refuses honest values is caught by `safe` |
| `narrowed_accepts_passes` | A wrong `accepts` hides the bug |
| `no_measure_realize`, `no_measure_reflect`, `no_measure_terminates` | Without the measure `Realization`, `Reflection` and the transfer of termination are each unsound |
| `no_determinism_reflect`, `no_determinism_settles` | Without determinism `Coverage` and `settles_of_determinate` are each unsound |
| `script_iff` and its instances | Wrong, dropped, repeated and reordered events are refuted, as is out of gas in place of panic |
| `empty_relation`, `empty_reflection`, `refusing_refuted` | Empty evidence and a verifier that accepts nothing do not pass |
| `missing_statement_stuck` | A Sierra program point without a statement is stuck |
| `ControlsCasm.preserved`, `free_honest`, `free_refuted` | On encoded instructions and the VM's `Step`: a checked constant is preserved for every accepted memory. An unchecked cell has a correct honest run and an accepted run returning 6. |

The loop and the constant are small programs written for these controls. They show that the
definitions can be satisfied and that they discriminate. They are not evidence about the compiler.

```sh
make lean
make audit-axioms
```
