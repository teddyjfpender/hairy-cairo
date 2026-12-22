# 19 The end-to-end statement

This chapter defines one claim about a source program and its compiled artifact:

> Against every host that respects a printed interface, every run of the artifact that the proof
> system accepts shows a behaviour of the source at an allowed cost. At every input and placement
> such a run exists, and it ends in a return, a panic, an exhaustion reported by the host or a
> refusal.

The Lean definition is `Correct` in
[Statement.lean](../../spec/HairyCairoSpec/EndToEnd/Statement.lean). It answers section 1 of
[issue #46](https://github.com/teddyjfpender/hairy-cairo/issues/46).

**Status.** The definitions, the theorems in 19.5 and the controls in 19.8 are proved. The only
platforms built so far are the one-instruction test systems in the controls. No compiler receipt is
an instance yet, no concrete Starknet platform is defined, and no release count changes. The
statement therefore does not make any current artifact “end-to-end validated”.

## 19.1 Modules

| Module | Contents |
| --- | --- |
| [`Source/Contract`](../../spec/HairyCairoSpec/Source/Contract.lean) | `Preserves`, extended here with `comap` (other inputs) and `map` (a common reader) |
| [`EndToEnd/Open`](../../spec/HairyCairoSpec/EndToEnd/Open.lean) | Programs that talk to a host, interfaces, `Refines`, meters, executable trees |
| [`EndToEnd/Observation`](../../spec/HairyCairoSpec/EndToEnd/Observation.lean) | Outcomes, Starknet requests and replies, the host contract, resource relations |
| [`EndToEnd/Statement`](../../spec/HairyCairoSpec/EndToEnd/Statement.lean) | `Platform`, `Accepts`, `Shows`, `EndToEnd`, `Correct` |
| [`EndToEnd/Arrival`](../../spec/HairyCairoSpec/EndToEnd/Arrival.lean) | From a padded trace and a partial memory to an accepted run |
| [`EndToEnd/Controls`](../../spec/HairyCairoSpec/EndToEnd/Controls.lean) | Positive and negative examples, checked by `make lean` |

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
| `cells` | Code, the return instruction after it, the price pointer, arguments, the saved frame and the padding at `halt` | Public memory of the proof |
| `halt` | Final program counter | Public input of the proof |
| `rules` | Facts that hold for **every** prover, such as range checks and the bound on trace length | AIR and builtin contracts. Each clause needs its own row in [chapter 2](02-trust-base.md). |
| `read` | The trace, outcome and counters shown by a finished run | A definition. It needs differential tests against 2.22.0. |

`cells` must contain the return instruction after the code. Programs that call the runtime helper
execute that word, and otherwise the prover would choose it (`starknet_os.program_tail`).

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

| Theorem | Content |
| --- | --- |
| `EndToEnd.correct` | A receipt implies the readable claim. |
| `Correct.endToEnd` | The converse, for a defined source with one behaviour against each host. `trees_unique` supplies this for trees. |
| `EndToEnd.compose` | An earlier pass with `Refines` and `Bounded`, followed by a receipt, is a receipt. |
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

So exhaustion inside a system call can be handled by the caller.
[`Host.V1`](host-assurance.md) treats it as uncatchable and must not be used as the host of this
statement. The runner is a test host. Which sequencer version is authoritative for deployment is not
decided.

## 19.7 From the proof system to `Accepts`

The AIR theorem of Avigad et al. (their Figure 1) yields a total memory `F → F` and a register trace
of fixed length with a given initial state, final `pc` and final `ap`. The step from there to
`Accepts` has these parts:

| Part | Status |
| --- | --- |
| Total memory | Required by `Accepts`. `RunS.fill` proves that every partial run extends to one. A partial memory could otherwise leave the result cell unset (`partial_memory`). |
| Fixed trace length | `Run.arrives`: if `halt` holds `jmp rel 0`, a trace ending there is a run up to its first arrival with the same registers. |
| Field addresses | **Open.** `Step` uses natural numbers, so an address below zero has no meaning (`addr_below`), while the AIR wraps around. A platform must exclude this through `fits`, for register offsets, and through a proof about the code, for pointers that the prover supplies. |
| Malformed instructions | **Open.** The AIR semantics leaves the next state of some malformed instructions unconstrained. `Step` has no successor (`jump_undefined`). A platform needs a proof that every accepted run stays in the loaded code. |

In both open cases `Step` accepts fewer runs than the AIR. Until they are closed, a claim over `Step`
does not cover every proof that the AIR accepts. Existing receipts use the same `Step`. Their premise
that the run stays in the checked code already excludes the second case, but it is a premise.

## 19.8 Controls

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
| `partial_memory`, `padded` | The two bridges in 19.7 apply to a real run |
| `endless`, `ends`, `unlimited`, `host_refuses` | The clauses of the host contract are needed |
| `useless` | Accepted, and exposed only by the failure of `Reaches` |

## 19.9 Relation to other work

- **Vertical composition.** Passes that already prove `Preserves` compose by `Preserves.trans`.
  Passes between open programs prove `Refines`, which is an instance of `Preserves`.
- **Simulation.** Forward simulation with a deterministic target gives the backward direction only
  within one fixed memory, because `Casm.Step.det` fixes the memory and the prover chooses it. The
  pattern suggested in section 3 of the issue therefore needs a separate argument for every accepted
  memory.
- **Linking.** `Refines` is stated so that the interface can be discharged by the called contracts.
  The linking theorem is not part of this repository yet. Until then the claim for a contract that
  calls others is conditional on its interface.

Not covered: resource totals across calls, runs that a host aborts between two instructions, and
infinite source traces as observations.

## 19.10 Open decisions

These need the repository owner. The statement works with either answer, except where noted.

1. Which reference tariff bounds the printed one? Proposed: the prices of upstream 2.22.0.
2. Which sequencer version is the authority for calls between contracts?
3. Is `Host.V1` corrected, or kept as a model of one workload?
4. May the first instance rely on the opt-in contract `air.range_check`? If not, it has to wait for a
   proof of that contract.

## 19.11 Reproduce

```sh
make lean
make audit-axioms
make lint-structure
```

## References

- X. Leroy, [Formal verification of a realistic compiler](https://doi.org/10.1145/1538788.1538814),
  CACM 2009, section 2.1.
- Y. K. Tan et al., [The verified CakeML compiler backend](https://doi.org/10.1017/S0956796818000229),
  JFP 2019, section 2.3.
- J. Avigad et al., [A verified algebraic representation of Cairo program execution](https://arxiv.org/abs/2109.14534),
  CPP 2022, section 3 and Figure 1.
