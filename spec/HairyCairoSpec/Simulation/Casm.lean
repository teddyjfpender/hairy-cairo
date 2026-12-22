import HairyCairoSpec.Simulation.Machine
import HairyCairoSpec.Casm.Deterministic
import HairyCairoSpec.Refine.Dynamic

/-! # CASM as a machine

The prover chooses the whole memory, the load address and the initial registers. Once the memory
is fixed the VM is deterministic (`Step.det`). A run stops exactly at the states `final` accepts.
There is deliberately no parameter that confines runs to a region: a run leaving a narrower region
would never finish, and every claim about all accepted runs would silently skip it.
`casm_contained` recovers a confined run (`RunS`) once containment has been proved.
-/

namespace HairyCairoSpec.Simulation

open HairyCairoSpec.Casm

variable {Q I E R : Type}

/-- CASM under one memory. `emit` reads the events of the move that starts at a state. -/
def casm (mem : Memory) (emit : Registers → List E) (final : Registers → R → Prop) :
    Lts Registers E R where
  step s e t := (∀ r, ¬ final s r) ∧ e = emit s ∧ Step mem s t
  final := final
  halted f h := h.1 _ f

/-- A finished state of the VM, which by itself would still step. -/
def Halted (final : Registers → R → Prop) (s : Registers) : Prop := ∃ r, final s r

variable {mem : Memory} {emit : Registers → List E} {final : Registers → R → Prop}

theorem casm_runs {n s t} : (∃ es, (casm mem emit final).Steps n s es t) ↔
    RunS mem (fun s => ¬ Halted final s) n s t := by
  constructor
  · rintro ⟨es, h⟩
    induction h with
    | refl => exact .done _
    | cons a _ ih => exact .step (fun ⟨r, f⟩ => a.1 r f) a.2.2 ih
  · intro h
    induction h with
    | done s => exact ⟨_, .refl s⟩
    | step a b _ ih => obtain ⟨es, p⟩ := ih; exact ⟨_, .cons ⟨fun r f => a ⟨r, f⟩, rfl, b⟩ p⟩

/-- `Step.det` lifted. The memory is an argument: two accepted memories may well disagree. -/
theorem casm_determinate (f : ∀ {s r r'}, final s r → final s r' → r = r') :
    (casm mem emit final).Determinate where
  step h k := ⟨h.2.1.trans k.2.1.symm, Step.det h.2.2 k.2.2⟩
  final := f

/-- Runs confined to `inside` are all the runs, provided that no run leaves `inside` before
halting. That premise is the one a narrowed run predicate would hide. -/
theorem casm_contained {inside : Registers → Prop} {s}
    (contained : ∀ k t, RunS mem (fun s => ¬ Halted final s) k s t → ¬ Halted final t → inside t)
    {n t} (h : RunS mem (fun s => ¬ Halted final s) n s t) : RunS mem inside n s t := by
  induction h with
  | done => exact .done _
  | step a b _ ih =>
    exact .step (contained 0 _ (.done _) a) b
      (ih fun k t p => contained (k + 1) t (.step a b p))

/-- What the prover of a CASM run chooses. -/
structure Placed where
  /-- The complete write-once memory, hint cells included. -/
  mem : Memory
  /-- Where the program was loaded. -/
  base : Nat
  /-- Registers before the first step. -/
  start : Registers

/-- The CASM level with a memory that is fixed before the run. `enforced` is what the verifier
checks about a witness. `reference` is HONEST ONLY: the witnesses of the reference runner.

Use it for accepted runs. A `reference` made of finished memories cannot say that a prover got
stuck, so it is **not** the honest side of a claim about compiled code. That one is `Target.casm`,
where the prover writes during the run. `Target.fixed_possible`, `fixed_honest` and `fixed_never_fails`
compare them. -/
def casmMachine (legal : Q → Prop) (enforced reference : Q → I → Placed → Prop)
    (sub : ∀ {q i w}, reference q i w → enforced q i w)
    (emit : Q → I → Placed → Registers → List E)
    (final : Q → I → Placed → Registers → R → Prop) :
    Machine Q I E R where
  State := Registers
  Choice := Placed
  admissible := legal
  accepts := enforced
  honest := reference
  honest_accepts := sub
  start _ _ w s := s = w.start
  sys q i w := casm w.mem (emit q i w) (final q i w)

/-- Progress at every state of every prefix, from one finished run in the same memory. It says
nothing about other accepted memories. -/
theorem casm_settle (f : ∀ {s r r'}, final s r → final s r' → r = r') {n s b}
    (h : (casm mem emit final).Completes n s b) :
    ∀ k t, RunS mem (fun s => ¬ Halted final s) k s t →
      Halted final t ∨ ∃ u, Step mem t u := by
  intro k t p
  obtain ⟨es, p⟩ := casm_runs (emit := emit).mpr p
  have safe := ((casm_determinate (final := final) f).settle h).1 k es t p
  refine Classical.byContradiction fun no => safe ⟨fun r h => no (.inl ⟨r, h⟩), ?_⟩
  exact fun _ u a => no (.inr ⟨u, a.2.2⟩)

end HairyCairoSpec.Simulation
