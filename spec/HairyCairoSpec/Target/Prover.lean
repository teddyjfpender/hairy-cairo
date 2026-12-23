import HairyCairoSpec.Casm.Access
import HairyCairoSpec.Casm.Deterministic
import HairyCairoSpec.Refine.Dynamic

/-! # A prover that writes memory while the program runs

An adversary fixes the whole memory before the run. The reference prover does not: it owns a
partial memory, and before each instruction it may write cells. A `Plan` says which. Cells are
write-once, so a plan that disagrees with a cell already written has failed.

`Plays` stops at the first arrival at the caller. From one start exactly one of three things
happens (`ending`): the run arrives, it is stuck, or it goes on for ever. See
docs/spec/21-target-progress.md.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- Cells to write, in order. -/
abbrev Writes := List (Nat × Felt)

/-- Write one cell. A different value already in the cell is a failure, never an overwrite. -/
def put (m : Memory) (a : Nat) (v : Felt) : Option Memory :=
  match m a with
  | none => some fun x => if x = a then some v else m x
  | some w => if w = v then some m else none

/-- Write several cells. -/
def writeAll (m : Memory) : Writes → Option Memory
  | [] => some m
  | w :: ws => (put m w.1 w.2).bind (writeAll · ws)

theorem put_le {m m' : Memory} {a : Nat} {v : Felt} (h : put m a v = some m') : m.Le m' := by
  unfold put at h
  split at h
  · rename_i free
    cases h
    intro x w hx
    have ne : x ≠ a := by rintro rfl; rw [free] at hx; cases hx
    simpa [ne] using hx
  · split at h <;> cases h
    exact fun _ _ h => h

theorem writeAll_le {ws : Writes} : ∀ {m m' : Memory}, writeAll m ws = some m' → m.Le m' := by
  induction ws with
  | nil => intro m m' h; cases h; exact fun _ _ h => h
  | cons w ws ih =>
    intro m m' h
    obtain ⟨u, one, rest⟩ := Option.bind_eq_some_iff.mp h
    exact fun a v x => ih rest a v (put_le one a v x)

/-- What a prover writes before the instruction at the current registers: hint outputs and cells
deduced from an assertion. `none` is a failed hint. -/
abbrev Plan := Memory → Registers → Option Writes

/-- The prover's memory so far, and the registers. -/
structure Config where
  /-- Cells written so far. -/
  mem : Memory
  /-- Current registers. -/
  reg : Registers

/-- Follow the plan, then execute one instruction on the extended memory. -/
def Tick (π : Plan) (σ τ : Config) : Prop :=
  ∃ ws, π σ.mem σ.reg = some ws ∧ writeAll σ.mem ws = some τ.mem ∧ Step τ.mem σ.reg τ.reg

variable {π : Plan} {fin n k : Nat} {σ τ υ : Config}

/-- A fixed plan leaves no choice. -/
theorem Tick.det (h : Tick π σ τ) (g : Tick π σ υ) : τ = υ := by
  obtain ⟨_, a, b, c⟩ := h
  obtain ⟨_, a', b', c'⟩ := g
  rw [a] at a'; cases a'
  rcases τ with ⟨m, r⟩; rcases υ with ⟨m', r'⟩
  simp only at b b' c c'
  rw [b] at b'; cases b'
  rw [Step.det c c']

/-- A run of the prover that has not passed the program counter `fin`. -/
inductive Plays (π : Plan) (fin : Nat) : Nat → Config → Config → Prop where
  /-- No step. -/
  | refl (σ : Config) : Plays π fin 0 σ σ
  /-- One step from a state that is not at `fin`, then a run. -/
  | step {n : Nat} {σ τ υ : Config} : σ.reg.pc ≠ fin → Tick π σ τ → Plays π fin n τ υ →
      Plays π fin (n + 1) σ υ

theorem Plays.snoc (h : Plays π fin n σ τ) (away : τ.reg.pc ≠ fin) (last : Tick π τ υ) :
    Plays π fin (n + 1) σ υ := by
  induction h with
  | refl => exact .step away last (.refl _)
  | step a b _ ih => exact .step a b (ih away last)

theorem Plays.le (h : Plays π fin n σ τ) : σ.mem.Le τ.mem := by
  induction h with
  | refl => exact fun _ _ h => h
  | step _ a _ ih =>
    obtain ⟨_, _, w, _⟩ := a
    exact fun x v h => ih x v (writeAll_le w x v h)

/-- **An honest run is one execution of the VM on the final memory.** Later writes never disturb
an earlier step. -/
theorem Plays.run (h : Plays π fin n σ τ) : RunS τ.mem (·.pc ≠ fin) n σ.reg τ.reg := by
  induction h with
  | refl => exact .done _
  | step away a rest ih =>
    obtain ⟨_, _, _, s⟩ := a
    exact .step away (s.mono rest.le) ih

/-- Of two runs from one start the shorter is a prefix of the longer. -/
theorem Plays.suffix (h : Plays π fin n σ τ) (g : Plays π fin k σ υ) (le : n ≤ k) :
    Plays π fin (k - n) τ υ := by
  induction h generalizing k υ with
  | refl => simpa using g
  | step _ a _ ih =>
    cases g with
    | refl => omega
    | step _ b g =>
      cases a.det b
      simpa using ih g (by omega)

/-- The run reaches the caller. -/
def Arrives (π : Plan) (fin : Nat) (σ : Config) : Prop :=
  ∃ n τ, Plays π fin n σ τ ∧ τ.reg.pc = fin

/-- The run reaches a state before the caller where the plan fails, contradicts a cell or leaves
the instruction without a step. -/
def Stuck (π : Plan) (fin : Nat) (σ : Config) : Prop :=
  ∃ n τ, Plays π fin n σ τ ∧ τ.reg.pc ≠ fin ∧ ∀ υ, ¬ Tick π τ υ

/-- The run has every finite length. -/
def Diverges (π : Plan) (fin : Nat) (σ : Config) : Prop := ∀ n, ∃ τ, Plays π fin n σ τ

/-- There is only one arrival. -/
theorem Plays.arrival (h : Plays π fin n σ τ) (g : Plays π fin k σ υ) (p : τ.reg.pc = fin)
    (q : υ.reg.pc = fin) : n = k ∧ τ = υ := by
  rcases Nat.le_total n k with le | le
  · have rest := h.suffix g le
    generalize e : k - n = d at rest
    cases rest with
    | refl => exact ⟨by omega, rfl⟩
    | step away => exact absurd p away
  · have rest := g.suffix h le
    generalize e : n - k = d at rest
    cases rest with
    | refl => exact ⟨by omega, rfl⟩
    | step away => exact absurd q away

theorem Arrives.not_diverges (h : Arrives π fin σ) : ¬ Diverges π fin σ := by
  obtain ⟨n, τ, run, there⟩ := h
  intro all
  obtain ⟨υ, longer⟩ := all (n + 1)
  have rest := run.suffix longer (Nat.le_succ n)
  rw [show n + 1 - n = 0 + 1 by omega] at rest
  cases rest with
  | step away => exact away there

theorem Stuck.not_diverges (h : Stuck π fin σ) : ¬ Diverges π fin σ := by
  obtain ⟨n, τ, run, _, no⟩ := h
  intro all
  obtain ⟨υ, longer⟩ := all (n + 1)
  have rest := run.suffix longer (Nat.le_succ n)
  rw [show n + 1 - n = 0 + 1 by omega] at rest
  cases rest with
  | step _ a => exact no _ a

theorem Arrives.not_stuck (h : Arrives π fin σ) : ¬ Stuck π fin σ := by
  obtain ⟨n, τ, run, there⟩ := h
  rintro ⟨k, υ, other, away, no⟩
  rcases Nat.le_total n k with le | le
  · have rest := run.suffix other le
    generalize k - n = d at rest
    cases rest with
    | refl => exact away there
    | step a => exact a there
  · have rest := other.suffix run le
    generalize n - k = d at rest
    cases rest with
    | refl => exact away there
    | step _ a => exact no _ a

/-- **Nothing else can happen.** With the three lemmas above exactly one case holds, so a stuck
run and a run without end are never confused with each other or with a return. -/
theorem ending (π : Plan) (fin : Nat) (σ : Config) :
    Arrives π fin σ ∨ Stuck π fin σ ∨ Diverges π fin σ := by
  refine Classical.byContradiction fun none => ?_
  simp only [not_or] at none
  obtain ⟨noArrival, noStuck, finite⟩ := none
  refine finite fun n => ?_
  induction n with
  | zero => exact ⟨σ, .refl σ⟩
  | succ n ih =>
    obtain ⟨τ, run⟩ := ih
    have away : τ.reg.pc ≠ fin := fun there => noArrival ⟨n, τ, run, there⟩
    refine Classical.byContradiction fun last => noStuck ⟨n, τ, run, away, fun υ a => ?_⟩
    exact last ⟨υ, run.snoc away a⟩

end HairyCairoSpec.Target
