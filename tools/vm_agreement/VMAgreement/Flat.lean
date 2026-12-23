import CairoVM.Refinement.Base
import VMAgreement.Words

/-!
# Segments and flat addresses

cairo-vm-lean keeps an address as a segment and an offset, and a cell holds a field element or an address.
`Casm.Memory` maps natural numbers to field elements. A placement `β` gives each segment its first flat
address. Everything else follows from it.

The witnesses in `Differences` give the cells of a store as a list. `StepsOn` and `FailsOn` say what the step
of cairo-vm-lean does on every store with those cells, and `eval_step` proves it by running that step. So
nothing depends on the hash map inside `Store`.
-/

namespace VMAgreement

open HairyCairoSpec
open CairoVM (Address MemoryView Store Value MachineState StepError)
open CairoVM.Execution

/-- The first flat address of each segment. -/
abbrev Bases := Int → Nat

/-- A flat address. -/
def loc (β : Bases) (a : Address) : Nat := β a.segment + a.offset

/-- A flat value. -/
def val (β : Bases) : Value → Felt
  | .felt x => x
  | .relocatable a => Felt.ofNat' (loc β a)

/-- Flat registers. `ap` and `fp` are offsets in segment 1. -/
def regs (β : Bases) (r : CairoVM.Registers) : Casm.Registers := ⟨loc β r.pc, loc β r.apAddr, loc β r.fpAddr⟩

/-- `mem` holds every assigned cell at its flat address. Other cells are arbitrary. -/
def Covers (β : Bases) (m : MemoryView) (mem : Casm.Memory) : Prop :=
  ∀ a v, m a = some v → mem (loc β a) = some (val β v)

/-! ## More cells do not change an answer -/

/-- What a computation may do when more cells are assigned. If it stopped at an unassigned cell, anything
can happen. Otherwise the error is the same, or both results exist and satisfy `R`. -/
inductive Keeps {α : Type} (R : α → α → Prop) : Base.Outcome α → Base.Outcome α → Prop
  /-- The first computation needed one more cell. -/
  | open (a : Address) (y : Base.Outcome α) : Keeps R (.error (.missingCell a)) y
  /-- The same refusal. -/
  | refused (e : StepError) : Keeps R (.error e) (.error e)
  /-- Two related results. -/
  | done {v w : α} (h : R v w) : Keeps R (.ok v) (.ok w)

namespace Keeps

variable {α β : Type} {R : α → α → Prop} {Q : β → β → Prop}

/-- A computation that reads no memory. -/
theorem fixed (x : Base.Outcome α) : Keeps Eq x x :=
  match x with
  | .error e => .refused e
  | .ok _ => .done rfl

theorem andThen {x y : Base.Outcome α} {f g : α → Base.Outcome β} (first : Keeps R x y)
    (rest : ∀ v w, R v w → Keeps Q (f v) (g w)) : Keeps Q (x >>= f) (y >>= g) :=
  match first with
  | .open a _ => .open a _
  | .refused e => .refused e
  | .done h => rest _ _ h

/-- The same, if both computations go on with one value. -/
theorem next {x y : Base.Outcome α} {f g : α → Base.Outcome β} (first : Keeps Eq x y)
    (rest : ∀ v, Keeps Q (f v) (g v)) : Keeps Q (x >>= f) (y >>= g) :=
  first.andThen fun v _ eq => eq ▸ rest v

theorem error {x y : Base.Outcome α} {e : StepError} (keeps : Keeps R x y) (h : x = .error e)
    (known : ∀ a, e ≠ .missingCell a) : y = .error e := by
  cases keeps with
  | «open» a => cases h; exact absurd rfl (known a)
  | refused => exact h
  | done => cases h

end Keeps

section More

variable {small big : Store} (more : big.read.Extends small.read)
include more

theorem keeps_read (a : Address) : Keeps Eq (Base.readCell small a) (Base.readCell big a) := by
  cases before : small.read a with
  | none => rw [Base.readCell, before]; exact .open a _
  | some v => rw [Base.readCell, Base.readCell, before, more before]; exact .done rfl

theorem keeps_step (p : CairoVM.ExecutionProfile) (r : CairoVM.Registers) :
    Keeps (fun s t => s.regs = t.regs) (Base.step p ⟨r, small⟩) (Base.step p ⟨r, big⟩) := by
  unfold Base.step
  split
  · refine .next (.next (keeps_read more _) fun _ => .fixed _) fun i => ?_
    split
    · refine .next ?_ fun o => .next (.fixed _) fun _ => .done rfl
      exact .next (.fixed _) fun _ => .next (.fixed _) fun _ => .next (keeps_read more _) fun _ =>
        .next (keeps_read more _) fun _ => .next (.fixed _) fun _ => .next (keeps_read more _) fun _ =>
          .done rfl
    · exact .refused _
  · exact .refused _

end More

/-! ## Stores with given cells -/

/-- The cells of a list, the first entry for an address counts. -/
def cells (xs : List (Address × Value)) : MemoryView := fun a => xs.lookup a

theorem mem_of_lookup {xs : List (Address × Value)} {a : Address} {v : Value}
    (h : xs.lookup a = some v) : (a, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨b, w⟩ := p
    rw [List.lookup_cons] at h
    split at h
    next eq => cases eq_of_beq eq; cases h; exact .head _
    next => exact .tail _ (ih h)

/-- So that `decide` can check the cells of a list. -/
instance : DecidablePred Value.Valid64
  | .felt _ => .isTrue trivial
  | .relocatable a => inferInstanceAs (Decidable a.Valid64)

/-- There is a store with exactly these cells, so a statement about `cells xs` is one about a store. -/
theorem store_of (xs : List (Address × Value))
    (ok : ∀ p ∈ xs, p.1.Valid64 ∧ p.2.Valid64 ∧ xs.lookup p.1 = some p.2) :
    ∃ m : Store, m.read = cells xs := by
  obtain ⟨m, written, le⟩ := Store.writeMany_complete (s := Store.empty) (xs := xs) (model := cells xs)
    (fun a v h => by simp at h) ok
  refine ⟨m, funext fun a => ?_⟩
  cases h : m.read a with
  | some v => exact (le h).symm
  | none =>
    cases h' : cells xs a with
    | none => rfl
    | some v =>
      have := (Store.writeMany_sound written).2 _ (mem_of_lookup h')
      rw [h] at this
      cases this

/-- On every store with these cells, cairo-vm-lean steps from `r` to `t` and writes nothing. -/
def StepsOn (xs : List (Address × Value)) (r t : CairoVM.Registers) : Prop :=
  ∀ m : Store, m.read = cells xs → Base.step .base ⟨r, m⟩ = .ok ⟨t, m⟩

/-- On every store with these cells, cairo-vm-lean stops at `r` with the error `e`. -/
def FailsOn (xs : List (Address × Value)) (r : CairoVM.Registers) (e : StepError) : Prop :=
  ∀ m : Store, m.read = cells xs → Base.step .base ⟨r, m⟩ = .error e

/-- Prove `StepsOn` or `FailsOn` for closed cells: run the step, with each read answered by the list. -/
macro "eval_step" : tactic => `(tactic|
  (intro m given
   simp only [Base.step, Base.fetch, Base.readOperands, Base.readCell, given]
   rfl))

/-- cairo-vm-lean has no step from `r`, whatever is written into the unassigned cells. This includes
deduced operands and hints. -/
def Refuses (m : MemoryView) (r : CairoVM.Registers) : Prop :=
  ∀ (s t : MachineState Store) (p : CairoVM.ExecutionProfile), s.regs = r → s.memory.read.Extends m →
    ¬ Deduction.Transition p s t

/-- A refusal on listed cells that names no missing cell is final. -/
theorem refuses {xs : List (Address × Value)} {r : CairoVM.Registers} {e : StepError}
    (stored : ∃ m : Store, m.read = cells xs) (h : FailsOn xs r e) (known : ∀ a, e ≠ .missingCell a) :
    Refuses (cells xs) r := by
  obtain ⟨m, given⟩ := stored
  rintro s t p rfl le ⟨more, -, step⟩
  have stuck : Base.step p ⟨s.regs, t.memory⟩ = .error e :=
    (keeps_step (given ▸ more.trans le) p s.regs).error (h m given) known
  cases stuck.symm.trans ((Base.step_ok_iff ..).mpr step)

end VMAgreement
