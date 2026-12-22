import CairoVM.Refinement.Base
import VMAgreement.Words

/-!
# Segments and flat addresses

cairo-vm-lean keeps an address as a segment and an offset, and a cell holds a field element or an address.
`Casm.Memory` maps natural numbers to field elements. A placement `β` gives each segment its first flat
address. Everything else follows from it.

`view_step` runs the assigned-operand step of cairo-vm-lean on any read function, so that the
witnesses in `Differences` do not depend on the hash map inside `Store`.
-/

namespace VMAgreement

open HairyCairoSpec
open CairoVM (Address MemoryView Store Value DecodedInstruction decodeInstruction MachineState StepError)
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

/-! ## The step of cairo-vm-lean on a read function -/

/-- `readCell` on a read function. -/
def cell (m : MemoryView) (a : Address) : Base.Outcome Value :=
  match m a with
  | some v => .ok v
  | none => .error (.missingCell a)

/-- Decode a fetched value. -/
def wordOf : Value → Base.Outcome DecodedInstruction
  | .relocatable _ => .error .invalidOperand
  | .felt w => (decodeInstruction w.val).mapError fun _ => .invalidInstruction w.val

/-- Execute a decoded instruction. -/
def viewRun (m : MemoryView) (r : CairoVM.Registers) (i : DecodedInstruction) :
    Base.Outcome CairoVM.Registers :=
  if i.opcodeExtension = .stone then
    Base.dstAddress r i >>= fun ad => Base.op0Address r i >>= fun a0 =>
      cell m ad >>= fun dst => cell m a0 >>= fun op0 =>
        Base.op1Address r i a0 (some op0) >>= fun a1 => cell m a1 >>= fun op1 =>
          Base.finish r i ⟨dst, op0, op1⟩
  else .error (.unsupportedExtension i.opcodeExtension)

/-- `Base.step` with the operands read through `m`. -/
def viewStep (m : MemoryView) (r : CairoVM.Registers) : Base.Outcome CairoVM.Registers :=
  if Base.RegistersValid r then cell m r.pc >>= fun v => wordOf v >>= viewRun m r
  else .error .invalidAddress

private theorem bind_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (v : β) :
    (x >>= f) = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [bind, Except.bind]

theorem cell_read (m : Store) (a : Address) : Base.readCell m a = cell m.read a := rfl

theorem view_step (p : CairoVM.ExecutionProfile) (s t : MachineState Store) :
    Base.Transition p s t ↔ t.memory = s.memory ∧ viewStep s.memory.read s.regs = .ok t.regs := by
  rw [← Base.step_ok_iff]
  have fetched : Base.fetch s.memory s.regs = cell s.memory.read s.regs.pc >>= wordOf := by
    unfold Base.fetch
    rw [cell_read]
    congr 1
  unfold Base.step viewStep
  rw [fetched]
  by_cases valid : Base.RegistersValid s.regs
  · simp only [valid, if_true, bind_ok, Base.readOperands, cell_read]
    constructor
    · rintro ⟨i, ⟨v, hv, hi⟩, h⟩
      split at h
      next stone =>
        simp only [bind_ok] at h
        obtain ⟨o, ⟨ad, had, a0, ha0, d, hd, x, hx, a1, ha1, y, hy, eq⟩, regs, hr, eq'⟩ := h
        cases eq
        cases eq'
        refine ⟨rfl, v, hv, i, hi, ?_⟩
        simp only [viewRun, stone, if_true, bind_ok]
        exact ⟨ad, had, a0, ha0, d, hd, x, hx, a1, ha1, y, hy, hr⟩
      next => cases h
    · rintro ⟨mem, v, hv, i, hi, h⟩
      refine ⟨i, ⟨v, hv, hi⟩, ?_⟩
      unfold viewRun at h
      split at h
      next stone =>
        simp only [bind_ok] at h
        obtain ⟨ad, had, a0, ha0, d, hd, x, hx, a1, ha1, y, hy, hr⟩ := h
        rw [if_pos stone]
        simp only [bind_ok]
        refine ⟨_, ⟨ad, had, a0, ha0, d, hd, x, hx, a1, ha1, y, hy, rfl⟩, t.regs, hr, ?_⟩
        cases t; cases mem; rfl
      next => cases h
  · simp [valid]

private theorem grow {small big : MemoryView} (le : big.Extends small) {e : StepError}
    (known : ∀ a, e ≠ .missingCell a) {α : Type} {a : Address} {f g : Value → Base.Outcome α}
    (next : ∀ v, f v = .error e → g v = .error e) (h : (cell small a >>= f) = .error e) :
    (cell big a >>= g) = .error e := by
  unfold cell at h ⊢
  cases eq : small a with
  | none =>
    simp only [eq, bind, Except.bind, Except.error.injEq] at h
    exact (known a h.symm).elim
  | some v =>
    rw [eq] at h
    rw [le eq]
    exact next v h

private theorem same {e : StepError} {α β : Type} {x : Base.Outcome α} {f g : α → Base.Outcome β}
    (next : ∀ v, f v = .error e → g v = .error e) (h : (x >>= f) = .error e) :
    (x >>= g) = .error e := by
  cases x with
  | error => exact h
  | ok v => exact next v h

/-- A refusal that names no missing cell stays when more cells are assigned. -/
theorem viewStep_mono {small big : MemoryView} (le : big.Extends small) {r : CairoVM.Registers}
    {e : StepError} (h : viewStep small r = .error e) (known : ∀ a, e ≠ .missingCell a) :
    viewStep big r = .error e := by
  unfold viewStep at h ⊢
  split at h
  next valid =>
    rw [if_pos valid]
    refine grow le known (fun v => same fun i h => ?_) h
    unfold viewRun at h ⊢
    split at h
    next stone =>
      rw [if_pos stone]
      exact same (fun ad => same fun a0 => grow le known fun d => grow le known fun x =>
        same fun a1 => grow le known fun y h => h) h
    next no => rw [if_neg no]; exact h
  next bad => rw [if_neg bad]; exact h

/-! ## Stores with given cells -/

/-- The cells of a list, the first entry for an address counts. -/
def cells (xs : List (Address × Value)) : MemoryView := fun a => xs.lookup a

private theorem mem_of_lookup {xs : List (Address × Value)} {a : Address} {v : Value}
    (h : xs.lookup a = some v) : (a, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨b, w⟩ := p
    rw [List.lookup_cons] at h
    split at h
    next eq => cases eq_of_beq eq; cases h; exact .head _
    next => exact .tail _ (ih h)

instance (v : Value) : Decidable v.Valid64 := by cases v <;> unfold Value.Valid64 <;> infer_instance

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

/-- cairo-vm-lean has no step from `r`, whatever is written into the unassigned cells. This includes
deduced operands and hints. -/
def Refuses (m : MemoryView) (r : CairoVM.Registers) : Prop :=
  ∀ (s t : MachineState Store) (p : CairoVM.ExecutionProfile), s.regs = r → s.memory.read.Extends m →
    ¬ Deduction.Transition p s t

theorem refuses {m : MemoryView} {r : CairoVM.Registers} {e : StepError}
    (h : viewStep m r = .error e) (known : ∀ a, e ≠ .missingCell a) : Refuses m r := by
  rintro s t p rfl le ⟨more, -, step⟩
  have := ((view_step p _ t).mp step).2
  rw [viewStep_mono (more.trans le) h known] at this
  cases this

end VMAgreement
