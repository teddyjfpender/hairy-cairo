import HairyCairoSpec.Felt

/-! # Memory model

Cairo memory is write-once and non-deterministic: a run is valid if *some* memory assignment
satisfies every instruction's constraints. We model a memory as a partial function from addresses
to field elements, fixed for the whole run; executions are relations over that fixed memory, so
write-once is structural: a value, once read, is the same at every later step. This is what makes
frame reasoning free in the refinement proofs (`Refine/Reference.lean`): a cell that a libfunc
does not constrain keeps its value.

Addresses are natural numbers after relocation (the AIR's view): segments are contiguous ranges
placed by the runner. Builtin segments are described by predicates on this memory
(`Casm/Builtins.lean`). A cell is a *hole* if it lies in an allocated range but no instruction
reads it; holes are a resource, not a semantic notion, and are counted outside this model.
-/

namespace HairyCairoSpec.Casm

/-- A (partial) memory: address ↦ value. -/
abbrev Memory := Nat → Option Felt

/-- Register file. -/
structure Registers where
  /-- Program counter. -/
  pc : Nat
  /-- Allocation pointer. -/
  ap : Nat
  /-- Frame pointer. -/
  fp : Nat
  deriving DecidableEq, Repr

/-- `base + off` as an address, if non-negative. -/
def addr (base : Nat) (off : Int) : Option Nat :=
  let a : Int := base + off
  if a < 0 then none else some a.toNat

/-- `addr` at a non-negative address. -/
theorem addr_eq {base : Nat} {off : Int} (h : 0 ≤ (base : Int) + off) :
    addr base off = some ((base : Int) + off).toNat := by
  unfold addr
  simp only
  split
  · omega
  · rfl

/-- `ws` is laid out in memory from `pc`, each word read as the VM reads it (`Felt.ofInt`). -/
def Loaded (mem : Memory) (pc : Nat) (ws : List Int) : Prop :=
  ∀ k (h : k < ws.length), mem (pc + k) = some (Felt.ofInt ws[k])

theorem Loaded.append {mem : Memory} {pc : Nat} {ws vs : List Int} :
    Loaded mem pc (ws ++ vs) ↔ Loaded mem pc ws ∧ Loaded mem (pc + ws.length) vs := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by simp; omega)
      rwa [List.getElem_append_left hk] at this
    · have := h (ws.length + k) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hlt : k < ws.length
    · rw [List.getElem_append_left hlt]; exact h1 k hlt
    · have := h2 (k - ws.length) (by simp at hk; omega)
      rw [List.getElem_append_right (by omega)]
      have e : pc + ws.length + (k - ws.length) = pc + k := by omega
      rwa [e] at this

end HairyCairoSpec.Casm
