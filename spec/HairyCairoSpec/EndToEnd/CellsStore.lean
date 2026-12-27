import HairyCairoSpec.EndToEnd.CellsFacts

/-!
# The typed memory of a run, and its assertions

Every address of a program gets a segment by the kind of the cell that holds it. All segments except the code and the
return address start at flat address 1, so each of them is a view of the whole flat memory. Regions may therefore
overlap, and a prover may put them anywhere.
-/

namespace HairyCairoSpec.EndToEnd.Cells

open HairyCairoSpec.Casm HairyCairoSpec.Casm.Segmented

/-- The code starts at `base` and the caller goes on at `halt`. -/
def bases (base halt : Nat) : Bases := fun s => if s = 0 then base else if s = 3 then halt else 1

/-- A flat value as a typed cell. -/
def Kind.view (β : Bases) (k : Kind) (x : Felt) : Segmented.Cell :=
  match k.segment with
  | none => .number x
  | some s => if (β s ≤ x.val ∧ x.val < β s + 2 ^ 64) ∧ s < 2 ^ 63 then .pointer ⟨s, x.val - β s⟩ else .number x

/-- What a cell of the code segment holds. -/
def Cert.codeKind (c : Cert) (o : Nat) : Kind :=
  match c.tail with
  | some (t, k) => if o = t then k else .number
  | none => .number

/-- **The typed memory.** -/
def store (base halt : Nat) (c : Cert) (K : Settled) (mem : Memory) : Store := fun p =>
  if p.offset < 2 ^ 64 then
    if p.segment = 0 then (mem (base + p.offset)).map ((c.codeKind p.offset).view (bases base halt))
    else if p.segment = 1 then (mem (1 + p.offset)).map (((K (1 + p.offset)).getD .number).view (bases base halt))
    else if 4 ≤ p.segment ∧ p.segment < 2 ^ 63 then
      (c.regions[(p.segment - 4).toNat]?).bind fun k => (mem (1 + p.offset)).map (k.view (bases base halt))
    else none
  else none

variable {base halt : Nat} {c : Cert} {K : Settled} {mem : Memory}

theorem view_flat (β : Bases) (k : Kind) (x : Felt) : (k.view β x).flat β = x := by
  unfold Kind.view
  split
  · rfl
  · split
    · rename_i s _ h
      apply Fin.ext
      simp only [Cell.flat, Pointer.flat, Felt.val_ofNat']
      rw [show β (s : Int) + (x.val - β s) = x.val by omega, Nat.mod_eq_of_lt x.isLt]
    · rfl

theorem view_small (β : Bases) (k : Kind) (x : Felt) : (k.view β x).Small := by
  unfold Kind.view
  split
  · trivial
  · split
    · simp only [Cell.Small, Pointer.Small]; omega
    · trivial

/-- The pointer in a cell with an address. -/
theorem view_pointer {low top : Nat} (small : top < 2 ^ 63) (hb : 0 < base ∧ base < 2 ^ 63) (_ : 0 < halt ∧ halt < 2 ^ 63) {k : Kind} {x : Felt}
    (fits : k.fits base halt low top x) {s : Nat} (seg : k.segment = some s) :
    k.view (bases base halt) x = .pointer ⟨s, x.val - bases base halt s⟩ ∧ bases base halt s ≤ x.val := by
  have key : (bases base halt s ≤ x.val ∧ x.val < bases base halt s + 2 ^ 64) ∧ s < 2 ^ 63 := by
    unfold bases
    cases k <;> simp only [Kind.segment, Option.some.injEq, reduceCtorEq] at seg <;> subst seg <;>
      simp only [Kind.fits] at fits <;> simp <;> (repeat' split) <;> omega
  unfold Kind.view
  simp only [seg]
  rw [ite_eq_left key]
  exact ⟨rfl, key.1.1⟩

/-- The segment of a cell, from its kind. -/
def Kind.typed (k : Kind) : Option Int := k.segment.map fun s : Nat => (s : Int)

theorem view_kind {low top : Nat} (small : top < 2 ^ 63) (hb : 0 < base ∧ base < 2 ^ 63) (hh : 0 < halt ∧ halt < 2 ^ 63) {k : Kind} {x : Felt}
    (fits : k.fits base halt low top x) : (k.view (bases base halt) x).kind = k.typed := by
  unfold Kind.typed
  cases seg : k.segment with
  | none => unfold Kind.view; simp only [seg]; rfl
  | some s => rw [(view_pointer small hb hh fits seg).1]; rfl

theorem store_covers : Covers (bases base halt) (store base halt c K mem) mem := by
  rintro ⟨seg, j⟩ x h
  simp only [store] at h
  split at h
  case isFalse => cases h
  split at h
  · rename_i z; subst z
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [view_flat]; exact hv
  split at h
  · rename_i z; subst z
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [view_flat]; exact hv
  split at h
  · rename_i no1 no2 range
    obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [view_flat]
    simp only [Pointer.flat, bases]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hv
  · cases h

theorem store_real : (store base halt c K mem).Real := by
  refine ⟨(List.range (2 ^ 63)).flatMap fun s : Nat => (List.range (2 ^ 64)).map fun j => ⟨(s : Int), j⟩, ?_⟩
  rintro ⟨seg, j⟩ x h
  have cell : x.Small ∧ 0 ≤ seg ∧ seg < 2 ^ 63 ∧ j < 2 ^ 64 := by
    simp only [store] at h
    split at h
    case isFalse => cases h
    split at h
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨view_small _ _ _, by omega, by omega, by assumption⟩
    split at h
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨view_small _ _ _, by omega, by omega, by assumption⟩
    split at h
    · obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨view_small _ _ _, by omega, by omega, by assumption⟩
    · cases h
  refine ⟨List.mem_flatMap.mpr ⟨seg.toNat, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨j, List.mem_range.mpr cell.2.2.2, ?_⟩⟩, ?_, cell.1⟩
  · congr 1; omega
  · simp only [Pointer.Small]; omega

/-! ## Cells -/

/-- The typed cell at a stack address. -/
def stackCell (base halt : Nat) (K : Settled) (a : Nat) (x : Felt) : Segmented.Cell :=
  ((K a).getD .number).view (bases base halt) x

/-- An operand in a register cell. -/
theorem stack_cell {R A : Nat} {off : Offset} {x : Felt} (R1 : 1 ≤ R) (Rs : R < 2 ^ 63) (at_ : addr R off.val = some A)
    (val : mem A = some x) (A1 : 1 ≤ A) :
    (store base halt c K mem).at ⟨1, R - 1⟩ off.val = some (stackCell base halt K A x) := by
  have o : off.val < 32768 := by have := off.biased.isLt; unfold Offset.val; omega
  have eq : A = ((R : Int) + off.val).toNat ∧ 0 ≤ (R : Int) + off.val := by
    unfold addr at at_
    simp only at at_
    split at at_
    · cases at_
    · cases at_; exact ⟨rfl, by omega⟩
  have move : (⟨1, R - 1⟩ : Pointer).move off.val = some ⟨1, A - 1⟩ := by
    unfold Pointer.move
    simp only
    rw [ite_eq_left (by omega)]
    congr 2
    omega
  have cell : 1 + (A - 1) = A := by omega
  simp only [Store.at, move, Option.bind_some, store]
  rw [ite_eq_left (by omega), ite_eq_right (by decide), cell, val]
  rfl

/-- The address of an operand. -/
theorem key_addr {s : Registers} {r : Register} {off : Offset} {A : Nat} (h : addr (s.base r) off.val = some A) :
    (key r off).addr s.ap s.fp = A := by
  unfold addr at h
  simp only at h
  split at h
  · cases h
  · cases h
    cases r <;> simp only [key, Key.addr, Registers.base] at * <;> omega

/-- A cell of the code. -/
theorem code_cell {o : Nat} {x : Felt} (small : o < 2 ^ 64) (val : mem (base + o) = some x) :
    store base halt c K mem ⟨0, o⟩ = some ((c.codeKind o).view (bases base halt) x) := by
  simp [store, small, val]

/-- A cell of a region. -/
theorem region_cell {r j : Nat} {k : Kind} {x : Felt} (listed : c.regions[r]? = some k) (rs : r < 2 ^ 62) (small : j < 2 ^ 64)
    (val : mem (1 + j) = some x) : store base halt c K mem ⟨(4 + r : Nat), j⟩ = some (k.view (bases base halt) x) := by
  simp only [store, small, ite_true, val]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (((4 + r : Nat) : Int) - 4).toNat = r by omega,
    listed]
  rfl

end HairyCairoSpec.EndToEnd.Cells
