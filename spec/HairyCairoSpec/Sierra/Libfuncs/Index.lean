import HairyCairoSpec.Sierra.Libfuncs.Signed
import HairyCairoSpec.Sierra.Libfuncs.Enum

/-! # Bounded indices and signed interval tests -/

namespace HairyCairoSpec.Sierra

/-- The selector of a data-free enum. Short enums use the index itself.
Long ones encode the offset to the corresponding match-table entry. -/
def indexEnum (n : Nat) : LibfuncSem where
  branches := 1
  pre vs := ∃ x, vs = [[x]] ∧ x.val < n
  rel br vs ws := br = 0 ∧ ∃ x, vs = [[x]] ∧
    ws = [[if n ≤ 2 then x else Felt.ofInt (longSelector n x.val)]]

/-- Cairo machine integers represented in the field have this lower bound.
The upper bound of 2^128 is built into asInt. -/
def machineInteger (x : Felt) : Prop := -(2 ^ 128) ≤ asInt x

/-- Both branches of a bounded-integer split keep the argument. -/
def constrainInt (bound : Int) : LibfuncSem where
  branches := 2
  pre vs := ∃ p x, vs = [[p], [x]] ∧ machineInteger x
  rel br vs ws := ∃ p x, vs = [[p], [x]] ∧ ws = [[p + 1], [x]] ∧
    ((br = 0 ∧ asInt x < bound) ∨ (br = 1 ∧ bound ≤ asInt x))

theorem constrainInt_det (bound : Int) : (constrainInt bound).Deterministic := by
  rintro vs i j ws ws' - ⟨p, x, rfl, rfl, h⟩ ⟨p', x', he, rfl, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    first | exact ⟨rfl, rfl⟩ | omega

/-- A signed source converted to an unsigned destination whose upper bound
covers all nonnegative values of the source. -/
def downcastNonnegative (limit : Int) : LibfuncSem where
  branches := 2
  pre vs := ∃ p x, vs = [[p], [x]] ∧ machineInteger x ∧ asInt x < limit
  rel br vs ws := ∃ p x, vs = [[p], [x]] ∧
    ((br = 0 ∧ 0 ≤ asInt x ∧ asInt x < limit ∧ ws = [[p + 1], [x]]) ∨
     (br = 1 ∧ asInt x < 0 ∧ ws = [[p + 1]]))

theorem downcastNonnegative_det (limit : Int) : (downcastNonnegative limit).Deterministic := by
  rintro vs i j ws ws' - ⟨p, x, rfl, h⟩ ⟨p', x', he, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases h' with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

/-- A split of NonZero at zero returns a strictly signed value on either path. -/
theorem constrainInt_nonzero {p x : Felt} {b : Nat} {ys : List Value}
    (nz : x ≠ 0) (h : (constrainInt 0).rel b [[p], [x]] ys) :
    ys = [[p + 1], [x]] ∧ ((b = 0 ∧ asInt x < 0) ∨ (b = 1 ∧ 0 < asInt x)) := by
  obtain ⟨_, _, eq, rfl, branch⟩ := h
  cases eq
  have ne : asInt x ≠ 0 := by
    intro zero
    apply nz
    rw [← ofInt_asInt x, zero]
    decide
  exact ⟨rfl, branch.imp id (fun h => ⟨h.1, by omega⟩)⟩

end HairyCairoSpec.Sierra
