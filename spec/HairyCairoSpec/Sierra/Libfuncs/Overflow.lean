import HairyCairoSpec.Sierra.Libfuncs.Index

/-! # Signed addition, subtraction and narrowing

All comparisons here are on mathematical integers. For a signed type with
2·h values the representable interval is [-h,h). Both overflow branches
return the corrected integer modulo 2·h.
-/

namespace HairyCairoSpec.Sierra

/-- Signed addition or subtraction before wrapping. -/
def signedOp (sub : Bool) (x y : Felt) : Int :=
  if sub then asInt x - asInt y else asInt x + asInt y

/-- Only a signed 128-bit result needs no additional upper check. -/
def signedChecks (h : Int) : Nat := if h = 2 ^ 127 then 1 else 2

/-- Return the exact sum or difference and distinguish overflow in both directions. -/
def signedOverflow (sub : Bool) (h : Int) : LibfuncSem where
  branches := 3
  pre vs := ∃ p x y, vs = [[p], [x], [y]] ∧ -h ≤ asInt x ∧ asInt x < h ∧
    -h ≤ asInt y ∧ asInt y < h
  rel br vs ws := ∃ p x y, vs = [[p], [x], [y]] ∧
    let z := signedOp sub x y
    ((br = 0 ∧ -h ≤ z ∧ z < h ∧ ws = [[p + Felt.ofNat' (signedChecks h)], [Felt.ofInt z]]) ∨
     (br = 1 ∧ z < -h ∧ ws = [[p + 1], [Felt.ofInt (z + 2*h)]]) ∨
     (br = 2 ∧ h ≤ z ∧ ws = [[p + 1], [Felt.ofInt (z - 2*h)]]))

theorem signedOverflow_det (sub : Bool) (h : Int) (pos : 0 < h) : (signedOverflow sub h).Deterministic := by
  rintro vs i j ws ws' - ⟨p, x, y, rfl, v⟩ ⟨p', x', y', he, v'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases v with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases v' with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    first | exact ⟨rfl, rfl⟩ | omega

/-- Check both ends of [lo,hi). Either overflow goes to the same failure exit. -/
def downcastBoth (lo hi : Int) : LibfuncSem where
  branches := 2
  pre vs := ∃ p x, vs = [[p], [x]] ∧ machineInteger x
  rel br vs ws := ∃ p x, vs = [[p], [x]] ∧
    ((br = 0 ∧ lo ≤ asInt x ∧ asInt x < hi ∧ ws = [[p + Felt.ofNat' 2], [x]]) ∨
     (br = 1 ∧ (asInt x < lo ∨ hi ≤ asInt x) ∧ ws = [[p + 1]]))

theorem downcastBoth_det (lo hi : Int) : (downcastBoth lo hi).Deterministic := by
  rintro vs i j ws ws' - ⟨p, x, rfl, v⟩ ⟨p', x', he, v'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases v with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases v' with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    first | exact ⟨rfl, rfl⟩ | omega

end HairyCairoSpec.Sierra
