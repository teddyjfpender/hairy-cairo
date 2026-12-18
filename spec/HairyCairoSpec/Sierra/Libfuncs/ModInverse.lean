import HairyCairoSpec.Sierra.Libfuncs.DoubleDiv

/-! # Inversion of an unsigned integer modulo a nonzero 256-bit integer

The success path returns a nonzero residue strictly below the modulus.
The failure path proves no inverse exists, including the modulus-one
case. The two paths return eight and two product tokens respectively.
-/

namespace HairyCairoSpec.Sierra

namespace ModInverse

/-- A canonical representative of an inverse in the ordinary naturals. -/
def Success (x y d e r s : Felt) : Prop :=
  r.val < 2 ^ 128 ∧ s.val < 2 ^ 128 ∧
  0 < wideValue r s ∧ wideValue r s < wideValue d e ∧
  wideValue r s * wideValue x y % wideValue d e = 1

/-- Failure carries a checkable obstruction to inversion. -/
def Failure (x y d e : Felt) : Prop :=
  wideValue d e = 1 ∨ ∃ g, 1 < g ∧ g ∣ wideValue x y ∧ g ∣ wideValue d e

/-- A failure witness rules out every inverse, even an unbounded candidate. -/
theorem Failure.no_inverse {x y d e : Felt} (h : Failure x y d e) (r : Nat) :
    r * wideValue x y % wideValue d e ≠ 1 := by
  rcases h with eq | ⟨g, gt, gx, gd⟩
  · rw [eq, Nat.mod_one]; decide
  · intro eq
    have div : g ∣ r * wideValue x y % wideValue d e :=
      (Nat.dvd_mod_iff gd).mpr (Nat.dvd_trans gx (Nat.dvd_mul_left _ _))
    rw [eq] at div
    have := Nat.eq_one_of_dvd_one div
    omega

/-- Number of ordinary outputs, including the range-check pointer. -/
def offset (b : Nat) := if b = 0 then 2 else 1

/-- Number of high/low decompositions to be checked. -/
def count (b : Nat) := if b = 0 then 8 else 2

/-- Exact arithmetic and pointer results. Tokens follow ordinary results. -/
def Outcome (b : Nat) (ins outs : List Value) : Prop :=
  ∃ p x y d e ts, ins = [[p], [x, y], [d, e]] ∧
    ((b = 0 ∧ ∃ r s, outs = [p + Felt.ofNat' 9] :: [r, s] :: ts ∧ Success x y d e r s) ∨
     (b = 1 ∧ outs = [p + Felt.ofNat' 7] :: ts ∧ Failure x y d e))

/-- A candidate product has two bounded inputs but arbitrary outputs. -/
def Ready (t : Value) : Prop :=
  ∃ a b hi lo, t = [a, b, hi, lo] ∧ a.val < 2 ^ 128 ∧ b.val < 2 ^ 128

/-- A consumed token proves the exact multiplication. -/
def Valid (t : Value) : Prop :=
  ∃ a b hi lo, t = [a, b, hi, lo] ∧ MulOK a b hi lo

end ModInverse

open ModInverse

/-- The local verification must prove all token inputs well typed
without relying on eventual success of any multiplication verifier. -/
def inverseWitness : LibfuncSem where
  branches := 2
  pre := doubleDivWitness.pre
  rel b ins outs := b < 2 ∧ outs.length = offset b + count b ∧
    (∀ t ∈ outs.drop (offset b), Ready t) ∧
    ((∀ t ∈ outs.drop (offset b), Valid t) → Outcome b ins outs)

/-- After consuming every token on the selected branch. -/
def guaranteedInverse : LibfuncSem where
  branches := 2
  pre := inverseWitness.pre
  rel b ins outs := Outcome b ins outs ∧ outs.length = offset b + count b ∧
    (∀ t ∈ outs.drop (offset b), Ready t ∧ Valid t)

end HairyCairoSpec.Sierra
