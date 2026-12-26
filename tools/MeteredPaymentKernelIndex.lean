import MeteredPaymentClassImage

/-! A balanced instruction index with an explicit in-order specification.
The generated tree must contain exactly the original words. Its claimed
branch lengths and equality with Original.code are both kernel checked. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
namespace MeteredPaymentKernel

inductive Index where
  | leaf (xs : List Felt)
  | fork (n : Nat) (left right : Index)

def Index.values : Index → List Felt
  | .leaf xs => xs
  | .fork _ a b => a.values ++ b.values

def Index.good : Index → Bool
  | .leaf _ => true
  | .fork n a b => n == a.values.length && a.good && b.good

def Index.atPC : Index → Nat → Option Felt
  | .leaf xs, i => xs[i]?
  | .fork n a b, i => if i < n then a.atPC i else b.atPC (i-n)

theorem lookup (v : Index) (good : v.good) (i : Nat) : v.atPC i = v.values[i]? := by
  induction v generalizing i with
  | leaf => rfl
  | fork n a b ia ib =>
    simp only [Index.good,Bool.and_eq_true,beq_iff_eq] at good
    obtain ⟨⟨rfl,left⟩,right⟩ := good
    simp only [Index.atPC,Index.values]
    split
    · rename_i lt
      rw [List.getElem?_append_left lt]
      exact ia left _
    · rename_i ge
      rw [List.getElem?_append_right (Nat.le_of_not_lt ge)]
      exact ib right _

#print axioms lookup
end MeteredPaymentKernel
