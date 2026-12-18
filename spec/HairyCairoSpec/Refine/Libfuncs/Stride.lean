import HairyCairoSpec.Refine.Libfuncs.ArrayRead
import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.Quotient
import HairyCairoSpec.Sierra.Libfuncs.Stride

/-! # Positive strides for array length

For wider elements the one assertion establishes the length in cells.
The deferred division then produces the number of elements. For
nonwrapping array intervals the field answer is the natural length.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

private theorem divisor {n : Nat} (lo : 0 < n) (hi : n < PRIME) : Felt.ofNat' n ≠ 0 := by
  intro eq
  have bad := congrArg Fin.val eq
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt hi] at bad
  exact Nat.ne_of_gt lo bad

theorem arrayLength_det {n : Nat} (lo : 0 < n) (hi : n < PRIME) :
    (arrayLength n).Deterministic := by
  unfold arrayLength
  split
  · exact arrayLen_det
  rintro ins b b' outs outs' _ ⟨rfl, a, e, q, rfl, rfl, h⟩
    ⟨rfl, _, _, q', eq, rfl, h'⟩
  cases eq
  have : q = q' := CairoPrime.mul_cancel (divisor lo hi) (by rw [Fin.mul_comm _ q, Fin.mul_comm _ q', h, h'])
  simp [this]

/-- Any ordinary array with this element width gives its natural length. -/
theorem arrayLength_exact {n k : Nat} {a e q : Felt} (lo : 0 < n) (hi : n < PRIME)
    (interval : e.val = a.val + k * n)
    (length : (arrayLength n).rel 0 [[a, e]] [[q]]) : q.val = k := by
  have bound : k * n < PRIME := by have := e.isLt; omega
  have small : k < PRIME := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right k lo) bound
  have endEq : e = Felt.ofNat' k * Felt.ofNat' n + a := by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt bound, Nat.add_comm, ← interval,
      Nat.mod_eq_of_lt e.isLt]
  have rel : (arrayLength n).rel 0 [[a, e]] [[Felt.ofNat' k]] := by
    rw [endEq]
    unfold arrayLength
    split
    · subst n
      refine ⟨rfl, _, _, rfl, ?_⟩
      rw [Felt.add_sub_cancel, show Felt.ofNat' 1 = 1 by decide, Fin.mul_one]
    exact ⟨rfl, _, _, _, rfl, rfl, (Felt.add_sub_cancel _ _).symm⟩
  have pre : (arrayLength n).pre [[a, e]] := by
    unfold arrayLength
    split <;> exact ⟨a, e, rfl⟩
  have eq := (arrayLength_det lo hi _ _ _ _ _ pre length rel).2
  cases eq
  exact (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt small)

/-- One cell uses the original no-code implementation. -/
def arrayLengthImpl (n : Nat) (ins : List RefExpr) : Option Compiled :=
  if n = 1 then arrayLenImpl ins else
  match ins with
  | [r] => do
    let (a, e) ← r.asArray
    if 0 < n ∧ n < PRIME then
      linear [diff (tmp 0) e (.deref a)] [[.binOp .div (tmp 0) (.imm n)]]
    else none
  | _ => none

theorem arrayLengthImpl_sound {n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : arrayLengthImpl n ins = some c) : c.Implements (arrayLength n) ins := by
  unfold arrayLengthImpl at h
  unfold arrayLength
  split at h
  · rename_i eq
    rw [ite_eq_left eq]
    exact arrayLenImpl_sound h
  rename_i ne
  rw [ite_eq_right ne]
  split at h
  case h_2 => cases h
  obtain ⟨⟨a, e⟩, arr, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i bound
  apply linear_sound (sem := fun _ => _) h
  intro mem s vs entry checks
  obtain ⟨_, _, hv, done, rfl⟩ := evalRefs_cons.mp entry.inputs
  cases done
  obtain ⟨x, y, hx, hy, rfl⟩ := RefExpr.eval_asArray arr hv
  have diffRead := read_diff checks.1 hy hx
  obtain ⟨inv, hi⟩ := CairoPrime.inverse_complete (divisor bound.1 bound.2)
  have q : Felt.div? (y-x) (Felt.ofNat' n) = some ((y-x) * inv) := by
    rw [Felt.div?, hi]; rfl
  refine ⟨[[(y-x) * inv]], ?_, rfl, x, y, _, rfl, rfl, (CairoPrime.div_iff (divisor bound.1 bound.2)).mpr q⟩
  simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, diffRead, Felt.ofInt_natCast, q]

end HairyCairoSpec.Refine
