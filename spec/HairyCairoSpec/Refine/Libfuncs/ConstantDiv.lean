import HairyCairoSpec.Refine.Libfuncs.Divmod128

/-! # Division by a singleton bounded integer

A nonzero divisor of type `BoundedInt<d,d>` is known when lowering.
The program checks both `r` and `r + (2^128 − d)` in the range-check
builtin. Together they imply `r < d`. The ordinary quotient check and
product equation still constrain the outputs of the untrusted DivMod
hint. This removes one temporary and one executed instruction and keeps
all three range checks and the same public relation.
-/

namespace HairyCairoSpec.Sierra

/-- The precondition reflects the singleton type, with an unchanged relation. -/
def constantDivmod (N d : Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ rc x y, ins = [[rc], [x], [y]] ∧ x.val < N ∧ y.val = d ∧ 0 < d
  rel := (rangedDivmod N (d+1)).rel

/-- On well-typed inputs every output of this relation is unique. -/
theorem constantDivmod_det (N d : Nat) : (constantDivmod N d).Deterministic := by
  rintro vs b b' outs outs' ⟨rc, x, y, hv, hx, hy, hd⟩
  exact rangedDivmod_det N (d+1) vs b b' outs outs' ⟨rc, x, y, hv, hx, by omega, by omega⟩

end HairyCairoSpec.Sierra

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Six assertions implement the three-check algorithm at AP change four. -/
def constantDivImpl (d : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra, rb] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let q := tmp 2
    let rem := tmp 3
    linear [atPtr rem rc k true,
      plus (tmp 0) rem (.imm (2 ^ 128 - (d : Int))),
      atPtr (tmp 0) rc (k+1) true, atPtr q rc (k+2) true,
      times (tmp 1) b (.deref q) false, plus a (tmp 1) (.deref rem) false]
      [advance rc k 3, [.deref q], [.deref rem]] (some (rc, k)) 3
  | _ => none

/-- Both available arithmetic checks are necessary. The biased check alone
would also constrain representatives near the top of the field. -/
theorem biasedResidual_iff {r : Felt} {d : Nat} (hd : d ≤ factorLimit) :
    (r.val < 2 ^ 128 ∧ (r + Felt.ofInt (2 ^ 128 - (d : Int))).val < 2 ^ 128) ↔ r.val < d := by
  constructor
  · exact fun ⟨hr, h⟩ => checkedFactor hd (Nat.le_of_lt hr) h
  · intro hr
    have max : factorLimit ≤ 2 ^ 128 := by decide
    refine ⟨by omega, ?_⟩
    rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)]
    simp only [PRIME_eq] at *
    omega

/-- The checks imply the actual integer quotient and remainder. No equation
from the prover for either output is assumed. -/
theorem constantDivImpl_sound {N d : Nat} (hlimit : d < factorLimit)
    {ins : List RefExpr} {c : Compiled} (h : constantDivImpl d ins = some c) :
    c.Implements (constantDivmod N d) ins := by
  unfold constantDivImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, b, hb, h⟩ := h
  apply linear_sound (sem := fun _ => constantDivmod N d) h
  intro mem s vs e checks
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, vs, hy, _, rfl⟩ := inputCell hb h₂
  obtain ⟨_, _, _, he, -, singleton, -⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨q, hq⟩ := read_tmp s 2 e.total
  obtain ⟨r, hrem⟩ := read_tmp s 3 e.total
  obtain ⟨rr, add, rd, rq, mul, sum, -⟩ := checks
  have smallQ := check_bound e hp rq hq
  have smallR := check_bound e hp rr hrem
  have lt := (biasedResidual_iff (Nat.le_of_lt hlimit)).mp
    ⟨smallR, check_bound e hp rd (read_plus add hrem rfl)⟩
  have hprod := read_times mul hy hq
  have eq : x = y * q + r := Option.some.inj (hx.symm.trans (read_plus sum hprod hrem))
  have smallY : y.val < factorLimit := singleton.symm ▸ hlimit
  have residual : (y - (r + 1)).val < 2 ^ 128 := by
    have max : factorLimit ≤ 2 ^ 128 := by decide
    rw [Felt.val_sub, Felt.val_add, show (1 : Felt).val = 1 by decide]
    simp only [PRIME_eq] at *
    omega
  have result := divmod_unique_factors (.inl smallY) smallR residual smallQ (sub_add_restore _ _) eq
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3], [q], [r]], ?_, rfl,
    p + Felt.ofInt k, x, y, q, r, rfl, rfl, result⟩
  simp [evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, hq, hrem]

end HairyCairoSpec.Refine
