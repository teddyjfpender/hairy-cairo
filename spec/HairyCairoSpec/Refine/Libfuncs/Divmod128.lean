import HairyCairoSpec.Refine.Join
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Refine.Libfuncs.Divmod

/-! # 128-bit division

The quotient and remainder each fit in a range-check cell. Checking one more
cell bounds either the divisor or the quotient by 2^64, so their product
cannot wrap in the field. The internal test is allowed to choose either
successful path, including when both factors are small. Both paths force
the same values for quotient and remainder.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The three initial checks and the two paths to the fourth one. -/
def div128Body (rc : CellRef) (k : Nat) (a b : CellRef) : Joined :=
  let q := tmp 5
  let r := tmp 6
  let fixer := DerefOrImm.imm (2 ^ 128 - 2 ^ 64)
  { pre := [atPtr q rc k true, atPtr r rc (k+1) true,
            plus (tmp 0) r (.imm 1), diff (tmp 1) b (.deref (tmp 0)),
            atPtr (tmp 1) rc (k+2) true]
    fork := ⟨tmp 2, true, [plus (tmp 3) b fixer], [plus (tmp 3) q fixer]⟩
    post := [atPtr (tmp 3) rc (k+3), times (tmp 4) b (.deref q) false,
             plus a (tmp 4) (.deref r) false]
    outs := [advance rc k 4, [.deref q], [.deref r]] }

/-- The KnownSmallLhs specialization for u128_safe_divmod. -/
def uint128DivmodImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra, rb] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    (div128Body rc k a b).build (some (rc, k)) 4
  | _ => none

theorem sub_add_restore (x y : Felt) : x = x - y + y := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_sub]
  have := x.isLt
  have := y.isLt
  simp only [PRIME_eq] at *
  omega

theorem uint128DivmodImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : uint128DivmodImpl ins = some c) : c.Implements uint128Divmod ins := by
  unfold uint128DivmodImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, b, hb, h⟩ := h
  apply Joined.sound (sem := fun _ => uint128Divmod) h
  intro mem s vs e pre fork post
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, vs, hy, _, rfl⟩ := inputCell hb h₂
  obtain ⟨_, _, _, he, -, smallY, -⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨q, hq⟩ := read_tmp s 5 e.total
  obtain ⟨r, hrem⟩ := read_tmp s 6 e.total
  obtain ⟨rq, rr, add, sub, rd, -⟩ := pre
  obtain ⟨rv, mul, sum, -⟩ := post
  have smallQ := check_bound e hp rq hq
  have smallR := check_bound e hp rr hrem
  have hinc := read_plus add hrem rfl
  rw [show Felt.ofInt 1 = 1 by decide] at hinc
  have hd := read_diff sub hy hinc
  have smallD := check_bound e hp rd hd
  have factor : y.val < 2 ^ 120 ∨ q.val < 2 ^ 120 := by
    rcases fork with ⟨-, checks⟩ | ⟨_, -, -, checks⟩
    · have small := shifted_bound (limit := 2 ^ 64) (by decide) smallY
        (check_bound e hp rv (read_plus checks.1 hy rfl))
      exact Or.inl (by omega)
    · have small := shifted_bound (limit := 2 ^ 64) (by decide) smallQ
        (check_bound e hp rv (read_plus checks.1 hq rfl))
      exact Or.inr (by omega)
  have hprod := read_times mul hy hq
  have eq : x = y * q + r := Option.some.inj (hx.symm.trans (read_plus sum hprod hrem))
  have result := divmod_unique_small factor smallR smallD smallQ (sub_add_restore _ _) eq
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 4], [q], [r]], ?_, rfl,
    p + Felt.ofInt k, x, y, q, r, rfl, rfl, result⟩
  simp [div128Body, evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, hq, hrem]

end HairyCairoSpec.Refine
