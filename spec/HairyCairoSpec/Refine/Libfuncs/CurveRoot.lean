import HairyCairoSpec.Refine.Decision
import HairyCairoSpec.Refine.Libfuncs.Secant

/-! # The FieldSqrt witness and canonical ordinate

A candidate that squares to the curve polynomial must also pass the
half-field bound. On rejection the square equals three times the curve
polynomial. The polynomial has no root and three is a nonsquare, ruling
out a second witness that would reach the opposite branch.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A zero difference skips the non-residue check and executes the linear split. -/
def ecRootBlock (r : RefExpr) (rc : CellRef) (k : Nat) (x : CellRef) : Decision :=
  { pre := curveRhs x (tmp 0) 1 ++
      [times (tmp 5) (tmp 4) (.deref (tmp 4)), diff (tmp 6) (tmp 5) (.deref (tmp 0))]
    flag := tmp 6
    inc := true
    yes := Flow.checks 7 []
    no := Flow.checks 7 [times (tmp 5) (tmp 0) (.imm 3) false]
    last := Flow.checks 7 (splitOne rc k (tmp 4) ((PRIME + 1) / 2) false 7)
    ok := [advance rc k 3, [.deref x, .deref (tmp 4)]]
    fail := [r] }

/-- Construct a point at x, or certify the absence of a square root. The half-field bound takes
three range checks. A rejection rests on field equations only, uses no range check, and hands the
pointer back unchanged. -/
def ecFromXImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref x]] => do
    let (rc, k) ← r.asBuffer
    (ecRootBlock r rc k x).build T (some (rc, k)) (.test (tmp 6) 3 0)
  | _ => none

theorem ecFromXImpl_sound {ins : List RefExpr} {c : Compiled} {T : Int}
    (h : ecFromXImpl T ins = some c) : c.Implements Curve.fromX ins := by
  unfold ecFromXImpl at h
  split at h
  case h_2 => cases h
  rename_i r cx
  obtain ⟨⟨rc,k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  apply Decision.sound (sem := fun _ => Curve.fromX) h
  intro mem s vs e checks flag hf
  have hflag := hf
  obtain ⟨v, _, hv, tail, rfl⟩ := evalRefs_cons.mp e.inputs
  obtain ⟨p, hp, rfl⟩ := RefExpr.eval_asBuffer hr hv
  obtain ⟨x, _, hx, done, rfl⟩ := inputCell (c := cx) rfl tail
  cases done
  obtain ⟨y, hy⟩ := read_tmp s 4 e.total
  obtain ⟨rhs, square, sub, -⟩ := Checks.holds_append checks
  have sum := read_curveRhs hx rhs
  have product := read_times square hy hy
  have diffEq := Option.some.inj (hf.symm.trans (read_diff sub product sum))
  subst flag
  constructor
  · intro zero _ bound
    rw [RcUses.eval_zero (cell := tmp 6) (hflag.trans (congrArg some zero))] at e
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3], [x,y]], ?_, p + Felt.ofInt k, x, rfl,
      Or.inl ⟨rfl, y, rfl, ?_, splitOne_bound e hp hy bound⟩⟩
    · simp [ecRootBlock, evalRefs, eval_advance _ _ hp]
      simp [RefExpr.eval, CellExpr.eval, hx, hy]
    · unfold Curve.On
      rw [← CairoPrime.sub_add (y*y) (Curve.rhs x), zero, Fin.zero_add]
  · intro _ nonresidue
    have triple := Option.some.inj (product.symm.trans (read_times nonresidue.1 sum rfl))
    exact ⟨[[p + Felt.ofInt k]], evalRefs_cons.mpr ⟨_, _, hv, rfl, rfl⟩,
      p + Felt.ofInt k, x, rfl, Or.inr ⟨rfl, rfl, CurveProof.no_point triple⟩⟩

theorem ecFromXImpl_constrained {ins : List RefExpr} {c : Compiled} {T : Int}
    (h : ecFromXImpl T ins = some c) : c.HintsConstrained Curve.fromX ins :=
  hintsConstrained CurveProof.fromX_det (ecFromXImpl_sound h)

end HairyCairoSpec.Refine
