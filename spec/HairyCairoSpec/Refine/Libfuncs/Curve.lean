import HairyCairoSpec.Refine.Curve
import HairyCairoSpec.Refine.Flow
import HairyCairoSpec.Refine.Libfuncs.Interval
import HairyCairoSpec.Refine.Libfuncs.Segments

/-! # Curve point construction, offset allocation and the EC-op record -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

variable {ins : List RefExpr} {mem : Memory} {s : Registers} {c : Compiled} {T : Int}

/-- The three distinct intermediate values are x², x³ and x+β. -/
def curveRhs (x dst : CellRef) (d : Nat) : Checks :=
  [times (tmp d) x (.deref x),
   times (tmp (d+1)) (tmp d) (.deref x),
   plus (tmp (d+2)) x (.imm Curve.beta),
   plus dst (tmp (d+1)) (.deref (tmp (d+2)))]

theorem read_curveRhs {cx dst : CellRef} {d : Nat} {x : Felt}
    (hx : cx.read mem s = some x) (h : (curveRhs cx dst d).Holds mem s) :
    dst.read mem s = some (Curve.rhs x) := by
  obtain ⟨square, cube, shift, sum, -⟩ := h
  exact read_plus sum (read_times cube (read_times square hx hx) hx) (read_plus shift hx rfl)

/-- Construct a point from a candidate pair by testing the curve equation. -/
def ecTryNewImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref x], [.deref y]] =>
    let start := times (tmp 0) y (.deref y) :: (curveRhs x (tmp 1) 2 ++
      [diff (tmp 5) (tmp 0) (.deref (tmp 1))])
    Test.build ⟨start, tmp 5, [[.deref x, .deref y]], []⟩ T
  | _ => none

theorem ecTryNewImpl_sound (h : ecTryNewImpl T ins = some c) : c.Implements Curve.tryNew ins := by
  unfold ecTryNewImpl at h
  split at h
  case h_2 => cases h
  rename_i cx cy
  apply Test.sound (sem := fun _ => Curve.tryNew) h
  intro mem s vs e checks flag hf
  obtain ⟨x, _, hx, tail, rfl⟩ := inputCell (c := cx) rfl e.inputs
  obtain ⟨y, _, hy, done, rfl⟩ := inputCell (c := cy) rfl tail
  cases done
  obtain ⟨rhs, sub⟩ := Checks.holds_append checks.2
  have lhs := read_times checks.1 hy hy
  have eq := Option.some.inj (hf.symm.trans (read_diff sub.1 lhs (read_curveRhs hx rhs)))
  subst flag
  constructor
  · intro eq
    exact ⟨[[x,y]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hx, hy], x, y, rfl,
      Or.inl ⟨rfl, rfl, by unfold Curve.On; rw [← CairoPrime.sub_add (x := y*y) (y := Curve.rhs x),
        eq, Fin.zero_add]⟩⟩
  · intro ne
    exact ⟨[], rfl, x, y, rfl, Or.inr ⟨rfl, rfl, fun bad => ne (by rw [bad, Fin.sub_self])⟩⟩

/-- The initialization hints supply a point and a pointer. The assertions
constrain the curve equation and both cells in the pointed-to box. -/
def ecInitImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [] =>
    linear (atPtr (tmp 4) (tmp 6) 0 true :: atPtr (tmp 5) (tmp 6) 1 true ::
      times (tmp 0) (tmp 5) (.deref (tmp 5)) :: curveRhs (tmp 4) (tmp 0) 1)
      [[.deref (tmp 4), .deref (tmp 5), .deref (tmp 6)]]
  | _ => none

theorem ecInitImpl_sound (h : ecInitImpl ins = some c) : c.ImplementsH Curve.init ins := by
  unfold ecInitImpl at h
  split at h
  case h_2 => cases h
  apply linear_sound h
  intro mem s vs e checks
  obtain ⟨x, hx⟩ := read_tmp s 4 e.total
  obtain ⟨y, hy⟩ := read_tmp s 5 e.total
  obtain ⟨p, hp⟩ := read_tmp s 6 e.total
  obtain ⟨xCell, yCell, square, rest⟩ := checks
  have eq := Option.some.inj ((read_times square hy hy).symm.trans (read_curveRhs hx rest))
  exact ⟨[[x,y,p]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hx, hy, hp],
    rfl, e.typed, x, y, p, rfl, eq, read_atPtr xCell hp hx, read_atPtr yCell hp hy, trivial⟩

/-- Read three dereferences in order, including the offset box pointer. -/
theorem inputTriple {a b ptr : CellRef} {rs : List RefExpr} {vs : List Value}
    (h : evalRefs mem s ([.deref a, .deref b, .deref ptr] :: rs) = some vs) :
    ∃ x y p xs, a.read mem s = some x ∧ b.read mem s = some y ∧ ptr.read mem s = some p ∧
      evalRefs mem s rs = some xs ∧ vs = [x,y,p] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
  obtain ⟨x, hx, _, ⟨y, hy, _, ⟨p, hp, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hv
  exact ⟨x, y, p, xs, hx, hy, hp, hxs, rfl⟩

/-- The builtin takes five inputs and returns two coordinates. -/
def ecAddMulImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref u, .deref v, .deref p], [.deref m], [.deref x, .deref y]] => do
    let (ec, k) ← r.asBuffer
    if k + 7 ≤ 2 ^ 15 then
      linear (writeCells ec k false [u,v,x,y,m])
        [advance ec k 7, [.doubleDeref ec (k+5 : Nat), .doubleDeref ec (k+6 : Nat), .deref p]]
    else none
  | _ => none

theorem ecAddMulImpl_sound (h : ecAddMulImpl ins = some c) : c.ImplementsH Curve.addMul ins := by
  unfold ecAddMulImpl at h
  split at h
  case h_2 => cases h
  rename_i r cu cv cp cm cx cy
  obtain ⟨⟨ec, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i limit
  apply linear_sound h
  intro mem s vs e checks
  obtain ⟨base, _, hb, tail₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨u,v,p,_,hu,hv,hp,tail₂,rfl⟩ := inputTriple tail₁
  obtain ⟨m,_,hm,tail₃,rfl⟩ := inputCell (c := cm) rfl tail₂
  obtain ⟨x,y,_,hx,hy,done,rfl⟩ :=
    inputPair (r := [.deref cx, .deref cy]) (a := cx) (b := cy) rfl tail₃
  cases done
  have writes := cells_of_writes (xs := [u,v,x,y,m]) hb
    (by simp [hu, hv, hx, hy, hm]) checks
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (e.total (base.val + (k+5)))
  obtain ⟨b, hbb⟩ := Option.isSome_iff_exists.mp (e.total (base.val + (k+6)))
  refine ⟨[[base + Felt.ofInt k + Felt.ofNat' 7], [a,b,p]], ?_, rfl, base + Felt.ofInt k,
    u, v, p, m, x, y, a, b, rfl, rfl, rfl, rfl, base, k, limit, rfl, writes, ?_⟩
  · refine evalRefs_cons.mpr ⟨_, _, eval_advance _ _ hb, ?_, rfl⟩
    simp only [evalRefs, RefExpr.eval, List.mapM_cons, List.mapM_nil, cell_at_offset hb ha,
      cell_at_offset hb hbb, show CellExpr.eval mem s (.deref cp) = some p from hp]
    rfl
  · change Heap.Cells mem (base.val + k + 5) [a,b]
    rw [Nat.add_assoc]
    exact ⟨ha, by rw [Nat.add_assoc]; exact hbb, trivial⟩

end HairyCairoSpec.Refine
