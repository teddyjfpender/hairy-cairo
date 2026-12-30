import HairyCairoSpec.Trust.OsBatchExecution
import HairyCairoSpec.Casm.Access

/-! # Positive reference reads on a projection of the execution memory

The projection need only contain the cells that were actually observed.
Every successful read still has the same result if other addresses are
filled by the surrounding call.
-/

namespace HairyCairoSpec.Trust.OsBatchVisit

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra.Circuit

variable {m H : Memory} {s t : Registers} {x : Felt}

private theorem read_keep (incl : m.Le H) {r : CellRef} (h : r.read m s = some x) :
    r.read H s = some x := by
  simp only [CellRef.read,Option.bind_eq_some_iff] at h ⊢
  obtain ⟨i,addr,found⟩ := h
  exact ⟨i,addr,incl _ _ found⟩

private theorem arg_keep (incl : m.Le H) {r : DerefOrImm} (h : r.eval m s = some x) :
    r.eval H s = some x := by
  cases r with
  | deref c => exact read_keep incl (r := c) h
  | imm _ => exact h

private theorem cell_keep (incl : m.Le H) (r : CellExpr) (v : Felt) (h : r.eval m s = some v) :
    r.eval H s = some v := by
  cases r with
  | deref c => exact read_keep incl (r := c) h
  | imm _ => exact h
  | doubleDeref c off =>
    simp only [CellExpr.eval,Option.bind_eq_some_iff] at h ⊢
    obtain ⟨p,cell,a,addr,read⟩ := h
    exact ⟨p,read_keep incl cell,a,addr,incl _ _ read⟩
  | binOp op a b =>
    cases first : a.read m s with
    | none => cases op <;> simp [CellExpr.eval,first] at h
    | some lhs =>
      cases second : b.eval m s with
      | none => cases op <;> simp [CellExpr.eval,first,second] at h
      | some rhs =>
        cases op <;> simpa only [CellExpr.eval,first,second,read_keep incl first,arg_keep incl second]
          using h

private theorem map_keep {α β : Type} {f g : α → Option β}
    (keep : ∀ r v, f r = some v → g r = some v)
    (xs : List α) (ys : List β) (h : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [hx] at h
    | some v =>
      cases tail : xs.mapM f with
      | none => simp [hx,tail] at h
      | some vs =>
        simpa only [List.mapM_cons,hx,tail,keep x v hx,ih vs tail] using h

/-- The instruction words and entry arguments cannot be changed by
adding assignments outside the projection. The branch is unchanged. -/
theorem site_mono {c : Compiled} {ins : List RefExpr} {q : Query} {branch : Nat}
    (incl : m.Le H) (ok : site m c ins q s t branch) :
    site H c ins q s t branch := by
  simp only [site,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨⟨pc,ap,rc,inputs,out⟩,words⟩,branches⟩ := ok
  have refs : evalRefs H s ins = some q.args := by
    unfold evalRefs RefExpr.eval at inputs ⊢
    exact map_keep (map_keep (cell_keep (s := s) incl)) _ _ inputs
  refine ⟨⟨⟨pc,ap,rc,refs,out⟩,List.all_eq_true.mpr ?_⟩,branches⟩
  intro i hi
  exact decide_eq_true (incl _ _ (of_decide_eq_true (List.all_eq_true.mp words i hi)))

end HairyCairoSpec.Trust.OsBatchVisit
