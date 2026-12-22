import HairyCairoChecker.Math.CompositeShape
import HairyCairoChecker.Math.DirectRun

/-! # Array allocation and append, generic over the element type

`array_new<T>` and `array_append<T>` for every element type `T` that the
program declares, whatever its cell width `n`. The width is read from the
program's size table and the nominal array descriptor must be the unique
`Array` of exactly that element.

* new: the empty descriptor `[p, p]`. The pointer is the allocation hint's
  choice, so the family is not exact as a whole; append is deterministic.
* append: `[a, b]` and `n` element cells give `[a, b + n]`. Beyond the
  Sierra relation, `stored` proves that every completed run finds element
  cell `i` in memory at `A + i`, for a machine address `A` that reads as `b`.

No claim is made that `[a, b]` describes an array, that the pointer is
fresh, that `A` belongs to its segment or who owns the cells: those are the
separate ownership obligation of the same statement. A one-cell `felt252`
element keeps the field-array rule, which states the exact instruction
effect as well.
-/

namespace HairyCairoChecker.Math.ArrayBuild

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/array-build/v1"

/-- The operation and the nominal types it is specialized at. -/
structure Shape where
  /-- Append when true, allocation when false. -/
  append : Bool
  /-- Element type. -/
  element : Nat
  /-- The array of that element. -/
  array : Nat
  /-- Cells of one element. -/
  width : Nat
  deriving DecidableEq, Repr

/-- Exact generic name. -/
def name (l : Shape) : String := if l.append then "array_append" else "array_new"

/-- Recover the nominal types and the element width. -/
def specialize (p : V1.Sierra) (d : V1.Decl) (_ : V1.ImplCtx) : Option Shape := do
  let (g,[.ty e]) ← Composite.key d | none
  let a ← Composite.unique p.types "Array" [.ty e]
  return ⟨g == "array_append",e,a,(← p.sizes.lookup e).size⟩

/-- One type argument, its unique array type, both widths and both
permission vectors, which must agree with upstream's type rules. -/
def Nominal (p : V1.Sierra) (d : V1.Decl) (l : Shape) : Prop :=
  Composite.key d = some (name l,[.ty l.element]) ∧
  Composite.unique p.types "Array" [.ty l.element] = some l.array ∧
  p.sizes.lookup l.element = some ⟨l.width,true⟩ ∧ p.sizes.lookup l.array = some ⟨2,true⟩ ∧
  (Composite.permissions p l.element).isSome = true ∧ (Composite.permissions p l.array).isSome = true

/-- Registry implementation. -/
def impl (l : Shape) : Impl := if l.append then .arrayAppend else .arrayNew

/-- Sierra relation. -/
def sem (l : Shape) : LibfuncSem := if l.append then arrayAppend else arrayNew

/-- Inputs with an outcome. -/
def Dom (l : Shape) (xs : List Value) : Prop :=
  if l.append then ∃ a b v, xs = [[a,b],v] else xs = []

/-- An empty descriptor, or the end advanced by the declared element width. -/
def Law (l : Shape) (xs : List Value) (b : Nat) (ys : List Value) : Prop :=
  b = 0 ∧ if l.append then ∀ s e v, xs = [[s,e],v] →
      ys = [[s,e + Felt.ofNat' v.length]] ∧ (v.length = l.width → ys = [[s,e + Felt.ofNat' l.width]])
    else ∃ q, ys = [[q,q]]

/-- The fixed-layout rule. -/
def rule : Direct.Rule where
  key := "arrayBuild"
  names := ["array_new", "array_append"]
  version := version
  L := Shape
  deq := inferInstance
  specialize := specialize
  Nominal := Nominal
  nominal := fun _ _ _ => by unfold Nominal; infer_instance
  Legal := fun l => 0 < l.width
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun ⟨g,_,_,_⟩ _ => by cases g <;> rfl
  helper := fun ⟨g,_,_,_⟩ => by cases g <;> rfl
  account := fun ⟨g,_,_,_⟩ => by cases g <;> rfl
  exact := false
  det := fun _ _ e => absurd e (by decide)
  Dom := Dom
  dom := fun ⟨g,_,_,_⟩ _ xs b ys pre _ => by cases g <;> exact pre
  inhabited := fun ⟨g,_,_,_⟩ _ => by
    cases g
    · exact ⟨[],rfl⟩
    · exact ⟨[[0,0],[]],0,0,[],rfl⟩
  total := fun ⟨g,_,_,_⟩ _ R fresh xs inside => by
    cases g
    · cases (show xs = [] from inside); rfl
    · obtain ⟨a,b,v,rfl⟩ := (show ∃ a b v, xs = [[a,b],v] from inside); rfl
  Law := Law
  law := fun ⟨g,_,_,n⟩ _ xs b ys _ rel => by
    cases g
    · obtain ⟨rfl,_,q,rfl⟩ := (show arrayNew.rel b xs ys from rel)
      exact ⟨rfl,q,rfl⟩
    · obtain ⟨rfl,s,e,v,rfl,rfl⟩ := (show arrayAppend.rel b xs ys from rel)
      refine ⟨rfl,fun s' e' v' h => ?_⟩
      simp only [List.cons.injEq,and_true] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      exact ⟨rfl,fun len => by rw [len]⟩

/-- Append returns one answer for each input. -/
theorem append_exact (e a n : Nat) : (rule.sem ⟨true,e,a,n⟩).Deterministic := arrayAppend_det

/-! ## The element is in memory -/

private theorem cells_hold {mem : Memory} {ce : CellRef} {q : Felt} :
    ∀ {cells : List CellRef} {ke : Nat} {s : Registers} {v : List Felt},
      ce.read mem s = some q → AssertsHold mem (arrayAppendCode ce ke cells) s →
      cells.mapM (fun c => c.read mem s) = some v →
      ∀ i x, v[i]? = some x → mem (q.val + ke + i) = some x
  | [],_,_,v,_,_,vals => by
    simp only [List.mapM_nil] at vals
    cases vals
    intro i x h
    simp at h
  | c :: cells,ke,s,v,hq,hold,vals => by
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at vals
    obtain ⟨y,hy,w,hw,rfl⟩ := vals
    have code : arrayAppendCode ce ke (c :: cells) =
        ⟨.assertEq c (.doubleDeref ce ke),false⟩ :: arrayAppendCode ce (ke+1) cells := by
      simp only [arrayAppendCode,List.mapIdx_cons,Int.natCast_zero,Int.add_zero]
      congr 2
      funext i c
      rw [show (ke : Int) + ((i+1 : Nat) : Int) = ((ke+1 : Nat) : Int) + (i : Int) by omega]
    rw [code] at hold
    obtain ⟨⟨z,hz,cell⟩,rest⟩ := hold
    have same : (s.afterAssert ⟨.assertEq c (.doubleDeref ce ke),false⟩).ap = s.ap := rfl
    have here : mem (q.val + ke) = some y := by
      cases Option.some.inj (hz.symm.trans hy)
      simp only [ResOperand.eval,hq,Option.bind_some,Casm.addr] at cell
      rw [ite_eq_right (by omega),Option.bind_some,
        show ((q.val : Int) + (ke : Int)).toNat = q.val + ke by omega] at cell
      exact cell
    intro i x h
    cases i with
    | zero => simp at h; subst h; exact here
    | succ i =>
      have := cells_hold (s := s.afterAssert ⟨.assertEq c (.doubleDeref ce ke),false⟩)
        (ke := ke+1) (cells := cells) (v := w) hq rest hw i x (by simpa using h)
      rwa [show q.val + (ke+1) + i = q.val + ke + (i+1) by omega] at this

private theorem deref_cells {mem : Memory} {s : Registers} :
    ∀ {r : RefExpr} {cells : List CellRef}, r.derefCells = some cells →
      r.eval mem s = cells.mapM fun c => c.read mem s
  | [],cells,h => by simp [RefExpr.derefCells] at h; subst h; rfl
  | e :: r,cells,h => by
    simp only [RefExpr.derefCells,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨c,hc,cs,hcs,rfl⟩ := h
    split at hc <;> cases hc
    have ih := deref_cells (mem := mem) (s := s) (r := r) hcs
    simp only [RefExpr.eval] at ih ⊢
    simp only [List.mapM_cons,ih,CellExpr.eval]

/-- Every completed run of an append finds the element's cells in memory at
consecutive machine addresses starting where the input descriptor ends. -/
def Stored : Prop :=
  ∀ T rs c, Impl.arrayAppend.build T rs = some c → ∀ mem s t k a b v,
    c.Setting arrayAppend rs mem s [[a,b],v] → RunIn mem (InRange s.pc c.size) k s t →
    ¬ InRange s.pc c.size t.pc →
    ∃ A, Felt.ofNat' A = b ∧ ∀ i x, v[i]? = some x → mem (A+i) = some x

theorem stored : Stored := by
  intro T rs c built mem s t k a b v setting run exit
  have h : arrayAppendImpl rs = some c := built
  unfold arrayAppendImpl at h
  split at h
  case h_2 => cases h
  rename_i es ee elem
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨cs,ks⟩,_,⟨ce,ke⟩,he,cells,hcells,h⟩ := h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  obtain ⟨varr,vs₁,harr,h₁,e⟩ := evalRefs_cons.mp setting.inputs
  obtain ⟨vel,vs₂,hel,h₂,rfl⟩ := evalRefs_cons.mp h₁
  cases h₂
  simp only [List.cons.injEq] at e
  obtain ⟨rfl,rfl,-⟩ := e
  simp only [RefExpr.eval,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,List.cons.injEq] at harr
  obtain ⟨x,_,_,⟨y,hy,_,rfl,rfl⟩,rfl,same⟩ := harr
  simp only [List.cons.injEq,and_true] at same
  subst same
  have hy' : RefExpr.eval mem s [ee] = some [y] := by simp [RefExpr.eval,hy]
  obtain ⟨q,hq,hv⟩ := RefExpr.eval_asBuffer he hy'
  simp only [List.cons.injEq,and_true] at hv
  subst hv
  have inside : ∀ j, j < codeSize (arrayAppendCode ce ke cells) →
      InRange s.pc (Compiled.size ⟨arrayAppendCode ce ke cells,[⟨.fallthrough,0,cells.length,
        [[bufExpr cs ks,bufExpr ce (ke + cells.length)]]⟩],0,none⟩) (s.pc + j) := by
    intro j hj; simp only [Compiled.size,InRange]; omega
  obtain ⟨hold,_⟩ := run.asserts (arrayAppendCode_asserts ce ke cells) valid setting.loaded inside exit
  refine ⟨q.val + ke,?_,fun i z hz => cells_hold hq hold ((deref_cells hcells).symm.trans hel) i z hz⟩
  apply Fin.ext
  rw [Felt.val_ofNat',Felt.val_add,Felt.ofInt_natCast,Felt.val_ofNat']
  simp [Nat.add_mod,Nat.mod_eq_of_lt q.isLt]

/-- The layout family. Its meaning adds the stored cells to the relation. -/
def family : Layout.Family :=
  { Direct.family rule with
    Meaning := fun p d ctx l => Direct.Meaning rule p d ctx l ∧ Stored
    agree := fun h => ⟨Direct.agree h,stored⟩ }

/-! ## Standalone executions -/

private def newCode : List Instr := ((arrayNewImpl []).map (·.code)).getD []

/-- An allocation at the hint's pointer 100. -/
theorem witness_new : Direct.Realized rule (⟨false,1,2,2⟩ : Shape) [] := by
  refine Direct.realized (T := 1000) (rs := []) (s := ⟨1,60,50⟩) (t := ⟨3,61,50⟩) (n := 1)
    (mem := Direct.image newCode [(60,100)]) (show 0 < 2 by decide) rfl
    ⟨by unfold Loaded; decide,by decide,by decide,by decide,rfl,rfl,by simp [RcHyp],
      fun _ => rfl⟩ ?_ (by decide)
  derive_family newCode

private def appendCode : List Instr :=
  ((arrayAppendImpl [[.deref ⟨.fp,0⟩,.deref ⟨.fp,1⟩],[.deref ⟨.fp,2⟩,.deref ⟨.fp,3⟩]]).map
    (·.code)).getD []

/-- The two-cell element `[7, 9]` appended to the descriptor `[100, 104]`. -/
theorem witness_append : Direct.Realized rule (⟨true,1,2,2⟩ : Shape) [[100,104],[7,9]] := by
  refine Direct.realized (T := 1000)
    (rs := [[.deref ⟨.fp,0⟩,.deref ⟨.fp,1⟩],[.deref ⟨.fp,2⟩,.deref ⟨.fp,3⟩]])
    (s := ⟨1,60,50⟩) (t := ⟨3,60,50⟩) (n := 2)
    (mem := Direct.image appendCode [(50,100),(51,104),(52,7),(53,9),(104,7),(105,9)])
    (show 0 < 2 by decide) rfl
    ⟨by unfold Loaded; decide,by decide,by decide,by decide,rfl,⟨100,104,[7,9],rfl⟩,
      by simp [RcHyp],fun _ => rfl⟩ ?_ (by decide)
  derive_family appendCode

end HairyCairoChecker.Math.ArrayBuild
