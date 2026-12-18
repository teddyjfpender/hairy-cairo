import HairyCairoSpec.Refine.Libfuncs.Boolean
import HairyCairoSpec.Refine.Libfuncs.EnumTree
import HairyCairoSpec.Refine.Libfuncs.Narrow
import HairyCairoSpec.Sierra.Libfuncs.EnumV2

/-! # Refinement of enum_match_v2, Cairo 2.22.0

The binary tree handles three or more variants. Smaller matches share the
short implementations of the legacy libfuncs, except that an empty enum
now compiles to an unconditional failing assertion.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace EnumTree

/-- Unboxed input. Retain the right-aligned payload after the selector. -/
def direct (sizes : List Nat) (words : Array Int) (tag : CellRef) (inner : RefExpr) : Layout :=
  { count := sizes.length, words, tag,
    payload := fun k => [inner.drop (sizes.foldl max 0 - sizes.getD k 0)] }

theorem direct_sound {sizes : List Nat} {words : Array Int} {tag : CellRef} {inner : RefExpr}
    (valid : (direct sizes words tag inner).valid = true) :
    (direct sizes words tag inner).compile.Implements
      (enumMatchN (sizes.foldl max 0) sizes) [.deref tag :: inner] := by
  intro mem s u n vals hs run exit
  obtain ⟨v, vs', hv, hvs', rfl⟩ := evalRefs_cons.mp hs.inputs
  cases hvs'
  simp only [RefExpr.eval, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hv
  obtain ⟨x, read, iv, fields, rfl⟩ := hv
  obtain ⟨k, hk, sel, outcome⟩ := Layout.run valid hs rfl rfl rfl read run exit
  refine ⟨k, [iv.drop (sizes.foldl max 0 - sizes.getD k 0)], outcome _ ?_ ?_⟩
  · simp [direct, evalRefs, RefExpr.eval, mapM_drop _ fields]
  · exact ⟨x, iv, rfl, hk, sel, rfl⟩

/-- Box input. First read the selector into a temporary, then move each
outgoing pointer past the selector and the variant's padding. -/
def boxed (sizes : List Nat) (words : Array Int) (ptr : CellRef) : Layout :=
  { count := sizes.length, words, tag := BoxDispatch.tag,
    payload := fun k => [[.binOp .add ptr (.imm (variantOffset sizes k))]],
    initial := [BoxDispatch.fetch ptr] }

theorem boxed_sound {sizes : List Nat} {words : Array Int} {ptr : CellRef}
    (many : 2 < sizes.length) (valid : (boxed sizes words ptr).valid = true) :
    (boxed sizes words ptr).compile.ImplementsH (boxedEnum sizes) [[.deref ptr]] := by
  intro mem s u n vals hs run exit
  obtain ⟨p, read, rfl⟩ := evalRefs_single_deref.mp hs.inputs
  obtain ⟨q, eq, k, hk, value⟩ := hs.typed
  simp only [List.cons.injEq, and_true] at eq
  subst q
  let l := boxed sizes words ptr
  have pos : 0 < l.compile.size := by
    rw [Layout.compile_size]
    change 0 < 1 + _
    omega
  have ok : (BoxDispatch.fetch ptr).valid = true := by
    simp only [Layout.valid, Bool.and_eq_true] at valid
    exact List.all_eq_true.mp valid.1.1.2 _ (List.Mem.head _)
  obtain ⟨v, _, rfl, step, rest⟩ := run.stepAt
    (show InRange s.pc l.compile.size s.pc by simp [InRange, pos]) exit ok
      (loaded_cons.mp hs.loaded).1
  obtain ⟨tag, pc, ap, fp⟩ := BoxDispatch.fetch_sem step read value
  obtain ⟨j, hj, sel, outcome⟩ := Layout.run valid hs pc ap fp tag rest exit
  refine ⟨j, [[p + Felt.ofNat' (variantOffset sizes j)]], outcome _ ?_ ?_⟩
  · simp [boxed, evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, read, Felt.ofInt_natCast]
  · refine ⟨p, rfl, hj, ?_, rfl⟩
    rw [value, sel]
    simp [boxed, variantTag, show ¬ sizes.length ≤ 2 by omega]

end EnumTree

/-- A multi-arm match on an ordinary enum or a box. -/
def enumTreeImpl (boxed : Bool) (sizes : List Nat) (words : Array Int) (ins : List RefExpr) :
    Option Compiled :=
  match boxed, ins with
  | false, [.deref tag :: inner] =>
    let l := EnumTree.direct sizes words tag inner
    if inner.length = sizes.foldl max 0 ∧ l.valid then some l.compile else none
  | true, [[.deref ptr]] =>
    let l := EnumTree.boxed sizes words ptr
    if l.valid then some l.compile else none
  | _, _ => none

theorem enumTreeImpl_sound {boxed : Bool} {sizes : List Nat} {words : Array Int}
    {ins : List RefExpr} {c : Compiled} (many : 2 < sizes.length)
    (h : enumTreeImpl boxed sizes words ins = some c) :
    c.ImplementsH (enumMatchV2 boxed sizes) ins := by
  have semantics : enumMatchV2 boxed sizes =
      if boxed then boxedEnum sizes else fun _ => enumMatchN (sizes.foldl max 0) sizes := by
    cases sizes with
    | nil => simp at many
    | cons a rest =>
      cases rest with
      | nil => simp at many
      | cons b rest =>
        cases rest with
        | nil => simp at many
        | cons => cases boxed <;> rfl
  rw [semantics]
  unfold enumTreeImpl at h
  split at h
  · dsimp only at h
    split at h
    · rename_i good
      cases h
      exact (EnumTree.direct_sound good.2).heap
    · cases h
  · dsimp only at h
    split at h
    · rename_i good
      cases h
      exact EnumTree.boxed_sound many good
    · cases h
  · cases h

/-- Uninhabited input still has the representation of one selector or one pointer. -/
def emptyEnumImpl : List RefExpr → Option Compiled
  | [[_]] => some ⟨[unsafePanicInstr], [], 0, none⟩
  | _ => none

theorem emptyEnumImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : emptyEnumImpl ins = some c) : c.Implements emptyEnum ins := by
  unfold emptyEnumImpl at h
  split at h
  case h_2 => cases h
  cases h
  intro mem s t n vs hs run exit
  have e : codeSize [unsafePanicInstr] = 2 := rfl
  simp only [Compiled.size, e] at run exit
  exact False.elim (panic_absurd ⟨by omega, by omega⟩ (loaded_cons.mp hs.loaded).1 run exit)

/-- Select a matching algorithm by the Sierra representation and number of variants. -/
def enumV2Impl (boxed : Bool) (sizes : List Nat) (words : Array Int) (T : Int)
    (ins : List RefExpr) : Option Compiled :=
  match sizes with
  | [] => emptyEnumImpl ins
  | [a] => if boxed then boxedEnumImpl [a] [] T ins else enumMatchOneImpl a ins
  | [a, b] =>
    if boxed then boxedEnumImpl [a,b] [] T ins else enumMatch2Impl (max a b) a b T ins
  | _ :: _ :: _ :: _ => enumTreeImpl boxed sizes words ins

theorem enumV2Impl_sound {boxed : Bool} {sizes : List Nat} {words : Array Int} {T : Int}
    {ins : List RefExpr} {c : Compiled}
    (h : enumV2Impl boxed sizes words T ins = some c) :
    c.ImplementsH (enumMatchV2 boxed sizes) ins := by
  unfold enumV2Impl at h
  split at h
  · exact (emptyEnumImpl_sound h).heap
  · cases boxed
    · exact (enumMatchOneImpl_sound h).heap
    · exact boxedEnumImpl_sound h
  · cases boxed
    · exact (enumMatch2Impl_sound h).heap
    · exact boxedEnumImpl_sound h
  · exact enumTreeImpl_sound (by simp) h

/-- Any two successful runs agree on the exact branch and payload.
For a box they need agree only on the selector stored in that box.
There is no agreement hypothesis on hint temporaries. -/
theorem enumV2Impl_hints {boxed : Bool} {sizes : List Nat} {words : Array Int} {T : Int}
    {ins : List RefExpr} {c : Compiled}
    (h : enumV2Impl boxed sizes words T ins = some c) (bound : sizes.length < 2 ^ 30)
    {m₁ m₂ : Memory} {s₁ s₂ u₁ u₂ : Registers} {n₁ n₂ : Nat} {vs : List Value}
    (same : boxed = true → ∀ p : Felt, vs = [[p]] → m₁ p.val = m₂ p.val)
    (e₁ : c.Setting (enumMatchV2 boxed sizes m₁) ins m₁ s₁ vs)
    (e₂ : c.Setting (enumMatchV2 boxed sizes m₂) ins m₂ s₂ vs)
    (r₁ : RunIn m₁ (InRange s₁.pc c.size) n₁ s₁ u₁) (x₁ : ¬ InRange s₁.pc c.size u₁.pc)
    (r₂ : RunIn m₂ (InRange s₂.pc c.size) n₂ s₂ u₂) (x₂ : ¬ InRange s₂.pc c.size u₂.pc) :
    ∃ k ws, c.Outcome (enumMatchV2 boxed sizes m₁) m₁ s₁ u₁ n₁ vs k ws ∧
      c.Outcome (enumMatchV2 boxed sizes m₂) m₂ s₂ u₂ n₂ vs k ws := by
  obtain ⟨i, ys, o₁⟩ := enumV2Impl_sound h _ _ _ _ _ e₁ r₁ x₁
  obtain ⟨j, zs, o₂⟩ := enumV2Impl_sound h _ _ _ _ _ e₂ r₂ x₂
  have first : (enumMatchV2 boxed sizes m₁).rel i vs ys := by
    obtain ⟨_, _, _, _, _, _, _, rel⟩ := o₁
    exact rel
  have second : (enumMatchV2 boxed sizes m₁).rel j vs zs := by
    obtain ⟨_, _, _, _, _, _, _, rel⟩ := o₂
    unfold enumMatchV2 at rel ⊢
    split at rel
    · exact False.elim rel
    · obtain ⟨p, eq, hj, sel, ret⟩ := rel
      refine ⟨p, eq, hj, ?_, ret⟩
      rwa [same rfl p eq]
    all_goals assumption
  obtain ⟨rfl, rfl⟩ := enumMatchV2_det boxed sizes bound _ vs i j ys zs e₁.typed first second
  exact ⟨_, _, o₁, o₂⟩

end HairyCairoSpec.Refine
