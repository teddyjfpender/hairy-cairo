import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Refine.Libfuncs.Segments
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.Limbs

/-! # RangeCheck96 and circuit comparison tokens -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

variable {ins : List RefExpr} {mem : Memory} {s : Registers} {c : Compiled} {T : Int} {n : Nat}

/-- RangeCheck96 uses a separate segment. It is never counted as a
RangeCheck128 record in the VM's range-check hypotheses. -/
def u96VerifyImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref x]] => do
    let (p,k) ← r.asBuffer
    if k < 2^15 then linear [atPtr x p k] [advance p k 1] else none
  | _ => none

theorem u96VerifyImpl_sound (h : u96VerifyImpl ins = some c) :
    c.ImplementsH Circuit.verify ins := by
  unfold u96VerifyImpl at h
  split at h
  case h_2 => cases h
  rename_i r cx
  obtain ⟨⟨p,k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hk
  apply linear_sound h
  intro mem s vs e checks
  obtain ⟨base, _, hp, tail, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, _, hx, done, rfl⟩ := inputCell (c := cx) rfl tail
  cases done
  exact ⟨[[base + Felt.ofInt k + Felt.ofNat' 1]],
    evalRefs_cons.mpr ⟨_, _, eval_advance _ _ hp, rfl, rfl⟩, rfl, _, x, rfl, rfl,
    base, k, hk, rfl, read_atPtr checks.1 hp hx⟩

/-- The final one-limb v1 step is a deferred subtraction. -/
def u96SingleImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref x,.deref y]] => linear [] [[.binOp .sub y (.deref x)]]
  | _ => none

theorem u96SingleImpl_sound (h : u96SingleImpl ins = some c) :
    c.Implements Circuit.single ins := by
  unfold u96SingleImpl at h
  split at h
  case h_2 => cases h
  rename_i cx cy
  apply linear_sound (sem := fun _ => Circuit.single) h
  intro mem s vs e _
  obtain ⟨x,y,_,hx,hy,done,rfl⟩ :=
    inputPair (r := [.deref cx,.deref cy]) (a := cx) (b := cy) rfl e.inputs
  cases done
  exact ⟨[[y-x]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hx, hy, DerefOrImm.eval],
    rfl, x, y, rfl, rfl⟩

/-- Decompose an input with two most-significant dereferences and arbitrary
remaining expressions. This includes the one-limb case. -/
theorem read_limb_pair {xs ys : RefExpr} {a b : CellRef} {v : Value}
    (h : RefExpr.eval mem s ((xs ++ [.deref a]) ++ (ys ++ [.deref b])) = some v) :
    ∃ as bs x y, v = (as ++ [x]) ++ (bs ++ [y]) ∧ xs.eval mem s = some as ∧
      ys.eval mem s = some bs ∧ a.read mem s = some x ∧ b.read mem s = some y := by
  simp only [RefExpr.eval, List.mapM_append, List.mapM_cons, List.mapM_nil, CellExpr.eval,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, ⟨as, ha, _, ⟨x, hx, _, rfl, rfl⟩, rfl⟩, _,
    ⟨bs, hb, _, ⟨y, hy, _, rfl, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨as, bs, x, y, rfl, ha, hb, hx, hy⟩

/-- Two limbs and the lower expressions on each side. -/
structure LimbPair where
  /-- Lower left limbs. -/
  left : RefExpr
  /-- Lower right limbs. -/
  right : RefExpr
  /-- Top left limb. -/
  x : CellRef
  /-- Top right limb. -/
  y : CellRef

/-- Peel a pair by reading the high cells. The shape is checked at use. -/
def LimbPair.ofRef (n : Nat) (r : RefExpr) : Option LimbPair := do
  let .deref x ← r[n-1]? | none
  let .deref y ← r[2*n-1]? | none
  return ⟨r.take (n-1), (r.drop n).take (n-1), x, y⟩

/-- Expected input encoding. -/
def LimbPair.cells (p : LimbPair) : RefExpr :=
  (p.left ++ [.deref p.x]) ++ (p.right ++ [.deref p.y])

/-- Branch on the difference of the highest limbs. -/
def u96PeelImpl (n : Nat) (T : Int) (ins : List RefExpr) : Option Compiled := do
  let r ← ins.head?
  let p ← LimbPair.ofRef n r
  if ins = [p.cells] ∧ p.left.length+1 = n ∧ p.right.length+1 = n then
    Test.build ⟨[diff (tmp 0) p.y (.deref p.x)], tmp 0, [p.left ++ p.right],
      [[.deref (tmp 0)]]⟩ T
  else none

theorem u96PeelImpl_sound (h : u96PeelImpl n T ins = some c) :
    c.Implements (Circuit.peel n) ins := by
  unfold u96PeelImpl at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, -, p, -, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i shape
  obtain ⟨rfl, hl, hr⟩ := shape
  apply Test.sound (sem := fun _ => Circuit.peel n) h
  intro mem s vs e checks flag hf
  obtain ⟨v, _, hv, done, rfl⟩ := evalRefs_cons.mp e.inputs
  cases done
  obtain ⟨as, bs, x, y, rfl, ha, hb, hx, hy⟩ := read_limb_pair (xs := p.left)
    (ys := p.right) (a := p.x) (b := p.y) hv
  have len₁ := (congrArg Nat.succ (mapM_length ha)).trans hl
  have len₂ := (congrArg Nat.succ (mapM_length hb)).trans hr
  have hd := read_diff checks.1 hy hx
  have eq := Option.some.inj (hf.symm.trans hd)
  subst flag
  constructor
  · intro z
    have he : x = y := by
      grind
    refine ⟨[as ++ bs], evalRefs_cons.mpr ⟨_, _, ?_, rfl, rfl⟩, as, bs, x, y,
      rfl, len₁, len₂, Or.inl ⟨rfl, he, rfl⟩⟩
    unfold RefExpr.eval at ha hb ⊢
    simp [List.mapM_append, ha, hb]
  · intro ne
    exact ⟨[[y-x]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hd], as, bs, x, y,
      rfl, len₁, len₂, Or.inr ⟨rfl, fun he => ne (by rw [he, Fin.sub_self]), rfl⟩⟩

end HairyCairoSpec.Refine
