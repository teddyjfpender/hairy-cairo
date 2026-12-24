import HairyCairoSpec.Cairo.Core

/-!
# Comparing core programs

A Boolean comparison of core programs that the kernel can compute, with the proof that `true`
means equality. The examples use it to compare a program that the reader produced with one that
was written by hand.
-/

namespace HairyCairoSpec.Cairo

deriving instance DecidableEq for Prim

mutual
/-- The expressions are equal. -/
def Expr.same : Expr → Expr → Bool
  | .lit a, .lit b => decide (a = b)
  | .place a, .place b => decide (a = b)
  | .tuple a, .tuple b => Expr.sameAll a b
  | .struct a, .struct b => Expr.sameFields a b
  | .prim p a, .prim q b => decide (p = q) && Expr.sameAll a b
  | .call f a r, .call g b s => decide (f = g ∧ r = s) && Expr.sameAll a b
  | .mat s a as, .mat t b bs => decide (s = t) && a.same b && Expr.sameAll as bs
  | .letE s a c, .letE t b d | .seq s a c, .seq t b d => decide (s = t) && a.same b && c.same d
  | .assign p a, .assign q b => decide (p = q) && a.same b
  | .loop s a, .loop t b => decide (s = t) && a.same b
  | .brk a, .brk b | .ret a, .ret b => a.same b
  | .cont, .cont => true
  | _, _ => false
/-- The lists are equal. -/
def Expr.sameAll : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Expr.sameAll as bs
  | _, _ => false
/-- The field lists are equal. -/
def Expr.sameFields : List (Nat × Expr) → List (Nat × Expr) → Bool
  | [], [] => true
  | (k, a) :: as, (l, b) :: bs => decide (k = l) && a.same b && Expr.sameFields as bs
  | _, _ => false
end

mutual
theorem Expr.eq_of_same : ∀ {a b : Expr}, a.same b = true → a = b := by
  intro a b h
  cases a <;> cases b <;>
    simp only [Expr.same, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  case lit | place => rw [h]
  case tuple => rw [Expr.eq_of_sameAll h]
  case struct => rw [Expr.eq_of_sameFields h]
  case prim => rw [h.1, Expr.eq_of_sameAll h.2]
  case call => rw [h.1.1, h.1.2, Expr.eq_of_sameAll h.2]
  case mat => rw [h.1.1, Expr.eq_of_same h.1.2, Expr.eq_of_sameAll h.2]
  case letE | seq => rw [h.1.1, Expr.eq_of_same h.1.2, Expr.eq_of_same h.2]
  case assign | loop => rw [h.1, Expr.eq_of_same h.2]
  case brk | ret => rw [Expr.eq_of_same h]
  case cont => rfl
theorem Expr.eq_of_sameAll : ∀ {a b : List Expr}, Expr.sameAll a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Expr.sameAll, Bool.and_eq_true] at h
    rw [Expr.eq_of_same h.1, Expr.eq_of_sameAll h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Expr.sameAll] at h
theorem Expr.eq_of_sameFields : ∀ {a b : List (Nat × Expr)}, Expr.sameFields a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [Expr.sameFields, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, Expr.eq_of_same h.1.2, Expr.eq_of_sameFields h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Expr.sameFields] at h
end

/-- The declarations are equal. -/
def Decl.same (a b : Decl) : Bool :=
  decide (a.args = b.args ∧ a.refs = b.refs ∧ a.out = b.out ∧ a.entry = b.entry ∧
    a.site = b.site) && a.body.same b.body

/-- The programs are equal. -/
def Program.same : Program → Program → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Program.same as bs
  | _, _ => false

theorem Decl.eq_of_same {a b : Decl} (h : a.same b = true) : a = b := by
  obtain ⟨_, _, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _, _⟩ := b
  simp only [Decl.same, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, e⟩ := h
  rw [h₁, h₂, h₃, h₄, h₅, Expr.eq_of_same e]

/-- The comparison is sound. -/
theorem Program.eq_of_same : ∀ {a b : Program}, Program.same a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Program.same, Bool.and_eq_true] at h
    rw [Decl.eq_of_same h.1, Program.eq_of_same h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Program.same] at h

end HairyCairoSpec.Cairo
