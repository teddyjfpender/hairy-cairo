import HairyCairoSpec.Refine.Soundness
import HairyCairoSpec.Sierra.Libfuncs.Guarantee

/-! # Deferred checks in a Sierra execution

A witness-producing statement need not constrain every returned cell in
its own code. A consumer can establish a stronger relation before the next
use. Lifting that argument through Returns and IllTyped gives the stronger
program semantics even across calls and recursive executions. The latter
case is essential: ill-typing at a consumer must not excuse a bad witness.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Sierra

/-- Either kind of continuation admitted by the soundness theorem. -/
def Continues (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Value) : Prop :=
  (∃ vs, Returns P H i V vs) ∨ IllTyped P H i V

/-- A local strengthening is justified by the actual remaining execution.
Every typing precondition and all branch targets must stay the same. -/
def StrengthensAt (P Q : Nat → Option PStmt) (i : Nat) : Prop :=
  P i = Q i ∨ ∃ (weak strong : ExecSem) (args : List Nat) (brs : List (Nat × List Nat)),
    P i = some (.invoke weak args brs) ∧ Q i = some (.invoke strong args brs) ∧
    (∀ H, (weak H).pre = (strong H).pre) ∧
    ∀ H b inputs outs t xs (V : Env Value), (weak H).pre inputs →
      (weak H).rel b inputs outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Continues P H t (V.setAll xs outs) → (strong H).rel b inputs outs

/-- A program whose witness obligations have all been discharged. -/
def Strengthens (P Q : Nat → Option PStmt) : Prop := ∀ i, StrengthensAt P Q i

namespace Strengthens

variable {P Q : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}

theorem returns {vs : List Value} (ok : Strengthens P Q) (h : Returns P H i V vs) :
    Returns Q H i V vs := by
  induction h with
  | ret stmt args =>
    rcases ok _ with same | ⟨_, _, _, _, contra, _⟩
    · exact .ret (same.symm.trans stmt) args
    · rw [stmt] at contra
      cases contra
  | invoke stmt args typed rel target len tail ih =>
    rcases ok _ with same | ⟨weak, strong, _, _, hw, hs, pre, proof⟩
    · exact .invoke (same.symm.trans stmt) args typed rel target len ih
    · rw [stmt] at hw
      cases hw
      exact .invoke hs args (by rw [← pre]; exact typed)
        (proof _ _ _ _ _ _ _ typed rel target len (.inl ⟨_, tail⟩)) target len ih
  | call stmt args _ len _ first rest =>
    rcases ok _ with same | ⟨_, _, _, _, contra, _⟩
    · exact .call (same.symm.trans stmt) args first len rest
    · rw [stmt] at contra
      cases contra

theorem illTyped (ok : Strengthens P Q) (h : IllTyped P H i V) : IllTyped Q H i V := by
  induction h with
  | here stmt args bad =>
    rcases ok _ with same | ⟨_, _, _, _, hw, hs, pre, _⟩
    · exact .here (same.symm.trans stmt) args bad
    · rw [stmt] at hw
      cases hw
      exact .here hs args (by rw [← pre]; exact bad)
  | invoke stmt args typed rel target len tail ih =>
    rcases ok _ with same | ⟨weak, strong, _, _, hw, hs, pre, proof⟩
    · exact .invoke (same.symm.trans stmt) args typed rel target len ih
    · rw [stmt] at hw
      cases hw
      exact .invoke hs args (by rw [← pre]; exact typed)
        (proof _ _ _ _ _ _ _ typed rel target len (.inr tail)) target len ih
  | callIn stmt args _ ih =>
    rcases ok _ with same | ⟨_, _, _, _, contra, _⟩
    · exact .callIn (same.symm.trans stmt) args ih
    · rw [stmt] at contra
      cases contra
  | callRet stmt args first len _ rest =>
    rcases ok _ with same | ⟨_, _, _, _, contra, _⟩
    · exact .callRet (same.symm.trans stmt) args (ok.returns first) len rest
    · rw [stmt] at contra
      cases contra

end Strengthens

/-- A typed consumer at the next statement must actually execute. This
also holds when the program reaches an ill-typed operation later on. -/
theorem Continues.checked {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}
    {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (tail : Continues P H i V) (stmt : P i = some (.invoke sem args brs))
    (typed : ∀ vs, V.get args = some vs → (sem H).pre vs) :
    ∃ b vs ws, V.get args = some vs ∧ (sem H).rel b vs ws := by
  rcases tail with ⟨vs, run⟩ | bad
  · cases run with
    | ret x _ | call x _ _ _ _ => rw [stmt] at x; cases x
    | invoke x vals _ rel _ _ _ =>
      rw [stmt] at x
      cases x
      exact ⟨_, _, _, vals, rel⟩
  · cases bad with
    | here x vals ne =>
      rw [stmt] at x
      cases x
      exact False.elim (ne (typed _ vals))
    | invoke x vals _ rel _ _ _ =>
      rw [stmt] at x
      cases x
      exact ⟨_, _, _, vals, rel⟩
    | callIn x _ _ | callRet x _ _ _ _ => rw [stmt] at x; cases x

/-- The verifier must consume exactly this token as its second argument. -/
theorem verified_product {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}
    {rc token : Nat} {brs : List (Nat × List Nat)} {a b hi lo : Felt}
    (tail : Continues P H i V)
    (stmt : P i = some (.invoke (fun _ => verifyMul) [rc, token] brs))
    (value : V.find? token = some [a, b, hi, lo])
    (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128) : MulOK a b hi lo := by
  have shape : ∀ vs, V.get [rc, token] = some vs → ∃ r, vs = [r, [a, b, hi, lo]] := by
    intro vs get
    simp only [Env.get, List.mapM_cons, List.mapM_nil, value, Option.bind_some,
      Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at get
    obtain ⟨r, _, _, ⟨_, rfl, rfl⟩, rfl⟩ := get
    exact ⟨r, rfl⟩
  obtain ⟨_, _, _, get, _, _, _, _, _, _, he, _, result⟩ := tail.checked stmt (by
    intro vs get
    obtain ⟨r, rfl⟩ := shape vs get
    exact ⟨r, a, b, hi, lo, rfl, ha, hb⟩)
  obtain ⟨r, rfl⟩ := shape _ get
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  exact result

/-- The adjacent pair is equivalent on every admitted execution to
producing an exact product, then verifying its guarantee. -/
theorem strengthen_mul {P Q : Nat → Option PStmt} {i rc h l token : Nat}
    {args : List Nat} {brs : List (Nat × List Nat)}
    (producer : P i = some (.invoke (fun _ => mulWitness) args [(i+1, [h, l, token])]))
    (consumer : P (i+1) = some (.invoke (fun _ => verifyMul) [rc, token] brs))
    (strict : Q i = some (.invoke (fun _ => guaranteedMul) args [(i+1, [h, l, token])])) :
    StrengthensAt P Q i := by
  refine Or.inr ⟨_, _, _, _, producer, strict, fun _ => rfl, ?_⟩
  rintro H b inputs outs t xs V typed ⟨rfl, a, y, hi, lo, rfl, rfl⟩ target _ tail
  cases target
  obtain ⟨_, _, he, ha, hy⟩ := typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨rfl, a, y, hi, lo, rfl, rfl,
    verified_product tail consumer (by simp [Env.setAll, Env.find?_set]) ha hy⟩

end HairyCairoSpec.Refine
