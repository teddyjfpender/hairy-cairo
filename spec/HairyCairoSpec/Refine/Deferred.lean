import HairyCairoSpec.Refine.Inversion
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

theorem ret {xs : List Nat} (ok : Strengthens P Q) (h : P i = some (.ret xs)) : Q i = some (.ret xs) := by
  rcases ok i with same | ⟨_, _, _, _, contra, _⟩
  · exact same.symm.trans h
  · cases h.symm.trans contra

theorem call {fn : Nat} {params args xs : List Nat} (ok : Strengthens P Q)
    (h : P i = some (.call fn params args xs)) : Q i = some (.call fn params args xs) := by
  rcases ok i with same | ⟨_, _, _, _, contra, _⟩
  · exact same.symm.trans h
  · cases h.symm.trans contra

/-- An invocation keeps its operands, its branches and its precondition. Its relation holds of every branch
from which the execution goes on. -/
theorem invoke {weak : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)} (ok : Strengthens P Q)
    (h : P i = some (.invoke weak args brs)) : ∃ strong : ExecSem, Q i = some (.invoke strong args brs) ∧
      (∀ H, (weak H).pre = (strong H).pre) ∧ ∀ H b inputs outs t xs (V : Env Value), (weak H).pre inputs →
        (weak H).rel b inputs outs → brs[b]? = some (t, xs) → outs.length = xs.length →
        Continues P H t (V.setAll xs outs) → (strong H).rel b inputs outs := by
  rcases ok i with same | ⟨_, strong, _, _, hw, hs, rest⟩
  · exact ⟨weak, same.symm.trans h, fun _ => rfl, fun _ _ _ _ _ _ _ _ rel _ _ _ => rel⟩
  · cases h.symm.trans hw
    exact ⟨strong, hs, rest⟩

theorem returns {vs : List Value} (ok : Strengthens P Q) (h : Returns P H i V vs) :
    Returns Q H i V vs := by
  induction h with
  | ret stmt args => exact .ret (ok.ret stmt) args
  | invoke stmt args typed rel target len tail ih =>
    obtain ⟨_, there, pre, proof⟩ := ok.invoke stmt
    exact .invoke there args (pre _ ▸ typed) (proof _ _ _ _ _ _ _ typed rel target len (.inl ⟨_, tail⟩)) target len ih
  | call stmt args _ len _ first rest => exact .call (ok.call stmt) args first len rest

theorem illTyped (ok : Strengthens P Q) (h : IllTyped P H i V) : IllTyped Q H i V := by
  induction h with
  | here stmt args bad =>
    obtain ⟨_, there, pre, _⟩ := ok.invoke stmt
    exact .here there args (pre _ ▸ bad)
  | invoke stmt args typed rel target len tail ih =>
    obtain ⟨_, there, pre, proof⟩ := ok.invoke stmt
    exact .invoke there args (pre _ ▸ typed) (proof _ _ _ _ _ _ _ typed rel target len (.inr tail)) target len ih
  | callIn stmt args _ ih => exact .callIn (ok.call stmt) args ih
  | callRet stmt args first len _ rest => exact .callRet (ok.call stmt) args (ok.returns first) len rest

/-- Forgetting a fact that a program adds to its invocations. -/
theorem forget {f : Nat → PStmt → PStmt}
    (other : ∀ i s, (∀ sem args brs, s ≠ .invoke sem args brs) → f i s = s)
    (weaker : ∀ i sem args brs, ∃ sem', f i (.invoke sem args brs) = .invoke sem' args brs ∧
      (∀ H, (sem' H).pre = (sem H).pre) ∧ ∀ H b vs ws, (sem' H).rel b vs ws → (sem H).rel b vs ws) :
    Strengthens (fun i => (P i).map (f i)) P := by
  intro i
  cases h : P i with
  | none => exact .inl (by simp [h])
  | some s =>
    cases s with
    | invoke sem args brs =>
      obtain ⟨sem', eq, pre, rel⟩ := weaker i sem args brs
      exact .inr ⟨sem', sem, args, brs, by simp [h, eq], h, pre, fun _ _ _ _ _ _ _ _ r _ _ _ => rel _ _ _ _ r⟩
    | _ => exact .inl (by simp only [h, Option.map_some]; rw [other]; intro _ _ _ e; cases e)

end Strengthens

/-- A typed consumer at the next statement must actually execute. This
also holds when the program reaches an ill-typed operation later on. -/
theorem Continues.checked {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}
    {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (tail : Continues P H i V) (stmt : P i = some (.invoke sem args brs))
    (typed : ∀ vs, V.get args = some vs → (sem H).pre vs) :
    ∃ b vs ws, V.get args = some vs ∧ (sem H).rel b vs ws := by
  rcases tail with ⟨vs, run⟩ | bad
  · obtain ⟨_, _, _, _, _, get, _, rel, _⟩ := run.ofInvoke stmt
    exact ⟨_, _, _, get, rel⟩
  · obtain ⟨_, get, no | ⟨_, _, _, _, _, rel, _⟩⟩ := bad.ofInvoke stmt
    · exact absurd (typed _ get) no
    · exact ⟨_, _, _, get, rel⟩

/-- The verifier must consume exactly this token as its second argument. -/
theorem verified_product {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}
    {rc token : Nat} {brs : List (Nat × List Nat)} {a b hi lo : Felt}
    (tail : Continues P H i V)
    (stmt : P i = some (.invoke (fun _ => verifyMul) [rc, token] brs))
    (value : V.find? token = some [a, b, hi, lo])
    (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128) : MulOK a b hi lo := by
  have shape : ∀ vs, V.get [rc, token] = some vs → ∃ r, vs = [r, [a, b, hi, lo]] := by
    intro vs get
    obtain ⟨r, _, _, rest, rfl⟩ := mapM_cons_some.mp get
    obtain ⟨_, _, token, ⟨⟩, rfl⟩ := mapM_cons_some.mp rest
    cases value.symm.trans token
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
  obtain ⟨_, _, ⟨⟩, ha, hy⟩ := typed
  exact ⟨rfl, a, y, hi, lo, rfl, rfl,
    verified_product tail consumer (by simp [Env.setAll, Env.find?_set]) ha hy⟩

end HairyCairoSpec.Refine
