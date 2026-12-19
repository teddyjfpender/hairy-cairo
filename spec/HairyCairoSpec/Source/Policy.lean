import HairyCairoSpec.Source.Reader

/-!
Compatibility is a second judgement. No choice of policy can change the
mathematical answer. This module is scoped to closed Boolean observations.
-/

namespace HairyCairoSpec.Source.Closed

/-- A semantic description of the historical divergence. It applies only to
forwarded constant comparisons. It never participates in evaluating the source. -/
def Comparison.legacy (x : Comparison) : Bool :=
  match x.initializer, x.dispatch with
  | true, .forwarded =>
    invert x.callNe ((List.finRange x.arity).all fun i => x.left i == x.right i)
  | _, _ => x.result

/-- Version-specific control for replaying the historical compiler. -/
def Program.historical (p : Program) (v : Profile) : List Bool :=
  match v with
  | .cairo219 => p.outputs.map Comparison.legacy
  | .cairo222 => p.result

/-- The caller chooses a policy independently of either compiler. The corrected
constructor is explicit consent to just the stated legacy rule, for this check. -/
inductive Policy where
  /-- Both executions must independently implement the mathematical result. -/
  | strict
  /-- The reference may instead use legacy structural snapshot constant equality. -/
  | correctedSnapshot219
  /-- An unmetered observation cannot establish a changed resource policy. -/
  | repriced

/-- Compare complete result vectors. The output of an upstream invocation is
evidence about compatibility only. Static legality is mandatory in every mode. -/
def Policy.accept (mode : Policy) (v : Profile) (p : Program) (candidate reference : List Bool) : Bool :=
  (p.legal v && decide (candidate = p.result)) &&
  match mode with
  | .strict => decide (reference = p.result)
  | .correctedSnapshot219 => decide (v = .cairo219) &&
      (decide (reference = p.result) || decide (reference = p.historical v))
  | .repriced => false

variable {m : Policy} {v : Profile} {p : Program} {a b : List Bool}

theorem Policy.sound (h : m.accept v p a b = true) : p.legal v = true ∧ a = p.result := by
  have left := (Bool.and_eq_true_iff.mp h).1
  exact ⟨(Bool.and_eq_true_iff.mp left).1, of_decide_eq_true (Bool.and_eq_true_iff.mp left).2⟩

/-- Even an exact match to a known historical result cannot qualify a wrong candidate. -/
theorem Policy.reject_shared (wrong : a ≠ p.result) (m : Policy) (v : Profile) :
    m.accept v p a a = false := by
  cases h : m.accept v p a a with
  | false => rfl
  | true => exact (wrong (sound h).2).elim

theorem Policy.strict_iff :
    Policy.strict.accept v p a b = true ↔ p.legal v = true ∧ a = p.result ∧ b = p.result := by
  simp [accept, and_assoc]

theorem Policy.correction_bound (h : Policy.correctedSnapshot219.accept v p a b = true)
    (different : a ≠ b) : v = .cairo219 ∧ a = p.result ∧ b = p.historical .cairo219 := by
  simp [accept] at h
  obtain ⟨⟨_, ha⟩, rfl, same | old⟩ := h
  · exact (different (ha.trans same.symm)).elim
  · exact ⟨rfl, ha, old⟩

/-- A simple, explicit per-instruction tariff for the reference stack machine.
Physical work and the published charge are separate observations. -/
structure Tariff where
  /-- Cost of one push. -/
  push : Nat
  /-- Cost of numeric equality. -/
  equal : Nat
  /-- Cost of logical complement. -/
  flip : Nat

/-- Fully determined block charge. -/
def Tariff.price (t : Tariff) (ops : List Op) : Nat :=
  (ops.map fun op => match op with
    | .push _ => t.push
    | .equal => t.equal
    | .flip => t.flip).sum

/-- At a block boundary an unaffordable charge fails atomically. The nested
option distinguishes a funded but stuck stack from exhaustion. -/
def execute (gas charge : Nat) (ops : List Op) (stack : List Cell) :
    Option (Nat × Option (List Cell)) :=
  if charge ≤ gas then some (gas - charge, run ops stack) else none

/-- Keeping the original charge makes the rewrite transparent at every budget,
including the exact exhaustion boundary, for every continuation. -/
theorem Expr.fold_preserve_charge (e : Expr .boolean) (t : Tariff) (gas : Nat)
    (tail : List Op) (stack : List Cell) :
    execute gas (t.price e.lower) (e.fold.lower ++ tail) stack =
      execute gas (t.price e.lower) (e.lower ++ tail) stack := by
  simp only [execute, fold_context]

/-- Repricing a cheaper fold admits a budget at which the original exhausted.
It cannot be advertised as strict compatibility. -/
theorem Expr.reprice_differs (e : Expr .boolean) (t : Tariff)
    (less : t.price e.fold.lower < t.price e.lower) (stack : List Cell) :
    ∃ gas, execute gas (t.price e.fold.lower) e.fold.lower stack ≠
      execute gas (t.price e.lower) e.lower stack := by
  exact ⟨t.price e.fold.lower, by simp [execute, Nat.not_le.mpr less]⟩

end HairyCairoSpec.Source.Closed
