import HairyCairoChecker.Source.Validator
import HairyCairoSpec.Source.Equality

/-!
# Validating folded comparisons

A compiler may replace `==` on constants by its value. `check` first builds the comparison function from the whole
tree of methods, and only then applies it to the operands. So a method without a permitted implementation is
refused even in a component that the comparison would not reach. No user code is run, and no claim of the producer
about purity is read.
-/

namespace HairyCairoChecker.Source.Equality

open HairyCairoSpec.Source HairyCairoSpec.Source.Equality

/-- A closed comparison with static authorization for every method involved. -/
def prepare {t : Shape} : Method t → Option (t.Value → t.Value → Bool)
  | .nat => some Nat.beq
  | .boolean => some (@BEq.beq Bool _)
  | .pair l r => do
    let left ← prepare l
    let right ← prepare r
    return fun x y => left x.1 y.1 && right x.2 y.2
  | .optional m => do
    let compare ← prepare m
    return fun x y => match x, y with
      | none, none => true
      | some a, some b => compare a b
      | _, _ => false
  | .snapshot m => prepare m
  | .user _ => none

/-- Construction either recovers the actual runtime function or proves that this
implementation tree has no permission for constant use. -/
theorem prepare_spec {t : Shape} (m : Method t) :
    (m.Eligible ∧ prepare m = some m.runtime) ∨ (¬ m.Eligible ∧ prepare m = none) := by
  induction m with
  | nat | boolean => exact .inl ⟨trivial, rfl⟩
  | user => exact .inr ⟨id, rfl⟩
  | snapshot m ih =>
    rcases ih with ⟨legal, h⟩ | ⟨illegal, h⟩
    · exact .inl ⟨legal, h⟩
    · exact .inr ⟨illegal, h⟩
  | pair l r hl hr =>
    rcases hl with ⟨left, h⟩ | ⟨bad, h⟩
    · rcases hr with ⟨right, k⟩ | ⟨bad, k⟩
      · exact .inl ⟨⟨left, right⟩, by rw [prepare, h, k]; rfl⟩
      · exact .inr ⟨fun ok => bad ok.2, by rw [prepare, h, k]; rfl⟩
    · exact .inr ⟨fun ok => bad ok.1, by rw [prepare, h]; rfl⟩
  | optional m ih =>
    rcases ih with ⟨legal, h⟩ | ⟨illegal, h⟩
    · left
      refine ⟨legal, ?_⟩
      rw [prepare, h]
      apply congrArg some
      funext x y
      cases x <;> cases y <;> rfl
    · exact .inr ⟨illegal, by rw [prepare, h]; rfl⟩

/-- The only proposed data is a replacement value. The caller supplies the original
resolved expression independently. -/
def check (e : Call) (value : Bool) : Bool :=
  match prepare e.method with
  | none => false
  | some compare => decide (compare e.left e.right = value)

/-- Exact acceptance for this fragment, including all operand values and nesting depths. -/
theorem check_iff (e : Call) (value : Bool) :
    check e value = true ↔ Preserves constant (literal Unit Bool) e value := by
  rw [preserves_iff]
  rcases prepare_spec e.method with ⟨ok, h⟩ | ⟨bad, h⟩
  · simp [check, h, ok, Call.result]
  · simp [check, h, bad]

/-- An accepted built-in equality constant has a mathematical characterization
independent of how either compiler or the runtime implements the comparison. -/
theorem checked_eq {e : Call} {value : Bool} (accepted : check e value = true) :
    value = true ↔ e.left = e.right := by
  obtain ⟨ok, h⟩ := (preserves_iff e value).mp ((check_iff e value).mp accepted)
  rw [← h]
  exact e.method.eligible_eq ok e.left e.right

/-- Package the comparison check as a composable validation pass. -/
def validator : Validator constant (literal Unit Bool) Unit where
  check e value _ := check e value
  sound h := (check_iff _ _).mp h

/-- Every statically eligible comparison has an accepted fold. -/
theorem covers : validator.Covers (fun e => e.method.Eligible) := by
  intro e ok
  exact ⟨e.result, (), (check_iff _ _).mpr ((preserves_iff _ _).mpr ⟨ok, rfl⟩)⟩

end HairyCairoChecker.Source.Equality
