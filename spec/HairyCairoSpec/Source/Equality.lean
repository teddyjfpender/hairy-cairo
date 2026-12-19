import HairyCairoSpec.Source.Contract

/-!
# A closed equality fragment for testing constant evaluation

This model begins at resolved calls. The source-side method selection is a
trusted input to this fragment. The strict policy admits only built-in dictionaries
closed transitively under the supported wrappers. Unsupported methods still have
runtime meanings. A compiler cannot justify folding one by guessing the right bit.
-/

namespace HairyCairoSpec.Source.Equality

/-- Mathematical types in the fragment. No machine arithmetic or layout is implicit. -/
inductive Shape where
  /-- A natural number. -/
  | nat
  /-- A Boolean. -/
  | boolean
  /-- A pair with ordered components. -/
  | pair (left right : Shape)
  /-- Optional payload. -/
  | optional (inner : Shape)

/-- Types of well-formed source values. -/
def Shape.Value : Shape → Type
  | .nat => Nat
  | .boolean => Bool
  | .pair l r => l.Value × r.Value
  | .optional t => Option t.Value

/-- The selected implementation tree, including dictionaries under forwarding calls.
A user-defined method supplies mathematical runtime behavior, never proof of eligibility. -/
inductive Method : Shape → Type where
  /-- Built-in numeric equality. -/
  | nat : Method .nat
  /-- Built-in Boolean equality. -/
  | boolean : Method .boolean
  /-- Both component implementations are needed for pair equality. -/
  | pair {l r : Shape} (left : Method l) (right : Method r) : Method (.pair l r)
  /-- The payload implementation belongs to the static call even on an empty value. -/
  | optional {t : Shape} (inner : Method t) : Method (.optional t)
  /-- Forwarding a snapshot keeps the original implementation. -/
  | snapshot {t : Shape} (inner : Method t) : Method t
  /-- An arbitrary total runtime method outside the strict constant language. -/
  | user {t : Shape} (body : t.Value → t.Value → Bool) : Method t

/-- The static rule deliberately inspects every dependency, independent of control flow. -/
def Method.Eligible {t : Shape} : Method t → Prop
  | .nat | .boolean => True
  | .pair l r => l.Eligible ∧ r.Eligible
  | .optional m | .snapshot m => m.Eligible
  | .user _ => False

/-- Dynamic dispatch follows the selected method, including a user method when present. -/
def Method.runtime {t : Shape} : Method t → t.Value → t.Value → Bool
  | .nat, x, y => Nat.beq x y
  | .boolean, x, y => @BEq.beq Bool _ x y
  | .pair l r, x, y => l.runtime x.1 y.1 && r.runtime x.2 y.2
  | .optional m, some x, some y => m.runtime x y
  | .optional _, none, none => true
  | .optional _, _, _ => false
  | .snapshot m, x, y => m.runtime x y
  | .user body, x, y => body x y

/-- Independent mathematical characterization of the built-in fragment. This theorem
does not presume that an arbitrary user method is structural equality. -/
theorem Method.eligible_eq {t : Shape} (m : Method t) (ok : m.Eligible)
    (x y : t.Value) : m.runtime x y = true ↔ x = y := by
  induction m with
  | nat => exact Nat.beq_eq.to_iff
  | boolean =>
    change (@BEq.beq Bool _ x y = true ↔ @Eq Bool x y)
    exact beq_iff_eq
  | snapshot m ih => exact ih ok x y
  | user => exact False.elim ok
  | pair l r hl hr =>
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    change (l.runtime x₁ y₁ && r.runtime x₂ y₂) = true ↔ (x₁, x₂) = (y₁, y₂)
    rw [Bool.and_eq_true, hl ok.1, hr ok.2, Prod.mk.injEq]
  | optional m ih =>
    cases x <;> cases y
    · exact iff_of_true rfl rfl
    · exact iff_of_false Bool.false_ne_true (by nofun)
    · exact iff_of_false Bool.false_ne_true (by nofun)
    · exact (ih ok _ _).trans (iff_of_eq (Option.some.injEq ..).symm)

/-- A resolved comparison of two closed values supplied by the source semantics. -/
structure Call where
  /-- The common source type. -/
  shape : Shape
  /-- The source-selected method. -/
  method : Method shape
  /-- First operand. -/
  left : shape.Value
  /-- Second operand. -/
  right : shape.Value

/-- The unique runtime value. -/
def Call.result (e : Call) : Bool := e.method.runtime e.left e.right

/-- Meaning of a comparison in a mandatory constant position. The observation is
the Boolean alone because this fragment is closed, total, pure and unmetered. -/
def constant : Semantics Call Unit Bool where
  admissible e := e.method.Eligible
  possible e _ b := b = e.result
  honest e _ out := out = some e.result
  honest_possible h := Option.some.inj h

/-- The strict rule separates static permission from the dynamic equality result. -/
theorem preserves_iff (e : Call) (value : Bool) :
    Preserves constant (literal Unit Bool) e value ↔ e.method.Eligible ∧ e.result = value := by
  rw [fold_iff]
  constructor
  · rintro ⟨defined, h⟩
    exact ⟨defined.legal, h () e.result rfl⟩
  · rintro ⟨eligible, rfl⟩
    exact ⟨⟨⟨()⟩, eligible, fun _ => ⟨e.result, rfl⟩, fun _ => nofun⟩, fun _ _ run => run⟩

end HairyCairoSpec.Source.Equality
