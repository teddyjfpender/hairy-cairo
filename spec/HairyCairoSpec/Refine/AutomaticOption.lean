import HairyCairoSpec.Refine.AutomaticRules

/-! # Typed two-variant enums with an empty second variant

Zero padding must inhabit the payload domain. Linear values cannot be
discarded by selecting the empty branch, even if their cells admit zero.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- Explicit data-only fragment. Additional builtin cells require review. -/
def optionCell : Cell → Bool
  | .field | .bit | .word _ | .signed _ | .address _ => true
  | _ => false

/-- Keep the identities of all three declared types, including the unit. -/
structure Optional where
  /-- Declared enum id. -/
  id : Nat
  /-- Declared empty struct id. -/
  unit : Nat
  /-- Original payload type at the constructor and branch boundary. -/
  payload : Ty
  /-- No cross-cell constraints can be lost at the variant boundary. -/
  flat : payload.flat
  /-- No linear cells, including in nested aggregates. -/
  dataOnly : payload.cells.all optionCell
  /-- The empty constructor extends the same cell domain with zeros. -/
  zeros : Good payload.cells (List.replicate payload.cells.length 0)

/-- Admit a layout only after checking the full flattened payload. -/
def optional? (id unit : Nat) (t : Ty) : Option Optional :=
  if h : t.flat ∧ t.cells.all optionCell ∧ Good t.cells (List.replicate t.cells.length 0) then
    some ⟨id, unit, t, h.1, h.2.1, h.2.2⟩
  else none

namespace Optional

/-- Representation shared by both constructors. -/
def ty (o : Optional) : Ty := .mk (some o.id) (.bit :: o.payload.cells)

private def present (o : Optional) : Rule (fun _ => enumInit 0 0) :=
  single _ [o.payload] [o.ty] (fun vs => [0 :: vs.headD []]) (enumInit_det _ _)
    fun _ h => by
      obtain ⟨v, rfl, hv⟩ := one h
      exact ⟨.cons (.cons (.inl rfl) hv) .nil, ⟨v, rfl⟩, rfl, v, rfl, rfl⟩

private def absent (o : Optional) : Rule (fun _ => enumInit 1 o.payload.cells.length) :=
  single _ [.mk (some o.unit) []] [o.ty] (fun _ => [1 :: List.replicate o.payload.cells.length 0])
    (enumInit_det _ _) fun _ h => by
      obtain ⟨_, rfl, hv⟩ := one h
      cases hv
      refine ⟨.cons (.cons (.inr rfl) o.zeros) .nil, ⟨[], rfl⟩, rfl, [], rfl, ?_⟩
      rw [List.append_nil]
      rfl

/-- Check the original selector and exact padding before constructing a rule. -/
def initRule (o : Optional) : (k : Int) → (pad : Nat) → Option (Rule (fun _ => enumInit k pad))
  | 0, 0 => some o.present
  | 1, pad => if h : pad = o.payload.cells.length then some (h.symm ▸ o.absent) else none
  | _, _ => none

private def choose (o : Optional) :
    Rule (fun _ => enumMatch2 o.payload.cells.length o.payload.cells.length 0) where
  inputs := [o.ty]
  outputs := [[o.payload], [.mk (some o.unit) []]]
  eval vs := if (vs.headD []).headD 0 = 0 then (0, [(vs.headD []).tail]) else (1, [[]])
  valid := by
    intro _ h
    obtain ⟨_, rfl, hv⟩ := one h
    cases hv with
    | @cons _ _ x xs hx ht =>
      rcases (show x = 0 ∨ x = 1 from hx) with rfl | rfl
      · refine ⟨[o.payload], rfl, .cons (Ty.ofFlat o.flat ht) .nil, fun _ =>
          ⟨⟨0, xs, rfl, ht.length, .inl rfl⟩, enumMatch2_det _ _ _, 0, xs, rfl,
            .inl ⟨rfl, rfl, ?_⟩⟩⟩
        rw [Nat.sub_self, List.drop_zero]
        rfl
      · refine ⟨[.mk (some o.unit) []], rfl, .cons .nil .nil, fun _ =>
          ⟨⟨1, xs, rfl, ht.length, .inr rfl⟩, enumMatch2_det _ _ _, 1, xs, rfl,
            .inr ⟨rfl, rfl, ?_⟩⟩⟩
        rw [Nat.sub_zero, ← ht.length, List.drop_length]
        rfl

/-- Unboxed v2 with two variants has exactly the legacy two-way semantics. -/
def matchRule (o : Optional) (width left right : Nat) :
    Option (Rule (fun _ => enumMatch2 width left right)) :=
  if h : width = o.payload.cells.length ∧ left = width ∧ right = 0 then
    some (by rw [h.2.1, h.1, h.2.2]; exact o.choose)
  else none

end Optional

/-- A result known to take the data arm. The other arm occupies two cells.
This postcondition is never used to determine the function input domain. -/
def successTy (id : Nat) (t : Ty) : Ty :=
  .mk (some id) (.zero :: (List.replicate (2 - t.cells.length) .zero ++ t.cells))

private theorem padded {n : Nat} {cs : List Cell} {v : Value} :
    Good (List.replicate n .zero ++ cs) v ↔
      ∃ xs, v = List.replicate n 0 ++ xs ∧ Good cs xs := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    constructor
    · rintro (_ | ⟨hz, ht⟩)
      obtain ⟨xs, eq, h⟩ := ih.mp ht
      exact ⟨xs, by rw [List.cons.injEq]; exact ⟨hz, eq⟩, h⟩
    · rintro ⟨xs, rfl, h⟩
      exact .cons rfl (ih.mpr ⟨xs, rfl, h⟩)

theorem success_iff {id : Nat} {t : Ty} {v : Value} :
    Good (successTy id t).cells v ↔
      ∃ xs, v = 0 :: (List.replicate (2 - t.cells.length) 0 ++ xs) ∧ Good t.cells xs := by
  simpa only [successTy, Ty.cells, List.replicate_succ, List.cons_append] using
    (padded (n := 2 - t.cells.length + 1) (cs := t.cells) (v := v))

/-- Only the actual selector-zero constructor can establish this result. -/
def initSuccess (id : Nat) (t : Ty) : Rule (fun _ => enumInit 0 (2 - t.cells.length)) :=
  single _ [t] [successTy id t]
    (fun vs => [0 :: (List.replicate (2 - t.cells.length) 0 ++ vs.headD [])])
    (enumInit_det _ _) fun _ h => by
      obtain ⟨v, rfl, hv⟩ := one h
      exact ⟨.cons ((success_iff (id := id)).mpr ⟨v, rfl, hv⟩) .nil, ⟨v, rfl⟩, rfl, v, rfl, rfl⟩

end HairyCairoSpec.Refine.TypedFlow
