import HairyCairoSpec.Refine.Env

/-! # Reading an environment after a step

A statement reads its operands with `get`, removes them with `drop` and binds its results with `setAll`. These
laws say what a variable holds afterwards. Every proof that follows a program statement by statement uses them.
-/

namespace HairyCairoSpec.Refine.Env

variable {α β : Type} {e : Env α} {x k : Nat} {xs : List Nat} {as : List α}

/-! ## Operands -/

theorem get_length (h : e.get xs = some as) : as.length = xs.length := mapM_length h

/-- The operand at a position is the value of the variable there. -/
theorem get_index (h : e.get xs = some as) (hk : xs[k]? = some x) : as[k]? = e.find? x := by
  induction xs generalizing as k with
  | nil => cases hk
  | cons y xs ih =>
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, bs, rest, rfl⟩ := h
    cases k with
    | zero => cases hk; exact ha.symm
    | succ k => exact (ih rest hk : bs[k]? = _)

/-- A variable that is an operand has a value. -/
theorem get_at (h : e.get xs = some as) (hk : xs[k]? = some x) : ∃ a, e.find? x = some a ∧ as[k]? = some a := by
  have lt : k < as.length := get_length h ▸ (List.getElem?_eq_some_iff.mp hk).1
  have there := List.getElem?_eq_getElem lt
  exact ⟨as[k], (get_index h hk).symm.trans there, there⟩

/-! ## Variables that keep their value -/

theorem find?_drop_of_not_mem (h : x ∉ xs) : (e.drop xs).find? x = e.find? x := by
  rw [Env.find?_drop, ite_eq_right fun m => h (List.contains_iff_mem.mp m)]

theorem find?_setAll_of_not_mem (h : x ∉ xs) : (e.setAll xs as).find? x = e.find? x := by
  induction xs generalizing e as with
  | nil => rfl
  | cons y xs ih =>
    simp only [List.mem_cons, not_or] at h
    cases as with
    | nil => rfl
    | cons a as => rw [Env.setAll, ih h.2, Env.find?_set, ite_eq_right h.1]

/-! ## Variables that get a value -/

/-- A name that is bound once has the value at its position. The other names may repeat. -/
theorem find?_setAll_unique (hx : xs[k]? = some x) (only : ∀ j : Nat, xs[j]? = some x → j = k) (hk : k < as.length) :
    (e.setAll xs as).find? x = as[k]? := by
  induction xs generalizing e as k with
  | nil => cases hx
  | cons y xs ih =>
    cases as with
    | nil => cases hk
    | cons a as =>
      cases k with
      | zero =>
        cases hx
        have last : x ∉ xs := fun m => by
          obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp m
          cases only (j + 1) at_
        rw [Env.setAll, find?_setAll_of_not_mem last, Env.find?_set, ite_eq_left rfl]
        rfl
      | succ k => exact ih hx (fun j at_ => Nat.succ.inj (only (j + 1) at_)) (Nat.lt_of_succ_lt_succ hk)

theorem find?_setAll_index (nodup : xs.Nodup) (hx : xs[k]? = some x) (hk : k < as.length) :
    (e.setAll xs as).find? x = as[k]? :=
  find?_setAll_unique hx (fun _ at_ =>
    (nodup.getElem?_inj (List.getElem?_eq_some_iff.mp at_).1).mp (at_.trans hx.symm)) hk

/-! ## The same function on every value -/

theorem map_drop (f : α → β) (e : Env α) (xs : List Nat) : (e.drop xs).map f = (e.map f).drop xs := by
  simp only [Env.drop, Env.map, List.filter_map]; rfl

theorem map_setAll (f : α → β) : ∀ {xs : List Nat} {as : List α} {e : Env α},
    (e.setAll xs as).map f = (e.map f).setAll xs (as.map f)
  | [], _, _ => by simp only [Env.setAll]
  | _ :: _, [], _ => by simp only [Env.setAll, List.map_nil]
  | x :: xs, a :: as, e => by
    simp only [Env.setAll, List.map_cons]; exact map_setAll f

theorem get_map (f : α → β) (h : e.get xs = some as) : (e.map f).get xs = some (as.map f) := by
  induction xs generalizing as with
  | nil => cases h; rfl
  | cons x xs ih =>
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ih ⊢
    obtain ⟨a, ha, bs, rest, rfl⟩ := h
    exact ⟨f a, by rw [Env.find?_map, ha]; rfl, _, ih rest, rfl⟩

end HairyCairoSpec.Refine.Env
