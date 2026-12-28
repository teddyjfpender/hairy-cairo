import HairyCairoSpec.Refine.EnvReads

/-! # Reading an environment after a step

A statement reads its operands with `get`, removes them with `drop` and binds its results with `setAll`. These
laws say what a variable holds afterwards. Every proof that follows a program statement by statement uses them.
-/

namespace HairyCairoSpec.Refine.Env

variable {α β : Type} {e : Env α} {x k : Nat} {xs : List Nat} {as : List α}

/-! ## Operands -/

theorem get_length (h : e.get xs = some as) : as.length = xs.length := mapM_length h

/-- A variable that is an operand has a value. -/
theorem get_at (h : e.get xs = some as) (hk : xs[k]? = some x) : ∃ a, e.find? x = some a ∧ as[k]? = some a := by
  have lt : k < as.length := get_length h ▸ (List.getElem?_eq_some_iff.mp hk).1
  have there := List.getElem?_eq_getElem lt
  exact ⟨as[k], (get_index h hk).symm.trans there, there⟩

/-! ## Variables that keep their value -/

theorem find?_drop_of_not_mem (h : x ∉ xs) : (e.drop xs).find? x = e.find? x := by
  rw [Env.find?_drop, ite_eq_right fun m => h (List.contains_iff_mem.mp m)]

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
