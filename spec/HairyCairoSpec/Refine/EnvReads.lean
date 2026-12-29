import HairyCairoSpec.Refine.Env

/-! # Reading an environment after a step

A statement reads its operands with `get`, removes them with `drop` and binds its results with `set` or `setAll`.
These laws say what `find?` and `get` give afterwards: the other names keep their data, and the names that were
assigned have the new data. Every proof that follows a program statement by statement uses them.
-/

namespace HairyCairoSpec.Refine.Env

variable {α β : Type} {e e' : Env α} {x : Nat} {xs ys : List Nat} {a : α} {as bs : List α}

/-! ## Several names -/

theorem get_index {k : Nat} (h : e.get xs = some as) (hk : xs[k]? = some x) : as[k]? = e.find? x := by
  rw [← (mapM_iff.mp h).2 k, hk]
  rfl

theorem get_length (h : e.get xs = some as) : as.length = xs.length := mapM_length h

/-- A variable that is an operand has a value. -/
theorem get_at {k : Nat} (h : e.get xs = some as) (hk : xs[k]? = some x) : ∃ a, e.find? x = some a ∧ as[k]? = some a := by
  have lt : k < as.length := get_length h ▸ (List.getElem?_eq_some_iff.mp hk).1
  have there := List.getElem?_eq_getElem lt
  exact ⟨as[k], (get_index h hk).symm.trans there, there⟩

theorem get_cons (h : e.find? x = some a) (g : e.get xs = some as) : e.get (x :: xs) = some (a :: as) :=
  mapM_cons_some.mpr ⟨a, as, h, g, rfl⟩

theorem get_append (h : e.get xs = some as) (g : e.get ys = some bs) : e.get (xs ++ ys) = some (as ++ bs) :=
  mapM_append' h g

theorem get_reverse (h : e.get xs = some as) : e.get xs.reverse = some as.reverse := by
  induction xs generalizing as with
  | nil => cases h; rfl
  | cons x xs ih =>
    obtain ⟨a, as, ha, has, rfl⟩ := mapM_cons_some.mp h
    rw [List.reverse_cons, List.reverse_cons]
    exact get_append (ih has) (get_cons ha rfl)

theorem get_congr (h : ∀ x ∈ xs, e.find? x = e'.find? x) : e.get xs = e'.get xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [Env.get] at rest
    simp only [Env.get, List.mapM_cons, h x List.mem_cons_self, rest]

/-! ## Names that keep their data -/

theorem find?_setAll_of_not_mem (h : x ∉ xs) : (e.setAll xs as).find? x = e.find? x := by
  induction xs generalizing e as with
  | nil => rfl
  | cons y xs ih =>
    simp only [List.mem_cons, not_or] at h
    cases as with
    | nil => rfl
    | cons a as => rw [Env.setAll, ih h.2, Env.find?_set, ite_eq_right h.1]

theorem find?_drop_of_not_mem (h : x ∉ xs) : (e.drop xs).find? x = e.find? x := by
  rw [Env.find?_drop, ite_eq_right fun m => h (List.contains_iff_mem.mp m)]

theorem get_set_of_not_mem (a : α) (h : x ∉ xs) : (e.set x a).get xs = e.get xs :=
  get_congr fun y hy => by
    rw [Env.find?_set, ite_eq_right (by rintro rfl; exact h hy)]

theorem get_drop_of_not_mem (h : ∀ y ∈ ys, y ∉ xs) : (e.drop ys).get xs = e.get xs :=
  get_congr fun x hx => by rw [Env.find?_drop, ite_eq_right fun m => h x (List.contains_iff_mem.mp m) hx]

/-! ## Names that were assigned -/

/-- A name that is bound once has the value at its position. The other names may repeat. -/
theorem find?_setAll_unique {k : Nat} (hx : xs[k]? = some x) (only : ∀ j : Nat, xs[j]? = some x → j = k)
    (hk : k < as.length) : (e.setAll xs as).find? x = as[k]? := by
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

theorem find?_setAll_index {k : Nat} (nodup : xs.Nodup) (hx : xs[k]? = some x) (hk : k < as.length) :
    (e.setAll xs as).find? x = as[k]? :=
  find?_setAll_unique hx (fun _ at_ =>
    (nodup.getElem?_inj (List.getElem?_eq_some_iff.mp at_).1).mp (at_.trans hx.symm)) hk

/-- Reading the assigned names from position `n` on. Only those names must differ. -/
theorem get_setAll_drop (n : Nat) (len : as.length = xs.length) (nodup : (xs.drop n).Nodup) :
    (e.setAll xs as).get (xs.drop n) = some (as.drop n) := by
  induction xs generalizing e n as with
  | nil => cases as with
    | nil => cases n <;> rfl
    | cons => cases len
  | cons x xs ih =>
    cases as with
    | nil => cases len
    | cons a as =>
      cases n with
      | zero =>
        rw [List.drop_zero, List.nodup_cons] at nodup
        exact get_cons (by rw [Env.setAll, find?_setAll_of_not_mem nodup.1, Env.find?_set, ite_eq_left rfl])
          (ih 0 (Nat.succ.inj len) nodup.2)
      | succ n => exact ih n (Nat.succ.inj len) nodup

theorem get_setAll (len : as.length = xs.length) (nodup : xs.Nodup) : (e.setAll xs as).get xs = some as :=
  get_setAll_drop 0 len nodup

/-! ## Equal environments -/

theorem setAll_concat (len : as.length = xs.length) :
    e.setAll (xs ++ [x]) (as ++ [a]) = (e.setAll xs as).set x a := by
  induction xs generalizing e as with
  | nil => cases List.length_eq_zero_iff.mp len; rfl
  | cons y xs ih =>
    cases as with
    | nil => cases len
    | cons b as => exact ih (Nat.succ.inj len)

theorem drop_set : (e.set x a).drop [x] = e.drop [x] := by
  simp [Env.drop, Env.set]

theorem drop_nil : e.drop [] = e := List.filter_eq_self.mpr fun _ _ => rfl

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
