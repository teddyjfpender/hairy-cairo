/-! # Mapping a partial function over a list

`Env.get`, `RefExpr.eval` and `evalRefs` are such maps: they succeed exactly when every element does. `mapM_iff`
says so position by position, and `mapM_cons_some` takes one element off the front.
-/

namespace HairyCairoSpec.Refine

variable {α β : Type} {f g : α → Option β} {x : α} {xs : List α} {ys : List β}

/-- An association list is a partial map too. What it gives for a key stands in it. -/
theorem mem_of_lookup {κ β : Type} [BEq κ] [LawfulBEq κ] {a : κ} {b : β} {l : List (κ × β)}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ List.mem_cons_self

theorem mapM_cons_some :
    (x :: xs).mapM f = some ys ↔ ∃ y zs, f x = some y ∧ xs.mapM f = some zs ∧ ys = y :: zs := by
  rw [List.mapM_cons]
  cases f x <;> cases xs.mapM f <;> simp [eq_comm]

/-- The results stand at the positions of their arguments. -/
theorem mapM_iff : xs.mapM f = some ys ↔ xs.length = ys.length ∧ ∀ k : Nat, xs[k]?.bind f = ys[k]? := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    rw [mapM_cons_some]
    constructor
    · rintro ⟨y, zs, hy, rest, rfl⟩
      obtain ⟨len, cells⟩ := ih.mp rest
      exact ⟨congrArg (· + 1) len, fun | 0 => hy | k + 1 => cells k⟩
    · rintro ⟨len, cells⟩
      cases ys with
      | nil => cases len
      | cons y ys => exact ⟨y, ys, cells 0, ih.mpr ⟨Nat.succ.inj len, fun k => cells (k + 1)⟩, rfl⟩

theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {vs : List β} (h : l.mapM f = some vs) :
    vs.length = l.length := (mapM_iff.mp h).1.symm

/-- The result at an index comes from the argument at that index. -/
theorem mapM_getElem? (h : xs.mapM f = some ys) {b : Nat} {y : β} (hy : ys[b]? = some y) :
    ∃ x, xs[b]? = some x ∧ f x = some y :=
  Option.bind_eq_some_iff.mp (((mapM_iff.mp h).2 b).trans hy)

/-- Every argument has a result. -/
theorem mapM_some_mem (h : xs.mapM f = some ys) (hx : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
  have at_ := (mapM_iff.mp h).2 k
  rw [hk, Option.bind_some] at at_
  cases hy : f x with
  | none =>
    have := List.getElem?_eq_none_iff.mp (at_.symm.trans hy)
    have := (List.getElem?_eq_some_iff.mp hk).1
    have := mapM_length h
    omega
  | some y => exact ⟨y, List.mem_of_getElem? (at_.symm.trans hy), rfl⟩

/-- The map succeeds if every element does. -/
theorem mapM_isSome (h : ∀ x ∈ xs, (f x).isSome) : (xs.mapM f).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact Option.isSome_iff_exists.mpr ⟨y :: ys, mapM_cons_some.mpr ⟨y, ys, hy, hys, rfl⟩⟩

/-- A function that is defined on more elements gives the same results. -/
theorem mapM_mono (le : ∀ a b, f a = some b → g a = some b) (h : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨y, zs, hy, hz, rfl⟩ := mapM_cons_some.mp h
    exact mapM_cons_some.mpr ⟨y, zs, le _ _ hy, ih hz, rfl⟩

/-- A partial function that agrees with a total one maps like it. -/
theorem mapM_total {g : α → β} (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact mapM_cons_some.mpr ⟨_, _, h x List.mem_cons_self, ih fun z hz => h z (List.mem_cons_of_mem _ hz), rfl⟩

theorem mapM_drop (k : Nat) (h : xs.mapM f = some ys) : (xs.drop k).mapM f = some (ys.drop k) := by
  obtain ⟨len, cells⟩ := mapM_iff.mp h
  exact mapM_iff.mpr ⟨by simp [len], fun i => by simpa only [List.getElem?_drop] using cells (k + i)⟩

theorem mapM_append' {xs' : List α} {ys' : List β} (h : xs.mapM f = some ys) (h' : xs'.mapM f = some ys') :
    (xs ++ xs').mapM f = some (ys ++ ys') := by
  simp [List.mapM_append, h, h']

theorem mapM_range' {f : Nat → Option β} {s : Nat} (h : ∀ i (hi : i < ys.length), f (s + i) = some ys[i]) :
    (List.range' s ys.length).mapM f = some ys := by
  refine mapM_iff.mpr ⟨List.length_range', fun k => ?_⟩
  by_cases hk : k < ys.length
  · simp [h k hk, hk]
  · simp [Nat.not_lt.mp hk]

end HairyCairoSpec.Refine
