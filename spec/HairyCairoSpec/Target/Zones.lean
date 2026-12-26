import HairyCairoSpec.Target.Semantics

/-! # Where the reference prover writes

HONEST ONLY. Everything here describes the reference prover's own memory. An adversary is not
bound by it.

The prover owns three regions of `Layout.Honest`: the stack, a heap in the upper part of the
stack's room, and the range-check segment. `Free` says which cells are still unset. An array gets
the window `heapAt ap`, which depends on `ap` alone, so the plan needs no allocator state. `ap`
never falls, so no window is used twice.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm

/-! ## Writing rows of cells -/

/-- Consecutive cells from `a`. -/
def row : Nat → List Felt → Writes
  | _, [] => []
  | a, v :: vs => (a, v) :: row (a + 1) vs

theorem writeAll_append {ws vs : Writes} : ∀ {m : Memory},
    writeAll m (ws ++ vs) = (writeAll m ws).bind (writeAll · vs) := by
  induction ws with
  | nil => intro m; rfl
  | cons w ws ih =>
    intro m
    simp only [List.cons_append, writeAll]
    cases put m w.1 w.2 <;> simp [ih]

/-- A row over unset cells is written, and changes nothing else. -/
theorem write_row {vs : List Felt} : ∀ {m : Memory} {a : Nat}, (∀ k, k < vs.length → m (a + k) = none) →
    ∃ m', writeAll m (row a vs) = some m' ∧ (∀ k x, vs[k]? = some x → m' (a + k) = some x) ∧
      ∀ b, b < a ∨ a + vs.length ≤ b → m' b = m b := by
  induction vs with
  | nil => intro m a _; exact ⟨m, rfl, fun k x h => by simp at h, fun _ _ => rfl⟩
  | cons v vs ih =>
    intro m a free
    have first := free 0 (by simp)
    let u : Memory := fun x => if x = a then some v else m x
    obtain ⟨m', eq, set, same⟩ := ih (m := u) (a := a + 1) fun k hk => by
      have := free (k + 1) (by simp; omega)
      simpa [u, show a + 1 + k ≠ a by omega, Nat.add_assoc, Nat.add_comm 1 k] using this
    refine ⟨m', by simpa [row, writeAll, put, show m a = none from first] using eq, ?_, ?_⟩
    · intro k x hx
      cases k with
      | zero =>
        cases hx
        rw [Nat.add_zero, same a (.inl (by omega))]
        simp [u]
      | succ k => simpa [Nat.add_assoc, Nat.add_comm 1 k] using set k x (by simpa using hx)
    · intro b hb
      simp only [List.length_cons] at hb
      rw [same b (by omega)]
      simp [u, show b ≠ a by omega]

/-! ## Regions -/

/-- Cells of stack that a run may use. -/
def depth : Nat := 2 ^ 28

/-- Cells of one array. -/
def width : Nat := 2 ^ 20

/-- The window of the array made when the stack ends at `ap`. -/
def heapAt (ap : Nat) : Nat := ap + 2 ^ 59 + 2 ^ 30 * (ap % 2 ^ 28)

/-- The stack starts at `F₀` and the range-check segment at `rc`. Each has `room`. -/
structure Zones (F₀ rc : Nat) : Prop where
  /-- They do not overlap. -/
  apart : F₀ + room ≤ rc ∨ rc + room ≤ F₀
  /-- Addresses are small. -/
  small : F₀ + room < 2 ^ 64 ∧ rc + room < 2 ^ 64

/-- The unset cells when the stack ends at `ap` and the range checks end at `cur`. -/
structure Free (F₀ rc : Nat) (m : Memory) (ap cur : Nat) : Prop where
  /-- Within the stack. -/
  low : F₀ ≤ ap
  /-- Within the segment. -/
  start : rc ≤ cur
  /-- The rest of the stack. -/
  stack : ∀ a, ap ≤ a → a < F₀ + depth → m a = none
  /-- The windows of arrays that do not exist yet. -/
  heap : ∀ a, ap ≤ a → a < F₀ + depth → ∀ j, j < width → m (heapAt a + j) = none
  /-- The rest of the segment. -/
  checks : ∀ a, cur ≤ a → a < rc + room → m a = none
  /-- The used cells are set and range-checked. -/
  used : ∀ a, rc ≤ a → a < cur → ∃ v, m a = some v ∧ v.val < 2 ^ 128

/-- `n` unset cells from `e` in the window of an array made below `ap`. -/
structure Tail (F₀ : Nat) (m : Memory) (ap e n : Nat) : Prop where
  /-- The window. -/
  window : ∃ a, F₀ ≤ a ∧ a < ap ∧ a < F₀ + depth ∧ heapAt a ≤ e ∧ e + n ≤ heapAt a + width
  /-- Unset. -/
  unset : ∀ j, j < n → m (e + j) = none

/-- What the prover writes before a statement. -/
structure Advice where
  /-- Cells from `ap`. -/
  stack : List Felt := []
  /-- Cells from the range-check pointer. -/
  checks : List Felt := []
  /-- An address and the cells from there, for an element of an array. -/
  heap : Nat × List Felt := (0, [])
  /-- The address of a new array. -/
  fresh : Option Felt := none

/-- All writes. -/
def Advice.writes (a : Advice) (ap cur : Nat) : Writes :=
  row ap a.stack ++ (row cur a.checks ++ row a.heap.1 a.heap.2)

/-- Every written cell holds its value. -/
structure Advice.Written (a : Advice) (m : Memory) (ap cur : Nat) : Prop where
  /-- Stack cells. -/
  stack : ∀ k x, a.stack[k]? = some x → m (ap + k) = some x
  /-- Range-check cells. -/
  checks : ∀ k x, a.checks[k]? = some x → m (cur + k) = some x
  /-- Array cells. -/
  heap : ∀ k x, a.heap.2[k]? = some x → m (a.heap.1 + k) = some x
  /-- Arrays are far from the other regions. -/
  high : a.heap.2 = [] ∨ 2 ^ 32 ≤ a.heap.1 ∧ a.heap.1 + a.heap.2.length < 2 ^ 64

/-- The two memories agree outside the stack with its arrays and the range-check segment. -/
def Quiet (F₀ rc : Nat) (m m' : Memory) : Prop :=
  ∀ b, b < F₀ ∨ F₀ + room ≤ b → b < rc ∨ rc + room ≤ b → m' b = m b

theorem Quiet.trans {F₀ rc : Nat} {m m' m'' : Memory} (h : Quiet F₀ rc m m') (g : Quiet F₀ rc m' m'') :
    Quiet F₀ rc m m'' := fun b x y => (g b x y).trans (h b x y)

variable {F₀ rc ap cur : Nat} {m : Memory} {a : Advice}

/-- **The plan's writes succeed and keep the invariant.** `d` is the growth of `ap`. -/
theorem Free.write (z : Zones F₀ rc) (free : Free F₀ rc m ap cur)
    (fits : ap + a.stack.length ≤ F₀ + depth) (more : cur + a.checks.length ≤ rc + room)
    (small : ∀ x ∈ a.checks, x.val < 2 ^ 128)
    (tail : a.heap.2 = [] ∨ Tail F₀ m ap a.heap.1 a.heap.2.length) :
    ∃ m', writeAll m (a.writes ap cur) = some m' ∧ a.Written m' ap cur ∧
      (∀ t, ap + a.stack.length ≤ t → Free F₀ rc m' t (cur + a.checks.length)) ∧
      (∀ e n, Tail F₀ m ap e n → (a.heap.2 = [] ∨ a.heap.1 + a.heap.2.length ≤ e) →
        Tail F₀ m' ap e n) ∧
      (a.heap.2 = [] → ap < F₀ + depth → ∀ j, j < width → m' (heapAt ap + j) = none) ∧
      Quiet F₀ rc m m' := by
  have ⟨apart, lo, hi⟩ := z
  have := free.low
  have := free.start
  simp only [depth, room] at *
  -- Where the array cells are, if there are any.
  have place : a.heap.2.length = 0 ∨ ∃ w, F₀ ≤ w ∧ w < ap ∧ w < F₀ + 2 ^ 28 ∧ heapAt w ≤ a.heap.1 ∧
      a.heap.1 + a.heap.2.length ≤ heapAt w + width := by
    rcases tail with h | h
    · exact .inl (by simp [h])
    · exact .inr h.window
  obtain ⟨m₁, w₁, s₁, k₁⟩ := write_row (m := m) (a := ap) (vs := a.stack)
    fun k hk => free.stack _ (by omega) (by simp only [depth]; omega)
  obtain ⟨m₂, w₂, s₂, k₂⟩ := write_row (m := m₁) (a := cur) (vs := a.checks) fun k hk => by
    rw [k₁ _ (by omega)]
    exact free.checks _ (by omega) (by simp only [room]; omega)
  obtain ⟨m₃, w₃, s₃, k₃⟩ := write_row (m := m₂) (a := a.heap.1) (vs := a.heap.2) fun k hk => by
    rcases tail with h | h
    · simp [h] at hk
    · obtain ⟨w, a1, a2, a3, a4, a5⟩ := h.window
      simp only [heapAt, width, depth] at a3 a4 a5
      rw [k₂ _ (by omega), k₁ _ (by omega)]
      exact h.unset k hk
  -- Cells outside the three rows.
  have keep : ∀ b, (b < ap ∨ ap + a.stack.length ≤ b) → (b < cur ∨ cur + a.checks.length ≤ b) →
      (a.heap.2.length = 0 ∨ b < a.heap.1 ∨ a.heap.1 + a.heap.2.length ≤ b) → m₃ b = m b := by
    intro b h1 h2 h3
    rw [k₃ b (by omega), k₂ b h2, k₁ b h1]
  have bound : ∀ k (x : Felt), a.stack[k]? = some x → k < a.stack.length :=
    fun k x h => (List.getElem?_eq_some_iff.mp h).1
  have bound' : ∀ k (x : Felt), a.checks[k]? = some x → k < a.checks.length :=
    fun k x h => (List.getElem?_eq_some_iff.mp h).1
  simp only [heapAt, width] at place
  refine ⟨m₃, ?_, ⟨fun k x h => ?_, fun k x h => ?_, s₃, ?_⟩, fun t ht => ?_, fun e n h after => ?_,
    fun nil inside j hj => ?_, fun b h1 h2 => ?_⟩
  · simp only [Advice.writes, writeAll_append, w₁, w₂, w₃, Option.bind_some]
  · have := bound k x h
    rw [k₃ _ (by omega), k₂ _ (by omega)]
    exact s₁ k x h
  · have := bound' k x h
    rw [k₃ _ (by omega)]
    exact s₂ k x h
  · rcases tail with h | h
    · exact .inl h
    · obtain ⟨w, a1, a2, a3, a4, a5⟩ := h.window
      simp only [heapAt, width, depth] at a3 a4 a5
      exact .inr ⟨by omega, by omega⟩
  · refine ⟨by omega, by omega, fun b h1 h2 => ?_, fun b h1 h2 j hj => ?_, fun b h1 h2 => ?_,
      fun b h1 h2 => ?_⟩
    · simp only [depth] at h2
      rw [keep b (by omega) (by omega) (by omega)]
      exact free.stack b (by omega) h2
    · simp only [depth] at h2
      have own := free.heap b (by omega) h2 j hj
      simp only [heapAt, width] at own hj ⊢
      rw [keep _ (by omega) (by omega) (by
        rcases place with h | ⟨w, p1, p2, p3, p4, p5⟩
        · exact .inl h
        · have : b / 2 ^ 28 = w / 2 ^ 28 ∨ b / 2 ^ 28 = w / 2 ^ 28 + 1 := by omega
          rcases this with e | e <;> omega)]
      exact own
    · simp only [room] at h2
      rw [keep b (by omega) (by omega) (by omega)]
      exact free.checks b (by omega) h2
    · by_cases old : b < cur
      · rw [keep b (by omega) (by omega) (by omega)]
        exact free.used b h1 old
      · have lt : b - cur < a.checks.length := by omega
        have own := s₂ (b - cur) _ (List.getElem?_eq_getElem lt)
        rw [show cur + (b - cur) = b by omega] at own
        exact ⟨_, by rw [k₃ _ (by omega)]; exact own, small _ (List.getElem_mem lt)⟩
  · obtain ⟨w, a1, a2, a3, a4, a5⟩ := h.window
    refine ⟨⟨w, a1, a2, a3, a4, a5⟩, fun j hj => ?_⟩
    simp only [heapAt, width, depth] at a3 a4 a5
    rw [keep _ (by omega) (by omega) (by
      rcases after with h | h
      · exact .inl (by simp [h])
      · omega)]
    exact h.unset j hj
  · have own := free.heap ap (Nat.le_refl _) inside j hj
    simp only [heapAt, width] at own hj ⊢
    rw [keep _ (by omega) (by omega) (.inl (by simp [nil]))]
    exact own
  · simp only [room] at h1 h2
    rcases place with h | ⟨w, p1, p2, p3, p4, p5⟩
    · exact keep b (by omega) (by omega) (.inl h)
    · exact keep b (by omega) (by omega) (.inr (by omega))

theorem Tail.later {t e n : Nat} (h : Tail F₀ m ap e n) (le : ap ≤ t) : Tail F₀ m t e n := by
  obtain ⟨⟨a, h1, h2, h3⟩, h⟩ := h
  exact ⟨⟨a, h1, by omega, h3⟩, h⟩

theorem Tail.skip {e n k r : Nat} (h : Tail F₀ m ap e n) (le : k + r ≤ n) : Tail F₀ m ap (e + k) r := by
  obtain ⟨⟨a, h1, h2, h3, h4, h5⟩, h⟩ := h
  exact ⟨⟨a, h1, h2, h3, by omega, by omega⟩, fun j hj => by rw [Nat.add_assoc]; exact h _ (by omega)⟩

end HairyCairoSpec.Target
