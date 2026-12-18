import HairyCairoSpec.Refine.Squash.Steps

/-! # Key comparisons in the recursive group processor

The large-key path selects two arcs by checking their sum and product.
The third path uses two fewer VM steps. The small-key path uses a
single extra range check. Each path aligns the arguments for recursion.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm HairyCairoSpec.Sierra.Dictionary

variable {w : Walk} {n a f : Nat}

private def Pair (x y s t : Felt) (route : Comparison) : Prop :=
  (route = .long ∧ ((s = -x-1 ∧ t = (x-y)*(y+1)) ∨
    (s = x+(-y-1) ∧ t = x*(-y-1)))) ∨ (route = .short ∧ s = y ∧ t = x*(y-x))

private theorem select (h : Layout w) (run : w.At n 147 (a+16) (f+9)) :
    ∃ m route, n = m + (if route = Comparison.short then 5 else 7) ∧
      Pair (get w.mem (f+3)) (get w.mem (f+9)) (get w.mem (a+14)) (get w.mem (a+15)) route ∧
      w.At m 172 (a+20) (f+9) := by
  obtain ⟨_, rfl, (⟨_, x⟩ | ⟨_, x⟩)⟩ := h.split147 run
  · obtain ⟨_, rfl, e, x⟩ := h.move149 x
    obtain ⟨m, rfl, done⟩ := h.jump157 x
    simp only [part149, Facts, Rhs.Fact, Slot.pos, int1, neg1] at e
    obtain ⟨u, s, d, g, t, _⟩ := e
    refine ⟨m, .long, rfl, Or.inl ⟨rfl, Or.inl ⟨?_, ?_⟩⟩, done⟩
    · rw [s, u]; grind
    · rw [t, g, d]; grind
  obtain ⟨_, rfl, (⟨_, y⟩ | ⟨_, y⟩)⟩ := h.split159 x
  · obtain ⟨_, rfl, e, y⟩ := h.move161 y
    obtain ⟨m, rfl, done⟩ := h.jump167 y
    simp only [part161, Facts, Rhs.Fact, Slot.pos, neg1] at e
    obtain ⟨u, v, s, t, _⟩ := e
    refine ⟨m, .long, rfl, Or.inl ⟨rfl, Or.inr ⟨?_, ?_⟩⟩, done⟩
    · rw [s, v, u]; grind
    · rw [t, v, u]; grind
  obtain ⟨m, rfl, e, y⟩ := h.move169 y
  simp only [part169, Facts, Rhs.Fact, Slot.pos] at e
  obtain ⟨s, d, t, _⟩ := e
  refine ⟨m, .short, rfl, Or.inr ⟨rfl, s, ?_⟩, y⟩
  rw [t, d]; grind

private theorem large (h : Layout w) (run : w.At n 130 (a+5) (f+9)) :
    ∃ m route, n+1 = m + route.steps ∧
      Arcs w.mem (get w.mem (a+2)) (get w.mem (f+3)) (get w.mem (f+9)) route ∧
      route.space = 20 ∧ w.At (m+5) 172 (a+20) (f+9) := by
  obtain ⟨_, rfl, diff, x⟩ := h.move130 run
  simp only [part130, Facts, Rhs.Fact, Slot.pos] at diff
  obtain ⟨_, rfl, (⟨_, y⟩ | ⟨nz, y⟩)⟩ := h.split131 x
  · obtain ⟨_, _, e, _⟩ := h.move133 y
    simp only [part133, Facts, Rhs.Fact, Slot.pos, int1] at e
    have : (0 : Felt) = 1 := by
      apply CairoPrime.add_cancel (z := get w.mem (f+8))
      rw [Fin.zero_add, show 1 + get w.mem (f+8) = get w.mem (f+8) + 1 by grind]
      exact e.1
    exact absurd this (by decide)
  have ne : get w.mem (f+3) ≠ get w.mem (f+9) := by
    intro eq
    exact nz (CairoPrime.add_cancel (z := get w.mem (f+9)) (by rw [← diff.1, Fin.zero_add]; exact eq))
  obtain ⟨_, rfl, e, z⟩ := h.move135 y
  obtain ⟨m, route, rfl, pair, run⟩ := select h z
  have len : 5 ≤ m := by obtain ⟨_, eq, _, _⟩ := h.move172 run; omega
  refine ⟨m-5, route, ?_, ?_, ?_, by rwa [Nat.sub_add_cancel len]⟩
  · cases route with
    | small => simp [Pair] at pair
    | long => simp [Comparison.steps]; omega
    | short => simp [Comparison.steps]; omega
  · simp only [part135, Facts, Rhs.Fact, Slot.pos] at e
    obtain ⟨a₀, a₁, p, u, b₀, b₁, q, v, s, t, _⟩ := e
    refine ⟨_, _, _, _, Walk.atGet a₀, Walk.atGet a₁, Walk.atGet b₀, Walk.atGet b₁, ne, ?_⟩
    rw [s, t, u, v, p, q] at pair
    exact pair
  · cases route <;> simp_all [Pair, Comparison.space]

/-- The five arguments aligned at both exits from the key comparison. -/
def Aligned (mem : Memory) (f a b : Nat) (route : Comparison) : Prop :=
  Ordered mem (get mem (f+6)) (get mem (a+2)) (get mem (f+3)) (get mem (f+9))
    (get mem b) route ∧ get mem (b+1) = get mem (f+1) ∧ get mem (b+2) = get mem (f+2) ∧
    get mem (b+3) = get mem (f+9) ∧ get mem (b+4) = get mem (f+10)

theorem Layout.compare (h : Layout w) (run : w.At n 116 (a+5) (f+9)) :
    ∃ m route, n = m + route.steps ∧ Aligned w.mem f a (a + route.space) route ∧
      w.At m 178 (a + route.space + 5) (f+9) := by
  obtain ⟨_, rfl, (⟨small, x⟩ | ⟨big, x⟩)⟩ := h.split116 run
  · obtain ⟨_, rfl, e, x⟩ := h.move118 x
    obtain ⟨m, rfl, done⟩ := h.jump128 x
    simp only [part118, Facts, Rhs.Fact, Slot.pos, int1, int2] at e
    obtain ⟨k, d, g, r, s, t, i, j, _⟩ := e
    rw [k] at d
    exact ⟨m, .small, rfl, ⟨Or.inl ⟨small, rfl, r, _, Walk.atGet g, d⟩, s, t, i, j⟩, done⟩
  obtain ⟨m, route, eq, arcs, space, y⟩ := large h x
  obtain ⟨l, d, e, z⟩ := h.move172 y
  have : l = m := by omega
  subst l
  simp only [part172, Facts, Rhs.Fact, Slot.pos, int5] at e
  obtain ⟨r, s, t, i, j, _⟩ := e
  refine ⟨m, route, eq, ?_, ?_⟩ <;> rw [space]
  · exact ⟨Or.inr ⟨big, r, arcs⟩, s, t, i, j⟩
  exact z

end HairyCairoSpec.Refine.Squash
