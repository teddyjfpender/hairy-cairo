/-! # Positive-width frame prefixes

In declaration order, each local starts just after the preceding locals.
Allocation returns an opaque Uninitialized token. Its width, type and
position are observable, its future contents are not. A single instruction
then reserves all the slots at once, starting with AP equal to FP.
-/

namespace HairyCairoSpec.Math.Frame

/-- Version of the positive, densely packed frame contract. -/
def version := "hc-math/frame/v1"

/-- The declaration determines an opaque result and a layout. -/
structure Local where
  /-- Storable concrete type. -/
  ty : Nat
  /-- Its unique Uninitialized wrapper. -/
  wrapper : Nat
  /-- Sierra result variable. -/
  result : Nat
  /-- Positive size in cells. -/
  width : Nat
  deriving DecidableEq, Repr

/-- Number of cells reserved by the complete prefix. -/
def size (xs : List Local) : Nat := (xs.map Local.width).sum

/-- Slot number relative to FP. -/
def offset (xs : List Local) (i : Nat) : Nat := size (xs.take i)

/-- The whole frame fits the nonnegative signed 16-bit reference range. -/
def Admitted (xs : List Local) : Prop :=
  0 < size xs ∧ size xs < 2^15 ∧ (xs.map Local.result).Nodup ∧
    ∀ x ∈ xs, 0 < x.width ∧ x.ty ≠ x.wrapper

instance (xs : List Local) : Decidable (Admitted xs) := by
  unfold Admitted
  infer_instance

/-- Each allocation emits exactly one nominal token, on branch zero. -/
def token (x : Local) : Nat × List (Nat × Nat) := (0, [(x.wrapper, x.width)])

/-- The AP instruction takes one step and two words. -/
def finish (pc fp n : Nat) : Nat × Nat × Nat × Nat := (pc + 2, fp + n, fp, 1)

variable {xs : List Local} {i j k : Nat}

theorem next (i : Nat) (h : i < xs.length) :
    offset xs (i+1) = offset xs i + xs[i].width := by
  rw [offset, List.take_succ_eq_append_getElem h, offset]
  rw [size, List.map_append, List.sum_append]
  simp [size]

theorem monotone (xs : List Local) (h : i ≤ j) : offset xs i ≤ offset xs j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases last : i = j+1
    · exact last ▸ Nat.le_refl _
    have prior := ih (by omega)
    by_cases bound : j < xs.length
    · rw [next _ bound]
      omega
    · rw [show offset xs (j+1) = offset xs j from by
        simp [offset, List.take_of_length_le (show xs.length ≤ j+1 by omega),
          List.take_of_length_le (show xs.length ≤ j by omega)]]
      exact prior

theorem inside (h : i < xs.length) : offset xs i + xs[i].width ≤ size xs := by
  rw [← next _ h]
  simpa [offset] using monotone xs (show i+1 ≤ xs.length from h)

theorem disjoint (h : i < j) (hj : j < xs.length) :
    offset xs i + xs[i].width ≤ offset xs j := by
  rw [← next i (by omega)]
  exact monotone xs h

/-- Every reserved cell belongs to an allocation. -/
theorem covers (hk : k < size xs) :
    ∃ i, ∃ hi : i < xs.length, offset xs i ≤ k ∧ k < offset xs i + xs[i].width := by
  suffices ∀ n, n ≤ xs.length → k < offset xs n →
      ∃ i, ∃ hi : i < xs.length, offset xs i ≤ k ∧ k < offset xs i + xs[i].width by
    exact this _ (Nat.le_refl _) (by simpa [offset])
  intro n
  induction n with
  | zero => simp [offset, size]
  | succ n ih =>
    intro h hn
    have bound : n < xs.length := h
    rw [next _ bound] at hn
    by_cases prior : k < offset xs n
    · exact ih (by omega) prior
    exact ⟨n, bound, by omega, hn⟩

theorem address (h : i < xs.length) (bounds : Admitted xs)
    (fp : Nat) (fits : fp + size xs < 2^64) :
    offset xs i + xs[i].width ≤ 2^15 ∧ fp + offset xs i + xs[i].width < 2^64 := by
  have := inside h
  have := bounds.2.1
  omega

end HairyCairoSpec.Math.Frame
