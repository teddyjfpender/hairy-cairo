import HairyCairoSpec.Felt

/-! # Fermat's theorem for bounded residues with cancellation

The argument permutes the nonzero residues. It applies to both the
Cairo field and the Mersenne base of the packed VM operations.
-/

namespace HairyCairoSpec.Refine.FiniteResidue

/-- Cancellation of a nonzero common factor. -/
def Cancels (p : Nat) [NeZero p] : Prop :=
  ∀ {x y z : Fin p}, x ≠ 0 → x * y = x * z → y = z

variable {p : Nat} [NeZero p]

private theorem zero_product (cancel : Cancels p) {x y : Fin p} (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  by_cases nz : x = 0
  · exact Or.inl nz
  exact Or.inr (cancel nz (h.trans (Fin.mul_zero _).symm))

private theorem residues (large : 1 < p) : ∃ xs : List (Fin p),
    xs.length = p - 1 ∧ xs.Nodup ∧ ∀ z, z ∈ xs ↔ z ≠ 0 := by
  let n := p - 1
  let f := fun i => Fin.ofNat p (i + 1)
  have val : ∀ i, i < n → (f i).val = i + 1 := by
    intro i hi
    unfold f
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by unfold n at hi; omega)]
  refine ⟨(List.range n).map f, by rw [List.length_map, List.length_range], ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_range] at hi hj
    rw [List.getElem_range, List.getElem_range]
    intro eq
    have h := congrArg Fin.val eq
    rw [val i hi, val j hj] at h
    omega
  intro z
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩ eq
    have h : (f i).val = 0 := congrArg Fin.val eq
    rw [val i (List.mem_range.mp hi)] at h
    omega
  intro nz
  have pos : z.val ≠ 0 := fun eq => nz (Fin.ext eq)
  have lt : z.val - 1 < n := by unfold n; have := z.isLt; omega
  exact ⟨z.val - 1, List.mem_range.mpr lt, Fin.ext ((val _ lt).trans (by omega))⟩

private theorem perm (cancel : Cancels p) {x : (Fin p)} (nz : x ≠ 0) {xs : List (Fin p)}
    (distinct : xs.Nodup) (all : ∀ z, z ∈ xs ↔ z ≠ 0) :
    (xs.map (x * ·)).Perm xs := by
  have mapped : (xs.map (x * ·)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (cancel nz eq)) distinct
  have sub : xs.map (x * ·) ⊆ xs := by
    intro z hz
    obtain ⟨y, mem, rfl⟩ := List.mem_map.mp hz
    exact (all _).mpr (fun eq => (all _).mp mem ((zero_product cancel eq).resolve_left nz))
  apply (List.perm_ext_iff_of_nodup mapped distinct).mpr
  intro a
  refine ⟨fun h => sub h, fun mem => ?_⟩
  by_cases miss : a ∈ xs.map (x * ·)
  · exact miss
  have longer : (a :: xs.map (x * ·)).Nodup := List.nodup_cons.mpr ⟨miss, mapped⟩
  have le := longer.length_le_of_subset (List.cons_subset.mpr ⟨mem, sub⟩)
  rw [List.length_cons, List.length_map] at le
  omega

private def product : List (Fin p) → (Fin p)
  | [] => 1
  | x :: xs => x * product xs

private theorem preserved {xs ys : List (Fin p)} (h : xs.Perm ys) :
    product xs = product ys := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [product, product, ih]
  | swap x y xs =>
    simp only [product]
    rw [← Fin.mul_assoc, Fin.mul_comm y x, Fin.mul_assoc]
  | trans _ _ ih ij => exact ih.trans ij

private theorem nonzero (large : 1 < p) (cancel : Cancels p) {xs : List (Fin p)} (h : ∀ z ∈ xs, z ≠ 0) :
    product xs ≠ 0 := by
  induction xs with
  | nil =>
    intro zero
    have eq : 1 % p = 0 := congrArg Fin.val zero
    rw [Nat.mod_eq_of_lt large] at eq
    cases eq
  | cons x xs ih =>
    intro zero
    exact ih (fun z hz => h z (List.mem_cons_of_mem x hz))
      ((zero_product cancel zero).resolve_left (h x (List.mem_cons_self ..)))

private theorem scaled (x : (Fin p)) (xs : List (Fin p)) :
    product (xs.map (x * ·)) = product xs * x ^ xs.length := by
  induction xs with
  | nil =>
    rw [List.length_nil, Fin.pow_zero, Fin.mul_one, List.map_nil]
  | cons y ys ih =>
    rw [List.map_cons, product, ih, product, List.length_cons, Fin.pow_succ]
    rw [Fin.mul_comm x, Fin.mul_assoc, Fin.mul_assoc, Fin.mul_comm x, Fin.mul_assoc]

/-- Multiplication by a nonzero value permutes the nonzero residues and
preserves their product, a nonzero value which can be cancelled. -/
theorem fermat (large : 1 < p) (cancel : Cancels p) {x : Fin p} (nz : x ≠ 0) :
    x ^ (p - 1) = 1 := by
  obtain ⟨xs, len, distinct, all⟩ := residues large
  have same := preserved (perm cancel nz distinct all)
  rw [scaled] at same
  have pos := nonzero large cancel (xs := xs) (fun z hz => (all z).mp hz)
  rw [← len]
  exact cancel pos (same.trans (Fin.mul_one _).symm)

end HairyCairoSpec.Refine.FiniteResidue
