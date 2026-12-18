import HairyCairoSpec.Refine.Field

/-! # Inversion and division in the Cairo field

Multiplication by a nonzero element permutes the nonzero residues. Take
the product on each side and cancel. The list is a mathematical witness
used only in proofs. The executable evaluator uses 252 binary steps.
-/

namespace HairyCairoSpec.Refine.CairoPrime

private theorem residues : ∃ xs : List Felt,
    xs.length = PRIME - 1 ∧ xs.Nodup ∧ ∀ z, z ∈ xs ↔ z ≠ 0 := by
  let n := PRIME - 1
  let f := fun i => Felt.ofNat' (i + 1)
  have val : ∀ i, i < n → (f i).val = i + 1 := by
    intro i hi
    unfold f
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by unfold n at hi; omega)]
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

private theorem perm {x : Felt} (nz : x ≠ 0) {xs : List Felt}
    (distinct : xs.Nodup) (all : ∀ z, z ∈ xs ↔ z ≠ 0) :
    (xs.map (x * ·)).Perm xs := by
  have mapped : (xs.map (x * ·)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (mul_cancel nz eq)) distinct
  have sub : xs.map (x * ·) ⊆ xs := by
    intro z hz
    obtain ⟨y, mem, rfl⟩ := List.mem_map.mp hz
    exact (all _).mpr (fun eq => (all _).mp mem ((mul_zero eq).resolve_left nz))
  apply (List.perm_ext_iff_of_nodup mapped distinct).mpr
  intro a
  refine ⟨fun h => sub h, fun mem => ?_⟩
  by_cases miss : a ∈ xs.map (x * ·)
  · exact miss
  have longer : (a :: xs.map (x * ·)).Nodup := List.nodup_cons.mpr ⟨miss, mapped⟩
  have le := longer.length_le_of_subset (List.cons_subset.mpr ⟨mem, sub⟩)
  rw [List.length_cons, List.length_map] at le
  omega

private def product : List Felt → Felt
  | [] => 1
  | x :: xs => x * product xs

private theorem preserved {xs ys : List Felt} (h : xs.Perm ys) :
    product xs = product ys := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [product, product, ih]
  | swap x y xs =>
    simp only [product]
    rw [← Fin.mul_assoc, Fin.mul_comm y x, Fin.mul_assoc]
  | trans _ _ ih ij => exact ih.trans ij

private theorem nonzero {xs : List Felt} (h : ∀ z ∈ xs, z ≠ 0) :
    product xs ≠ 0 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    intro zero
    exact ih (fun z hz => h z (List.mem_cons_of_mem x hz))
      ((mul_zero zero).resolve_left (h x (List.mem_cons_self ..)))

private theorem scaled (x : Felt) (xs : List Felt) :
    product (xs.map (x * ·)) = product xs * Felt.ofNat' (x.val ^ xs.length) := by
  induction xs with
  | nil =>
    rw [List.length_nil, Nat.pow_zero]
    rfl
  | cons y ys ih =>
    rw [List.map_cons, product, ih, product, List.length_cons, Nat.pow_succ]
    have eq (n : Nat) : Felt.ofNat' (n * x.val) = Felt.ofNat' n * x := by
      apply Fin.ext
      rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Nat.mod_mul_mod]
    rw [eq, Fin.mul_comm x, Fin.mul_assoc, Fin.mul_assoc,
      Fin.mul_comm x, Fin.mul_assoc]

/-- Fermat's little theorem at the Cairo prime. -/
theorem fermat {x : Felt} (nz : x ≠ 0) : x.val ^ (PRIME - 1) % PRIME = 1 := by
  obtain ⟨xs, len, distinct, all⟩ := residues
  have same := preserved (perm nz distinct all)
  rw [scaled] at same
  have pos := nonzero (xs := xs) (fun z hz => (all z).mp hz)
  have eq : Felt.ofNat' (x.val ^ xs.length) = 1 :=
    mul_cancel pos (same.trans (Fin.mul_one _).symm)
  rw [len] at eq
  exact congrArg Fin.val eq

theorem inverse_complete {b : Felt} (nz : b ≠ 0) : ∃ i, Felt.inverse? b = some i :=
  Felt.inverse?_complete_of_fermat (fermat nz)

/-- The single CASM multiplication equation has exactly the quotient
computed by the reference evaluator for all well-typed denominators. -/
theorem div_iff {x y q : Felt} (nz : y ≠ 0) :
    q * y = x ↔ Felt.div? x y = some q := by
  obtain ⟨i, hi⟩ := inverse_complete nz
  rw [Felt.div?,hi, Option.map_some, Option.some.injEq]
  constructor
  · rintro rfl
    rw [Fin.mul_assoc, Felt.inverse?_sound hi, Fin.mul_one]
  rintro rfl
  rw [Fin.mul_assoc, Fin.mul_comm i y, Felt.inverse?_sound hi, Fin.mul_one]

end HairyCairoSpec.Refine.CairoPrime
