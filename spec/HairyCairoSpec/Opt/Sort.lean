/-! # Replacing a repeated adjacent sweep with merge sort

The carry is the largest value read so far. A step appends the smaller
value and carries the larger. Only a strict inversion sets the flag.
The argument covers arbitrary lists of natural numbers, with duplicates,
and does not use the caller's data generator or any observed result. -/

namespace HairyCairoSpec.Opt.Sort

/-- One pass starting with the first element in the carry register. -/
def pass (x : Nat) : List Nat → List Nat × Bool
  | [] => ([x],false)
  | y::ys =>
    if y < x then
      (y :: (pass x ys).1,true)
    else
      (x :: (pass y ys).1,(pass y ys).2)

/-- Mathematical contents and outgoing flag of a sweep. The entry
adapter handles the empty-input panic separately. -/
def sweep : List Nat → List Nat × Bool
  | [] => ([],false)
  | x::xs => pass x xs

/-- Returning executions of a loop that repeats exactly when a swap occurred. -/
inductive Runs : List Nat → List Nat → Prop
  /-- A clean pass returns its result immediately. -/
  | done {xs} (ok : (sweep xs).2 = false) : Runs xs (sweep xs).1
  /-- A pass with a swap recursively sorts the new buffer. -/
  | again {xs zs} (swapped : (sweep xs).2 = true) (next : Runs (sweep xs).1 zs) : Runs xs zs

private theorem perm (x : Nat) (xs : List Nat) : (pass x xs).1.Perm (x::xs) := by
  induction xs generalizing x with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [pass]
    split
    · exact ((ih x).cons y).trans (.swap x y ys)
    · exact (ih y).cons x

private theorem clean (x : Nat) (xs : List Nat) (ok : (pass x xs).2 = false) :
    (pass x xs).1 = x::xs ∧ (x::xs).Pairwise (· ≤ ·) := by
  induction xs generalizing x with
  | nil => simp [pass]
  | cons y ys ih =>
    by_cases h : y < x
    · simp [pass, h] at ok
    simp only [pass, ite_eq_right h] at ok ⊢
    obtain ⟨eq, sorted⟩ := ih y ok
    refine ⟨by rw [eq], List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
    intro z member
    rcases List.mem_cons.mp member with rfl | hz
    · exact Nat.le_of_not_gt h
    · exact Nat.le_trans (Nat.le_of_not_gt h) ((List.pairwise_cons.mp sorted).1 z hz)

/-- Every swap reduces the number of out-of-order pairs. -/
def inversions : List Nat → Nat
  | [] => 0
  | x::xs => xs.countP (fun y => decide (y < x)) + inversions xs

private theorem decreases (x : Nat) (xs : List Nat) :
    inversions (pass x xs).1 + (if (pass x xs).2 then 1 else 0) ≤ inversions (x::xs) := by
  induction xs generalizing x with
  | nil => simp [pass]
  | cons y ys ih =>
    by_cases h : y < x
    · have step := ih x
      simp only [pass, ite_eq_left h, inversions, (perm x ys).countP_eq, List.countP_cons] at step ⊢
      simp [h, Nat.not_lt.mpr (Nat.le_of_lt h)]
      omega
    · have step := ih y
      simp only [pass, ite_eq_right h, inversions, (perm y ys).countP_eq, List.countP_cons] at step ⊢
      omega

/-- The source loop always reaches a clean pass, even for descending input. -/
theorem terminates (xs : List Nat) : ∃ zs, Runs xs zs := by
  suffices ∀ n xs, inversions xs < n → ∃ zs, Runs xs zs from this _ xs (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro ys h
    cases flag : (sweep ys).2 with
    | false => exact ⟨_, .done flag⟩
    | true =>
      cases ys with
      | nil => contradiction
      | cons x xs =>
        have step := decreases x xs
        simp only [sweep] at flag ⊢
        rw [flag, ite_eq_left rfl] at step
        obtain ⟨zs, hz⟩ := ih (pass x xs).1 (by omega)
        exact ⟨zs, .again flag hz⟩

private theorem correct {xs zs : List Nat} (h : Runs xs zs) :
    zs.Perm xs ∧ zs.Pairwise (· ≤ ·) := by
  induction h with
  | @done xs ok =>
    cases xs with
    | nil => simp [sweep]
    | cons x xs =>
      obtain ⟨eq, s⟩ := clean x xs ok
      exact ⟨perm x xs, by simpa only [sweep,eq] using s⟩
  | @again xs zs _ _ ih =>
    cases xs with
    | nil => exact ih
    | cons x xs => exact ⟨ih.1.trans (perm x xs), ih.2⟩

/-- Merge sort returns exactly the buffer produced by the repeated sweeps. -/
theorem equivalent {xs zs : List Nat} (h : Runs xs zs) :
    xs.mergeSort (fun a b => decide (a ≤ b)) = zs := by
  let cmp := fun a b : Nat => decide (a ≤ b)
  have sorted := List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) xs
  obtain ⟨p, s⟩ := correct h
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm)
    (by simpa only [cmp,decide_eq_true_eq] using sorted) s ((List.mergeSort_perm xs cmp).trans p.symm)

end HairyCairoSpec.Opt.Sort
