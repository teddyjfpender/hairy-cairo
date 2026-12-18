import HairyCairoSpec.Sierra.Libfuncs.Dictionary

/-! # Reordering dictionary accesses

A valid replay can process the records of different keys independently.
If every original index occurs exactly once and the order of each key is
preserved, moving the least remaining index to the front crosses only
commuting updates. Induction recovers the chronological history.
-/

namespace HairyCairoSpec.Sierra.Dictionary

/-- Key in the input record at index i. Replay also requires that
this read and the two payload reads are defined. -/
def keyAt (H : Heap) (base i : Nat) : Felt := (H (base + i*3)).getD 0

/-- The checked previous and new values of one record. -/
def Access (H : Heap) (base i : Nat) (s : State) (value : Felt) : Prop :=
  Open H (base + i*3) (keyAt H base i) (s (keyAt H base i)) ∧
  Close H (base + i*3 + 3) value

/-- Apply the given sequence of original indices in order. -/
inductive Replay (H : Heap) (base : Nat) : State → List Nat → State → Prop where
  /-- No step. -/
  | nil {s} : Replay H base s [] s
  /-- Read and update a key. -/
  | cons {s t i xs value} : Access H base i s value →
      Replay H base (update s (keyAt H base i) value) xs t →
      Replay H base s (i :: xs) t

/-- The original order is preserved within each key. -/
def Stable (H : Heap) (base : Nat) (xs : List Nat) :=
  xs.Pairwise fun i j => keyAt H base i = keyAt H base j → i < j

variable {H : Heap} {base i j : Nat} {s t u : State} {xs ys : List Nat}

theorem Stable.nodup (h : Stable H base xs) : xs.Nodup :=
  h.imp fun h' eq => by subst eq; exact Nat.lt_irrefl _ (h' rfl)

theorem Replay.append (first : Replay H base s xs t) (last : Replay H base t ys u) :
    Replay H base s (xs ++ ys) u := by
  induction first with
  | nil => exact last
  | cons access _ ih => exact .cons access (ih last)

theorem Replay.split (h : Replay H base s (xs ++ ys) u) :
    ∃ t, Replay H base s xs t ∧ Replay H base t ys u := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil, h⟩
  | cons i xs ih =>
    cases h with
    | cons a rest =>
      obtain ⟨t, first, next⟩ := ih rest
      exact ⟨t, .cons a first, next⟩

theorem update_commute {a b x y : Felt} (s : State) (ne : a ≠ b) :
    update (update s a x) b y = update (update s b y) a x := by
  funext k
  by_cases h : k = a
  · subst k; simp [update, ne]
  simp [update, h]

theorem Replay.swap (h : Replay H base s (j :: i :: xs) t)
    (ne : keyAt H base j ≠ keyAt H base i) : Replay H base s (i :: j :: xs) t := by
  cases h with
  | @cons _ _ _ _ v access tail =>
    cases tail with
    | @cons _ _ _ _ w other rest =>
      rw [update_commute _ ne] at rest
      have first : Access H base i s w := by
        simpa only [Access, update, ite_eq_right (Ne.symm ne)] using other
      have second : Access H base j (update s (keyAt H base i) w) v := by
        simpa only [Access, update, ite_eq_right ne] using access
      exact .cons first (.cons second rest)

theorem Replay.move (h : Replay H base s (xs ++ i :: ys) t)
    (ne : ∀ j ∈ xs, keyAt H base j ≠ keyAt H base i) :
    Replay H base s (i :: (xs ++ ys)) t := by
  induction xs generalizing s with
  | nil => exact h
  | cons j xs ih =>
    cases h with
    | cons a tail =>
      exact (Replay.cons a (ih tail (fun k hk => ne k (List.mem_cons_of_mem j hk)))).swap
        (ne j (by simp))

theorem Replay.chronological (h : Replay H base s xs t) (stable : Stable H base xs)
    (perm : xs.Perm ys) (sorted : ys.Pairwise (· < ·)) : Replay H base s ys t := by
  induction ys generalizing s xs with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero perm.length_eq
    subst xs; exact h
  | cons i ys ih =>
    have mem : i ∈ xs := perm.mem_iff.mpr (by simp)
    obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp mem
    have suffix := (List.Perm.trans List.perm_middle.symm perm).cons_inv
    obtain ⟨least, remain⟩ := List.pairwise_cons.mp sorted
    have ne : ∀ j ∈ left, keyAt H base j ≠ keyAt H base i := by
      intro j hj eq
      have earlier := (List.pairwise_append.mp stable).2.2 j hj i (by simp) eq
      have later := least j (suffix.mem_iff.mp (List.mem_append_left _ hj))
      omega
    have order : Stable H base (left ++ right) := by
      exact List.Pairwise.sublist (List.Sublist.middle (List.Sublist.refl _) i) stable
    cases h.move ne with
    | cons a tail => exact .cons a (ih tail order suffix remain)

theorem covers {n : Nat} (len : xs.length = n) (inside : ∀ i ∈ xs, i < n)
    (once : xs.Nodup) : xs.Perm (List.range n) := by
  have sub : xs ⊆ List.range n := fun i hi => List.mem_range.mpr (inside i hi)
  apply (List.perm_ext_iff_of_nodup once List.nodup_range).mpr
  intro i
  refine ⟨fun h => sub h, fun hi => ?_⟩
  by_cases hit : i ∈ xs
  · exact hit
  have extra : (i :: xs).Nodup := List.nodup_cons.mpr ⟨hit, once⟩
  have bound := extra.length_le_of_subset (List.cons_subset.mpr ⟨hi, sub⟩)
  simp only [len, List.length_cons, List.length_range] at bound; omega

theorem Replay.history {n : Nat} (h : Replay H base (fun _ => 0) (List.range n) t) :
    History H base n t := by
  induction n generalizing t with
  | zero => cases h; exact .empty
  | succ n ih =>
    rw [List.range_succ] at h
    obtain ⟨_, before, last⟩ := h.split
    cases last with
    | cons a done =>
      cases done
      exact .next (ih before) a.1 a.2

theorem Replay.complete {n : Nat} (h : Replay H base (fun _ => 0) xs t)
    (stable : Stable H base xs) (len : xs.length = n) (inside : ∀ i ∈ xs, i < n) :
    History H base n t :=
  (h.chronological stable (covers len inside stable.nodup) List.pairwise_lt_range).history

end HairyCairoSpec.Sierra.Dictionary
