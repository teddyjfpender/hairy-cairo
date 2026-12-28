import HairyCairoSpec.Sierra.Dictionary.Replay
import HairyCairoSpec.Sierra.Libfuncs.Squash

/-! # Meaning of an ordered dictionary summary

A summary lists each touched key once, in strict canonical order.
Each output record has previous value zero and the final value in the
replayed map. Untouched keys keep their initial value. The key set is
explicit because zero-valued final entries are still emitted.
-/

namespace HairyCairoSpec.Sierra.Dictionary

/-- Summary records in order at consecutive addresses. -/
inductive Stores (H : Heap) (t : State) : Felt → List Felt → Prop where
  /-- An empty array. -/
  | nil {p} : Stores H t p []
  /-- One final value preceding a strictly larger suffix. -/
  | cons {p key ks} : Record H p key 0 (t key) →
      (∀ k ∈ ks, key.val < k.val) → Stores H t (p+3) ks → Stores H t p (key :: ks)

/-- The group-by-key replay and its output. -/
structure Summary (H : Heap) (base n : Nat) (out : Felt) (s t : State)
    (indices : List Nat) (keys : List Felt) : Prop where
  /-- Every access is in the real input interval. -/
  within : ∀ i ∈ indices, i < n
  /-- The relative order of each key's accesses is preserved. -/
  order : Stable H base indices
  /-- The checked accesses actually implement the state transitions. -/
  replay : Replay H base s indices t
  /-- Exactly the keys of these input records. -/
  covers : ∀ k, k ∈ keys ↔ ∃ i ∈ indices, keyAt H base i = k
  /-- The array contains the corresponding final values. -/
  records : Stores H t out keys
  /-- Every unmentioned key is unchanged. -/
  untouched : ∀ k, k ∉ keys → t k = s k

variable {H : Heap} {base n : Nat} {out key z : Felt} {s t : State} {xs ys : List Nat}
  {ks : List Felt}

theorem Summary.empty (H : Heap) (base n : Nat) (out : Felt) (s : State) :
    Summary H base n out s s [] [] :=
  ⟨by simp, .nil, .nil, by simp, .nil, fun _ _ => rfl⟩

theorem Summary.prepend (suffix : Summary H base n (out+3) (update s key z) t ys ks)
    (nonempty : xs ≠ []) (entries : ∀ i ∈ xs, i < n ∧ keyAt H base i = key)
    (order : Stable H base xs) (record : Record H out key 0 z)
    (replay : Replay H base s xs (update s key z))
    (greater : ∀ k ∈ ks, key.val < k.val) :
    Summary H base n out s t (xs ++ ys) (key :: ks) := by
  have missing : key ∉ ks := fun h => Nat.lt_irrefl _ (greater _ h)
  have value := suffix.untouched key missing
  simp only [update, ↓reduceIte] at value
  have first : ∀ i ∈ xs, keyAt H base i = key := fun i hi => (entries i hi).2
  refine ⟨?_, ?_, replay.append suffix.replay, ?_, .cons (by rw [value]; exact record)
    greater suffix.records, ?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (fun h => (entries i h).1) (suffix.within i)
  · refine List.pairwise_append.mpr ⟨order, suffix.order, ?_⟩
    intro i hi j hj eq
    exact False.elim (missing ((suffix.covers _).mpr ⟨j, hj, eq.symm.trans (first i hi)⟩))
  · intro k
    constructor
    · intro hk
      rcases List.mem_cons.mp hk with rfl | h
      · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil xs nonempty
        exact ⟨i, List.mem_append_left _ hi, first i hi⟩
      obtain ⟨i, hi, eq⟩ := (suffix.covers k).mp h
      exact ⟨i, List.mem_append_right _ hi, eq⟩
    rintro ⟨i, hi, eq⟩
    rcases List.mem_append.mp hi with h | h
    · exact List.mem_cons.mpr (.inl (eq.symm.trans (first i h)))
    exact List.mem_cons.mpr (.inr ((suffix.covers k).mpr ⟨i, h, eq⟩))
  intro k absent
  simp only [List.mem_cons, not_or] at absent
  rw [suffix.untouched k absent.2]
  exact ite_eq_right absent.1

theorem Stores.sorted (h : Stores H t out ks) : ks.Pairwise (fun a b => a.val < b.val) := by
  induction h with
  | nil => exact .nil
  | cons _ lt _ ih => exact .cons lt ih

/-- Record `i` of a summary lies at `out + 3 * i` and holds the final value of the `i`-th key. -/
theorem Stores.at_index {i : Nat} (h : Stores H t out ks)
    (address : out.val + ks.length * 3 < PRIME) (mem : ks[i]? = some key) :
    ∃ p : Felt, p.val = out.val + i*3 ∧ Record H p key 0 (t key) := by
  induction h generalizing i with
  | nil => simp at mem
  | @cons p k keys record _ _ ih =>
    simp only [List.length_cons] at address
    cases i with
    | zero =>
      cases mem
      exact ⟨p, rfl, record⟩
    | succ i =>
      have next : (p+3).val = p.val+3 := by
        rw [Felt.val_add, show (3 : Felt).val = 3 by decide, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨q, eq, h⟩ := ih (i := i) (by omega) mem
      exact ⟨q, by omega, h⟩

end HairyCairoSpec.Sierra.Dictionary
