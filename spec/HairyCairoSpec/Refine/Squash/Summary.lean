import HairyCairoSpec.Refine.Squash.Chain
import HairyCairoSpec.Sierra.Dictionary.Summary

/-! # Combining groups into a chronological dictionary history

Key order gives disjointness of the groups. Within each group the
strictly increasing indices exclude duplicates. The number of visits
equals the input length, so the replay is a permutation of precisely
the original records. No external history is assumed.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary

variable {H : Heap} {start edge flag rc out key endRc stop last : Felt} {u : Usage} {n : Nat}

/-- The resource bound, the first key and the actual interval of RC
cells suffice to validate every group. -/
theorem groups_summary (groups : Groups H start edge flag rc out key endRc stop u)
    (first : start.val < 2^64) (length : edge.val + 1 = start.val + n*3)
    (size : u.space < 2^64) (room : rc.val + u.space < PRIME)
    (checked : Checked H rc.val endRc.val) (bound : KeyBound flag key u.keys)
    (s : State) (empty : ∀ k : Felt, key.val ≤ k.val → s k = 0) :
    ∃ t xs ks, Summary H start.val n out s t xs ks ∧ xs.length = u.count ∧
      ks.length = u.keys ∧ ∀ k ∈ ks, key.val ≤ k.val := by
  induction groups generalizing s with
  | @last rc out key slack r g =>
    simp only [Usage.last] at size room
    have pos := group_advance g (by omega)
    rw [plus_one (by omega)] at checked
    obtain ⟨xs, z, len, inside, order, record, replay⟩ :=
      group_path g checked (by omega) first length (by omega)
    have suffix := Summary.empty H start.val n (out+3) (update s key z)
    have all := suffix.prepend (xs := xs) (by intro eq; simp [eq] at len) inside order record
      (replay s (empty _ (Nat.le_refl _))) (by simp)
    refine ⟨_, _, _, all, ?_, rfl, by simp⟩
    simp [Usage.last, Usage.count, len, Nat.add_comm]
  | @more rc out key slack r next nextRc route endRc stop tail g cmp suffix ih =>
    simp only [Usage.push] at size room bound
    have slackPos := group_advance g (by omega)
    have rcStep := order_advance cmp (by omega)
    have rcEnd := groups_advance suffix (by omega)
    obtain ⟨lt, budget⟩ := ordered cmp (by omega) (checked.sub (by omega) (by omega)) bound
    obtain ⟨xs, z, len, inside, order, record, replay⟩ :=
      group_path g (checked.sub (Nat.le_refl _) (by omega)) (by omega) first length (by omega)
    have untouched : ∀ k : Felt, next.val ≤ k.val → update s key z k = 0 := by
      intro k h
      have ne : k ≠ key := by rintro rfl; omega
      rw [update, ite_eq_right ne]
      exact empty _ (by omega)
    obtain ⟨t, ys, ks, rest, visits, keys, greater⟩ :=
      ih (by omega) (by omega) (checked.sub (by omega) (Nat.le_refl _)) budget _ untouched
    have all := rest.prepend (xs := xs) (by intro eq; simp [eq] at len) inside order record
      (replay s (empty _ (Nat.le_refl _))) (fun k hk => Nat.lt_of_lt_of_le lt (greater k hk))
    refine ⟨t, xs ++ ys, key :: ks, all, ?_, ?_, ?_⟩
    · simp only [List.length_append, Usage.count, Usage.push] at *
      omega
    · simp [keys, Usage.push]
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact Nat.le_refl _
    exact Nat.le_trans (Nat.le_of_lt lt) (greater k h)

/-- Observable map result. Every key in the input is present exactly
once, including keys whose final value is zero. -/
def Correct (H : Heap) (start last out stop : Felt) (u : Usage) : Prop :=
  last.val = start.val + u.count * 3 ∧ stop.val = out.val + u.keys * 3 ∧
  ∃ state keys, History H start.val u.count state ∧ keys.length = u.keys ∧
    keys.Pairwise (fun a b : Felt => a.val < b.val) ∧ Stores H state out keys ∧
    (∀ k, k ∈ keys ↔ ∃ i, i < u.count ∧ keyAt H start.val i = k) ∧
    ∀ k, k ∉ keys → state k = 0

private theorem end_position {a : Felt} {k : Nat} (small : a.val < 2^64) (count : k < 2^64) :
    (Felt.ofNat' k * 3 + a).val = a.val + k * 3 := by
  have prime := PRIME_eq
  rw [Felt.val_add, Felt.val_mul, Felt.val_ofNat', show (3 : Felt).val = 3 by decide,
    Nat.mod_eq_of_lt (show k < PRIME by omega),
    Nat.mod_eq_of_lt (show k*3 < PRIME by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem core_summary (core : Core H rc start last endRc out stop u)
    (base : start.val < 2^64) (output : out.val < 2^64) (space : u.space < 2^64)
    (room : rc.val + u.space < PRIME) (valid : Checked H rc.val endRc.val) :
    Correct H start last out stop u := by
  rcases core with ⟨rfl, _, rfl, rfl⟩ | ⟨ne, big, k, ptr, v, initial, groups, size, rfl⟩
  · exact ⟨rfl, rfl, _, [], .empty, rfl, .nil, .nil, by simp [Usage.count], fun _ _ => rfl⟩
  dsimp only at room space
  have ptrBound : rc.val ≤ ptr.val ∧ ptr.val ≤ rc.val+1 := by
    rcases initial with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · rw [plus_one (by omega)]; omega
    omega
  have usage := groups_advance groups (by omega)
  have count : v.count < 2^64 := by omega
  have keys : v.keys < 2^64 := by unfold Usage.count at count; omega
  have nonempty : 0 < v.count := by
    by_cases zero : v.count = 0
    · rw [zero, nat0, Fin.zero_mul, Fin.zero_add] at size
      exact absurd size.symm ne
    omega
  have budget : KeyBound big k v.keys := by
    intro small
    rcases initial with ⟨_, read, rfl⟩ | ⟨large, _⟩
    · rw [plus_one (by omega)] at usage
      have := valid _ (Nat.le_refl _) (by omega) _ read
      omega
    exact absurd small large
  have lastPos : last.val = start.val + v.count * 3 := by rw [size, end_position base count]
  have stopPos : stop.val = out.val + v.keys * 3 := by rw [groups_length groups, end_position output keys]
  have edgePos : (last-1).val + 1 = start.val + v.count * 3 := by
    have ext : (last-1).val = last.val - 1 := by
      rw [Felt.val_sub, show (1 : Felt).val = 1 by decide,
        show PRIME - 1 + last.val = last.val - 1 + PRIME by have := PRIME_eq; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by have := last.isLt; omega)]
    omega
  obtain ⟨state, xs, names, summary, len, keyCount, _⟩ := groups_summary groups base edgePos
    (by omega) (by omega) (valid.sub ptrBound.1 (Nat.le_refl _)) budget (fun _ => 0) (by simp)
  have ordered := covers len summary.within summary.order.nodup
  refine ⟨lastPos, stopPos, state, names, summary.replay.complete summary.order len summary.within,
    keyCount, summary.records.sorted, summary.records, ?_, summary.untouched⟩
  intro key
  rw [summary.covers]
  constructor
  · rintro ⟨i, hi, eq⟩
    exact ⟨i, summary.within i hi, eq⟩
  rintro ⟨i, hi, eq⟩
  exact ⟨i, ordered.mem_iff.mpr (List.mem_range.mpr hi), eq⟩

end HairyCairoSpec.Refine.Squash
