import HairyCairoSpec.Refine.Squash.Bounds
import HairyCairoSpec.Sierra.Dictionary.Replay

/-! # Natural input indices for a group of accesses

The initial index and all gap-minus-one values fit in 128 bits.
The actual AP usage bounds their count. Consequently their cumulative
offset cannot wrap in the field. The checked slack at the final position
then bounds every position in the group by the input length.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary

variable {H : Heap} {rc p q endRc key value final start edge out : Felt}
  {base i r n : Nat}

private theorem advance {d : Felt} (small : d.val < 2 ^ 128)
    (bound : p.val < 2 ^ 200) : (p+d*3).val = p.val + d.val*3 := by
  have prime := PRIME_eq
  rw [Felt.val_add, Felt.val_mul, show (3 : Felt).val = 3 by decide,
    Nat.mod_eq_of_lt (show d.val*3 < PRIME by omega), Nat.mod_eq_of_lt (by omega)]

private theorem skip {d : Felt} (small : d.val < 2 ^ 128)
    (bound : p.val < 2 ^ 200) : (p+(d+1)*3).val = p.val + (d.val+1)*3 := by
  have prime := PRIME_eq
  rw [Felt.val_add, Felt.val_mul, show (3 : Felt).val = 3 by decide, plus_one (by omega),
    Nat.mod_eq_of_lt (show (d.val+1)*3 < PRIME by omega), Nat.mod_eq_of_lt (by omega)]

private theorem record_key (h : Record H p key value final)
    (eq : p.val = base + i*3) : keyAt H base i = key := by
  simp [keyAt, ← eq, h.1]

private theorem record_access {s : State} (h : Record H p key value final)
    (eq : p.val = base + i*3) (current : s key = value) : Access H base i s final := by
  unfold Access
  rw [record_key h eq, current, ← eq]
  exact ⟨⟨h.1, h.2.1⟩, by omega, h.2.2⟩

private theorem overwrite (s : State) (k x y : Felt) :
    update (update s k x) k y = update s k y := by
  funext i
  by_cases h : i = k <;> simp [update, h]

/-- Repetitions stay in increasing index order. A single update with
the final value gives precisely the state reached by this replay. -/
theorem trail_path (trail : Trail H key p value rc q final endRc r)
    (checked : Checked H rc.val endRc.val) (room : rc.val + r < PRIME)
    (atIndex : p.val = base + i*3) (bound : p.val + r * (3 * 2^128) < 2^200) :
    q.val < 2^200 ∧ ∃ j xs, q.val = base + j*3 ∧ i ≤ j ∧ xs.length = r ∧
      (∀ l ∈ xs, i < l ∧ l ≤ j ∧ keyAt H base l = key) ∧ xs.Pairwise (· < ·) ∧
      ∀ s, Replay H base (update s key value) xs (update s key final) := by
  induction trail generalizing i with
  | done =>
    exact ⟨by omega, i, [], atIndex, by omega, rfl, by simp, by simp, fun _ => .nil⟩
  | @next p v rc d x q z endRc r hd record suffix ih =>
    have high : endRc.val = rc.val + 1 + r := by
      rw [trail_rc suffix, plus_val (by rw [plus_one (by omega)]; omega), plus_one (by omega)]
    have small := checked _ (Nat.le_refl _) (by omega) _ hd
    have next := skip (p := p) small (by omega)
    have nextRc := plus_one (x := rc) (by omega)
    let k := i+d.val+1
    have greater : i < k := by unfold k; omega
    have pos : (p + (d+1)*3).val = base + k*3 := by unfold k; omega
    obtain ⟨max, j, xs, index, le, len, bounds, order, replay⟩ :=
      ih (checked.sub (by omega) (by omega)) (by omega) pos (by omega)
    have atKey := record_key record pos
    refine ⟨max, j, k :: xs, index, by omega, by simp [len], ?_, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨greater, le, atKey⟩
      obtain ⟨lo, hi, id⟩ := bounds l hl
      exact ⟨by omega, hi, id⟩
    · exact List.pairwise_cons.mpr ⟨fun l hl => (bounds l hl).1, order⟩
    intro s
    refine .cons (record_access record pos (by simp [update])) ?_
    rw [atKey, overwrite]
    exact replay s

/-- The slack ties the increasing chain to the actual input interval.
The output record contains the final value at this same key. -/
theorem group_path (group : Group H start edge key rc out endRc r)
    (checked : Checked H rc.val (endRc.val+1)) (room : rc.val+1+r < PRIME)
    (first : start.val < 2^64) (last : edge.val + 1 = start.val + n*3)
    (steps : r < 2^64) :
    ∃ xs z, xs.length = r+1 ∧ (∀ i ∈ xs, i < n ∧ keyAt H start.val i = key) ∧
      Stable H start.val xs ∧ Record H out key 0 z ∧
      ∀ s : State, s key = 0 → Replay H start.val s xs (update s key z) := by
  have eq := group_advance group room
  obtain ⟨idx, x, q, z, slack, hi, record, trail, hs, bound, res⟩ := group
  have small := checked _ (Nat.le_refl _) (by omega) _ hi
  have sd := checked _ (by omega) (by omega) _ hs
  have pos := advance (p := start) small (by omega)
  have nextRc := plus_one (x := rc) (by omega)
  obtain ⟨qBound, j, ys, index, le, len, bounds, order, replay⟩ :=
    trail_path trail (checked.sub (by omega) (by omega)) (by omega) pos (by omega)
  have edgeEq : edge.val = slack.val + q.val := by
    rw [bound, Felt.val_add_of_lt (by have := PRIME_eq; omega)]
  have hj : j < n := by omega
  have id := record_key record pos
  refine ⟨idx.val :: ys, z, by simp [len], ?_, ?_, res, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨by omega, id⟩
    obtain ⟨_, h, k⟩ := bounds i hi
    exact ⟨by omega, k⟩
  · unfold Stable
    refine List.pairwise_cons.mpr ⟨fun i hi _ => (bounds i hi).1, ?_⟩
    apply List.Pairwise.imp _ order
    intro i j h _
    exact h
  intro s h
  refine .cons (record_access record pos h) ?_
  rw [id]
  exact replay s

end HairyCairoSpec.Refine.Squash
