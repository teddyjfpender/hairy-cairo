import HairyCairoSpec.Refine.Squash.Compare

/-! # Repeated accesses and recursion over distinct keys

The induction parameter is the number of *actual remaining VM steps*.
Neither loop termination nor the number of iterations is supplied by a
hint. The two exit pointers, remaining-accesses equation and the AP and
step deltas are recovered from those iterations.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm HairyCairoSpec.Sierra.Dictionary

variable {w : Walk} {n a f : Nat}

/-- A live state at the loop body or its exit. -/
def Loop (w : Walk) (n a f : Nat) : Prop :=
  w.At n 91 (a+3) (f+9) ∨ w.At n 104 (a+3) (f+9)

theorem Layout.repeats (h : Layout w) (run : Loop w n a f) :
    ∃ m r b, n = m + 9*r ∧ b = a + 7*r ∧
      Trail w.mem (get w.mem (f+3))
        (get w.mem a) (get w.mem (a+1)) (get w.mem (a+2))
        (get w.mem b) (get w.mem (b+1)) (get w.mem (b+2)) r ∧
      w.At m 104 (b+3) (f+9) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rcases run with loop | done
    · obtain ⟨_, rfl, e, after⟩ := h.move91 loop
      obtain ⟨k, rfl, next⟩ := h.split102 after
      have more : Loop w k (a+7) f := next.elim (fun t => .inr t.2) (fun t => .inl t.2)
      obtain ⟨m, r, b, hn, hb, trail, stop⟩ := ih k (by omega) more
      simp only [part91, Facts, Rhs.Fact, Slot.pos, Nat.add_zero, int1, int3] at e
      obtain ⟨gap, d, scale, addr, prev, new, key, rc, _⟩ := e
      rw [scale, d] at addr
      refine ⟨m, r+1, b, by omega, by omega, ?_, stop⟩
      apply Trail.next (y := get w.mem (a+8)) (Walk.atGet gap)
      · rw [← addr]
        exact ⟨Walk.atGet key, Walk.atGet prev, Walk.atGet new⟩
      rw [← addr, ← rc]
      exact trail
    exact ⟨n, 0, a, rfl, rfl, .done, done⟩

theorem trail_rc {H : Memory} {key p v rc q z endRc : Felt} {r : Nat}
    (t : Trail H key p v rc q z endRc r) : endRc = rc + Felt.ofNat' r := by
  induction t with
  | done => rw [nat0, Fin.add_zero]
  | next _ _ _ ih => rw [ih, natAdd, nat1]; grind

/-- The current group is complete and its repetition count has been
deducted along with the first access. -/
theorem Layout.group (h : Layout w) (run : w.At n 76 (f+9) (f+9)) :
    ∃ m r b, n = m + 17 + 9*r ∧ b = f + 15 + 7*r ∧
      Group w.mem (get w.mem (f+1)) (get w.mem (f+2)) (get w.mem (f+3))
        (get w.mem f) (get w.mem (f+5)) (get w.mem (b+2)) r ∧
      get w.mem (f+4) = get w.mem (f+10) + Felt.ofNat' (r+1) ∧
      ((get w.mem (f+10) = 0 ∧ w.At m 111 (b+5) (f+9)) ∨
       (get w.mem (f+10) ≠ 0 ∧ w.At m 116 (b+5) (f+9))) := by
  obtain ⟨_, rfl, e, x⟩ := h.move76 run
  obtain ⟨k, rfl, start⟩ := h.split89 x
  have more : Loop w k (f+15) f := start.elim (fun t => .inl t.2) (fun t => .inr t.2)
  obtain ⟨_, r, b, hn, hb, trail, done⟩ := h.repeats more
  obtain ⟨_, rfl, e', y⟩ := h.move104 done
  obtain ⟨m, rfl, finish⟩ := h.split109 y
  simp only [part76, part104, Facts, Rhs.Fact, Slot.pos, Nat.add_zero, int0, int1, int3] at e e'
  obtain ⟨idx, d, addr, value, rc, key, out, prev, zero, z, _⟩ := e
  obtain ⟨last, slack, dist, res, debit, _⟩ := e'
  rw [z] at prev zero
  rw [d] at addr
  refine ⟨m, r, b, by omega, hb, ?_, ?_, finish⟩
  · refine ⟨_, get w.mem (f+16), get w.mem b, get w.mem (b+1), _,
      Walk.atGet idx, ?_, ?_, Walk.atGet slack, last,
      Walk.atGet out, Walk.atGet zero, Walk.atGet res⟩
    · rw [← addr]
      exact ⟨Walk.atGet key, Walk.atGet prev, Walk.atGet value⟩
    rw [← addr, ← rc]
    exact trail
  have advance := trail_rc trail
  change get w.mem (b+2) = get w.mem (f+17) + Felt.ofNat' r at advance
  rw [rc] at advance
  rw [debit, natAdd, nat1]
  have used : get w.mem (b+4) = Felt.ofNat' r + 1 := by
    apply CairoPrime.add_cancel (z := get w.mem f)
    rw [← dist, advance]
    grind
  rw [used]

/-- The return values are the output of the innermost frame. The
outer frames return those same two cells without copying them. -/
theorem Layout.inner {ret caller : Nat} (h : Layout w) (saved : w.Saved (f+9) ret caller)
    (small : caller < 2 ^ 64) (run : w.At n 76 (f+9) (f+9)) :
    ∃ m b u, n = m + u.steps ∧ b = f + 7 + u.space ∧
      Groups w.mem (get w.mem (f+1)) (get w.mem (f+2)) (get w.mem (f+6))
        (get w.mem f) (get w.mem (f+5)) (get w.mem (f+3))
        (get w.mem b) (get w.mem (b+1)) u ∧
      get w.mem (f+4) = Felt.ofNat' u.count ∧ w.At m ret (b+2) caller := by
  induction n using Nat.strongRecOn generalizing f ret caller with
  | ind n ih =>
    have frame := Walk.bound run (by rw [h.size]; decide)
    obtain ⟨k, r, a, hn, ha, group, debit, (⟨zero, x⟩ | ⟨_, x⟩)⟩ := h.group run
    · obtain ⟨_, rfl, e, y⟩ := h.move111 x
      obtain ⟨m, rfl, z⟩ := Walk.pop (h.atPC 115) saved small y
      simp only [part111, Facts, Rhs.Fact, Slot.pos, int1, int3] at e
      refine ⟨m, a+5, .last r, ?_, ?_, ?_, ?_, z⟩
      · simp only [Usage.last]; omega
      · simp only [Usage.last]; omega
      · change Groups _ _ _ _ _ _ _ _ (get w.mem (a+6)) _
        rw [e.1, e.2.1]
        exact .last group
      · rw [debit, zero, Fin.zero_add]
        simp [Usage.last, Usage.count, Nat.add_comm]
    obtain ⟨l, route, hl, aligned, y⟩ := h.compare x
    obtain ⟨_, rfl, e, z⟩ := h.move178 y
    obtain ⟨j, rfl, link, sub⟩ := h.call181 z
    obtain ⟨_, b, u, hj, hb, suffix, used, back⟩ := ih j (by omega) link frame sub
    obtain ⟨m, rfl, done⟩ := Walk.pop (h.atPC 183) saved small back
    obtain ⟨ord, start, last, key, remain⟩ := aligned
    simp only [part178, Facts, Rhs.Fact, Slot.pos, int3] at e
    rw [start, last, key, e.1, e.2.1] at suffix
    rw [remain] at used
    refine ⟨m, b, .push r route u, ?_, ?_, .more group ord suffix, ?_, done⟩
    · simp only [Usage.push]; omega
    · simp only [Usage.push]; omega
    rw [debit, used, ← natAdd]
    congr 1
    simp only [Usage.count, Usage.push]
    omega

end HairyCairoSpec.Refine.Squash
