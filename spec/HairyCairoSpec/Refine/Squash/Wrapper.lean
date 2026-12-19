import HairyCairoSpec.Refine.Squash.Group

/-! # Array bounds, allocation and the arena wrapper

The three return cells of the inner procedure are the final range-check
pointer, the end of the output array and its start. The wrapper uses
their difference and the original input length to compute the refund.
Cancellation in the Cairo field identifies the quotient by three.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm HairyCairoSpec.Sierra.Dictionary

variable {w : Walk} {n f : Nat}

private theorem first_key (h : Layout w) (run : w.At n 57 (f+10) (f+5)) :
    ∃ m, n = m + (if get w.mem (f+7) = 0 then 4 else 2) ∧
      ((get w.mem (f+7) = 0 ∧ w.mem (get w.mem f).val = some (get w.mem (f+6)) ∧
        get w.mem (f+10) = get w.mem f + 1) ∨
       (get w.mem (f+7) ≠ 0 ∧ get w.mem (f+10) = get w.mem f)) ∧ w.At m 65 (f+11) (f+5) := by
  obtain ⟨_, rfl, (⟨small, x⟩ | ⟨big, x⟩)⟩ := h.split57 run
  · obtain ⟨_, rfl, e, y⟩ := h.move59 x
    obtain ⟨m, rfl, z⟩ := h.jump62 y
    simp only [part59, Facts, Rhs.Fact, Slot.pos, Nat.add_zero, int1] at e
    exact ⟨m, by rw [ite_eq_left small], .inl ⟨small, Walk.atGet e.1, e.2.1⟩, z⟩
  obtain ⟨m, rfl, e, y⟩ := h.move64 x
  simp only [part64, Facts, Rhs.Fact, Slot.pos, Nat.add_zero] at e
  exact ⟨m, by rw [ite_eq_right big], .inr ⟨big, e.1⟩, y⟩

theorem Layout.core {ret caller : Nat} (h : Layout w) (saved : w.Saved (f+5) ret caller)
    (small : caller < 2 ^ 64) (run : w.At n 46 (f+5) (f+5)) :
    ∃ m b u, n = m + u.steps ∧ b = f + 2 + u.space ∧
      Core w.mem (get w.mem f) (get w.mem (f+1)) (get w.mem (f+2))
        (get w.mem b) (get w.mem (b+2)) (get w.mem (b+1)) u ∧ w.At m ret (b+3) caller := by
  have frame := Walk.bound run (by rw [h.size]; decide)
  obtain ⟨_, rfl, e, x⟩ := h.move46 run
  simp only [part46, Facts, Rhs.Fact, Slot.pos] at e
  obtain ⟨_, rfl, y⟩ := Walk.reserve (h.atPC 47) (by decide) x
  obtain ⟨_, rfl, (⟨zero, z⟩ | ⟨nz, z⟩)⟩ := h.split49 (a := f) y
  · obtain ⟨_, rfl, eqs, t⟩ := h.move51 z
    obtain ⟨m, rfl, done⟩ := Walk.pop (h.atPC 54) saved small t
    simp only [part51, Facts, Rhs.Fact, Slot.pos, Nat.add_zero] at eqs
    obtain ⟨rc, endPtr, ptr, _⟩ := eqs
    refine ⟨m, f+9, ⟨0, 0, 7, 7⟩, rfl, rfl, .inl ⟨?_, rc, ptr.trans endPtr.symm, rfl⟩, done⟩
    rw [e.1, zero, Fin.zero_add]
  obtain ⟨_, rfl, size, t⟩ := h.move55 z
  obtain ⟨_, count, first, t'⟩ := first_key h t
  obtain ⟨_, rfl, eqs, before⟩ := h.move65 t'
  obtain ⟨_, rfl, link, call⟩ := h.call72 before
  obtain ⟨_, b, u, steps, height, groups, used, after⟩ :=
    h.inner (f := f+10) link frame call
  obtain ⟨_, rfl, out, last⟩ := h.move74 after
  obtain ⟨m, rfl, back⟩ := Walk.pop (h.atPC 75) saved small last
  simp only [part55, part65, part74, Facts, Rhs.Fact, Slot.pos, int1, int3] at size eqs out
  obtain ⟨start, stop, key, len, result, big, _⟩ := eqs
  have e12 : get w.mem (f+12) = get w.mem (f+2) - 1 := by rw [stop, Felt.add_sub_cancel]
  change Groups _ (get w.mem (f+11)) (get w.mem (f+12)) (get w.mem (f+16))
    _ (get w.mem (f+15)) (get w.mem (f+13)) _ _ _ at groups
  rw [start, e12, big, key, result, ← out.1] at groups
  change get w.mem (f+14) = _ at used
  have nonempty : get w.mem (f+1) ≠ get w.mem (f+2) := by
    intro q
    apply nz
    apply CairoPrime.add_cancel (z := get w.mem (f+1))
    rw [← e.1, Fin.zero_add, q]
  refine ⟨m, b, {u with steps := u.steps + (if get w.mem (f+7) = 0 then 17 else 15), space := u.space+15},
    ?_, ?_, .inr ⟨nonempty, _, _, _, u, first, groups, ?_, rfl⟩, back⟩
  · dsimp
    by_cases flag : get w.mem (f+7) = 0 <;> simp only [flag, ↓reduceIte] at count ⊢ <;> omega
  · dsimp; omega
  rw [e.1, size.1, ← len, used]

theorem groups_length {H : Memory} {start limit big rc p key endRc q : Felt} {u : Usage}
    (h : Groups H start limit big rc p key endRc q u) :
    q = Felt.ofNat' u.keys * 3 + p := by
  induction h with
  | last => simp only [Usage.last, nat1]; grind
  | more _ _ _ ih => simp only [Usage.push, natAdd, nat1]; grind

theorem core_lengths {H : Memory} {rc start last endRc p q : Felt} {u : Usage}
    (h : Core H rc start last endRc p q u) :
    last = Felt.ofNat' u.count * 3 + start ∧ q = Felt.ofNat' u.keys * 3 + p := by
  rcases h with ⟨rfl, _, rfl, rfl⟩ | ⟨_, _, _, _, v, _, groups, eq, rfl⟩
  · simp only [Usage.count, Nat.zero_add, nat0]; grind
  exact ⟨eq, groups_length (u := v) groups⟩

private theorem refund {H : Memory} {rc start last endRc p q diff len delta count : Felt}
    {u : Usage} (h : Core H rc start last endRc p q u)
    (size : last = len + start) (e : q = diff + p) (d : len = delta + diff)
    (scale : delta = count * 3) : count = Felt.ofNat' u.repeated := by
  obtain ⟨total, endPtr⟩ := core_lengths h
  have a := CairoPrime.add_cancel (size.symm.trans total)
  have b := CairoPrime.add_cancel (e.symm.trans endPtr)
  rw [d, b, scale, Usage.count, natAdd] at a
  apply CairoPrime.mul_cancel (x := 3) (by decide)
  grind

/-- The fixed wrapper checks arena metadata, calls the array processor
and computes both the refund and the returned pointer tuple. -/
theorem Layout.destruct {ret caller : Nat} (h : Layout w) (saved : w.Saved (f+6) ret caller)
    (small : caller < 2 ^ 64) (run : w.At n 8 (f+6) (f+6)) :
    ∃ m p u, n + 6 = m + u.steps ∧ p + 5 = f + u.space ∧
      Trace w.mem (get w.mem f) (get w.mem (f+1)) (get w.mem (f+2)) (get w.mem (f+3))
        (get w.mem p) (get w.mem (p+1)) (get w.mem (p+2)) (get w.mem (p+3))
        (get w.mem (p+4)) u ∧ w.At m ret (p+5) caller := by
  have frame := Walk.bound run (by rw [h.size]; decide)
  obtain ⟨_, rfl, e, before⟩ := h.move8 run
  obtain ⟨_, rfl, link, call⟩ := h.call31 before
  obtain ⟨_, b, u, steps, height, core, after⟩ := h.core (f := f+16) link frame call
  obtain ⟨_, rfl, e', last⟩ := h.move33 after
  have bound := Walk.bound last (by rw [h.size]; decide)
  obtain ⟨m, rfl, done⟩ := Walk.pop (h.atPC 45) saved small last
  simp only [part8, part33, Facts, Rhs.Fact, Slot.pos, Nat.add_zero, int1, int2, int3,
    show Felt.ofInt 4050 = 4050 by decide] at e e'
  obtain ⟨⟨pos, info⟩, ⟨_, count⟩, ⟨_, closed⟩, idx, dec, sum, gap, scale, addr, a₂, a₁,
    nextInfo, nextCount, add, nextClosed, rc, start, stop, size, _⟩ := e
  obtain ⟨q, d, mul, refundGas, rcOut, gasOut, arenaOut, first, endPtr, _⟩ := e'
  have final : Finalize w.mem (get w.mem f) (get w.mem (f+2)) (get w.mem (f+3))
      (get w.mem (f+17)) := by
    rw [addr, scale] at start a₁ a₂
    rw [add] at nextClosed
    exact ⟨_, _, _, _, _, pos, Walk.atGet info, Walk.atGet count, Walk.atGet closed,
      Walk.atGet nextInfo, Walk.atGet nextCount, Walk.atGet nextClosed, Walk.atGet idx,
      Walk.atGet gap, by rw [dec, sum], Walk.atGet start, Walk.atGet a₁, Walk.atGet a₂⟩
  change Core _ _ (get w.mem (f+17)) (get w.mem (f+18)) _ _ _ _ at core
  rw [stop, rc] at core
  have times := refund core size q d mul
  rw [refundGas, times] at gasOut
  refine ⟨m, b+7, { u with steps := u.steps + 36, space := u.space + 30 },
    ?_, ?_, ⟨by dsimp; omega, _, u, final, ?_, gasOut, arenaOut, rfl⟩, done⟩
  · dsimp; omega
  · dsimp; omega
  change Core _ _ _ _ _ (get w.mem (b+10)) (get w.mem (b+11)) _
  rw [rcOut, first, endPtr]
  exact core

end HairyCairoSpec.Refine.Squash
