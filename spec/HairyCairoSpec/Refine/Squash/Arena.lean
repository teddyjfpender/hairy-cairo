import HairyCairoSpec.Refine.Squash.Summary

/-! # Segment binding and the map-level dictionary theorem

The arena interface supplies canonical counters and the info slot whose
index the squash stored. It is not enough to know that a slot ends at the
dictionary pointer: in a flat heap the empty segments right after a
dictionary also start and end at its end pointer. It gives no
claim about keys, reads, updates, the RC index or the output records.
The actual RC interval is the only builtin assumption for ordering.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary

/-- Among the first `count` info slots, a nonempty segment that ends at
`last` starts at `start`, unless `start` is itself an empty segment
(`start = last`). Empty segments (`x = last`) may end there too. -/
def Alone (H : Heap) (info count last start : Felt) : Prop :=
  ∀ i x, i < count.val → H (info.val + i*3 + 1) = some last →
    H (info.val + i*3) = some x → x = start ∨ x = last ∨ start = last

/-- Conditions supplied by the runner for the arena. `start` is the start
of the info slot whose index the squash stored at `rc`, and a second
nonempty segment with the same end does not exist (`Alone`).

A relocated heap cannot say more. If that slot is empty (`start = last`), a
nonempty segment may end at the same address, and nothing here excludes
that the squashed dictionary was that one. The unrelocated run tells them
apart (`dictionary_squash` in `tools/check_contracts.py`). -/
def Registered (H : Heap) (rc arena last start : Felt) : Prop :=
  ∃ info count closed index : Felt,
    H (arena.val-3) = some info ∧ H (arena.val-2) = some count ∧ H (arena.val-1) = some closed ∧
    info.val < 2^64 ∧ count.val < 2^64 ∧ closed.val < count.val ∧
    H rc.val = some index ∧ H (info.val + index.val*3) = some start ∧
    Alone H info count last start

/-- A stronger link: every info slot that ends at `last` starts at `start`. Here no
index is needed, because an end pointer names one start. A run with empty
segments next to each other need not have it. A table that the wrapper's check
accepted does (`WriteOnce.Arena.Log.validated`), and `Pinned.registered` gives
`Registered` at every squash. -/
def Pinned (H : Heap) (arena last start : Felt) : Prop :=
  ∃ info count closed : Felt,
    H (arena.val-3) = some info ∧ H (arena.val-2) = some count ∧ H (arena.val-1) = some closed ∧
    info.val < 2^64 ∧ count.val < 2^64 ∧ closed.val < count.val ∧
    ∀ i, i < count.val → H (info.val + i*3 + 1) = some last →
      H (info.val + i*3) = some start

/-- The finalized arena entry and the exact incremented counter,
expressed at natural addresses. No other nonempty segment ends at `last`
unless the finalized one is empty (`Alone`). -/
def Indexed (H : Heap) (rc arena last start : Felt) : Prop :=
  ∃ info count closed index : Felt, Alone H info count last start ∧
    H (arena.val-3) = some info ∧ H (arena.val-2) = some count ∧ H (arena.val-1) = some closed ∧
    H arena.val = some info ∧ H (arena.val+1) = some count ∧ H (arena.val+2) = some (closed+1) ∧
    (closed+1).val = closed.val+1 ∧ closed.val+1 ≤ count.val ∧
    H rc.val = some index ∧ index.val < count.val ∧
    H (info.val + index.val*3) = some start ∧ H (info.val + index.val*3 + 1) = some last ∧
    H (info.val + index.val*3 + 2) = some closed

variable {H : Heap} {rc gas arena last start endRc endGas endArena out stop : Felt} {u : Usage}

/-- The slot a squash finalized, at natural addresses. -/
private theorem slot {actual info count : Felt} (record : Finalize H rc arena last actual)
    (hi' : H (arena.val-3) = some info) (hn' : H (arena.val-2) = some count)
    (base : info.val < 2^64) (valid : Checked H rc.val (rc.val+2)) :
    ∃ closed index : Felt, H (arena.val-1) = some closed ∧
      H arena.val = some info ∧ H (arena.val+1) = some count ∧ H (arena.val+2) = some (closed+1) ∧
      H rc.val = some index ∧ index.val < count.val ∧
      H (info.val + index.val*3) = some actual ∧ H (info.val + index.val*3 + 1) = some last ∧
      H (info.val + index.val*3 + 2) = some closed := by
  obtain ⟨_, _, closed, idx, gap, _, hi, hn, hc, io, no, co, hidx, hgap, neq, first, end', fin⟩ := record
  cases hi.symm.trans hi'
  cases hn.symm.trans hn'
  have idxSmall := valid rc.val (by omega) (by omega) idx hidx
  have gapSmall := valid _ (by omega) (by omega) gap hgap
  have prime := PRIME_eq
  have countEq : count.val = gap.val + idx.val + 1 := by
    rw [neq, Felt.val_add, Felt.val_add, show (1 : Felt).val = 1 by decide,
      Nat.mod_eq_of_lt (show gap.val + idx.val < PRIME by omega), Nat.mod_eq_of_lt (by omega)]
  have index : idx.val < count.val := by omega
  have address : (info+idx*3).val = info.val + idx.val*3 := by
    rw [Felt.val_add, Felt.val_mul, show (3 : Felt).val = 3 by decide,
      Nat.mod_eq_of_lt (show idx.val*3 < PRIME by omega), Nat.mod_eq_of_lt (by omega)]
  rw [address] at first end' fin
  exact ⟨closed, idx, hc, io, no, co, hidx, index, first, end', fin⟩

private theorem indexed {actual : Felt}
    (record : Finalize H rc arena last actual) (link : Registered H rc arena last start)
    (valid : Checked H rc.val (rc.val+2)) :
    actual = start ∧ Indexed H rc arena last start := by
  obtain ⟨info, count, closed, idx, hi, hn, hc, base, small, order, hidx, found, alone⟩ := link
  obtain ⟨_, _, hc', io, no, co, hidx', index, first, end', fin⟩ := slot record hi hn base valid
  cases hc.symm.trans hc'
  cases hidx.symm.trans hidx'
  have prime := PRIME_eq
  exact ⟨Option.some.inj (first.symm.trans found), _, _, _, _, alone, hi, hn, hc, io, no, co,
    plus_one (by omega), by omega, hidx, index, found, end', fin⟩

private theorem used {p : Felt} (core : Core H p start last endRc out stop u)
    (room : p.val + u.space < PRIME) :
    p.val ≤ endRc.val ∧ endRc.val ≤ p.val + u.space ∧ u.count ≤ u.space := by
  rcases core with ⟨_, rfl, _, rfl⟩ | ⟨_, _, _, q, v, init, groups, _, rfl⟩
  · simp [Usage.count]
  dsimp only [Usage.count] at *
  have next : p.val ≤ q.val ∧ q.val ≤ p.val + 1 := by
    rcases init with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · rw [plus_one (by omega)]; omega
    omega
  have h := groups_advance groups (by omega)
  unfold Usage.count at h
  omega

/-- Conditions on real addresses, the starting wallet and the actual
segment arena and RC span. No input history or sorted output premise. -/
structure Conditions (H : Heap) (rc gas arena last start endRc out : Felt) : Prop where
  /-- Starting range-check address. -/
  rcBound : rc.val < 2^64
  /-- Starting segment arena address. -/
  arenaBound : arena.val < 2^64
  /-- Canonical start of the dictionary input segment. -/
  inputBound : start.val < 2^64
  /-- Canonical output allocation. -/
  outputBound : out.val < 2^64
  /-- Gas is representable as a Cairo u128. -/
  gasBound : gas.val < 2^128
  /-- The arena identifies the registered dictionary segment. -/
  registered : Registered H rc arena last start
  /-- The range-check builtin validates every cell in the returned interval. -/
  valid : Checked H rc.val endRc.val

/-- A map-level result on the registered segment, exact gas credit,
real arena indexing and pointer advancement, and chronological history. -/
theorem trace_correct (trace : Trace H rc gas arena last endRc endGas endArena out stop u)
    (ok : Conditions H rc gas arena last start endRc out) :
    Indexed H rc arena last start ∧ rc.val + 2 ≤ endRc.val ∧ endArena.val = arena.val+3 ∧
    endGas.val = gas.val + u.repeated*4050 ∧ Correct H start last out stop u := by
  obtain ⟨bound, actual, v, final, core, refund, rfl, rfl⟩ := trace
  obtain ⟨rcBound, arenaBound, inputBound, outputBound, gasBound, link, valid⟩ := ok
  dsimp only at bound
  have prime := PRIME_eq
  have next := plus_two (x := rc) (by omega)
  have room : (rc+2).val + v.space < PRIME := by omega
  obtain ⟨lo, hi, size⟩ := used core room
  obtain ⟨rfl, arenaRecord⟩ := indexed final link (valid.sub (by omega) (by omega))
  have complete := core_summary core inputBound outputBound (by omega) room
    (valid.sub (by omega) (Nat.le_refl _))
  refine ⟨arenaRecord, by omega, plus_three (by omega), ?_, complete⟩
  unfold Usage.count at size
  rw [refund, Felt.val_add, Felt.val_mul, Felt.val_ofNat',
    show (4050 : Felt).val = 4050 by decide, Nat.mod_eq_of_lt (show v.repeated < PRIME by omega),
    Nat.mod_eq_of_lt (show v.repeated*4050 < PRIME by omega), Nat.mod_eq_of_lt (by omega)]

/-- A squash consumes at least the two cells of its table index. -/
theorem trace_forward (trace : Trace H rc gas arena last endRc endGas endArena out stop u)
    (rcBound : rc.val < 2^64) : rc.val + 2 ≤ endRc.val := by
  obtain ⟨bound, _, v, _, core, _, _, rfl⟩ := trace
  dsimp only at bound
  have prime := PRIME_eq
  have next := plus_two (x := rc) (by omega)
  have room : (rc+2).val + v.space < PRIME := by omega
  have := (used core room).1
  omega

/-- An end pointer that names one start gives the link at the index the squash stored. -/
theorem Pinned.registered (link : Pinned H arena last start)
    (trace : Trace H rc gas arena last endRc endGas endArena out stop u)
    (rcBound : rc.val < 2^64) (valid : Checked H rc.val endRc.val) : Registered H rc arena last start := by
  have far := trace_forward trace rcBound
  obtain ⟨_, _, _, final, _⟩ := trace
  obtain ⟨info, count, closed, hi, hn, hc, base, small, order, ident⟩ := link
  obtain ⟨_, idx, -, -, -, -, hidx, index, -, end', -⟩ :=
    slot final hi hn base (valid.sub (Nat.le_refl _) far)
  refine ⟨info, count, closed, idx, hi, hn, hc, base, small, order, hidx, ident _ index end',
    fun i x inside found hs => ?_⟩
  rw [ident i inside found] at hs
  exact .inl (Option.some.inj hs).symm

/-- The accesses of a squashed dictionary, from the arena link of its own
start. The gas counter and the arena address play no part. -/
theorem trace_history (trace : Trace H rc gas arena last endRc endGas endArena out stop u)
    (rcBound : rc.val < 2^64) (inputBound : start.val < 2^64) (outputBound : out.val < 2^64)
    (link : Registered H rc arena last start) (valid : Checked H rc.val endRc.val) :
    Correct H start last out stop u := by
  obtain ⟨bound, actual, v, final, core, _, _, rfl⟩ := trace
  dsimp only at bound
  have prime := PRIME_eq
  have next := plus_two (x := rc) (by omega)
  have room : (rc+2).val + v.space < PRIME := by omega
  obtain ⟨lo, _, _⟩ := used core room
  obtain ⟨rfl, _⟩ := indexed final link (valid.sub (by omega) (by omega))
  have complete := core_summary core inputBound outputBound (by omega) room
    (valid.sub (by omega) (Nat.le_refl _))
  exact complete

/-- Every index of the checked interval supplies the two adjacent
prefixes required by the separate entry-get and entry-finalize proofs. -/
private theorem history_prefix {n i : Nat} {state : State}
    (history : History H start.val n state) (prior : i ≤ n) :
    ∃ before, History H start.val i before := by
  induction history with
  | empty =>
    have : i = 0 := by omega
    subst i
    exact ⟨_, .empty⟩
  | @next j s k v prev read write ih =>
    by_cases same : i = j+1
    · subst i; exact ⟨_, .next prev read write⟩
    exact ih (by omega)

theorem contract_at {i : Nat} (correct : Correct H start last out stop u) (inside : i < u.count) :
    ∃ s t, Contract H (start.val + i*3) (start.val + i*3 + 3) s t := by
  obtain ⟨_, _, state, _, history, _⟩ := correct
  obtain ⟨s, a⟩ := history_prefix (i := i) history (by omega)
  obtain ⟨t, b⟩ := history_prefix (i := i+1) history (by omega)
  exact ⟨s, t, _, i, rfl, rfl, a, b⟩

/-- The user-facing theorem starts at the actual Sierra relation.
The trace also discloses how many accesses and distinct keys occurred. -/
theorem dict_squash_correct
    (result : (dictSquash H).rel 0 [[rc], [gas], [arena], [last]]
      [[endRc], [endGas], [endArena], [out, stop]])
    (ok : Conditions H rc gas arena last start endRc out) :
    ∃ u, Trace H rc gas arena last endRc endGas endArena out stop u ∧
      Indexed H rc arena last start ∧ rc.val + 2 ≤ endRc.val ∧ endArena.val = arena.val+3 ∧
      endGas.val = gas.val + u.repeated*4050 ∧ Correct H start last out stop u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, u, vs, ws, trace⟩ := result
  cases vs
  cases ws
  exact ⟨u, trace, trace_correct trace ok⟩

end HairyCairoSpec.Refine.Squash
