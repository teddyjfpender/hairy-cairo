import HairyCairoSpec.Refine.ArenaCheck
import HairyCairoSpec.Refine.WriteOnce

/-! # What the arena check gives a program's dictionaries

The arena is a list of records. Each `felt252_dict_new` and each
`felt252_dict_squash` appends one, and the program passes the pointer on.
`Log` is that history: the starts in the order of allocation, and for each
squash the arena pointer it was given and the end pointer of the dictionary it
finished. Its steps are the relations `dictNew` and `dictSquash`, which the
registry proves from the code of the two libfuncs. The table index of a squash
is the prover's choice and appears nowhere in the log.

`Log.checked` combines a log with an accepted run of `arenaCheck`
(`Refine/ArenaCheck.lean`), in one memory of any content:

1. as many dictionaries were squashed as made (`complete`), and each table row
   was filled by exactly one squash;
2. the table rows are disjoint, in order, and no two starts are equal
   (`distinct`);
3. each dictionary was finished in its own row, and `Squash.Pinned` holds
   for its own start at the squash that finished it (`pinned`).
   `Squash.Pinned.registered` turns that into the link `Squash.Registered`.

The premises that are left, none of which speaks of the honest VM's segments:

* `Log`: the program passes one arena pointer from the wrapper's first record
  to the check, uses it only in these two libfuncs, and the pointer does not
  wrap in the field. The first two cells of each squash's range-check window
  hold values below `2^128` (the range-check builtin).
* `Paired`: each dictionary is squashed once, with a pointer that moved
  forward from its own start by whole records. This is what linear use of
  dictionary values gives. It is about the program and not about the prover.
* The table's address and the number of steps are below `2^64`.

`Refine/DictFlow.lean` and `Refine/DictRun.lean` derive `Log` and `Paired` for
every checked program. The loop, the range-check cells and the address bounds
stay premises (`Trust.ArenaCondition`).
-/

namespace HairyCairoSpec.Refine.WriteOnce.Arena

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary
open HairyCairoSpec.Refine.Squash (Checked Pinned)

/-! ## The history of the arena -/

/-- The arena records from the wrapper's first one up to the pointer `p`.
`starts` are the results of `felt252_dict_new`, in order. `ends` has the arena
pointer and the dictionary pointer of each `felt252_dict_squash`, in order.
The allocation is stated at the canonical address `p.val`: the relation
`dictNew` also admits the address `p.val + PRIME`, which no real memory has. -/
inductive Log (H : Heap) (info : Felt) : Felt → List Felt → List (Felt × Felt) → Prop where
  /-- The record the wrapper writes before the call. -/
  | init {p : Felt} : 3 ≤ p.val → H (p.val - 3) = some info → H (p.val - 2) = some 0 →
      H (p.val - 1) = some 0 → Log H info p [] []
  /-- A `felt252_dict_new`. -/
  | new {p info' count closed start : Felt} {starts : List Felt} {ends : List (Felt × Felt)} :
      Log H info p starts ends → p.val + 3 < PRIME → Allocation H p.val info' count closed start →
      Log H info (p + 3) (starts ++ [start]) ends
  /-- A `felt252_dict_squash`. -/
  | squash {p q rc gas last rc' gas' out stop : Felt} {starts : List Felt} {ends : List (Felt × Felt)} :
      Log H info p starts ends → p.val + 3 < PRIME → Checked H rc.val (rc.val + 2) →
      (dictSquash H).rel 0 [[rc], [gas], [p], [last]] [[rc'], [gas'], [q], [out, stop]] →
      Log H info q starts (ends ++ [(p, last)])

/-- Linear use of dictionary values: `fin d` is the squash that receives
dictionary `d`. No squash receives two, and the pointer it receives is `m`
records past the dictionary's own start. -/
structure Paired (starts : List Felt) (ends : List (Felt × Felt)) (fin : Nat → Nat) : Prop where
  /-- Every dictionary is squashed. -/
  range : ∀ d, d < starts.length → fin d < ends.length
  /-- No squash takes two dictionaries. -/
  once : ∀ d e, d < starts.length → e < starts.length → fin d = fin e → d = e
  /-- The pointer moved forward from the start by whole records. -/
  advance : ∀ d (hd : d < starts.length) (hf : fin d < ends.length),
    ∃ m, m < 2 ^ 64 ∧ ends[fin d].2 = starts[d] + Felt.ofNat' (m * 3)

variable {H : Heap} {info p : Felt} {starts : List Felt} {ends : List (Felt × Felt)}

private theorem three_val : (3 : Felt).val = 3 := by decide

private theorem ofNat_inj {i j : Nat} (hi : i < PRIME) (hj : j < PRIME) (e : Felt.ofNat' i = Felt.ofNat' j) :
    i = j := by
  have e := congrArg Fin.val e
  rwa [val_small hi, val_small hj] at e

/-- The last record of a log holds the table and the two counts. -/
theorem Log.last (h : Log H info p starts ends) :
    3 * (starts.length + ends.length) + 3 ≤ p.val ∧ H (p.val - 3) = some info ∧
      H (p.val - 2) = some (Felt.ofNat' starts.length) ∧ H (p.val - 1) = some (Felt.ofNat' ends.length) := by
  induction h with
  | init low hi hn hc => exact ⟨by simpa using low, hi, hn, hc⟩
  | @new p info' count closed start starts ends _ room alloc ih =>
    obtain ⟨low, hi, hn, hc⟩ := ih
    obtain ⟨-, hi', hn', hc', io, no, co, -⟩ := alloc
    cases hi.symm.trans hi'; cases hn.symm.trans hn'; cases hc.symm.trans hc'
    have next : (p + 3).val = p.val + 3 := Squash.plus_three room
    rw [next, List.length_append, List.length_singleton, ofNat'_add]
    refine ⟨by omega, by simpa using io, ?_, ?_⟩
    · rw [show p.val + 3 - 2 = p.val + 1 by omega, no]; rfl
    · rw [show p.val + 3 - 1 = p.val + 2 by omega, co]
  | @squash p q rc gas last rc' gas' out stop starts ends _ room _ rel ih =>
    obtain ⟨low, hi, hn, hc⟩ := ih
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, vs, ws, -, _, _, fin, -, -, rfl, -⟩ := rel
    cases vs; cases ws
    obtain ⟨info', count, closed, _, _, -, hi', hn', hc', io, no, co, -⟩ := fin
    cases hi.symm.trans hi'; cases hn.symm.trans hn'; cases hc.symm.trans hc'
    have next : (p + 3).val = p.val + 3 := Squash.plus_three room
    rw [next, List.length_append, List.length_singleton, ofNat'_add]
    refine ⟨by omega, by simpa using io, ?_, ?_⟩
    · rw [show p.val + 3 - 2 = p.val + 1 by omega, no]
    · rw [show p.val + 3 - 1 = p.val + 2 by omega, co]; rfl

private theorem slot_val {i n : Nat} (lt : i ≤ n) (fits : info.val + n * 3 < PRIME) :
    (info + Felt.ofNat' i * 3).val = info.val + i * 3 := by
  rw [Felt.val_add, Felt.val_mul, Felt.val_ofNat', three_val, Nat.mod_eq_of_lt (show i < PRIME by omega),
    Nat.mod_eq_of_lt (show i * 3 < PRIME by omega), Nat.mod_eq_of_lt (by omega)]

/-- Table row `d` starts at the pointer the `d`-th allocation returned. -/
theorem Log.slots (h : Log H info p starts ends) (fits : info.val + starts.length * 3 < PRIME) :
    ∀ d (hd : d < starts.length), H (info.val + d * 3) = some starts[d] := by
  induction h with
  | init => intro d hd; cases hd
  | @new p info' count closed start starts ends log room alloc ih =>
    intro d hd
    rw [List.length_append, List.length_singleton] at fits hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with lt | rfl
    · rw [List.getElem_append_left lt]; exact ih (by omega) d lt
    · obtain ⟨-, hi, hn, -⟩ := log.last
      obtain ⟨-, hi', hn', -, -, -, -, slot⟩ := alloc
      cases hi.symm.trans hi'; cases hn.symm.trans hn'
      rw [show Felt.ofInt 3 = 3 by decide, slot_val (Nat.le_succ _) fits] at slot
      simpa using slot
  | squash _ _ _ _ ih => exact ih fits

private theorem groups_count {s e flag rc out key q stop : Felt} {u : Usage}
    (h : Groups H s e flag rc out key q stop u) : u.count ≤ u.space := by
  induction h with
  | last => simp only [Usage.count, Usage.last]; omega
  | more _ _ _ ih => simp only [Usage.count, Usage.push] at *; omega

/-- A squash reads forward from the start it looked up. -/
private theorem core_forward {rc s e q out stop : Felt} {u : Usage} (h : Core H rc s e q out stop u)
    (small : u.space < 2 ^ 64) : ∃ c, c < 2 ^ 64 ∧ e = s + Felt.ofNat' (c * 3) := by
  rcases h with ⟨rfl, -⟩ | ⟨-, _, _, _, v, _, groups, hl, rfl⟩
  · exact ⟨0, by decide, by rw [Nat.zero_mul, add_zero']⟩
  · refine ⟨v.count, ?_, ?_⟩
    · have := groups_count groups
      simp only at small
      omega
    · have e : Felt.ofNat' v.count * 3 = Felt.ofNat' (v.count * 3) := by
        apply Fin.ext
        rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', three_val, Nat.mod_mul_mod]
      rw [hl, e]
      grind

/-- Each squash filled some row below the count: its end, a third cell that
names the squash, and a start from which it read forward. -/
theorem Log.closes (h : Log H info p starts ends) (fits : info.val + starts.length * 3 < PRIME) :
    ∀ k (hk : k < ends.length), ∃ i s c, i < starts.length ∧ H (info.val + i * 3) = some s ∧
      H (info.val + i * 3 + 1) = some ends[k].2 ∧ H (info.val + i * 3 + 2) = some (Felt.ofNat' k) ∧
      c < 2 ^ 64 ∧ ends[k].2 = s + Felt.ofNat' (c * 3) := by
  induction h with
  | init => intro k hk; cases hk
  | new _ _ _ ih =>
    intro k hk
    rw [List.length_append, List.length_singleton] at fits
    obtain ⟨i, s, c, lt, rest⟩ := ih (by omega) k hk
    exact ⟨i, s, c, by rw [List.length_append, List.length_singleton]; omega, rest⟩
  | @squash p q rc gas last rc' gas' out stop starts ends log room valid rel ih =>
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [List.getElem_append_left lt]; exact ih fits k lt
    · obtain ⟨-, hi, hn, hc⟩ := log.last
      obtain ⟨-, _, _, _, _, _, _, _, _, _, _, vs, ws, space, s, v, fin, core, -, -, rfl⟩ := rel
      cases vs; cases ws
      obtain ⟨info', count, closed, idx, gap, -, hi', hn', hc', -, -, -, hidx, hgap, neq, hs, he, hf⟩ := fin
      cases hi.symm.trans hi'; cases hn.symm.trans hn'; cases hc.symm.trans hc'
      have idxSmall := valid rc.val (by omega) (by omega) idx hidx
      have gapSmall := valid _ (by omega) (by omega) gap hgap
      have prime := PRIME_eq
      have total : starts.length = gap.val + idx.val + 1 := by
        have e := congrArg Fin.val neq
        rwa [val_small (by omega), Felt.val_add, Felt.val_add, show (1 : Felt).val = 1 by decide,
          Nat.mod_eq_of_lt (show gap.val + idx.val < PRIME by omega), Nat.mod_eq_of_lt (by omega)] at e
      have address := slot_val (info := info) (show idx.val ≤ starts.length by omega) fits
      rw [show Felt.ofNat' idx.val = idx from Fin.ext (val_small idx.isLt)] at address
      rw [address] at hs he hf
      obtain ⟨c, hc, eq⟩ := core_forward core (by simp only at space; omega)
      exact ⟨idx.val, s, c, by omega, hs, by simpa using he, by simpa using hf, hc, by simpa using eq⟩

/-! ## Counting -/

private theorem pigeon : ∀ {n k : Nat} {f : Nat → Nat}, (∀ j, j < k → f j < n) →
    (∀ i j, i < k → j < k → f i = f j → i = j) → k ≤ n
  | _, 0, _, _, _ => Nat.zero_le _
  | 0, k + 1, _, lt, _ => absurd (lt 0 (Nat.succ_pos _)) (Nat.not_lt_zero _)
  | n + 1, k + 1, f, lt, inj => by
    refine Nat.succ_le_succ (pigeon (n := n) (k := k) (f := fun j => if f j = n then f k else f j) ?_ ?_)
    · intro j hj
      have := lt j (by omega); have := lt k (by omega)
      have := fun e => inj j k (by omega) (by omega) e
      split <;> omega
    · intro i j hi hj e
      have := fun e => inj i k (by omega) (by omega) e
      have := fun e => inj j k (by omega) (by omega) e
      have := fun e => inj i j (by omega) (by omega) e
      split at e <;> split at e <;> omega

/-- Distinct values below `n`, `n` of them, reach every number below `n`. -/
private theorem onto {n : Nat} {f : Nat → Nat} (lt : ∀ j, j < n → f j < n)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) {i : Nat} (hi : i < n) : ∃ j, j < n ∧ f j = i := by
  refine Classical.byContradiction fun none => ?_
  have miss : ∀ j, j < n → f j ≠ i := fun j hj e => none ⟨j, hj, e⟩
  have := pigeon (n := n) (k := n + 1) (f := fun j => if j = n then i else f j)
    (fun j hj => by
      split
      · exact hi
      · exact lt j (by omega))
    (fun a b ha hb e => by
      split at e <;> split at e
      · omega
      · exact absurd e.symm (miss b (by omega))
      · exact absurd e (miss a (by omega))
      · exact inj a b (by omega) (by omega) e)
  omega

/-- The row each squash filled. -/
private theorem Log.choice (h : Log H info p starts ends) (fits : info.val + starts.length * 3 < PRIME) :
    ∃ row : Nat → Nat, (∀ k (hk : k < ends.length), row k < starts.length ∧
      H (info.val + row k * 3 + 1) = some ends[k].2 ∧
      ∃ s c, H (info.val + row k * 3) = some s ∧ c < 2 ^ 64 ∧ ends[k].2 = s + Felt.ofNat' (c * 3)) ∧
      ∀ i j, i < ends.length → j < ends.length → row i = row j → i = j := by
  have all := h.closes fits
  have : ∀ k, ∃ i, ∀ hk : k < ends.length, i < starts.length ∧
      H (info.val + i * 3 + 1) = some ends[k].2 ∧ H (info.val + i * 3 + 2) = some (Felt.ofNat' k) ∧
      ∃ s c, H (info.val + i * 3) = some s ∧ c < 2 ^ 64 ∧ ends[k].2 = s + Felt.ofNat' (c * 3) := by
    intro k
    by_cases hk : k < ends.length
    · obtain ⟨i, s, c, lt, hs, he, hf, hc, eq⟩ := all k hk
      exact ⟨i, fun _ => ⟨lt, he, hf, s, c, hs, hc, eq⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  obtain ⟨row, spec⟩ := Classical.axiomOfChoice this
  refine ⟨row, fun k hk => ?_, fun i j hi hj e => ?_⟩
  · obtain ⟨lt, he, -, rest⟩ := spec k hk
    exact ⟨lt, he, rest⟩
  · obtain ⟨-, -, fi, -⟩ := spec i hi
    obtain ⟨-, -, fj, -⟩ := spec j hj
    rw [e, fj] at fi
    have := h.last.1
    have := p.isLt
    exact (ofNat_inj (by omega) (by omega) (Option.some.inj fi)).symm

/-- No more squashes than allocations, at every point of the run. -/
theorem Log.balanced (h : Log H info p starts ends) (fits : info.val + starts.length * 3 < PRIME) :
    ends.length ≤ starts.length := by
  obtain ⟨row, spec, inj⟩ := h.choice fits
  exact pigeon (fun k hk => (spec k hk).1) inj

/-- The arena record that squash `k` was given. -/
theorem Log.given (h : Log H info p starts ends) (fits : info.val + starts.length * 3 < PRIME) :
    ∀ k (hk : k < ends.length), ∃ count, k < count ∧ count ≤ starts.length ∧
      H (ends[k].1.val - 3) = some info ∧ H (ends[k].1.val - 2) = some (Felt.ofNat' count) ∧
      H (ends[k].1.val - 1) = some (Felt.ofNat' k) := by
  induction h with
  | init => intro k hk; cases hk
  | new _ _ _ ih =>
    intro k hk
    rw [List.length_append, List.length_singleton] at fits
    obtain ⟨count, lt, le, rest⟩ := ih (by omega) k hk
    exact ⟨count, lt, by rw [List.length_append]; omega, rest⟩
  | @squash p q rc gas last rc' gas' out stop starts ends log room valid rel ih =>
    intro k hk
    have le := (Log.squash log room valid rel).balanced fits
    rw [List.length_append, List.length_singleton] at hk le
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · rw [List.getElem_append_left lt]; exact ih fits k lt
    · obtain ⟨-, hi, hn, hc⟩ := log.last
      exact ⟨starts.length, le, Nat.le_refl _, by simpa using hi, by simpa using hn, by simpa using hc⟩

/-! ## Positions relative to the first start -/

/-- Distance from `z`, going up. -/
private def off (z x : Felt) : Nat := (x - z).val

private theorem off_add {z x : Felt} {j : Nat} (h : off z x + j < PRIME) :
    off z (x + Felt.ofNat' j) = off z x + j := by
  unfold off at *
  rw [show x + Felt.ofNat' j - z = (x - z) + Felt.ofNat' j by grind]
  exact Squash.plus_val h

/-- Chained rows that each read forward by less than `2^64` records cover less
than the field, measured from the first start. No bound on that start is
needed. -/
private theorem off_start {n : Nat} {st en : Nat → Felt} (small : n < 2 ^ 64)
    (row : ∀ i, i < n → ∃ c, c < 2 ^ 64 ∧ en i = st i + Felt.ofNat' (c * 3))
    (link : ∀ i, i + 1 < n → st (i + 1) = en i + 1) : ∀ i, i < n → off (st 0) (st i) ≤ i * 2 ^ 66
  | 0, _ => by simp [off, show st 0 - st 0 = 0 by grind]
  | i + 1, hi => by
    have prime := PRIME_eq
    have ih := off_start small row link i (by omega)
    obtain ⟨c, hc, e⟩ := row i (by omega)
    rw [link i hi, e, Felt.add_assoc', show (1 : Felt) = Felt.ofNat' 1 from rfl, ← ofNat'_add,
      off_add (by omega)]
    omega

/-! ## The theorem -/

/-- What the check and the log establish for `n` dictionaries. -/
structure Validated (H : Heap) (info : Felt) (starts : List Felt) (ends : List (Felt × Felt))
    (fin : Nat → Nat) : Prop where
  /-- Every dictionary made was squashed. -/
  complete : starts.length = ends.length
  /-- The table holds each dictionary's own start and own end in its own row. -/
  table : ∀ d (hd : d < starts.length) (hf : fin d < ends.length),
    H (info.val + d * 3) = some starts[d] ∧ H (info.val + d * 3 + 1) = some ends[fin d].2
  /-- No two dictionaries have one start. -/
  distinct : ∀ d e (hd : d < starts.length) (he : e < starts.length), starts[d] = starts[e] → d = e
  /-- **The arena link of each squash, to the dictionary's own start.** -/
  pinned : ∀ d (hd : d < starts.length) (hf : fin d < ends.length),
    Pinned H ends[fin d].1 ends[fin d].2 starts[d]
  /-- `Arena.Chained` holds of the table, with every row in order. -/
  chained : ∃ start stop : Nat → Nat, Chained start stop starts.length ∧
    (∀ i, i < starts.length → start i ≤ stop i) ∧
    ∀ d (hd : d < starts.length) (hf : fin d < ends.length),
      start d = (starts[d] - starts[0]).val ∧ stop d = (ends[fin d].2 - starts[0]).val

/-- With the arena link, the squash of dictionary `d` proves that the records
from its own start to its end are one consistent access history, and that the
output is its summary (`Squash.dict_squash_correct`). The other conditions are
bounds on addresses and the range-check builtin. -/
theorem Validated.squashed {fin : Nat → Nat} (v : Validated H info starts ends fin) {d : Nat}
    (hd : d < starts.length) (hf : fin d < ends.length) {rc gas rc' gas' q out stop : Felt}
    (rel : (dictSquash H).rel 0 [[rc], [gas], [ends[fin d].1], [ends[fin d].2]] [[rc'], [gas'], [q], [out, stop]])
    (rcBound : rc.val < 2 ^ 64) (arenaBound : ends[fin d].1.val < 2 ^ 64) (inputBound : starts[d].val < 2 ^ 64)
    (outputBound : out.val < 2 ^ 64) (gasBound : gas.val < 2 ^ 128) (valid : Checked H rc.val rc'.val) :
    ∃ u, Squash.Correct H starts[d] ends[fin d].2 out stop u := by
  obtain ⟨-, _, _, _, _, _, _, _, _, _, u, vs, ws, trace⟩ := rel
  cases vs; cases ws
  have link := (v.pinned d hd hf).registered trace rcBound valid
  exact ⟨u, (Squash.trace_correct trace
    ⟨rcBound, arenaBound, inputBound, outputBound, gasBound, link, valid⟩).2.2.2.2⟩

/-- The table theorem, from the links the check proves. -/
theorem Log.validated {fin : Nat → Nat} (log : Log H info p starts ends) (paired : Paired starts ends fin)
    (small : starts.length < 2 ^ 64) (low : info.val < 2 ^ 64) (equal : starts.length = ends.length)
    (link : ∀ i, i + 1 < starts.length → ∃ e, H (info.val + i * 3 + 1) = some e ∧
      H (info.val + (i + 1) * 3) = some (e + 1)) : Validated H info starts ends fin := by
  have prime := PRIME_eq
  have fits : info.val + starts.length * 3 < PRIME := by omega
  obtain ⟨row, spec, inj⟩ := log.choice fits
  have slots := log.slots fits
  obtain ⟨n, hn⟩ : ∃ n, n = starts.length := ⟨_, rfl⟩
  rw [← hn] at small equal link fits
  -- Every row is filled, so every row reads forward.
  let st : Nat → Felt := fun i => (H (info.val + i * 3)).getD 0
  let en : Nat → Felt := fun i => (H (info.val + i * 3 + 1)).getD 0
  have hst : ∀ d (hd : d < starts.length), st d = starts[d] := fun d hd => by
    simp [st, slots d hd]
  have hen : ∀ k (hk : k < ends.length), en (row k) = ends[k].2 := fun k hk => by
    simp [en, (spec k hk).2.1]
  have filled : ∀ i, i < n → ∃ k, k < ends.length ∧ row k = i := fun i hi => by
    obtain ⟨k, hk, e⟩ := onto (n := n) (f := row) (fun j hj => hn ▸ (spec j (by omega)).1)
      (fun a b ha hb => inj a b (by omega) (by omega)) hi
    exact ⟨k, by omega, e⟩
  have forward : ∀ i, i < n → ∃ c, c < 2 ^ 64 ∧ en i = st i + Felt.ofNat' (c * 3) := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := filled i hi
    obtain ⟨-, he, s, c, hs, hc, eq⟩ := spec k hk
    exact ⟨c, hc, by simp [en, st, he, hs, eq]⟩
  have linked : ∀ i, i + 1 < n → st (i + 1) = en i + 1 := fun i hi => by
    obtain ⟨e, he, hs⟩ := link i hi
    simp [st, en, he, hs]
  have bound := off_start small forward linked
  have reach : ∀ i m, i < n → m < 2 ^ 64 →
      off (st 0) (st i + Felt.ofNat' (m * 3)) = off (st 0) (st i) + m * 3 := fun i m hi hm => by
    have := bound i hi
    exact off_add (by omega)
  have fwd : ∀ i, i < n → off (st 0) (st i) ≤ off (st 0) (en i) := fun i hi => by
    obtain ⟨c, hc, e⟩ := forward i hi
    rw [e, reach i c hi hc]; omega
  have chain : Chained (fun i => off (st 0) (st i)) (fun i => off (st 0) (en i)) n := fun i hi => by
    obtain ⟨c, hc, e⟩ := forward i (by omega)
    have := bound i (by omega)
    show off (st 0) (st (i + 1)) = off (st 0) (en i) + 1
    rw [linked i hi, show (1 : Felt) = Felt.ofNat' 1 from rfl]
    exact off_add (by rw [e, reach i c (by omega) hc]; omega)
  have own := chain.own (slot := fun d => row (fin d)) fwd
    (fun d hd => hn ▸ (spec _ (paired.range d (by omega))).1)
    (fun d e hd he eq => paired.once d e (by omega) (by omega)
      (inj _ _ (paired.range d (by omega)) (paired.range e (by omega)) eq))
    (fun d hd => by
      have hf := paired.range d (by omega)
      obtain ⟨m, hm, e⟩ := paired.advance d (by omega) hf
      show off (st 0) (st d) ≤ off (st 0) (en (row (fin d)))
      rw [hen _ hf, e, ← hst d (by omega), reach d m hd hm]
      omega)
  have ends_at : ∀ d (hd : d < n) (hf : fin d < ends.length), en d = ends[fin d].2 := fun d hd hf => by
    rw [← hen _ hf]; exact congrArg en (own d hd).symm
  have cell : ∀ d (hd : d < n) (hf : fin d < ends.length),
      H (info.val + d * 3 + 1) = some ends[fin d].2 := fun d hd hf => by
    have := (spec _ hf).2.1
    rwa [show row (fin d) = d from own d hd] at this
  refine ⟨by omega, fun d hd hf => ⟨slots d (by omega), cell d (by omega) hf⟩, fun d e hd he eq => ?_,
    fun d hd hf => ?_, _, _, by rw [← hn]; exact chain, by rw [← hn]; exact fwd, fun d hd hf => ?_⟩
  · rw [← hst d hd, ← hst e he] at eq
    rcases Nat.lt_trichotomy d e with lt | rfl | lt
    · have a := chain.lt fwd lt (by omega)
      have b := fwd d (by omega)
      simp only [eq] at a b; omega
    · rfl
    · have a := chain.lt fwd lt (by omega)
      have b := fwd e (by omega)
      simp only [eq] at a b; omega
  · obtain ⟨count, before, le, hi, hc, hk⟩ := log.given (by omega) _ hf
    have size : (Felt.ofNat' count).val = count := val_small (by omega)
    refine ⟨info, _, _, hi, hc, hk, low, by rw [size]; omega, ?_, fun i lt found => ?_⟩
    · rw [size, val_small (by omega)]; exact before
    · rw [size] at lt
      have same : en i = en d := by rw [ends_at d (by omega) hf]; simp [en, found]
      have : i = d := by
        rcases Nat.lt_trichotomy i d with l | e | l
        · have a := chain.lt fwd l (by omega)
          have b := fwd d (by omega)
          simp only [same] at a b; omega
        · exact e
        · have a := chain.lt fwd l (by omega)
          have b := fwd i (by omega)
          simp only [same] at a b; omega
      subst this
      exact slots i (by omega)
  · have first : st 0 = starts[0] := hst 0 (by omega)
    simp only [off, first, hst d hd, ends_at d (by omega) hf, and_self]

/-- **An accepted run through the wrapper's check ties each dictionary to its
own start**, in every memory. `s` is the state at the first word of the
check, `[ap - k]` the cell with the arena pointer the program returned, and
`log` the records from the wrapper's first one to that pointer. The table indices
of the squashes, and every address a hint returned, are arbitrary. -/
theorem Log.checked {mem : Memory} {info arena : Felt} {fin : Nat → Nat} {k : Int} {steps : Nat}
    {s u : Registers} (code : Loaded mem s.pc (wordsOf (arenaCheck k)))
    (valid : (arenaCheck k).all Instr.valid = true) (small : s.pc + 24 < 2 ^ 64)
    (run : RunIn mem (InRange s.pc 24) steps s u) (out : ¬InRange s.pc 24 u.pc) (short : steps < 2 ^ 64)
    (passed : CellRef.read mem s ⟨.ap, -k⟩ = some arena) (log : Log mem info arena starts ends)
    (low : info.val < 2 ^ 64) (paired : Paired starts ends fin) : Validated mem info starts ends fin := by
  have prime := PRIME_eq
  obtain ⟨arena', count, ha, -, hn, hc, -, -, sizes⟩ := arenaCheck_sound code valid small run out
  cases passed.symm.trans ha
  obtain ⟨room, hi, hn', hc'⟩ := log.last
  have := arena.isLt
  have cn : count = Felt.ofNat' starts.length := Option.some.inj (hn.symm.trans hn')
  have cc : count = Felt.ofNat' ends.length := Option.some.inj (hc.symm.trans hc')
  have equal : starts.length = ends.length := ofNat_inj (by omega) (by omega) (cn.symm.trans cc)
  have size : count.val = starts.length := by rw [cn, val_small (by omega)]
  rcases sizes with ⟨zero, -⟩ | ⟨-, eq, -, info', hi', links⟩
  · have : starts.length = 0 := by rw [← size, zero]; rfl
    exact log.validated paired (by omega) low equal fun i hi => by omega
  · cases hi.symm.trans hi'
    exact log.validated paired (by omega) low equal fun i hi =>
      links.rows (by omega) i (by omega)

end HairyCairoSpec.Refine.WriteOnce.Arena
