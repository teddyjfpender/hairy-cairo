import HairyCairoSpec.Gas.Squash
import HairyCairoSpec.Refine.Prefix
import HairyCairoSpec.Refine.Squash.Bounds
import HairyCairoSpec.Gas.Trace

/-! # The prepaid credit of a dictionary (opt-in arena contract, named)

Every `felt252_dict_entry_get` prepays the squash of one record at the price of a new key
(`recordCredit = 5020`: 46 steps and 6 range checks); `felt252_dict_squash` pays its data-dependent
work out of what was prepaid and refunds `4050` per repeated key. The ledger therefore needs to
know, at a squash, how many records were paid for.

**The credit is a function of the pointer.** A dictionary is one cell, its end pointer. The credit
of the pointer `d` is `recordCredit` per whole record between `d` and the start of the segment
holding it (`Arena.records`), where the segment starts are read from the segment arena's table in
the run's memory. No history is kept: allocation gives a pointer at a segment start (credit `0`,
`Arena.credit_new`), an access moves it by one record (at most one more credit,
`Arena.credit_next`), moves and calls leave it alone, and a squash finds exactly the credit of the
records it summarizes (`squash_paid`).

**SEGMENT-ARENA-VALIDATED.** The program does not check the table: which row a squash finalizes is
the prover's choice, and the program only checks that the row *ends* at the dictionary. A row with
an earlier start would summarize records nobody paid for and refund them. What excludes this is
the segment arena's validation, which runs outside the program. `ArenaHost` states it as a named
contract: `Arena.Valid` (every row's start is at most its end, and the next row starts one cell
after it) and, at every `felt252_dict_new` and `felt252_dict_squash` reached from the entry, the
row used is a row of that table. It is **not** an axiom and is never assumed globally: it is a
hypothesis of the whole-program theorem, required only when the composed program allocates,
accesses or squashes a dictionary, named in the receipt, and counted by the release gate only on an explicit
opt-in. It says nothing about keys, values, the number of records or gas.

`Arena.Valid` describes the table after that validation, which places each segment one cell after
the previous one. The pinned `cairo-lang-runner` does not run it: there a segment starts where the
previous one ends, so a run with two adjacent dictionary segments does not satisfy the contract
(`Arena.not_valid_of_adjacent`). `Trust/Qualify/Arena.lean` relates it to `Trust.ArenaFresh`.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Sierra (ExecSem RunContext dictNew dictSquash)
open HairyCairoSpec.Sierra.Dictionary
open HairyCairoSpec.Refine (Value Env PStmt Prefix)

/-- The receipt name of the assumption. -/
def arenaName : String := "SEGMENT-ARENA-VALIDATED"

/-- A segment arena's table: its address and the number of registered segments. -/
structure Arena where
  /-- First cell of the table; row `i` is at `info + 3 i`. -/
  info : Felt
  /-- Registered segments. -/
  size : Nat

namespace Arena

/-- Address of row `i`: its start cell, followed by its end cell. -/
def row (A : Arena) (i : Nat) : Nat := (A.info + Felt.ofNat' i * 3).val

/-- **The validated table**: consecutive, nonoverlapping segments. -/
structure Valid (A : Arena) (H : Sierra.Heap) : Prop where
  /-- Every row has a start and an end, in order. -/
  rows : ∀ i, i < A.size → ∃ s e : Felt, H (A.row i) = some s ∧ H (A.row i + 1) = some e ∧ s.val ≤ e.val
  /-- The next segment starts one cell after this one ends. -/
  next : ∀ i (e s : Felt), i + 1 < A.size → H (A.row i + 1) = some e → H (A.row (i + 1)) = some s →
    s.val = e.val + 1

/-- The last start at or below `d` among the first `n` rows (`0` if there is none). -/
def floor (A : Arena) (H : Sierra.Heap) (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => match H (A.row n) with
    | some s => if s.val ≤ d then max s.val (floor A H d n) else floor A H d n
    | none => floor A H d n

/-- Whole records between the start of the segment holding `d` and `d`. -/
def records (A : Arena) (H : Sierra.Heap) (d : Felt) : Nat := (d.val - A.floor H d.val A.size) / 3

variable {A : Arena} {H : Sierra.Heap}

theorem floor_le (d : Nat) : ∀ n, A.floor H d n ≤ d
  | 0 => Nat.zero_le _
  | n + 1 => by
    have := floor_le d n
    unfold floor
    split
    · split <;> omega
    · exact this

theorem floor_mono {d d' : Nat} (le : d ≤ d') : ∀ n, A.floor H d n ≤ A.floor H d' n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := floor_mono le n
    unfold floor
    split
    · split <;> split <;> omega
    · exact this

theorem le_floor {d i : Nat} {s : Felt} (hs : H (A.row i) = some s) (le : s.val ≤ d) :
    ∀ n, i < n → s.val ≤ A.floor H d n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    unfold floor
    by_cases e : i = n
    · subst e; simp only [hs, le, ↓reduceIte]; omega
    · have := le_floor hs le n (by omega)
      split
      · split <;> omega
      · exact this

/-- An upper bound on the starts at or below `d` bounds the floor. -/
theorem floor_bound {d b : Nat} : ∀ n, (∀ i s, i < n → H (A.row i) = some s → s.val ≤ d → s.val ≤ b) →
    A.floor H d n ≤ b
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have := floor_bound n fun i s lt => h i s (by omega)
    unfold floor
    split
    · rename_i s hs
      split
      · have := h n s (by omega) hs ‹_›; omega
      · exact this
    · exact this

/-- Rows are strictly ordered: a later segment starts after an earlier one ends. -/
theorem Valid.ordered (ok : A.Valid H) {i : Nat} {e : Felt} (he : H (A.row i + 1) = some e) :
    ∀ k (s : Felt), i + k + 1 < A.size → H (A.row (i + k + 1)) = some s → e.val < s.val
  | 0, s, lt, hs => by have := ok.next i e s lt he hs; omega
  | k + 1, s, lt, hs => by
    obtain ⟨s', e', hs', he', le⟩ := ok.rows (i + k + 1) (by omega)
    have := ok.ordered he k s' (by omega) hs'
    have := ok.next (i + k + 1) e' s lt he' hs
    omega

/-- The segment ending at `e` is the one holding `e`. -/
theorem Valid.floor_stop (ok : A.Valid H) {i : Nat} {s e : Felt} (lt : i < A.size)
    (hs : H (A.row i) = some s) (he : H (A.row i + 1) = some e) :
    A.floor H e.val A.size = s.val ∧ s.val ≤ e.val := by
  obtain ⟨s', e', hs', he', le⟩ := ok.rows i lt
  cases hs.symm.trans hs'
  cases he.symm.trans he'
  refine ⟨Nat.le_antisymm (floor_bound _ fun j t jt ht te => ?_) (le_floor hs le _ lt), le⟩
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · obtain ⟨t', f, ht', hf, tf⟩ := ok.rows j jt
    cases ht.symm.trans ht'
    obtain ⟨k, rfl⟩ : ∃ k, i = j + k + 1 := ⟨i - j - 1, by omega⟩
    have := ok.ordered hf k s lt hs
    omega
  · cases ht.symm.trans hs; exact Nat.le_refl _
  · obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
    have := ok.ordered he k t jt ht
    omega

/-- A fresh dictionary has no records. -/
theorem records_new {i : Nat} {s : Felt} (lt : i < A.size) (hs : H (A.row i) = some s) :
    A.records H s = 0 := by
  have := le_floor hs (Nat.le_refl _) _ lt
  unfold records
  rw [show s.val - A.floor H s.val A.size = 0 by omega]

/-- An access adds at most one record, wherever the pointer is. -/
theorem records_next (p : Felt) : A.records H (p + Felt.ofNat' 3) ≤ A.records H p + 1 := by
  unfold records
  have three : (Felt.ofNat' 3).val = 3 := by decide
  have lt := p.isLt
  by_cases wrap : p.val + 3 < PRIME
  · have v : (p + Felt.ofNat' 3).val = p.val + 3 := by
      rw [Felt.val_add, three, Nat.mod_eq_of_lt wrap]
    rw [v]
    have := floor_mono (A := A) (H := H) (show p.val ≤ p.val + 3 by omega) A.size
    omega
  · have v : (p + Felt.ofNat' 3).val = p.val + 3 - PRIME := by
      rw [Felt.val_add, three, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [v]
    omega

end Arena

/-! ## The work of a squash -/

/-- Prepaid per access: the squash of a new key, 46 steps and 6 range checks. -/
def recordCredit : Nat := 5020

/-- The fixed cost of a squash, 57 steps and 3 range checks. -/
def squashFixed : Nat := 5910

/-- The prepaid credit of the dictionary pointer `d`. -/
def Arena.credit (A : Arena) (H : Sierra.Heap) (d : Felt) : Nat := recordCredit * A.records H d

theorem Arena.credit_new {A : Arena} {H : Sierra.Heap} {i : Nat} {s : Felt} (lt : i < A.size)
    (hs : H (A.row i) = some s) : A.credit H s = 0 := by
  rw [Arena.credit, Arena.records_new lt hs, Nat.mul_zero]

theorem Arena.credit_next {A : Arena} {H : Sierra.Heap} (p : Felt) :
    A.credit H (p + Felt.ofNat' 3) ≤ A.credit H p + recordCredit := by
  have := A.records_next (H := H) p
  unfold Arena.credit recordCredit
  omega

/-- Range-check cells, steps and stack cells of the groups, by keys and repeated accesses. -/
theorem groups_work {H : Sierra.Heap} {start endMinusOne big rc out key endRc stop : Felt} {u : Usage}
    (h : Groups H start endMinusOne big rc out key endRc stop u) :
    u.steps + 26 ≤ 46 * u.keys + 9 * u.repeated ∧ u.count ≤ u.space ∧
      ∃ m, endRc = rc + Felt.ofNat' m ∧ m + 4 ≤ 6 * u.keys + u.repeated := by
  have cells : ∀ {rc q : Felt} {r k : Nat}, q = rc + 1 + Felt.ofNat' r →
      q + Felt.ofNat' k = rc + Felt.ofNat' (1 + r + k) := by
    intro rc q r k e
    rw [e, ofNat'_add, ofNat'_add, show Felt.ofNat' 1 = 1 from rfl]
    simp only [Felt.add_assoc']
  induction h with
  | last g =>
    obtain ⟨_, _, _, _, _, _, _, trail, _⟩ := g
    have e := Refine.Squash.trail_rc trail
    refine ⟨by simp only [Usage.last]; omega, by simp only [Usage.count, Usage.last]; omega,
      _, cells (k := 1) e, by simp only [Usage.last]; omega⟩
  | @more rc out key slackRc r key' nextRc route endRc stop used g ord _ ih =>
    obtain ⟨_, _, _, _, _, _, _, trail, _⟩ := g
    have e := Refine.Squash.trail_rc trail
    obtain ⟨steps, space, m, hm, le⟩ := ih
    have : route.steps ≤ 25 := by cases route <;> decide
    unfold Usage.count at space
    refine ⟨by simp only [Usage.push]; omega, by simp only [Usage.count, Usage.push]; omega, ?_⟩
    rcases ord with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
    · refine ⟨1 + r + 2 + m, ?_, by simp only [Usage.push]; omega⟩
      rw [hm, show (2 : Felt) = Felt.ofNat' 2 from rfl, cells e, ofNat'_add _ m, Felt.add_assoc']
    · refine ⟨1 + r + 5 + m, ?_, by simp only [Usage.push]; omega⟩
      rw [hm, show (5 : Felt) = Felt.ofNat' 5 from rfl, cells e, ofNat'_add _ m, Felt.add_assoc']

/-- Steps of a squash of `n` records with `r` repeated accesses, at most. -/
def squashSteps (n r : Nat) : Nat := 43 + 46 * (n - r) + 9 * r

/-- What a run of the squash does, in terms of its record count `n` and repeated accesses `r`: the
dictionary's end pointer is `n` records past the start of the row it finalizes, the counter grows
by `4050 r`, the range-check pointer by `m` cells, and the steps are at most `squashSteps n r`. -/
theorem squash_work {H : Sierra.Heap} {rc gas arena last endRc endGas endArena out stop : Felt}
    {u : Usage} (h : Trace H rc gas arena last endRc endGas endArena out stop u) :
    ∃ start n r m, Finalize H rc arena last start ∧ last = Felt.ofNat' n * 3 + start ∧ n < 2 ^ 64 ∧
      r ≤ n ∧ endGas = gas + Felt.ofNat' r * 4050 ∧ endRc = rc + Felt.ofNat' m ∧
      u.steps ≤ squashSteps n r ∧ m ≤ 2 + 6 * (n - r) + r := by
  obtain ⟨small, start, v, fin, core, hg, -, rfl⟩ := h
  dsimp only at small
  have hl := (core_count core).1
  have two : ∀ k, rc + 2 + Felt.ofNat' k = rc + Felt.ofNat' (2 + k) := by
    intro k; rw [ofNat'_add, Felt.add_assoc']; rfl
  rcases core with ⟨-, rfl, -, rfl⟩ | ⟨-, big, first, nextRc, w, first', groups, -, rfl⟩
  · exact ⟨start, 0, 0, 2, fin, hl, by decide, Nat.le_refl _, hg, rfl, by decide, by decide⟩
  · obtain ⟨steps, space, m, hm, le⟩ := groups_work groups
    unfold Usage.count at space hl
    dsimp only at small hl hg ⊢
    have extra : ∃ k, k ≤ 1 ∧ nextRc = rc + 2 + Felt.ofNat' k := by
      rcases first' with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨1, Nat.le_refl _, rfl⟩
      · exact ⟨0, Nat.zero_le _, (add_ofNat'_zero _).symm⟩
    obtain ⟨k, k1, hk⟩ := extra
    refine ⟨start, w.keys + w.repeated, w.repeated, 2 + k + m, fin, hl, by omega, by omega, hg, ?_,
      ?_, by omega⟩
    · rw [hm, hk, two, ofNat'_add _ m, Felt.add_assoc']
    · unfold squashSteps; split <;> omega

/-- **The prepaid credit pays for the squash.** When the finalized row is a row of a validated
table, the dictionary's credit is `recordCredit` for each of its `n` records, the refund is at most
that credit, and what the squash consumes (steps at `100`, range checks at `70`) fits its fixed
cost plus the credit less the refund. -/
theorem squash_paid {A : Arena} {H : Sierra.Heap} (ok : A.Valid H)
    {rc gas arena last endRc endGas endArena out stop : Felt} {u : Usage}
    (h : Trace H rc gas arena last endRc endGas endArena out stop u)
    (bound : ∀ start, Finalize H rc arena last start → ∃ i, i < A.size ∧ H (A.row i) = some start ∧
      H (A.row i + 1) = some last) :
    ∃ r, r ≤ A.records H last ∧ (endGas - gas).val = 4050 * r ∧ endGas.val ≤ gas.val + 4050 * r ∧
      u.steps ≤ squashSteps (A.records H last) r ∧
      (endRc - rc).val ≤ 2 + 6 * (A.records H last - r) + r := by
  obtain ⟨start, n, r, m, fin, hl, small, rn, hg, hm, steps, cells⟩ := squash_work h
  obtain ⟨i, lt, hs, he⟩ := bound start fin
  obtain ⟨fl, le⟩ := ok.floor_stop lt hs he
  have prime := PRIME_eq
  have three : (3 : Felt).val = 3 := rfl
  have cost : (4050 : Felt).val = 4050 := rfl
  have rec_ : A.records H last = n := by
    have v : last.val = (n * 3 + start.val) % PRIME := by
      rw [hl, Felt.val_add, Felt.val_mul, Felt.val_ofNat', three,
        Nat.mod_eq_of_lt (show n < PRIME by omega), Nat.mod_eq_of_lt (show n * 3 < PRIME by omega)]
    have := start.isLt
    unfold Arena.records
    rw [fl]
    by_cases wrap : n * 3 + start.val < PRIME
    · rw [Nat.mod_eq_of_lt wrap] at v; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at v; omega
  have sub : ∀ a b : Felt, a + b - a = b := by intro a b; grind
  have gv : (Felt.ofNat' r * 4050 : Felt).val = 4050 * r := by
    rw [Felt.val_mul, Felt.val_ofNat', cost, Nat.mod_eq_of_lt (show r < PRIME by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [rec_]
  refine ⟨r, rn, by rw [hg, sub, gv], ?_, steps, ?_⟩
  · rw [hg, Felt.val_add, gv]; exact Nat.mod_le _ _
  · rw [hm, sub, Felt.val_ofNat']; exact Nat.le_trans (Nat.mod_le _ _) cells

/-! ## The contract -/

/-- The row a `felt252_dict_new` on inputs `vals` registers is a row of the table. -/
def NewBound (A : Arena) (H : Sierra.Heap) (vals : List Value) : Prop :=
  ∀ (p : Felt) (a : Nat) (info count finalized start : Felt), vals = [[p]] → Address p a →
    Allocation H a info count finalized start → info = A.info ∧ count.val < A.size

/-- The row a `felt252_dict_squash` on inputs `vals` finalizes (the arena record's table pointer and
the index in the first range-check cell) is a row of the table. -/
def SquashBound (A : Arena) (H : Sierra.Heap) (vals : List Value) : Prop :=
  ∀ (r g a d info idx : Felt), vals = [[r], [g], [a], [d]] → 3 ≤ a.val → H (a.val - 3) = some info →
    H r.val = some idx → info = A.info ∧ idx.val < A.size

/-- **The arena bound** at the states of `R`: `A` is a validated table in run context `H`, and
every dictionary allocation and squash whose inputs are read at a state of `R` uses a row of it. -/
structure ArenaBound (P : Nat → Option PStmt) (H : RunContext) (R : Nat → Env Value → Prop)
    (A : Arena) : Prop where
  /-- The table is validated. -/
  valid : A.Valid H.heap
  /-- Allocations register its rows. -/
  new : ∀ (i : Nat) (V : Env Value) (args : List Nat) (brs : List (Nat × List Nat))
    (vals : List Value), R i V → P i = some (.invoke dictNew.atRun args brs) →
    V.get args = some vals → NewBound A H.heap vals
  /-- Squashes finalize its rows. -/
  squash : ∀ (i : Nat) (V : Env Value) (args : List Nat) (brs : List (Nat × List Nat))
    (vals : List Value), R i V → P i = some (.invoke dictSquash.atRun args brs) →
    V.get args = some vals → SquashBound A H.heap vals

/-- **SEGMENT-ARENA-VALIDATED.** `A` is a validated segment-arena table in run context `H`, and
every dictionary allocation and squash an execution of `P` from `(i0, V0)` reaches uses a row of
it. -/
def ArenaHost (P : Nat → Option PStmt) (H : RunContext) (i0 : Nat) (V0 : Env Value)
    (A : Arena) : Prop :=
  ArenaBound P H (fun i V => Prefix P H i0 V0 i V) A

/-- The empty table is validated in every memory. -/
theorem Arena.valid_empty (info : Felt) (H : Sierra.Heap) : (⟨info, 0⟩ : Arena).Valid H :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **Unvalidated layout.** A table in which a segment starts exactly where the previous one ends,
as an ordinary runner lays segments out, is not validated. -/
theorem Arena.not_valid_of_adjacent {A : Arena} {H : Sierra.Heap} {i : Nat} {e : Felt}
    (lt : i + 1 < A.size) (stop : H (A.row i + 1) = some e) (start : H (A.row (i + 1)) = some e) :
    ¬ A.Valid H := fun ok => by
  have := ok.next i e e lt stop start
  omega

/-- The contract constrains only reached allocations and squashes: a program with neither satisfies
it in every run, whatever its memory holds. -/
theorem arenaHost_unreached {P : Nat → Option PStmt} (H : RunContext) (i0 : Nat) (V0 : Env Value)
    (new : ∀ i args brs, P i ≠ some (.invoke dictNew.atRun args brs))
    (squash : ∀ i args brs, P i ≠ some (.invoke dictSquash.atRun args brs)) :
    ArenaHost P H i0 V0 ⟨0, 0⟩ :=
  ⟨Arena.valid_empty _ _, fun i _ args brs _ _ hp => absurd hp (new i args brs),
    fun i _ args brs _ _ hp => absurd hp (squash i args brs)⟩

/-- The contract is satisfiable by a table with rows: two consecutive segments, the first holding
one record. -/
theorem Arena.valid_example :
    (⟨10, 2⟩ : Arena).Valid fun a =>
      if a = 10 then some 100 else if a = 11 then some 103 else
      if a = 13 then some 104 else if a = 14 then some 104 else none := by
  refine ⟨fun i h => ?_, fun i e s h he hs => ?_⟩
  · match i, h with
    | 0, _ => exact ⟨100, 103, rfl, rfl, by decide⟩
    | 1, _ => exact ⟨104, 104, rfl, rfl, by decide⟩
  · match i, h with
    | 0, _ =>
      have he' : some (103 : Felt) = some e := he
      have hs' : some (104 : Felt) = some s := hs
      cases he'; cases hs'; decide

/-- The start a reached allocation returns has no credit. -/
theorem new_credit {A : Arena} {H : RunContext} {b : Nat} {vals outs : List Value}
    (ok : NewBound A H.heap vals) (rel : (dictNew.atRun H).rel b vals outs) :
    ∃ p s : Felt, outs = [[p], [s]] ∧ A.credit H.heap s = 0 := by
  obtain ⟨-, p, a, info, count, finalized, start, rfl, addr, alloc, rfl⟩ := rel
  obtain ⟨rfl, lt⟩ := ok p a info count finalized start rfl addr alloc
  refine ⟨_, start, rfl, Arena.credit_new lt ?_⟩
  have slot := alloc.2.2.2.2.2.2.2
  unfold Arena.row
  rw [show Felt.ofNat' count.val = count from by
    apply Fin.ext; rw [Felt.val_ofNat', Nat.mod_eq_of_lt count.isLt]]
  exact slot

/-- What is left of the credit of a squashed dictionary once the counter is refunded. -/
def squashLeft (A : Arena) (H : Sierra.Heap) (g g' d : Felt) : Int :=
  (A.credit H d : Int) + g.val - g'.val

/-- Steps of a squash read off its values: `n` records, `(g' - g) / 4050` of them repeated. -/
def stepsOf (A : Arena) (H : Sierra.Heap) (g g' d : Felt) : Nat :=
  squashSteps (A.records H d) ((g' - g).val / 4050)

/-- Every run of a reached squash: its machine cost fits the fixed cost plus what is left of the
credit after the refund, which is not negative. The steps of the run are at most `stepsOf`. -/
theorem squash_cost {A : Arena} {H : RunContext} (valid : A.Valid H.heap)
    {r g a d r' g' a' p q : Felt} {u : Usage} (ok : SquashBound A H.heap [[r], [g], [a], [d]])
    (h : Trace H.heap r g a d r' g' a' p q u) :
    0 ≤ squashLeft A H.heap g g' d ∧ u.steps ≤ stepsOf A H.heap g g' d ∧
      100 * (stepsOf A H.heap g g' d : Int) + 70 * ((r' - r).val : Int) ≤
        squashFixed + squashLeft A H.heap g g' d := by
  obtain ⟨k, le, refund, counter, steps, cells⟩ := squash_paid valid h (by
    rintro start ⟨info, count, closed, idx, gap, pos, hi, -, -, -, -, -, hr, -, -, hs, he, -⟩
    obtain ⟨rfl, lt⟩ := ok r g a d info idx rfl pos hi hr
    have e : Felt.ofNat' idx.val = idx := by
      apply Fin.ext; rw [Felt.val_ofNat', Nat.mod_eq_of_lt idx.isLt]
    exact ⟨idx.val, lt, by unfold Arena.row; rw [e]; exact hs, by unfold Arena.row; rw [e]; exact he⟩)
  have e : stepsOf A H.heap g g' d = squashSteps (A.records H.heap d) k := by
    unfold stepsOf; rw [refund, Nat.mul_div_cancel_left _ (by decide)]
  rw [e]
  unfold squashLeft Arena.credit recordCredit squashFixed squashSteps at *
  refine ⟨by omega, steps, by omega⟩

end HairyCairoSpec.Gas
