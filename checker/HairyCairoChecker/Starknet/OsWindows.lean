import HairyCairoChecker.Starknet.OsTrace

/-! # Coverage of a relocated OS trace

Recheck a list of call windows independently of the frame parser.
The OS starts at address 1. Its first excluded address is `limit`.
A window is a maximal nonempty interval outside that region.
-/

namespace HairyCairoChecker.V1.OsWindows

open HairyCairoSpec.Casm

/-- The return row belongs to the OS. -/
structure Window where
  /-- First contract instruction. -/
  first : Nat
  /-- Number of contract transitions through the return. -/
  count : Nat
  /-- Recorded contract entry. -/
  entry : Registers
  /-- OS registers after the return. -/
  back : Registers

/-- First row back in the OS. -/
def Window.last (w : Window) := w.first + w.count

/-- All and only the steps before returning. -/
def Window.contains (w : Window) (i : Nat) := w.first ≤ i ∧ i < w.last

private def scan (tr : Nat → Registers) (limit : Nat) (os : Bool) (k : Nat) : Nat → Bool
  | 0 => true
  | n+1 => if decide (0 < (tr k).pc ∧ (decide ((tr k).pc < limit) = os)) then
      scan tr limit os (k+1) n else false

/-- Match both relocated dispatch sites, their pushed frame and their return. -/
def boundary (tr : Nat → Registers) (limit cursor n : Nat) (w : Window) : Bool :=
  let site := tr (w.first - 1)
  decide (cursor < w.first ∧ 0 < w.count ∧ w.last < n ∧
    tr w.first = w.entry ∧ tr w.last = w.back ∧ w.back.pc < limit ∧
    (site.pc = 6919 ∨ site.pc = 8907) ∧ w.back.pc = site.pc + 1 ∧
    w.back.fp = site.fp ∧ w.entry.fp = site.ap + 2 ∧ w.entry.ap = w.entry.fp ∧
    w.entry.fp + w.count * (2^16) < 2^64)

/-- A linear check of the partition, including the gaps between calls. -/
def check (tr : Nat → Registers) (limit n cursor : Nat) : List Window → Bool
  | [] => decide (cursor ≤ n) && scan tr limit true cursor (n-cursor)
  | w :: ws =>
    boundary tr limit cursor n w &&
    scan tr limit true cursor (w.first-cursor) &&
    scan tr limit false w.first w.count &&
    check tr limit n w.last ws

variable {tr : Nat → Registers} {limit n cursor : Nat} {ws : List Window}

/-- Endpoint, dispatch and first-return guarantees for a recovered call. -/
structure Valid (tr : Nat → Registers) (limit n cursor : Nat) (w : Window) : Prop where
  /-- An OS step precedes the call. -/
  later : cursor < w.first
  /-- The contract executes at least one instruction. -/
  positive : 0 < w.count
  /-- The return row belongs to the trace. -/
  fits : w.last < n
  /-- The entry registers are from the first row. -/
  entry : tr w.first = w.entry
  /-- The return registers are from the actual return. -/
  back : tr w.last = w.back
  /-- The return PC belongs to the program region. -/
  inside : w.back.pc < limit
  /-- One of the two supported call sites precedes the window. -/
  site : (tr (w.first-1)).pc = 6919 ∨ (tr (w.first-1)).pc = 8907
  /-- The dispatched instruction occupies a single word. -/
  returnPc : w.back.pc = (tr (w.first-1)).pc + 1
  /-- The caller frame pointer is restored. -/
  restored : w.back.fp = (tr (w.first-1)).fp
  /-- The call pushes two words. -/
  pushed : w.entry.fp = (tr (w.first-1)).ap + 2
  /-- The first row has an empty local stack. -/
  fresh : w.entry.ap = w.entry.fp
  /-- The worst-case growth fits in the address space. -/
  growth : w.entry.fp + w.count * (2^16) < 2^64
  /-- Every intermediate instruction is outside the OS. -/
  outside : ∀ k, w.contains k → limit ≤ (tr k).pc

private theorem scanned {os : Bool} (h : scan tr limit os cursor n = true)
    {k : Nat} (lo : cursor ≤ k) (hi : k < cursor + n) :
    0 < (tr k).pc ∧ decide ((tr k).pc < limit) = os := by
  induction n generalizing cursor with
  | zero => omega
  | succ n ih =>
    rw [scan] at h
    split at h
    · rename_i test
      by_cases eq : k = cursor
      · subst k; simpa using test
      · exact ih h (by omega) (by omega)
    · contradiction

/-- Every member has the specified dispatch, entry, uninterrupted body and return. -/
theorem valid (h : check tr limit n cursor ws = true) {w : Window} (mem : w ∈ ws) :
    Valid tr limit n cursor w := by
  induction ws generalizing cursor with
  | nil => contradiction
  | cons v vs ih =>
    simp only [check, Bool.and_eq_true, boundary, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨later, pos, fits, entry, back, inside, site, ret, fp, push, fresh, growth⟩, _⟩, body⟩, tail⟩ := h
    rcases List.mem_cons.mp mem with eq | rest
    · subst w
      refine ⟨later, pos, fits, entry, back, inside, site, ret, fp, push, fresh, growth, ?_⟩
      intro k inBody
      simpa using (scanned body inBody.1 inBody.2).2
    · have sub := ih tail rest
      exact { sub with later := Nat.lt_trans (Nat.lt_of_lt_of_le later
        (Nat.le_add_right v.first v.count)) sub.later }

/-- Consecutive windows are separated by at least one OS row. -/
theorem ordered (h : check tr limit n cursor ws = true) :
    ws.Pairwise (fun v w => v.last < w.first) := by
  induction ws generalizing cursor with
  | nil => exact .nil
  | cons w ws ih =>
    simp only [check, Bool.and_eq_true] at h
    have tail := h.2
    exact .cons (fun _ mem => (valid tail mem).later) (ih tail)

/-- No excursion outside the OS can be omitted or invented. -/
theorem coverage (h : check tr limit n cursor ws = true) {k : Nat} (lo : cursor ≤ k) (hi : k < n) :
    limit ≤ (tr k).pc ↔ ∃ w ∈ ws, w.contains k := by
  refine ⟨fun outside => ?_, ?_⟩
  · induction ws generalizing cursor with
    | nil =>
      simp only [check, Bool.and_eq_true] at h
      have gap := h.2
      have inside : (tr k).pc < limit := of_decide_eq_true (scanned gap lo (by omega)).2
      omega
    | cons w ws ih =>
      simp only [check, Bool.and_eq_true] at h
      by_cases first : k < w.first
      · have inside : (tr k).pc < limit := of_decide_eq_true (scanned h.1.1.2 lo (by omega)).2
        omega
      by_cases last : k < w.last
      · exact ⟨w, List.mem_cons_self, Nat.le_of_not_gt first, last⟩
      obtain ⟨v, mem, body⟩ := ih h.2 (Nat.le_of_not_gt last)
      exact ⟨v, List.mem_cons_of_mem _ mem, body⟩
  · rintro ⟨w, mem, body⟩
    exact (valid h mem).outside k body

/-- No step in the contract can have reached this return site early. -/
theorem Valid.firstReturn {w : Window} (h : Valid tr limit n cursor w) {k : Nat}
    (lo : w.first ≤ k) (hi : k < w.first + w.count) : (tr k).pc ≠ w.back.pc :=
  (Nat.ne_of_lt (Nat.lt_of_lt_of_le h.inside (h.outside k ⟨lo, hi⟩))).symm

end HairyCairoChecker.V1.OsWindows
