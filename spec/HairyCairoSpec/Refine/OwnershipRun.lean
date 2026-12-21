import HairyCairoSpec.Refine.Ownership

/-! # A placed ledger for every run

`Ledger.Placed` is a property of one ledger and one trace. This file builds,
for an arbitrary trace, the ledger that records exactly its first heap
accesses, and proves it placed. No checker or certificate is involved: the
only premises are that the states form a trace, that a `Layout` describes it
(`SegHyp`), and that every cell the trace reads, and the cell after it, is
below `2^64` (`Bounded`).

* `HeapFirst`: step `k` reads cell `c`, which lies at or above the layout's
  floor, and no earlier step reads `c`.
* `heap_unique`: a step reads at most one heap cell. Every other cell it
  reads is addressed from a register, so `SegHyp` puts it below the floor.
* `realize`: one reservation per step, holding the step's first heap access
  if it has one and empty otherwise.
* `realize_placed`: the realized ledger is placed.
* `realize_claims`: it claims cell `c` at step `k` exactly when
  `HeapFirst c k`. So a step that writes a heap cell no earlier step read is
  a claim (`realize_write`), and a step that reads a heap cell some earlier
  step read is not.
* `HeapFirst.frame` and `HeapFirst.prefix` are the call-frame rule. For a
  trace split at step `n₁` into a caller prefix and a callee (or continuation)
  suffix, a first heap access of the suffix is a first access of the whole
  trace exactly when the prefix left the cell untouched. A first access of
  the prefix stays one in the whole trace.
* `Execution` bundles the premises. `Execution.prefix` and
  `Execution.suffix` split an execution at a step, and `Execution.frame`
  composes the realized ledgers of the two parts into the ledger of the
  whole: the call-frame rule at the level of ledgers.
* `RunS.realize` applies this to a `RunS`, such as the live runs of
  `Automatic.Run`.

The realized ledger has one cell per reservation, so `Ledger.Valid.owned`
gives per-cell ownership. Grouping cells into array buffers, and proving that
a write site of the compiled code is a first access, are separate steps. The
second needs the allocator's freshness and Sierra's linear use of arrays.
Nothing here proves either.
-/

namespace HairyCairoSpec.Refine.Ownership

open HairyCairoSpec.Casm

variable {m : Memory} {tr : Nat → Registers} {n : Nat} {Lay : Layout}

/-- Every cell the first `n` steps read, and the cell after it, is a valid pointer. -/
def Bounded (m : Memory) (tr : Nat → Registers) (n : Nat) : Prop :=
  ∀ k, k < n → ∀ c, Accesses m (tr k) c → c + 1 < 2^64

/-- Step `k` is the first step to read heap cell `c`. -/
def HeapFirst (m : Memory) (tr : Nat → Registers) (n : Nat) (Lay : Layout) (c k : Nat) : Prop :=
  k < n ∧ Lay.floor ≤ c ∧ Accesses m (tr k) c ∧ Untouched m (only c) tr k

theorem Memory.hide_only_of_none {m : Memory} {c : Nat} (h : m c = none) : m.hide (only c) = m := by
  funext j
  unfold Memory.hide only
  by_cases e : j = c
  · subst e; simp [h]
  · simp [e]

/-- A cell a step reads holds a value. -/
theorem Step.accessed_some {s t : Registers} {c : Nat} (h : Step m s t) (a : Accesses m s c) :
    ∃ v, m c = some v := by
  cases e : m c with
  | some v => exact ⟨v, rfl⟩
  | none =>
    have h' : Step (m.hide (only c)) s t := by rw [Memory.hide_only_of_none e]; exact h
    have := h'.avoids a
    rw [only_self] at this
    contradiction

/-- **A step reads at most one heap cell.** -/
theorem heap_unique (seg : SegHyp m tr n Lay) {k c c' : Nat} (hk : k < n)
    (a : Accesses m (tr k) c) (a' : Accesses m (tr k) c') (hc : Lay.floor ≤ c)
    (hc' : Lay.floor ≤ c') : c = c' := by
  have deref : ∀ {d}, Accesses m (tr k) d → Lay.floor ≤ d →
      ∃ w i a y, m (tr k).pc = some w ∧ decode w.val = some i ∧
        addr ((tr k).base i.op0Register) i.off1.val = some a ∧ m a = some y ∧
        addr y.val i.off2.val = some d := by
    intro d acc hd
    rcases acc.direct_or_deref with dir | ⟨w, i, a, y, hw, hi, _, ha, hy, hc⟩
    · exact absurd (seg.ordered.below (seg.direct_runner hk dir)) (Nat.not_lt.mpr hd)
    · exact ⟨w, i, a, y, hw, hi, ha, hy, hc⟩
  obtain ⟨w, i, a₁, y, hw, hi, ha, hy, e⟩ := deref a hc
  obtain ⟨w', i', a₁', y', hw', hi', ha', hy', e'⟩ := deref a' hc'
  rw [hw] at hw'; cases hw'
  rw [hi] at hi'; cases hi'
  rw [ha] at ha'; cases ha'
  rw [hy] at hy'; cases hy'
  rw [e] at e'
  exact Option.some.inj e'

open Classical in
/-- The reservation of step `k`: its first heap access, or nothing. -/
noncomputable def realizeAt (m : Memory) (tr : Nat → Registers) (n : Nat) (Lay : Layout) (k : Nat) :
    Reservation :=
  if h : ∃ c, HeapFirst m tr n Lay c k then
    ⟨h.choose, [(m h.choose).getD 0], [k]⟩
  else
    ⟨Lay.floor, [], []⟩

/-- **The ledger of first heap accesses** of an `n`-step trace. -/
noncomputable def realize (m : Memory) (tr : Nat → Registers) (n : Nat) (Lay : Layout) : Ledger :=
  (List.range n).map (realizeAt m tr n Lay)

theorem realize_length : (realize m tr n Lay).length = n := by simp [realize]

theorem realize_getElem {i : Nat} (hi : i < (realize m tr n Lay).length) :
    (realize m tr n Lay)[i] = realizeAt m tr n Lay i := by
  simp [realize]

/-- The steps of a reservation of the realized ledger. -/
theorem realizeAt_steps (k : Nat) :
    (realizeAt m tr n Lay k).steps = [] ∨
      ∃ h : ∃ c, HeapFirst m tr n Lay c k, realizeAt m tr n Lay k = ⟨h.choose, [(m h.choose).getD 0], [k]⟩ := by
  unfold realizeAt
  split
  · next h => exact .inr ⟨h, rfl⟩
  · exact .inl rfl

theorem realizeAt_valid (tr_ok : Trace m n tr) (seg : SegHyp m tr n Lay) (bd : Bounded m tr n)
    (k : Nat) : (realizeAt m tr n Lay k).Valid m tr n Lay.floor := by
  unfold realizeAt
  split
  · next h =>
    obtain ⟨hk, lo, acc, un⟩ := h.choose_spec
    obtain ⟨v, hv⟩ := Step.accessed_some (tr_ok k hk) acc
    refine ⟨rfl, lo, by simpa using bd k hk _ acc, fun j hj => ?_, fun j hj => ?_⟩
    · have : j = 0 := by simpa using hj
      subst this
      simp [hv]
    · have : j = 0 := by simpa using hj
      subst this
      exact ⟨hk, by simpa using acc, by simpa using un⟩
  · exact ⟨rfl, Nat.le_refl _, by simpa using seg.ordered.bound, fun j hj => by simp at hj,
      fun j hj => by simp at hj⟩

/-- **Every run has a placed ledger.** The ledger of first heap accesses of a
trace described by a layout is fresh, exclusive, non-wrapping and separated
from the runner's segments. -/
theorem realize_placed (tr_ok : Trace m n tr) (seg : SegHyp m tr n Lay) (bd : Bounded m tr n) :
    (realize m tr n Lay).Placed m tr n Lay := by
  refine ⟨⟨tr_ok, fun i hi => ?_, fun {i j c k i' j' c'} a b => ?_⟩, seg⟩
  · rw [realize_getElem]; exact realizeAt_valid tr_ok seg bd i
  · obtain ⟨hi, hj, _, ek⟩ := a
    obtain ⟨hi', hj', _, ek'⟩ := b
    have pin : ∀ {i j} (hi : i < (realize m tr n Lay).length) (hj : j < (realize m tr n Lay)[i].steps.length),
        i = (realize m tr n Lay)[i].steps[j] ∧ j = 0 := by
      intro i j hi hj
      have hj' := hj
      simp only [realize_getElem] at hj' ⊢
      rcases realizeAt_steps (m := m) (tr := tr) (n := n) (Lay := Lay) i with e | ⟨h, e⟩
      · simp [e] at hj'
      · simp only [e] at hj' ⊢
        have : j = 0 := by simpa using hj'
        subst this
        exact ⟨rfl, rfl⟩
    obtain ⟨p1, p2⟩ := pin hi hj
    obtain ⟨p1', p2'⟩ := pin hi' hj'
    exact ⟨by omega, by omega⟩

/-- **The realized ledger claims exactly the first heap accesses.** -/
theorem realize_claims (seg : SegHyp m tr n Lay) {c k : Nat} :
    (∃ i j, (realize m tr n Lay).Claims i j c k) ↔ HeapFirst m tr n Lay c k := by
  constructor
  · rintro ⟨i, j, hi, hj, ec, ek⟩
    have hj' := hj
    simp only [realize_getElem] at hj' ec ek
    rcases realizeAt_steps (m := m) (tr := tr) (n := n) (Lay := Lay) i with e | ⟨h, e⟩
    · simp [e] at hj'
    · simp only [e] at hj' ec ek
      have : j = 0 := by simpa using hj'
      subst this
      simp only [List.getElem_cons_zero, Nat.add_zero] at ec ek
      subst ec; subst ek
      exact h.choose_spec
  · intro hf
    have hk : k < (realize m tr n Lay).length := by rw [realize_length]; exact hf.1
    have ex : ∃ c, HeapFirst m tr n Lay c k := ⟨c, hf⟩
    have same : ex.choose = c :=
      heap_unique seg hf.1 ex.choose_spec.2.2.1 hf.2.2.1 ex.choose_spec.2.1 hf.2.1
    have e : realizeAt m tr n Lay k = ⟨ex.choose, [(m ex.choose).getD 0], [k]⟩ := by
      unfold realizeAt; simp only [ex, dite_true]
    refine ⟨k, 0, hk, ?_, ?_, ?_⟩
    · simp [realize_getElem, e]
    · simp [realize_getElem, e, same]
    · simp [realize_getElem, e]

/-- **A fresh heap write is a claim.** A step that reads a heap cell no
earlier step read claims it in the realized ledger. -/
theorem realize_write (seg : SegHyp m tr n Lay) {c k : Nat} (hk : k < n) (lo : Lay.floor ≤ c)
    (acc : Accesses m (tr k) c) (fresh : Untouched m (only c) tr k) :
    ∃ i j, (realize m tr n Lay).Claims i j c k :=
  (realize_claims seg).mpr ⟨hk, lo, acc, fresh⟩

/-- **A repeated heap access is not a claim.** -/
theorem realize_not_repeat (seg : SegHyp m tr n Lay) {c k k' : Nat} (lt : k' < k)
    (acc' : Accesses m (tr k') c) {i j : Nat} : ¬(realize m tr n Lay).Claims i j c k := by
  intro cl
  have hf := (realize_claims seg).mp ⟨i, j, cl⟩
  have := hf.2.2.2.no_access lt acc'
  rw [only_self] at this
  contradiction

/-! ## The call-frame rule -/

theorem untouched_split {S : Nat → Bool} {n₁ k : Nat} :
    Untouched m S tr (n₁ + k) ↔ Untouched m S tr n₁ ∧ Untouched m S (fun j => tr (n₁ + j)) k := by
  constructor
  · intro h
    refine ⟨h.shorten (Nat.le_add_right _ _), fun j hj => ?_⟩
    have := h (n₁ + j) (by omega)
    simpa [Nat.add_assoc] using this
  · rintro ⟨h₁, h₂⟩ j hj
    by_cases lt : j < n₁
    · exact h₁ j lt
    · have := h₂ (j - n₁) (by omega)
      have e : n₁ + (j - n₁) = j := by omega
      have e' : n₁ + (j - n₁ + 1) = j + 1 := by omega
      simpa [e, e'] using this

/-- **Call-frame rule.** A first heap access of the suffix after step `n₁`
(a callee, or the continuation after a call) is a first heap access of the
whole trace exactly when the prefix left the cell untouched. -/
theorem HeapFirst.frame {n₁ n₂ c k : Nat} :
    HeapFirst m tr (n₁ + n₂) Lay c (n₁ + k) ↔
      HeapFirst m (fun j => tr (n₁ + j)) n₂ Lay c k ∧ Untouched m (only c) tr n₁ := by
  unfold HeapFirst
  rw [untouched_split]
  constructor
  · rintro ⟨hk, lo, acc, u₁, u₂⟩
    exact ⟨⟨by omega, lo, acc, u₂⟩, u₁⟩
  · rintro ⟨⟨hk, lo, acc, u₂⟩, u₁⟩
    exact ⟨by omega, lo, acc, u₁, u₂⟩

/-- A first heap access of the prefix stays one in the whole trace. -/
theorem HeapFirst.prefix {n₁ n₂ c k : Nat} (lt : k < n₁) :
    HeapFirst m tr (n₁ + n₂) Lay c k ↔ HeapFirst m tr n₁ Lay c k := by
  unfold HeapFirst
  exact ⟨fun ⟨_, h⟩ => ⟨lt, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩

/-- An execution: a trace of `n` steps, a layout that describes it, and
bounded addresses. -/
structure Execution (m : Memory) (tr : Nat → Registers) (n : Nat) (Lay : Layout) : Prop where
  /-- The states form a trace. -/
  trace : Trace m n tr
  /-- The layout describes the trace. -/
  seg : SegHyp m tr n Lay
  /-- Every address read is a valid pointer. -/
  bounded : Bounded m tr n

/-- The realized ledger of an execution is placed and claims exactly its first heap accesses. -/
theorem Execution.realize (e : Execution m tr n Lay) :
    (Ownership.realize m tr n Lay).Placed m tr n Lay ∧
      ∀ c k, (∃ i j, (Ownership.realize m tr n Lay).Claims i j c k) ↔ HeapFirst m tr n Lay c k :=
  ⟨realize_placed e.trace e.seg e.bounded, fun _ _ => realize_claims e.seg⟩

/-- The steps after `n₁` of an execution are an execution. -/
theorem Execution.suffix {n₁ n₂ : Nat} (e : Execution m tr (n₁ + n₂) Lay) :
    Execution m (fun j => tr (n₁ + j)) n₂ Lay where
  trace j hj := by simpa [Nat.add_assoc] using e.trace (n₁ + j) (by omega)
  seg := ⟨e.seg.ordered, e.seg.loaded, fun k hk c d => e.seg.direct (n₁ + k) (by omega) c d⟩
  bounded k hk c acc := e.bounded (n₁ + k) (by omega) c acc

/-- The first `n₁` steps of an execution are an execution. -/
theorem Execution.prefix {n₁ n₂ : Nat} (e : Execution m tr (n₁ + n₂) Lay) : Execution m tr n₁ Lay where
  trace j hj := e.trace j (by omega)
  seg := ⟨e.seg.ordered, e.seg.loaded, fun k hk c d => e.seg.direct k (by omega) c d⟩
  bounded k hk c acc := e.bounded k (by omega) c acc

/-- **Composition across a call frame.** Split an execution at step `n₁`. A
claim of the suffix's own ledger (the callee, or the continuation) at local
step `k` is a claim of the whole execution's ledger at step `n₁ + k` exactly
when the prefix left the cell untouched. A claim of the prefix's ledger is
a claim of the whole ledger at the same step. -/
theorem Execution.frame {n₁ n₂ : Nat} (e : Execution m tr (n₁ + n₂) Lay) {c k : Nat} :
    ((∃ i j, (Ownership.realize m tr (n₁ + n₂) Lay).Claims i j c (n₁ + k)) ↔
      (∃ i j, (Ownership.realize m (fun j => tr (n₁ + j)) n₂ Lay).Claims i j c k) ∧
        Untouched m (only c) tr n₁) ∧
    (k < n₁ → ((∃ i j, (Ownership.realize m tr (n₁ + n₂) Lay).Claims i j c k) ↔
      ∃ i j, (Ownership.realize m tr n₁ Lay).Claims i j c k)) := by
  refine ⟨?_, fun lt => ?_⟩
  · rw [realize_claims e.seg, realize_claims e.suffix.seg]
    exact HeapFirst.frame
  · rw [realize_claims e.seg, realize_claims e.prefix.seg]
    exact HeapFirst.prefix lt

/-- **Every `RunS` has a placed ledger** of its first heap accesses, for any
layout that describes its trace. -/
theorem RunS.realize {live : Registers → Prop} {N : Nat} {s t : Registers} (run : RunS m live N s t) :
    ∃ tr : Nat → Registers, tr 0 = s ∧ tr N = t ∧ Trace m N tr ∧ (∀ j, j < N → live (tr j)) ∧
      ∀ Lay, SegHyp m tr N Lay → Bounded m tr N →
        (realize m tr N Lay).Placed m tr N Lay ∧
          ∀ c k, (∃ i j, (realize m tr N Lay).Claims i j c k) ↔ HeapFirst m tr N Lay c k := by
  obtain ⟨tr, h0, hn, ht, hl⟩ := RunS.trace run
  exact ⟨tr, h0, hn, ht, hl, fun Lay seg bd => ⟨realize_placed ht seg bd, fun _ _ => realize_claims seg⟩⟩

end HairyCairoSpec.Refine.Ownership
