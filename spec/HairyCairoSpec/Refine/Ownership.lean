import HairyCairoSpec.Casm.Access
import HairyCairoSpec.Math.Array
import HairyCairoSpec.Refine.Dynamic

/-! # One segment-ownership ledger for a whole execution

A ledger lists heap reservations (array buffers, boxes, segments). Each cell
of a reservation is *claimed* by one step of a single trace over one
write-once memory. A claim is valid when that step reads the cell and no
earlier step of the same trace reads it, the cell lies at or above a given
`floor`, and the whole reservation fits below `2^64`. A ledger is valid when
every reservation is valid and no step claims two cells.

`Ledger.Valid` does not by itself separate the heap from runner memory: its
`floor` is a free parameter. `Ledger.Placed` adds a `Layout` of the runner's
segments and `SegHyp`, which ties that layout to the same trace; only a
placed ledger is separated from code, constants, stack, frames, builtin
segments and loaded cells (`Ledger.Placed.separated`).

From these per-write facts the theorems derive the ownership facts for the
whole execution at once, instead of per array or per invocation:

* `Ledger.Valid.claim_unique`: no cell is claimed twice (exclusive).
* `Ledger.Valid.disjoint`: distinct reservations never share a cell.
* `Ledger.Valid.owned`: every nonempty reservation is `Math.Array.Owned` in
  the logical heap of the execution, with all other reservations as
  competitors. Its pointer arithmetic does not wrap (`Ledger.Valid.descriptor`).
* `Ledger.Valid.owned_at` and `Ledger.Valid.heapAt_succ`: at every prefix, the
  cells written so far are owned, and the next claim is exactly one
  `Math.Array.write`, so `Math.Array.Owned.append` invalidates the stale
  descriptor.
* `Ledger.Valid.combine` and `Ledger.Valid.lengthen`: ledgers of the
  sub-executions of one trace compose into a whole-execution ledger when no
  step is claimed twice.

Validity is a statement about one concrete trace: the pointer returned by an
allocation hint is unconstrained, so freshness is a runner property and not
a theorem about arbitrary runs. `Reservation.Valid.not_of_early_access`
shows that a reservation over a cell an earlier step already read (for
example an activation record) is rejected.
-/

namespace HairyCairoSpec.Refine.Ownership

open HairyCairoSpec.Casm HairyCairoSpec.Math.Array

/-- The single cell `c`, as a set to hide. -/
def only (c : Nat) : Nat → Bool := fun j => j == c

theorem only_self (c : Nat) : only c c = true := by simp [only]

/-- A contiguous reservation together with the step that first constrains
each of its cells. -/
structure Reservation where
  /-- First address. -/
  start : Nat
  /-- Contents of the cells, in address order. -/
  values : List Felt
  /-- The trace step that first reads each cell. -/
  steps : List Nat

/-- The reservation covers address `c`. -/
def Reservation.covers (r : Reservation) (c : Nat) : Bool :=
  decide (r.start ≤ c) && decide (c < r.start + r.values.length)

theorem Reservation.covers_iff (r : Reservation) (c : Nat) :
    r.covers c = true ↔ ∃ j, j < r.values.length ∧ r.start + j = c := by
  simp only [Reservation.covers, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨c - r.start, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩; omega

/-- Every cell of a reservation is first constrained at its listed step,
inside one trace of `n` steps. -/
structure Reservation.Valid (m : Memory) (tr : Nat → Registers) (n floor : Nat)
    (r : Reservation) : Prop where
  /-- One step per cell. -/
  lengths : r.steps.length = r.values.length
  /-- Above code, stack and builtin segments. -/
  above : floor ≤ r.start
  /-- Every pointer, including one past the end, is below `2^64`. -/
  bound : r.start + r.values.length < 2^64
  /-- The contents are the memory assignment. -/
  cells : ∀ j (h : j < r.values.length), m (r.start + j) = some r.values[j]
  /-- The listed step is in the trace, reads the cell, and no earlier step does. -/
  first : ∀ j (h : j < r.steps.length), r.steps[j] < n ∧
    Accesses m (tr r.steps[j]) (r.start + j) ∧ Untouched m (only (r.start + j)) tr r.steps[j]

/-- **Negative control.** A cell read by an earlier step cannot be claimed. -/
theorem Reservation.Valid.not_of_early_access {m : Memory} {tr : Nat → Registers} {n floor : Nat}
    {r : Reservation} {j k : Nat} (hj : j < r.steps.length) (early : k < r.steps[j])
    (acc : Accesses m (tr k) (r.start + j)) : ¬r.Valid m tr n floor := by
  intro h
  have := (h.first j hj).2.2.no_access early acc
  rw [only_self] at this
  contradiction

/-- All reservations of one execution. -/
abbrev Ledger := List Reservation

/-- Reservation `i` claims its `j`-th cell `c` at step `k`. -/
def Ledger.Claims (L : Ledger) (i j c k : Nat) : Prop :=
  ∃ (hi : i < L.length) (hj : j < L[i].steps.length), L[i].start + j = c ∧ L[i].steps[j] = k

/-- The ledger of one trace. -/
structure Ledger.Valid (m : Memory) (tr : Nat → Registers) (n floor : Nat) (L : Ledger) : Prop where
  /-- One composed execution. -/
  trace : Trace m n tr
  /-- Every reservation. -/
  each : ∀ i (h : i < L.length), L[i].Valid m tr n floor
  /-- A step is the first constraint of at most one claimed cell. -/
  distinct : ∀ {i j c k i' j' c'}, L.Claims i j c k → L.Claims i' j' c' k → i = i' ∧ j = j'

variable {m : Memory} {tr : Nat → Registers} {n floor : Nat} {L : Ledger}

/-- **Exclusive.** A cell is claimed by exactly one reservation index and offset. -/
theorem Ledger.Valid.claim_unique (h : L.Valid m tr n floor) {i j c k i' j' k' : Nat}
    (a : L.Claims i j c k) (b : L.Claims i' j' c k') : i = i' ∧ j = j' := by
  obtain ⟨hi, hj, ec, ek⟩ := a
  obtain ⟨hi', hj', ec', ek'⟩ := b
  have fa := ((h.each i hi).first j hj)
  have fb := (h.each i' hi').first j' hj'
  rw [ec, ek] at fa
  rw [ec', ek'] at fb
  have same : k = k' := Untouched.first_unique (only_self c) fa.2.2 fa.2.1 fb.2.2 fb.2.1
  subst same
  exact h.distinct ⟨hi, hj, ec, ek⟩ ⟨hi', hj', ec', ek'⟩

/-- A covered cell is claimed. -/
theorem Ledger.Valid.claims_of_covers (h : L.Valid m tr n floor) {i c : Nat} (hi : i < L.length)
    (cov : L[i].covers c = true) : ∃ j k, L.Claims i j c k ∧ j < L[i].values.length := by
  obtain ⟨j, hj, ec⟩ := (Reservation.covers_iff _ _).mp cov
  have hs : j < L[i].steps.length := by rw [(h.each i hi).lengths]; exact hj
  exact ⟨j, L[i].steps[j], ⟨hi, hs, ec, rfl⟩, hj⟩

/-- **Disjoint.** Two different reservations never cover the same cell. -/
theorem Ledger.Valid.disjoint (h : L.Valid m tr n floor) {i i' c : Nat} (hi : i < L.length)
    (hi' : i' < L.length) (ne : i ≠ i') (a : L[i].covers c = true) (b : L[i'].covers c = true) :
    False := by
  obtain ⟨_, _, ca, _⟩ := h.claims_of_covers hi a
  obtain ⟨_, _, cb, _⟩ := h.claims_of_covers hi' b
  exact ne (h.claim_unique ca cb).1

/-- **Non-wrapping, above the floor.** -/
theorem Ledger.Valid.range (h : L.Valid m tr n floor) {i c : Nat} (hi : i < L.length)
    (cov : L[i].covers c = true) : floor ≤ c ∧ c < 2^64 := by
  obtain ⟨j, hj, rfl⟩ := (Reservation.covers_iff _ _).mp cov
  have v := h.each i hi
  have := v.above; have := v.bound
  omega

/-- The descriptor words `start + j`, computed in the field, are the
physical addresses: no reduction modulo the prime happens anywhere in the
reservation, including the one-past-the-end pointer. -/
theorem Ledger.Valid.descriptor (h : L.Valid m tr n floor) {i j : Nat} (hi : i < L.length)
    (hj : j ≤ L[i].values.length) :
    (Felt.ofNat' L[i].start + Felt.ofNat' j).val = L[i].start + j := by
  have b := (h.each i hi).bound
  have lt : 2^64 < PRIME := by rw [PRIME_eq]; decide
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (a := L[i].start) (by omega),
    Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (a := L[i].start + j) (by omega)]

/-- Some reservation covers `c`. -/
def Ledger.covers (L : Ledger) (c : Nat) : Bool := L.any fun r => r.covers c

theorem Ledger.covers_iff (L : Ledger) (c : Nat) :
    L.covers c = true ↔ ∃ i, ∃ h : i < L.length, L[i].covers c = true := by
  simp only [Ledger.covers, List.any_eq_true, List.mem_iff_getElem]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hc⟩; exact ⟨i, hi, hc⟩
  · rintro ⟨i, hi, hc⟩; exact ⟨_, ⟨i, hi, rfl⟩, hc⟩

/-- The logical heap of the execution: exactly the claimed cells. -/
def Ledger.heap (L : Ledger) (m : Memory) : Memory := fun c => if L.covers c then m c else none

/-- Cells of the other reservations. -/
def Ledger.others (L : Ledger) (i c : Nat) : Prop :=
  ∃ i', ∃ h : i' < L.length, i' ≠ i ∧ L[i'].covers c = true

/-- The logical heap agrees with the VM memory. -/
theorem Ledger.heap_extends (L : Ledger) (m : Memory) : Extends (L.heap m) m := by
  intro j x hx
  unfold Ledger.heap at hx
  split at hx
  · exact hx
  · contradiction

theorem two_pow_64_lt_modulus : 2^64 < Math.Array.modulus := by decide

/-- **Whole-execution ownership.** Every nonempty reservation of a valid
ledger is owned in the logical heap, against all the other reservations. -/
theorem Ledger.Valid.owned (h : L.Valid m tr n floor) {i : Nat} (hi : i < L.length)
    (ne : L[i].values ≠ []) :
    Owned (L.heap m) (L.others i) L[i].start L[i].values.length L[i].values := by
  have v := h.each i hi
  refine ⟨List.length_pos_iff.mpr ne, Nat.le_refl _, ?_, ?_, ?_⟩
  · have := v.bound; have := two_pow_64_lt_modulus; omega
  · rintro j hj ⟨i', hi', ne', cov⟩
    have own : L[i].covers (L[i].start + j) = true :=
      (Reservation.covers_iff _ _).mpr ⟨j, hj, rfl⟩
    exact h.disjoint hi' hi ne' cov own
  · intro j hj
    have cov : L.covers (L[i].start + j) = true :=
      (Ledger.covers_iff _ _).mpr ⟨i, hi, (Reservation.covers_iff _ _).mpr ⟨j, hj, rfl⟩⟩
    simp only [Ledger.heap, cov, ite_true, v.cells j hj, List.getElem?_eq_getElem hj]

/-- The heap after the first `k` steps: claimed cells whose claim has happened. -/
def Ledger.heapAt (L : Ledger) (m : Memory) (k : Nat) : Memory := fun c =>
  if L.any (fun r => (List.range r.steps.length).any fun j =>
      decide (r.start + j = c) && decide ((r.steps[j]?.getD k) < k)) then m c else none

theorem Ledger.heapAt_some_iff (L : Ledger) (m : Memory) (k c : Nat) (x : Felt) :
    L.heapAt m k c = some x ↔ m c = some x ∧ ∃ i j k', L.Claims i j c k' ∧ k' < k := by
  unfold Ledger.heapAt
  split
  · next hc =>
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨r, hr, j, hj, ec, lt⟩ := hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at lt
    exact ⟨fun e => ⟨e, i, j, _, ⟨hi, hj, ec, rfl⟩, lt⟩, fun e => e.1⟩
  · next hc =>
    refine ⟨fun e => by contradiction, ?_⟩
    rintro ⟨_, i, j, k', ⟨hi, hj, ec, ek⟩, lt⟩
    exfalso
    apply hc
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨_, List.getElem_mem hi, j, hj, ec, ?_⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some, ek]
    exact lt

/-- Prefix heaps only grow, and all of them agree with the VM memory. -/
theorem Ledger.heapAt_mono (L : Ledger) (m : Memory) {k k' : Nat} (le : k ≤ k') :
    Extends (L.heapAt m k) (L.heapAt m k') := by
  intro c x hx
  obtain ⟨hm, i, j, k'', cl, lt⟩ := (L.heapAt_some_iff m k c x).mp hx
  exact (L.heapAt_some_iff m k' c x).mpr ⟨hm, i, j, k'', cl, by omega⟩

theorem Ledger.heapAt_extends (L : Ledger) (m : Memory) (k : Nat) : Extends (L.heapAt m k) m :=
  fun c x hx => ((L.heapAt_some_iff m k c x).mp hx).1

/-- At the end of the trace, the prefix heap is the logical heap. -/
theorem Ledger.Valid.heapAt_final (h : L.Valid m tr n floor) : L.heapAt m n = L.heap m := by
  funext c
  cases hc : L.covers c
  · cases e : L.heapAt m n c with
    | none => simp [Ledger.heap, hc]
    | some x =>
      obtain ⟨_, i, j, _, ⟨hi, hj, ec, _⟩, _⟩ := (L.heapAt_some_iff m n c x).mp e
      have : L.covers c = true := (Ledger.covers_iff _ _).mpr ⟨i, hi,
        (Reservation.covers_iff _ _).mpr ⟨j, by rw [← (h.each i hi).lengths]; exact hj, ec⟩⟩
      rw [hc] at this; contradiction
  · obtain ⟨i, hi, cov⟩ := (Ledger.covers_iff _ _).mp hc
    obtain ⟨j, k, ⟨_, hj, ec, ek⟩, hv⟩ := h.claims_of_covers hi cov
    obtain ⟨x, hx⟩ : ∃ x, m c = some x := ⟨_, ec ▸ (h.each i hi).cells j hv⟩
    have lt : k < n := ek ▸ ((h.each i hi).first j hj).1
    have := (L.heapAt_some_iff m n c x).mpr ⟨hx, i, j, k, ⟨hi, hj, ec, ek⟩, lt⟩
    simp [Ledger.heap, hc, this, hx]

/-- **One claim per step is one write.** If reservation `i` claims its
`p`-th cell at step `k`, the heap after step `k` is the heap before it with
exactly that cell written, and the cell was unassigned before. -/
theorem Ledger.Valid.heapAt_succ (h : L.Valid m tr n floor) {i p : Nat} (hi : i < L.length)
    (hp : p < L[i].steps.length) :
    let k := L[i].steps[p]
    let c := L[i].start + p
    ∃ x, m c = some x ∧ L.heapAt m k c = none ∧ L.heapAt m (k+1) = write (L.heapAt m k) c x := by
  intro k c
  have hv : p < L[i].values.length := by rw [← (h.each i hi).lengths]; exact hp
  have cl : L.Claims i p c k := ⟨hi, hp, rfl, rfl⟩
  refine ⟨_, (h.each i hi).cells p hv, ?_, ?_⟩
  · cases e : L.heapAt m k c with
    | none => rfl
    | some x =>
      obtain ⟨_, i', j', k', cl', lt⟩ := (L.heapAt_some_iff m k c x).mp e
      obtain ⟨rfl, rfl⟩ := h.claim_unique cl' cl
      obtain ⟨_, _, _, ek⟩ := cl'
      exact absurd (ek ▸ lt) (Nat.lt_irrefl _)
  · funext d
    unfold write
    split
    · next ed =>
      subst ed
      exact (L.heapAt_some_iff m (k+1) c _).mpr
        ⟨(h.each i hi).cells p hv, i, p, k, cl, Nat.lt_succ_self k⟩
    · next ed =>
      cases e : L.heapAt m (k+1) d with
      | none =>
        cases e' : L.heapAt m k d with
        | none => rfl
        | some y =>
          have := L.heapAt_mono m (Nat.le_succ k) d y e'
          rw [e] at this; contradiction
      | some y =>
        obtain ⟨hm, i', j', k', cl', lt⟩ := (L.heapAt_some_iff m (k+1) d y).mp e
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | eq
        · exact ((L.heapAt_some_iff m k d y).mpr ⟨hm, i', j', k', cl', lt⟩).symm
        · subst eq
          obtain ⟨rfl, rfl⟩ := h.distinct cl' cl
          obtain ⟨_, _, ec, _⟩ := cl'
          exact absurd ec.symm ed

/-- **Prefix ownership.** If exactly the first `p` cells of reservation `i`
are claimed before step `k`, those cells hold the first `p` values and the
rest of the reservation is still unassigned and owned by `i` alone. -/
theorem Ledger.Valid.owned_at (h : L.Valid m tr n floor) {i k p : Nat} (hi : i < L.length)
    (ne : L[i].values ≠ [])
    (hp : ∀ j (hj : j < L[i].steps.length), L[i].steps[j] < k ↔ j < p) :
    Owned (L.heapAt m k) (L.others i) L[i].start L[i].values.length (L[i].values.take p) := by
  have v := h.each i hi
  refine ⟨List.length_pos_iff.mpr ne, by simpa using Nat.min_le_right _ _, ?_, ?_, ?_⟩
  · have := v.bound; have := two_pow_64_lt_modulus; omega
  · rintro j hj ⟨i', hi', ne', cov⟩
    have own : L[i].covers (L[i].start + j) = true :=
      (Reservation.covers_iff _ _).mpr ⟨j, hj, rfl⟩
    exact h.disjoint hi' hi ne' cov own
  · intro j hj
    have hs : j < L[i].steps.length := by rw [v.lengths]; exact hj
    by_cases before : j < p
    · rw [List.getElem?_take_of_lt before, List.getElem?_eq_getElem hj]
      exact (L.heapAt_some_iff m k _ _).mpr
        ⟨v.cells j hj, i, j, _, ⟨hi, hs, rfl, rfl⟩, (hp j hs).mpr before⟩
    · rw [List.getElem?_eq_none (by simp; omega)]
      cases e : L.heapAt m k (L[i].start + j) with
      | none => rfl
      | some x =>
        obtain ⟨_, i', j', k', cl', lt⟩ := (L.heapAt_some_iff m k _ x).mp e
        obtain ⟨rfl, rfl⟩ := h.claim_unique ⟨hi, hs, rfl, rfl⟩ cl'
        obtain ⟨_, _, _, ek⟩ := cl'
        exact absurd ((hp j hs).mp (ek ▸ lt)) before

/-- **Append, with the stale descriptor revoked.** When the `p`-th claim of
reservation `i` happens at step `k`, the reservation goes from owning the
first `p` values to owning the first `p+1`, every earlier assignment is
kept, and the descriptor of the first `p` values is no longer owned. -/
theorem Ledger.Valid.append (h : L.Valid m tr n floor) {i p : Nat} (hi : i < L.length)
    (hp : p < L[i].steps.length)
    (order : ∀ j (hj : j < L[i].steps.length), L[i].steps[j] < L[i].steps[p] ↔ j < p) :
    let k := L[i].steps[p]
    Extends (L.heapAt m k) (L.heapAt m (k+1)) ∧
      Owned (L.heapAt m (k+1)) (L.others i) L[i].start L[i].values.length
        (L[i].values.take (p+1)) ∧
      ¬Owned (L.heapAt m (k+1)) (L.others i) L[i].start L[i].values.length (L[i].values.take p) := by
  intro k
  have v := h.each i hi
  have hv : p < L[i].values.length := by rw [← v.lengths]; exact hp
  have ne : L[i].values ≠ [] := List.ne_nil_of_length_pos (by omega)
  have before := h.owned_at hi ne order
  obtain ⟨x, hx, _, eq⟩ := h.heapAt_succ hi hp
  have room : (L[i].values.take p).length < L[i].values.length := by simp; omega
  have step := before.append room x
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hv)] at step
  rw [eq]
  refine ⟨step.1, ?_, step.2.2⟩
  have hxv : L[i].values[p] = x := by
    have := v.cells p hv
    rw [hx] at this; exact (Option.some.inj this).symm
  have tk : L[i].values.take (p+1) = L[i].values.take p ++ [x] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hv, hxv]; rfl
  rw [tk]
  exact step.2.1

/-- A ledger stays valid when the same trace is followed for longer. -/
theorem Ledger.Valid.lengthen (h : L.Valid m tr n floor) {n' : Nat} (le : n ≤ n')
    (more : Trace m n' tr) : L.Valid m tr n' floor := by
  refine ⟨more, fun i hi => ?_, h.distinct⟩
  have v := h.each i hi
  exact ⟨v.lengths, v.above, v.bound, v.cells, fun j hj =>
    ⟨Nat.lt_of_lt_of_le (v.first j hj).1 le, (v.first j hj).2⟩⟩

theorem Ledger.claims_append {L₁ L₂ : Ledger} {i j c k : Nat} (h : (L₁ ++ L₂).Claims i j c k) :
    (i < L₁.length ∧ L₁.Claims i j c k) ∨
      (L₁.length ≤ i ∧ L₂.Claims (i - L₁.length) j c k) := by
  obtain ⟨hi, hj, ec, ek⟩ := h
  by_cases lt : i < L₁.length
  · left
    have e : (L₁ ++ L₂)[i] = L₁[i] := List.getElem_append_left lt
    refine ⟨lt, lt, ?_, ?_, ?_⟩
    · rw [← e]; exact hj
    · simp only [e] at ec; exact ec
    · simp only [e] at ek; exact ek
  · right
    have lt2 : i - L₁.length < L₂.length := by simp at hi; omega
    have e : (L₁ ++ L₂)[i] = L₂[i - L₁.length] := List.getElem_append_right (by omega)
    refine ⟨by omega, lt2, ?_, ?_, ?_⟩
    · rw [← e]; exact hj
    · simp only [e] at ec; exact ec
    · simp only [e] at ek; exact ek

/-- **Composition.** Ledgers of sub-executions of one trace (for example the
invocations and calls of a program) combine into one whole-execution ledger
when no step is claimed by both. Exclusivity across the parts then follows
from the per-write freshness alone. -/
theorem Ledger.Valid.combine {L₁ L₂ : Ledger} (h₁ : L₁.Valid m tr n floor) (h₂ : L₂.Valid m tr n floor)
    (apart : ∀ {i j c k i' j' c'}, L₁.Claims i j c k → L₂.Claims i' j' c' k → False) :
    (L₁ ++ L₂).Valid m tr n floor := by
  refine ⟨h₁.trace, fun i hi => ?_, fun a b => ?_⟩
  · by_cases lt : i < L₁.length
    · rw [List.getElem_append_left lt]; exact h₁.each i lt
    · rw [List.getElem_append_right (by omega)]
      exact h₂.each _ (by simp at hi; omega)
  · rcases Ledger.claims_append a with ⟨la, ca⟩ | ⟨la, ca⟩ <;>
      rcases Ledger.claims_append b with ⟨lb, cb⟩ | ⟨lb, cb⟩
    · exact h₁.distinct ca cb
    · exact (apart ca cb).elim
    · exact (apart cb ca).elim
    · obtain ⟨e1, e2⟩ := h₂.distinct ca cb
      exact ⟨by omega, e2⟩

/-! ## The runner layout

`Ledger.Valid` alone only says that each claimed cell is first read at its
claimed step and lies at or above a number `floor`. Nothing in it ties
`floor` to the memory the runner owns: with a small `floor` it accepts a
reservation over a code word, the frame cell holding a pointer, a stack cell
written through `ap`, or a constant loaded before the first step, because
each of those is also read for the first time at some step.

`Layout` names the runner's segments after relocation: the program segment
(code and constants), the execution segment (stack, frames, initial
arguments and the return frame), the builtin segments, the cells loaded
before the first step, and the `floor` where the heap segments that hints add
at run time begin. `SegHyp` ties a layout to one concrete trace: the
segments lie below `floor < 2^64`, every loaded cell is a program or
execution cell, and every cell a step addresses from `pc`, `ap` or `fp`
(`Direct`) is a program or execution cell. `Ledger.Placed` is
`Ledger.Valid` at the layout's floor together with `SegHyp`.

From it, every reserved cell is separated from code, constants, stack,
frames, builtin segments and loaded cells (`Ledger.Placed.separated`), no
step ever addresses it directly (`Ledger.Placed.not_direct`), and its claim
is an access through a pointer (`Ledger.Placed.claim_deref`).

`SegHyp` is checked against the trace, but whether the program segment and
the loaded cells of a layout are the ones the runner actually used is a
fact about the artifact and the runner, not about the trace. A consumer must
build the layout from the artifact; `Layout` does not establish that.
-/

/-- A half-open address range `[base, stop)`. -/
structure Segment where
  /-- First address. -/
  base : Nat
  /-- One past the last address. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- The segment contains `c`. -/
def Segment.has (g : Segment) (c : Nat) : Bool := decide (g.base ≤ c) && decide (c < g.stop)

/-- The relocated memory layout of one runner execution. -/
structure Layout where
  /-- Code and constants. -/
  program : Segment
  /-- Stack, frames, initial arguments and the return frame. -/
  execution : Segment
  /-- Builtin segments. -/
  builtins : List Segment
  /-- Cells holding a value before the first step. -/
  loaded : List Nat
  /-- First heap address: every segment added at run time starts here or above. -/
  floor : Nat
  deriving DecidableEq, Repr

/-- A program or execution cell: the cells a register addresses. -/
def Layout.direct (Lay : Layout) (c : Nat) : Bool := Lay.program.has c || Lay.execution.has c

/-- Any runner-owned cell: program, execution or builtin. -/
def Layout.runner (Lay : Layout) (c : Nat) : Bool := Lay.direct c || Lay.builtins.any (·.has c)

/-- Runner segments lie below the floor, and the floor is a valid pointer. -/
structure Layout.Ordered (Lay : Layout) : Prop where
  /-- Code and constants below the heap. -/
  program : Lay.program.stop ≤ Lay.floor
  /-- Stack and frames below the heap. -/
  execution : Lay.execution.stop ≤ Lay.floor
  /-- Builtin segments below the heap. -/
  builtins : ∀ g ∈ Lay.builtins, g.stop ≤ Lay.floor
  /-- Pointers into the heap do not wrap. -/
  bound : Lay.floor < 2^64

/-- Every runner cell is below the floor. -/
theorem Layout.Ordered.below {Lay : Layout} (h : Lay.Ordered) {c : Nat} (r : Lay.runner c = true) :
    c < Lay.floor := by
  simp only [Layout.runner, Layout.direct, Segment.has, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true] at r
  rcases r with (⟨_, lt⟩ | ⟨_, lt⟩) | ⟨g, mem, _, lt⟩
  · exact Nat.lt_of_lt_of_le lt h.program
  · exact Nat.lt_of_lt_of_le lt h.execution
  · exact Nat.lt_of_lt_of_le lt (h.builtins g mem)

/-- A layout describes one trace of `n` steps. -/
structure SegHyp (m : Memory) (tr : Nat → Registers) (n : Nat) (Lay : Layout) : Prop where
  /-- Runner segments below the floor, floor below `2^64`. -/
  ordered : Lay.Ordered
  /-- Loaded cells are program or execution cells. -/
  loaded : ∀ c ∈ Lay.loaded, Lay.direct c = true
  /-- Every cell a step addresses from `pc`, `ap` or `fp` is a program or execution cell. -/
  direct : ∀ k, k < n → ∀ c, Direct m (tr k) c → Lay.direct c = true

/-- A ledger whose floor is the floor of a layout of the same trace. -/
structure Ledger.Placed (m : Memory) (tr : Nat → Registers) (n : Nat) (Lay : Layout) (L : Ledger) :
    Prop where
  /-- Fresh, exclusive, non-wrapping claims above the layout's floor. -/
  valid : L.Valid m tr n Lay.floor
  /-- The layout describes the trace. -/
  seg : SegHyp m tr n Lay

section Placed

variable {Lay : Layout}

/-- A loaded cell is a runner cell. -/
theorem SegHyp.loaded_runner (h : SegHyp m tr n Lay) {c : Nat} (mem : c ∈ Lay.loaded) :
    Lay.runner c = true := by
  simp [Layout.runner, h.loaded c mem]

/-- A directly addressed cell is a runner cell. -/
theorem SegHyp.direct_runner (h : SegHyp m tr n Lay) {k c : Nat} (hk : k < n)
    (d : Direct m (tr k) c) : Lay.runner c = true := by
  simp [Layout.runner, h.direct k hk c d]

/-- **Separation.** A reserved cell is not a code, constant, stack, frame,
builtin or loaded cell. -/
theorem Ledger.Placed.separated (h : L.Placed m tr n Lay) {i c : Nat} (hi : i < L.length)
    (cov : L[i].covers c = true) : Lay.runner c = false ∧ c ∉ Lay.loaded := by
  have lo := (h.valid.range hi cov).1
  have not : Lay.runner c = false := by
    cases e : Lay.runner c
    · rfl
    · exact absurd (h.seg.ordered.below e) (Nat.not_lt.mpr lo)
  exact ⟨not, fun mem => by rw [h.seg.loaded_runner mem] at not; contradiction⟩

/-- **No register addresses a reserved cell.** No step of the trace fetches
it or uses it as a destination, first operand, or register-addressed second
operand. -/
theorem Ledger.Placed.not_direct (h : L.Placed m tr n Lay) {i c k : Nat} (hi : i < L.length)
    (cov : L[i].covers c = true) (hk : k < n) : ¬Direct m (tr k) c := by
  intro d
  have := (h.separated hi cov).1
  rw [h.seg.direct_runner hk d] at this
  contradiction

/-- **Every claim goes through a pointer.** The step that first reads a
reserved cell reads it as `[op0 + off2]`, with the cell's address the value of
the first operand. -/
theorem Ledger.Placed.claim_deref (h : L.Placed m tr n Lay) {i j : Nat} (hi : i < L.length)
    (hj : j < L[i].steps.length) :
    let s := tr L[i].steps[j]
    ∃ w ins a y, m s.pc = some w ∧ decode w.val = some ins ∧ ins.op1Addr = .op0 ∧
      addr (s.base ins.op0Register) ins.off1.val = some a ∧ m a = some y ∧
      addr y.val ins.off2.val = some (L[i].start + j) := by
  intro s
  have v := h.valid.each i hi
  have f := v.first j hj
  have hv : j < L[i].values.length := by rw [← v.lengths]; exact hj
  have cov : L[i].covers (L[i].start + j) = true := (Reservation.covers_iff _ _).mpr ⟨j, hv, rfl⟩
  rcases f.2.1.direct_or_deref with d | e
  · exact absurd d (h.not_direct hi cov f.1)
  · exact e

/-- **Negative control.** A reservation over a cell that some step addresses
from a register (a code word, a frame or stack cell) is never placed. -/
theorem Ledger.Placed.not_of_direct {i c k : Nat} (hi : i < L.length) (cov : L[i].covers c = true)
    (hk : k < n) (d : Direct m (tr k) c) : ¬L.Placed m tr n Lay :=
  fun h => h.not_direct hi cov hk d

/-- **Negative control.** A reservation over a loaded cell is never placed. -/
theorem Ledger.Placed.not_of_loaded {i c : Nat} (hi : i < L.length) (cov : L[i].covers c = true)
    (mem : c ∈ Lay.loaded) : ¬L.Placed m tr n Lay :=
  fun h => (h.separated hi cov).2 mem

/-- A placed ledger stays placed when the same trace is followed for longer,
provided the layout describes the longer trace. -/
theorem Ledger.Placed.lengthen (h : L.Placed m tr n Lay) {n' : Nat} (le : n ≤ n')
    (more : Trace m n' tr) (seg : SegHyp m tr n' Lay) : L.Placed m tr n' Lay :=
  ⟨h.valid.lengthen le more, seg⟩

/-- Placed ledgers of one trace and layout combine like valid ledgers. -/
theorem Ledger.Placed.combine {L₁ L₂ : Ledger} (h₁ : L₁.Placed m tr n Lay) (h₂ : L₂.Placed m tr n Lay)
    (apart : ∀ {i j c k i' j' c'}, L₁.Claims i j c k → L₂.Claims i' j' c' k → False) :
    (L₁ ++ L₂).Placed m tr n Lay :=
  ⟨h₁.valid.combine h₂.valid apart, h₁.seg⟩

end Placed

/-- The trace of a `RunS`, with every non-final state inside the predicate. -/
theorem RunS.trace {live : Registers → Prop} : ∀ {k : Nat} {s t : Registers}, RunS m live k s t →
    ∃ tr : Nat → Registers, tr 0 = s ∧ tr k = t ∧ Trace m k tr ∧ ∀ j, j < k → live (tr j)
  | _, _, _, .done s => ⟨fun _ => s, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | _, s, _, .step (n := k) hin hs hr => by
    obtain ⟨tr, h0, hn, ht, hl⟩ := RunS.trace hr
    refine ⟨fun j => if j = 0 then s else tr (j-1), by simp, by simpa using hn, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa [h0] using hs
      | succ j => simpa using ht j (by omega)
    · intro j hj
      cases j with
      | zero => simpa using hin
      | succ j => simpa using hl j (by omega)

end HairyCairoSpec.Refine.Ownership
