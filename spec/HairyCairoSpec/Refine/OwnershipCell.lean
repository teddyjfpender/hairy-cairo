import HairyCairoSpec.Refine.OwnershipFresh

/-! # Fresh, non-wrapping and exclusively owned cells

One statement for every cell a run writes to the heap, whichever libfunc
writes it. `OwnedCell … c k` says of cell `c` and step `k`:

* `first`: step `k` is the first step of the run that reads `c`. Memory is
  write-once, so this is the step that fixes its value;
* `bound`: `c < 2^64`, so the field addition that computed `c` did not wrap;
* `owner`: exactly one allocation of the run holds `c`, and it was made at or
  before step `k`;
* `sole`: no other step is a first reader of `c`.

`AllocatorContract.owned_of_first` derives it from `HeapFirst`, which
`into_box` and `array_append` stores already satisfy. `blake2s` writes its
eight output words inside its opcode extension, which `Accesses` does not
list. `Reads` adds those cells, `Step.reads_avoids` proves that a step which
holds with a set of cells hidden reads none of them, output words included, and
`AllocatorContract.blake_owned` proves `OwnedCell` for all eight words at every
`blake2s` step whose word carries the `AllocConstantSize { size: 8, dst: [ap + 0] }`
hint.

`AllocatorContract.alloc_owned` is the statement for whole allocations, those
of dictionaries, system calls and cheatcodes included, and
`AllocatorContract.access_owned` places every heap access of every step in
exactly one earlier allocation.

`OwnedCell.not_of_read` is the negative control: an earlier read of the cell
refutes it.

What this does not say: the `blake2s` step reads its state and message in the
same step that writes its output. That those inputs do not alias the output is
the VM's order of hint and operand evaluation, and it is not stated here.
-/

namespace HairyCairoSpec.Refine.Ownership

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust

/-! ## Reads, with the output words of `blake2s` -/

/-- Cell `c` is one of the eight output words of the `blake2s` instruction at `s.pc`. -/
def BlakeOut (m : Memory) (s : Registers) (c : Nat) : Prop :=
  ∃ w i p, m s.pc = some w ∧ decode w.val = some i ∧
    (i.opcodeExtension = .blake2s ∨ i.opcodeExtension = .blake2sFinalize) ∧
    m s.ap = some p ∧ ∃ j, j < 8 ∧ c = p.val + j

/-- The step at `s` reads `c` as an operand or fixes it as a `blake2s` output word. -/
def Reads (m : Memory) (s : Registers) (c : Nat) : Prop := Accesses m s c ∨ BlakeOut m s c

/-- **A step that holds with `S` hidden fixes no cell of `S`.** -/
theorem Step.reads_avoids {S : Nat → Bool} {m : Memory} {s t : Registers} {c : Nat}
    (h : Step (m.hide S) s t) (r : Reads m s c) : S c = false := by
  rcases r with acc | ⟨w, i, p, hw, hi, ext, hp, j, hj, rfl⟩
  · exact h.avoids acc
  · cases h with
    | mk fetch dec hx =>
      obtain ⟨fm, _⟩ := Memory.hide_some fetch
      rw [fm] at hw; cases hw
      rw [dec] at hi; cases hi
      have out : ∃ q l a b d, m.hide S s.ap = some q ∧ Blake.Holds (m.hide S) l a b d q := by
        rcases ext with e | e <;> simp only [extensionHolds, e, blakeStep] at hx <;>
          exact ⟨_, _, _, _, _, hx.2.2.2.2.choose_spec⟩
      obtain ⟨q, _, _, _, _, hq, _, _, _, _, _, _, words⟩ := out
      obtain ⟨hq, _⟩ := Memory.hide_some hq
      rw [hp] at hq; cases hq
      obtain ⟨_, hv, _⟩ := words ⟨j, hj⟩
      exact (Memory.hide_some hv).2

variable {R : Relocation} {base : Nat} {ws : List Int} {sites : List AllocSite} {makers : List Nat}
  {m : Memory} {tr : Nat → Registers} {n : Nat} {allocs : List Allocation}

/-! ## Owned cells -/

/-- **Cell `c` is fresh at step `k`, its address did not wrap, and one
allocation of the run owns it.** -/
structure OwnedCell (floor : Nat) (allocs : List Allocation) (m : Memory) (tr : Nat → Registers)
    (n c k : Nat) : Prop where
  /-- Step `k` is a step of the run that reads or fixes `c`, and no earlier step did. -/
  first : k < n ∧ floor ≤ c ∧ Reads m (tr k) c ∧ Untouched m (only c) tr k
  /-- The address is a valid pointer. -/
  bound : c < 2^64
  /-- Exactly one allocation holds the cell, and it was made by step `k`. -/
  owner : ∃ i, ∃ hi : i < allocs.length, allocs[i].seg.has c = true ∧ allocs[i].step ≤ k ∧
    ∀ j, ∀ hj : j < allocs.length, allocs[j].seg.has c = true → j = i
  /-- No other step is a first reader of the cell. -/
  sole : ∀ k', Reads m (tr k') c → Untouched m (only c) tr k' → k' = k

/-- Two first readers of a cell are the same step. -/
theorem first_reader_unique {c k₁ k₂ : Nat} (r₁ : Reads m (tr k₁) c)
    (u₁ : Untouched m (only c) tr k₁) (r₂ : Reads m (tr k₂) c)
    (u₂ : Untouched m (only c) tr k₂) : k₁ = k₂ := by
  rcases Nat.lt_trichotomy k₁ k₂ with lt | eq | gt
  · have := Step.reads_avoids (u₂ k₁ lt) r₁; rw [only_self] at this; contradiction
  · exact eq
  · have := Step.reads_avoids (u₁ k₂ gt) r₂; rw [only_self] at this; contradiction

/-- **Negative control.** A cell an earlier step read is not fresh. -/
theorem OwnedCell.not_of_read {floor c k k' : Nat} (lt : k' < k) (r : Reads m (tr k') c) :
    ¬OwnedCell floor allocs m tr n c k := by
  intro h
  have := Step.reads_avoids (h.first.2.2.2 k' lt) r
  rw [only_self] at this
  contradiction

end HairyCairoSpec.Refine.Ownership

namespace HairyCairoSpec.Trust.AllocatorContract

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership

variable {R : Relocation} {base : Nat} {ws : List Int} {sites : List AllocSite} {makers : List Nat}
  {m : Memory} {tr : Nat → Registers} {n : Nat} {allocs : List Allocation}

/-- Every cell of an allocation is a valid heap address. -/
theorem has_bounds (h : AllocatorContract R base ws sites makers m tr n allocs) {a : Allocation}
    (ha : a ∈ allocs) {c : Nat} (hc : a.seg.has c = true) : R.floor ≤ c ∧ c < 2^64 := by
  have ab := h.above a ha
  have bl := h.below a ha
  simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq] at hc
  omega

/-- A cell of an allocation, first read by step `k` at or after the
allocation, is owned. -/
theorem owned_of_reads (h : AllocatorContract R base ws sites makers m tr n allocs) {i : Nat}
    (hi : i < allocs.length) {c k : Nat} (hc : allocs[i].seg.has c = true)
    (le : allocs[i].step ≤ k) (hk : k < n) (r : Reads m (tr k) c) (u : Untouched m (only c) tr k) :
    OwnedCell R.floor allocs m tr n c k :=
  have b := h.has_bounds (List.getElem_mem hi) hc
  ⟨⟨hk, b.1, r, u⟩, b.2, ⟨i, hi, hc, le, fun _ hj hc' => h.owner_unique hj hi hc' hc⟩,
    fun _ r' u' => first_reader_unique r' u' r u⟩

/-- **Every heap access is in exactly one allocation, made at or before the
access.** It holds for every step of every statement. -/
theorem access_owned (h : AllocatorContract R base ws sites makers m tr n allocs) {c k : Nat}
    (hk : k < n) (acc : Accesses m (tr k) c) (lo : R.floor ≤ c) :
    ∃ i, ∃ hi : i < allocs.length, allocs[i].seg.has c = true ∧ allocs[i].step ≤ k ∧
      ∀ j, ∀ hj : j < allocs.length, allocs[j].seg.has c = true → j = i := by
  obtain ⟨a, ha, hc⟩ := h.cover k hk c acc lo
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  refine ⟨i, hi, hc, ?_, fun j hj hc' => h.owner_unique hj hi hc' hc⟩
  exact Nat.le_of_not_lt fun lt => h.no_early ha hc lt acc

/-- **A first heap access is an owned cell.** -/
theorem owned_of_first (h : AllocatorContract R base ws sites makers m tr n allocs) {F c k : Nat}
    (hf : HeapFirst m tr n (R.layout ws F) c k) : OwnedCell R.floor allocs m tr n c k := by
  obtain ⟨hk, lo, acc, u⟩ := hf
  obtain ⟨i, hi, hc, le, _⟩ := h.access_owned hk acc lo
  exact h.owned_of_reads hi hc le hk (.inl acc) u

/-- **Every allocation is fresh, non-wrapping and disjoint from every other**,
whether an `AllocSegment` or `AllocConstantSize` hint, a dictionary, a system
call or a cheatcode made it. -/
theorem alloc_owned (h : AllocatorContract R base ws sites makers m tr n allocs) {i : Nat}
    (hi : i < allocs.length) :
    allocs[i].step < n ∧ R.floor ≤ allocs[i].seg.base ∧ allocs[i].seg.base ≤ allocs[i].seg.stop ∧
      allocs[i].seg.stop < 2^64 ∧ Untouched m allocs[i].seg.has tr allocs[i].step ∧
      ∀ j, ∀ hj : j < allocs.length, j ≠ i → allocs[j].seg.Disjoint allocs[i].seg :=
  have ha := List.getElem_mem hi
  ⟨(h.exact _ ha).1, (h.above _ ha).1, (h.above _ ha).2, h.below _ ha, h.fresh _ ha,
    fun _ hj ne => h.apart hj hi ne⟩

/-- **The eight output words of a `blake2s` step are owned cells.** The step is
at the word that carries the `AllocConstantSize { size: 8, dst: [ap + 0] }` hint. -/
theorem blake_owned (h : AllocatorContract R base ws sites makers m tr n allocs) (tr_ok : Trace m n tr)
    {state count block : CellRef} {last inc : Bool}
    (valid : (⟨.blake state count block last, inc⟩ : Instr).valid = true) {off : Nat}
    (site : ⟨off, tmp 0, some 8⟩ ∈ sites) {k : Nat} (hk : k < n) (pc : (tr k).pc = base + off)
    (hl : Loaded m (tr k).pc (⟨.blake state count block last, inc⟩ : Instr).words) :
    ∃ P : Felt, (tmp 0).read m (tr k) = some P ∧
      ∀ j, j < 8 → OwnedCell R.floor allocs m tr n (P.val + j) k := by
  obtain ⟨a, ha, step, _, hp, hz⟩ := h.complete k hk _ site pc
  have stop := hz 8 rfl
  obtain ⟨⟨_, _, _, P, _, _, _, ptr, _⟩, _⟩ := Instr.sem_of_step valid hl (tr_ok k hk)
  have rd : (tmp 0).read m (tr k) = some P := (CellRef.read_ap0 m (tr k)).trans ptr
  rw [rd] at hp
  simp only [Option.map_some, Option.some.injEq] at hp
  refine ⟨P, rd, fun j hj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have has : allocs[i].seg.has (P.val + j) = true := by
    simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq]; omega
  refine h.owned_of_reads hi has (Nat.le_of_eq step) hk ?_ ?_
  · cases tr_ok k hk with
    | mk fetch dec =>
      refine .inr ⟨_, _, P, fetch, dec, ?_, ptr, j, hj, rfl⟩
      rw [fetch_decode hl fetch dec]
      cases last <;> simp [Instr.repr]
  · refine (step ▸ h.fresh _ ha).mono fun x hx => ?_
    simp only [only, beq_iff_eq] at hx
    exact hx ▸ has

end HairyCairoSpec.Trust.AllocatorContract
