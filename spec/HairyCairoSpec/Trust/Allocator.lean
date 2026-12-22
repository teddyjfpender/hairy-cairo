import HairyCairoSpec.Refine.OwnershipRun

/-! # The allocator contract and the layout of a run

This file states one trusted premise, `AllocatorContract`, and derives the
runner `Layout` of `HairyCairoSpec.Refine.Ownership` from it. The contract is
a `Prop`. It is never postulated: a theorem that uses it takes it as a
hypothesis, and a receipt that relies on it must name it
(`docs/spec/02-trust-base.md`, policy id `alloc.segments`).

## Status

The contract is a premise about runs of the honest Cairo VM. A proof does not
enforce it: the step relation reads one memory that the prover chooses, hint
outputs included, and it accepts executions of compiled code in which no layout
satisfies the contract (`HairyCairoChecker.V1.Adversary`). A result that uses the
contract holds for honest runs only. `HairyCairoSpec.Refine.WriteOnce` proves
what holds without it.

## What the contract says

It restates the Cairo VM segment model after relocation for one trace `tr`
of `n` steps over memory `m`, the loaded image `ws` at address `base`, the
allocation hints `sites` of the artifact, and the word offsets `makers` of its
hints that create memory at a place the artifact does not name (dictionary
allocation, system calls, cheatcodes).

* **Relocation** (`Relocation`). The runner's segments are consecutive from
  `R.origin = base`: the program segment, which holds the image, then the
  execution segment, which holds the entry frame below the initial `fp`, then
  the builtin segments, then every other segment that exists before the first
  step (`R.prior`: the system segment, the segment arena, the builtin-cost
  table, and the memory the caller's arguments point to). The heap starts at
  `R.floor`, the end of the last of them, and `R.floor < 2^64`.
* **Registers.** Every cell a step addresses from `pc`, `ap` or `fp` is in the
  program or execution segment. In the VM `pc` is a pointer into the program
  segment and `ap` and `fp` are pointers into the execution segment.
* **Bounded.** Every cell a step reads, and the cell after it, is below
  `2^64` (`Bounded`).
* **Allocations.** Each step at a hinted instruction (`AllocSegment`, or
  `AllocConstantSize` with an immediate size) is an `Allocation`: the hint's
  destination cell holds the base of a segment `seg` (of exactly the given
  size for `AllocConstantSize`). Every allocation is made by such a step or by
  a step at a maker (`exact`). Of a maker's allocations the contract says only
  what it says of all: nothing about their number, size or destination.
  Allocated segments lie at or above `R.floor` and below `2^64`, are pairwise
  disjoint, and no earlier step reads any of their cells (`fresh`). Every
  cell at or above the floor that a step reads lies in an allocated segment
  (`cover`).

`AllocSegment` creates a new VM segment, so `fresh` and `disjoint` are the
VM's segment discipline and the relocation of distinct segments to disjoint
ranges. `AllocConstantSize` hands out consecutive chunks of one bump segment;
for it, `fresh` and `cover` also say that no step reads past the end of an
earlier chunk. A run whose bump segment was made before the first step does not
satisfy the contract, because its chunks then lie below `R.floor`. `cover` holds only when `sites` and `makers` together list every
hint that creates memory, and when `R.prior` lists every segment made before
the first step: a read through an argument pointer is a read of prior memory.
The checker derives `sites` and `makers` from the artifact's hint table and
refuses an artifact with any hint it does not classify
(`HairyCairoChecker.V1.Alloc.allocSites`, `HairyCairoChecker.V1.Alloc.makerSites`).

## What is derived, not trusted

`Relocation.layout` builds the `Layout` from the relocation, the image and the
initial `fp`. Its floor is the end of the prior segments, not a free
parameter (`Relocation.layout_floor`); its program segment starts at the
image (`Relocation.layout_program`). `Relocation.layout_ordered` and
`AllocatorContract.seg` prove `Layout.Ordered` and `SegHyp` for it, and
`AllocatorContract.execution` gives the `Execution` of `OwnershipRun`, so
`realize_placed` applies with this layout and no other.

A layout whose floor lies above an allocation the run makes is rejected
(`AllocatorContract.alloc_above`, `not_of_low_alloc`): the floor is bounded by
the pointers the trace itself receives from the allocator, so a degenerate
layout cannot empty the ledger. Overlapping allocations (`not_of_overlap`)
and an allocation over a cell an earlier step read (`not_of_early`) are
rejected too.

## What the contract does not say

The contract bounds an `AllocSegment` segment only by its relocated end. It
does not say which flat addresses a pointer derived from the segment's base
may reach: that is the provenance of relocatable values, which the flat
memory model does not record.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Refine.Ownership

/-- Consecutive segments of the given sizes, starting at `b`. -/
def segsFrom : Nat → List Nat → List Segment
  | _, [] => []
  | b, z :: zs => ⟨b, b + z⟩ :: segsFrom (b + z) zs

theorem segsFrom_bounds : ∀ {b : Nat} {zs : List Nat} {g : Segment}, g ∈ segsFrom b zs →
    b ≤ g.base ∧ g.stop ≤ b + zs.sum
  | _, [], _, h => by simp [segsFrom] at h
  | b, z :: zs, g, h => by
    simp only [segsFrom, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [List.sum_cons]; omega
    · have := segsFrom_bounds h
      simp only [List.sum_cons]; omega

/-- The runner's relocation of its own segments: program, execution and
builtin segments, consecutive from `origin`, with these sizes. -/
structure Relocation where
  /-- First address of the program segment: where the image is loaded. -/
  origin : Nat
  /-- Size of the program segment. -/
  program : Nat
  /-- Size of the execution segment. -/
  execution : Nat
  /-- Sizes of the builtin segments, in order. -/
  builtins : List Nat
  /-- Sizes of every other segment that exists before the first step, in
  order: the system segment, the segment arena and its tables, the
  builtin-cost table, and the memory the caller's arguments point to. -/
  prior : List Nat
  deriving DecidableEq, Repr

namespace Relocation

/-- First address of the execution segment. -/
def execBase (R : Relocation) : Nat := R.origin + R.program

/-- First address of the builtin segments. -/
def builtinBase (R : Relocation) : Nat := R.execBase + R.execution

/-- First heap address: the end of the segments that exist before the first step. -/
def floor (R : Relocation) : Nat := R.builtinBase + (R.builtins.sum + R.prior.sum)

/-- **The derived layout.** Program, execution, builtin and prior segments from
the relocation; loaded cells are the image words and the entry frame below the
initial `fp`; the floor is the end of the segments that exist before the first
step. -/
def layout (R : Relocation) (ws : List Int) (fp : Nat) : Layout where
  program := ⟨R.origin, R.execBase⟩
  execution := ⟨R.execBase, R.builtinBase⟩
  builtins := segsFrom R.builtinBase (R.builtins ++ R.prior)
  loaded := List.range' R.origin ws.length ++ List.range' R.execBase (fp - R.execBase)
  floor := R.floor

theorem layout_floor (R : Relocation) (ws : List Int) (fp : Nat) :
    (R.layout ws fp).floor =
      R.origin + R.program + R.execution + (R.builtins.sum + R.prior.sum) := rfl

theorem layout_program (R : Relocation) (ws : List Int) (fp : Nat) :
    (R.layout ws fp).program = ⟨R.origin, R.origin + R.program⟩ := rfl

/-- The derived layout is ordered once the floor is a valid pointer. -/
theorem layout_ordered (R : Relocation) (ws : List Int) (fp : Nat) (h : R.floor < 2^64) :
    (R.layout ws fp).Ordered where
  program := by simp only [layout, floor, builtinBase]; omega
  execution := by simp only [layout, floor]; omega
  builtins g mem := by
    have := segsFrom_bounds mem
    simp only [layout, floor, List.sum_append] at this ⊢; omega
  bound := h

/-- The loaded cells of the derived layout are program or execution cells
when the image fits the program segment and the entry frame the execution
segment. -/
theorem layout_loaded (R : Relocation) (ws : List Int) (fp : Nat) (img : ws.length ≤ R.program)
    (fr : R.execBase ≤ fp ∧ fp ≤ R.builtinBase) :
    ∀ c ∈ (R.layout ws fp).loaded, (R.layout ws fp).direct c = true := by
  intro c mem
  simp only [layout, List.mem_append, List.mem_range'_1] at mem
  simp only [execBase, builtinBase] at fr mem
  simp only [Layout.direct, layout, Segment.has, Bool.or_eq_true, Bool.and_eq_true, execBase,
    builtinBase]
  rcases mem with mem | mem
  · exact .inl ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  · exact .inr ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩

end Relocation

/-- An allocation hint of the artifact: the word offset of its instruction in
the image, its destination cell, and the size for `AllocConstantSize`
(`none` for `AllocSegment`). -/
structure AllocSite where
  /-- Word offset of the hinted instruction. -/
  pc : Nat
  /-- The cell the hint writes the new pointer to. -/
  dst : CellRef
  /-- The chunk size of `AllocConstantSize`; `none` for a new segment. -/
  size : Option Nat
  deriving DecidableEq, Repr

/-- One allocation of a run: the step whose hint made it, and the segment. -/
structure Allocation where
  /-- The step at the hinted instruction. -/
  step : Nat
  /-- The allocated segment, after relocation. -/
  seg : Segment
  deriving DecidableEq, Repr

/-- Two segments share no cell. -/
def _root_.HairyCairoSpec.Refine.Ownership.Segment.Disjoint (g g' : Segment) : Prop := ∀ c, g.has c = true → g'.has c = true → False

/-- State `s` is at the hinted instruction of `site`, the hint's destination
holds the base of `a`, and `a` has the hint's size if it has one. -/
def AllocSite.Hit (base : Nat) (m : Memory) (s : Registers) (site : AllocSite) (a : Allocation) :
    Prop :=
  s.pc = base + site.pc ∧ (CellRef.read m s site.dst).map (·.val) = some a.seg.base ∧
    ∀ z, site.size = some z → a.seg.stop = a.seg.base + z

/-- **The allocator contract** (policy id `alloc.segments`). The Cairo VM
segment model, after relocation, for one trace of `n` steps: see the module
documentation. This is the single trusted premise of the ownership receipt;
it is a hypothesis of every theorem that uses it and is never assumed. -/
structure AllocatorContract (R : Relocation) (base : Nat) (ws : List Int) (sites : List AllocSite)
    (makers : List Nat) (m : Memory) (tr : Nat → Registers) (n : Nat) (allocs : List Allocation) : Prop where
  /-- The program segment starts where the image is loaded. -/
  origin : R.origin = base
  /-- The image fits in the program segment. -/
  image : ws.length ≤ R.program
  /-- The initial `fp` is in the execution segment, above the entry frame. -/
  frame : R.execBase ≤ (tr 0).fp ∧ (tr 0).fp ≤ R.builtinBase
  /-- Relocated below `2^64`. -/
  floor : R.floor < 2^64
  /-- Register-addressed cells are program or execution cells. -/
  registers : ∀ k, k < n → ∀ c, Direct m (tr k) c → (R.layout ws (tr 0).fp).direct c = true
  /-- Every address read is a valid pointer. -/
  bounded : Bounded m tr n
  /-- Every step at an allocation hint allocates. -/
  complete : ∀ k, k < n → ∀ site ∈ sites, (tr k).pc = base + site.pc →
    ∃ a ∈ allocs, a.step = k ∧ site.Hit base m (tr k) a
  /-- Every allocation is made by a step at an allocation hint or at a maker. -/
  exact : ∀ a ∈ allocs, a.step < n ∧ ((∃ site ∈ sites, site.Hit base m (tr a.step) a) ∨
    ∃ o ∈ makers, (tr a.step).pc = base + o)
  /-- Allocated segments are heap segments. -/
  above : ∀ a ∈ allocs, R.floor ≤ a.seg.base ∧ a.seg.base ≤ a.seg.stop
  /-- Allocated segments are relocated below `2^64`. -/
  below : ∀ a ∈ allocs, a.seg.stop < 2^64
  /-- No step before an allocation reads any cell of its segment. -/
  fresh : ∀ a ∈ allocs, Untouched m a.seg.has tr a.step
  /-- Allocated segments are pairwise disjoint. -/
  disjoint : allocs.Pairwise fun a b => a.seg.Disjoint b.seg
  /-- Every heap cell a step reads is in an allocated segment. -/
  cover : ∀ k, k < n → ∀ c, Accesses m (tr k) c → R.floor ≤ c → ∃ a ∈ allocs, a.seg.has c = true

namespace AllocatorContract

variable {R : Relocation} {base : Nat} {ws : List Int} {sites : List AllocSite} {makers : List Nat}
  {m : Memory}
  {tr : Nat → Registers} {n : Nat} {allocs : List Allocation}

/-- **The derived layout describes the trace.** -/
theorem seg (h : AllocatorContract R base ws sites makers m tr n allocs) :
    SegHyp m tr n (R.layout ws (tr 0).fp) :=
  ⟨R.layout_ordered ws _ h.floor, R.layout_loaded ws _ h.image h.frame, h.registers⟩

/-- The trace is an `Execution` with the derived layout. -/
theorem execution (h : AllocatorContract R base ws sites makers m tr n allocs) (tr_ok : Trace m n tr) :
    Execution m tr n (R.layout ws (tr 0).fp) :=
  ⟨tr_ok, h.seg, h.bounded⟩

/-- **The ledger of the run, with the derived layout.** It is placed and it
claims exactly the first heap accesses above the derived floor. -/
theorem realize (h : AllocatorContract R base ws sites makers m tr n allocs) (tr_ok : Trace m n tr) :
    let Lay := R.layout ws (tr 0).fp
    (Refine.Ownership.realize m tr n Lay).Placed m tr n Lay ∧
      ∀ c k, (∃ i j, (Refine.Ownership.realize m tr n Lay).Claims i j c k) ↔ HeapFirst m tr n Lay c k :=
  (h.execution tr_ok).realize

/-- **The floor is bounded by the run's own allocations.** At every step at
an allocation hint, the destination holds a pointer at or above the derived
floor and below `2^64`. -/
theorem alloc_above (h : AllocatorContract R base ws sites makers m tr n allocs) {k : Nat} (hk : k < n)
    {site : AllocSite} (mem : site ∈ sites) (pc : (tr k).pc = base + site.pc) :
    ∃ v, (CellRef.read m (tr k) site.dst).map (·.val) = some v ∧
      (R.layout ws (tr 0).fp).floor ≤ v ∧ v < 2^64 := by
  obtain ⟨a, ha, _, _, hv, _⟩ := h.complete k hk site mem pc
  have ab := h.above a ha
  have bl := h.below a ha
  exact ⟨a.seg.base, hv, by simp only [Relocation.layout]; omega, by omega⟩

/-- An allocated cell is a heap cell of the derived layout and not a runner cell. -/
theorem alloc_heap (h : AllocatorContract R base ws sites makers m tr n allocs) {a : Allocation}
    (ha : a ∈ allocs) {c : Nat} (hc : a.seg.has c = true) :
    (R.layout ws (tr 0).fp).floor ≤ c ∧ c < 2^64 ∧ (R.layout ws (tr 0).fp).runner c = false := by
  have ab := h.above a ha
  have bl := h.below a ha
  simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq] at hc
  have lo : (R.layout ws (tr 0).fp).floor ≤ c := by simp only [Relocation.layout]; omega
  refine ⟨lo, by omega, ?_⟩
  cases e : (R.layout ws (tr 0).fp).runner c
  · rfl
  · exact absurd ((R.layout_ordered ws _ h.floor).below e) (Nat.not_lt.mpr lo)

/-- Distinct allocations in the list share no cell. -/
theorem apart (h : AllocatorContract R base ws sites makers m tr n allocs) {i j : Nat}
    (hi : i < allocs.length) (hj : j < allocs.length) (ne : i ≠ j) : allocs[i].seg.Disjoint allocs[j].seg := by
  have pw := List.pairwise_iff_getElem.mp h.disjoint
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact pw i j hi hj lt
  · exact fun c a b => pw j i hj hi lt c b a

/-- A heap cell is in exactly one allocated segment (by list position). -/
theorem owner_unique (h : AllocatorContract R base ws sites makers m tr n allocs) {i j c : Nat}
    (hi : i < allocs.length) (hj : j < allocs.length) (a : allocs[i].seg.has c = true)
    (b : allocs[j].seg.has c = true) : i = j :=
  Classical.byContradiction fun ne => h.apart hi hj ne c a b

/-- No step before an allocation reads a cell of it. -/
theorem no_early (h : AllocatorContract R base ws sites makers m tr n allocs) {a : Allocation} (ha : a ∈ allocs)
    {c k : Nat} (hc : a.seg.has c = true) (lt : k < a.step) : ¬Accesses m (tr k) c := by
  intro acc
  have := (h.fresh a ha).no_access lt acc
  rw [hc] at this
  contradiction

end AllocatorContract

/-! ## Negative controls -/

section Controls

variable {R : Relocation} {base : Nat} {ws : List Int} {sites : List AllocSite} {makers : List Nat}
  {m : Memory}
  {tr : Nat → Registers} {n : Nat} {allocs : List Allocation}

/-- **Degenerate layout.** A relocation whose floor lies above a pointer the
run receives from an allocation hint is rejected. -/
theorem not_of_low_alloc {k : Nat} (hk : k < n) {site : AllocSite} (mem : site ∈ sites)
    (pc : (tr k).pc = base + site.pc) {v : Nat} (hv : (CellRef.read m (tr k) site.dst).map (·.val) = some v)
    (low : v < R.floor) : ¬AllocatorContract R base ws sites makers m tr n allocs := by
  intro h
  obtain ⟨v', hv', lo, _⟩ := h.alloc_above hk mem pc
  rw [hv] at hv'
  cases hv'
  simp only [Relocation.layout] at lo
  omega

/-- **Degenerate layout.** A relocation that does not fit below `2^64` is rejected. -/
theorem not_of_wrap (wrap : 2^64 ≤ R.floor) : ¬AllocatorContract R base ws sites makers m tr n allocs :=
  fun h => absurd h.floor (Nat.not_lt.mpr wrap)

/-- **Overlap.** Two allocations sharing a cell are rejected. -/
theorem not_of_overlap {i j c : Nat} (hi : i < allocs.length) (hj : j < allocs.length) (ne : i ≠ j)
    (a : allocs[i].seg.has c = true) (b : allocs[j].seg.has c = true) :
    ¬AllocatorContract R base ws sites makers m tr n allocs :=
  fun h => ne (h.owner_unique hi hj a b)

/-- **Late allocation.** An allocation over a cell that an earlier step read
is rejected. -/
theorem not_of_early {a : Allocation} (ha : a ∈ allocs) {c k : Nat} (hc : a.seg.has c = true)
    (lt : k < a.step) (acc : Accesses m (tr k) c) : ¬AllocatorContract R base ws sites makers m tr n allocs :=
  fun h => h.no_early ha hc lt acc

/-- **Runner cell.** An allocation below the floor (over code, stack, frames
or builtin segments) is rejected. -/
theorem not_of_below_floor {a : Allocation} (ha : a ∈ allocs) (low : a.seg.base < R.floor) :
    ¬AllocatorContract R base ws sites makers m tr n allocs :=
  fun h => absurd (h.above a ha).1 (Nat.not_le.mpr low)

end Controls

end HairyCairoSpec.Trust
