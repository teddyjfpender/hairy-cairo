import HairyCairoSpec.Trust.Allocator

/-! # The minimal allocation statement (`alloc.segments`, issue #44)

`AllocatorContract` (`Trust/Allocator.lean`) is a 13-field structure over a
trace. Five fields describe the runner layout (`origin`, `image`, `frame`,
`registers`, `bounded`); the other eight are the allocation statement proper.
`AllocMinimal` states those eight over an abstract trace, without the
ownership types, and `allocMinimal_of_contract` proves that the contract
implies it:

| `AllocatorContract` | `AllocMinimal` | instance |
| --- | --- | --- |
| `floor` | `floor_lt` | `R.floor` |
| `complete` | `complete` | `Hinted k`: step `k` is at an allocation site |
| `exact` | `exact` | `Made k s`: a site's hint made `s`; `Maker k`: step `k` is at a maker |
| `above` | `above` | |
| `below` | `below` | |
| `fresh` (`Untouched`) | `fresh` | `Reads k c`: step `k` accesses `c` |
| `disjoint` | `disjoint` | |
| `cover` | `cover` | |

A maker is a dictionary, system-call or cheatcode hint of the artifact, which
may allocate too.

**No model theorem.** The cairo-vm-lean model at `3872c12d` has no
`AllocSegment` hint, so nothing there implies this statement. It stays a
trusted premise. The runtime checks `segments_disjoint` and
`segment_allocations` test the fields `disjoint`, `above`, `below` and part of
`complete` on the tested runs only.
-/

namespace HairyCairoSpec.Trust

/-- An allocated segment after relocation, `[base, stop)`. -/
structure AllocSeg where
  /-- First address. -/
  base : Nat
  /-- One past the last address. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- The segment holds the address. -/
def AllocSeg.Has (s : AllocSeg) (c : Nat) : Prop := s.base ≤ c ∧ c < s.stop

/-- Two segments share no address. -/
def AllocSeg.Apart (s t : AllocSeg) : Prop := ∀ c, s.Has c → t.Has c → False

/-- **Minimal allocation statement** over a trace of `n` steps: `Reads k c`
(step `k` reads cell `c`), `Hinted k` (step `k` is at an allocation hint),
`Maker k` (step `k` is at another hint that may allocate), `Made k s` (that
step's allocation hint has `s.base` in its destination, with the hinted size),
and the allocations `(step, segment)`. -/
structure AllocMinimal (n floor : Nat) (Reads : Nat → Nat → Prop) (Hinted Maker : Nat → Prop)
    (Made : Nat → AllocSeg → Prop) (allocs : List (Nat × AllocSeg)) : Prop where
  /-- The heap floor is a real address. -/
  floor_lt : floor < 2 ^ 64
  /-- Every hinted step allocates. -/
  complete : ∀ k, k < n → Hinted k → ∃ a ∈ allocs, a.1 = k ∧ Made k a.2
  /-- Every allocation is made by a hinted step or at a maker. -/
  exact : ∀ a ∈ allocs, a.1 < n ∧ (Hinted a.1 ∧ Made a.1 a.2 ∨ Maker a.1)
  /-- Allocations are heap segments. -/
  above : ∀ a ∈ allocs, floor ≤ a.2.base ∧ a.2.base ≤ a.2.stop
  /-- Allocations are relocated below `2^64`. -/
  below : ∀ a ∈ allocs, a.2.stop < 2 ^ 64
  /-- No step before an allocation reads its cells. -/
  fresh : ∀ a ∈ allocs, ∀ k, k < a.1 → ∀ c, Reads k c → ¬ a.2.Has c
  /-- Allocations are pairwise disjoint. -/
  disjoint : allocs.Pairwise fun a b => a.2.Apart b.2
  /-- Every heap cell a step reads is allocated. -/
  cover : ∀ k, k < n → ∀ c, Reads k c → floor ≤ c → ∃ a ∈ allocs, a.2.Has c

/-- The statement is not contradictory: a trace with no steps satisfies it. -/
theorem allocMinimal_empty (Reads : Nat → Nat → Prop) (Hinted Maker : Nat → Prop)
    (Made : Nat → AllocSeg → Prop) : AllocMinimal 0 0 Reads Hinted Maker Made [] where
  floor_lt := by decide
  complete := fun _ h => absurd h (Nat.not_lt_zero _)
  exact := fun _ h => by cases h
  above := fun _ h => by cases h
  below := fun _ h => by cases h
  fresh := fun _ h => by cases h
  disjoint := List.Pairwise.nil
  cover := fun _ h => absurd h (Nat.not_lt_zero _)

section Contract

open HairyCairoSpec.Casm HairyCairoSpec.Refine.Ownership

/-- An allocation of the contract as a pair (step, segment). -/
def Allocation.minimal (a : Allocation) : Nat × AllocSeg := (a.step, ⟨a.seg.base, a.seg.stop⟩)

theorem has_minimal (a : Allocation) (c : Nat) :
    a.minimal.2.Has c ↔ a.seg.has c = true := by
  simp only [Allocation.minimal, AllocSeg.Has, Segment.has, Bool.and_eq_true, decide_eq_true_eq]

/-- **The declared contract gives the minimal statement**, makers included. -/
theorem allocMinimal_of_contract {R : Relocation} {base : Nat} {ws : List Int}
    {sites : List AllocSite} {makers : List Nat} {m : Memory} {tr : Nat → Registers} {n : Nat}
    {allocs : List Allocation} (h : AllocatorContract R base ws sites makers m tr n allocs) :
    AllocMinimal n R.floor (fun k c => Accesses m (tr k) c)
      (fun k => ∃ site ∈ sites, (tr k).pc = base + site.pc)
      (fun k => ∃ o ∈ makers, (tr k).pc = base + o)
      (fun k s => ∃ site ∈ sites, site.Hit base m (tr k) ⟨k, ⟨s.base, s.stop⟩⟩)
      (allocs.map Allocation.minimal) where
  floor_lt := h.floor
  complete := by
    rintro k hk ⟨site, mem, pc⟩
    obtain ⟨a, ha, rfl, hit⟩ := h.complete k hk site mem pc
    exact ⟨a.minimal, List.mem_map_of_mem ha, rfl, site, mem, hit⟩
  exact := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨lt, made⟩ := h.exact a ha
    refine ⟨lt, made.imp ?_ id⟩
    rintro ⟨site, mem, hit⟩
    exact ⟨⟨site, mem, hit.1⟩, site, mem, hit⟩
  above := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h.above a ha
  below := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h.below a ha
  fresh := by
    intro x hx k lt c acc has
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h.no_early ha ((has_minimal a c).mp has) lt acc
  disjoint := by
    rw [List.pairwise_map]
    exact h.disjoint.imp fun {a b} apart c l r =>
      apart c ((has_minimal a c).mp l) ((has_minimal b c).mp r)
  cover := by
    intro k hk c acc le
    obtain ⟨a, ha, has⟩ := h.cover k hk c acc le
    exact ⟨a.minimal, List.mem_map_of_mem ha, (has_minimal a c).mpr has⟩

end Contract

end HairyCairoSpec.Trust
