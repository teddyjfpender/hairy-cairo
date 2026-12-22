import HairyCairoSpec.Trust.Model

/-! # Mirror: the minimal allocation statement (`alloc.segments`, issue #44)

The allocator contract lives on branch `codex/segment-ownership` as
`HairyCairoSpec.Trust.AllocatorContract` (`spec/HairyCairoSpec/Trust/Allocator.lean`,
sha256 `55fcb4ed1c4f2cd9f57355e78b620c24b4ac3366f27139af71df4b1096ee506d`
at `1d8caefa`), a 13-field structure over a trace. Five fields describe the
runner layout (`origin`, `image`, `frame`, `registers`, `bounded`); the
other eight are the allocation statement proper. `AllocMinimal` restates
those eight over an abstract trace, so that the statement can be qualified
without the ownership types:

| `AllocatorContract` | `AllocMinimal` |
| --- | --- |
| `floor` | `floor_lt` |
| `complete` | `complete` (`Hinted k` for `(tr k).pc = base + site.pc`) |
| `exact` | `exact` (`Made k s` for `AllocSite.Hit`) |
| `above` | `above` |
| `below` | `below` |
| `fresh` (`Untouched`) | `fresh` (`Reads k c` for an access of step `k`) |
| `disjoint` | `disjoint` |
| `cover` | `cover` |

**Nothing is claimed.** The cairo-vm-lean model at `3872c12d` has no
`AllocSegment` hint, so no model theorem implies this statement; it is
qualified, if at all, by the stage-3 runtime check (fresh segment indices,
disjoint after relocation, relocated end below `2^64`).

**Older than the merged contract.** `AllocatorContract` now also takes the
artifact's makers (dictionary, system-call and cheatcode hints), and its `exact`
admits an allocation at one of them. `AllocMinimal.exact` still describes the
version pinned above, so it is stronger than the merged field for programs with
makers.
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
`Made k s` (that hint's destination holds `s.base`, with the hinted size),
and the allocations `(step, segment)`. -/
structure AllocMinimal (n floor : Nat) (Reads : Nat → Nat → Prop) (Hinted : Nat → Prop)
    (Made : Nat → AllocSeg → Prop) (allocs : List (Nat × AllocSeg)) : Prop where
  /-- The heap floor is a real address. -/
  floor_lt : floor < 2 ^ 64
  /-- Every hinted step allocates. -/
  complete : ∀ k, k < n → Hinted k → ∃ a ∈ allocs, a.1 = k ∧ Made k a.2
  /-- Every allocation is made by a hinted step. -/
  exact : ∀ a ∈ allocs, a.1 < n ∧ Hinted a.1 ∧ Made a.1 a.2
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
theorem allocMinimal_empty (Reads : Nat → Nat → Prop) (Hinted : Nat → Prop)
    (Made : Nat → AllocSeg → Prop) : AllocMinimal 0 0 Reads Hinted Made [] where
  floor_lt := by decide
  complete := fun _ h => absurd h (Nat.not_lt_zero _)
  exact := fun _ h => by cases h
  above := fun _ h => by cases h
  below := fun _ h => by cases h
  fresh := fun _ h => by cases h
  disjoint := List.Pairwise.nil
  cover := fun _ h => absurd h (Nat.not_lt_zero _)

end HairyCairoSpec.Trust
