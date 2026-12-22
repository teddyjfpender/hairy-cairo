import HairyCairoSpec.Gas.Arena
import HairyCairoSpec.Trust.Runtime

/-! # The two segment-arena contracts

Two opt-in contracts speak about the segment arena, under two policy ids:

* `runtime.segment_arena` (`Trust.ArenaFresh`) closes `external_arena` rows. At each allocation
  the counters fit, and an earlier slot whose start is used again is an empty segment.
* `runtime.segment_arena_gas` (`Gas.ArenaHost`) closes `gas_metadata` rows. The table is validated:
  each segment starts one cell after the previous one ends (`Gas.Arena.Valid`), and every
  allocation and squash uses a row of it.

They are not interchangeable, so each keeps its own id and neither counts the other's rows:

* The gas contract gives the slot condition of the other one, because validated starts strictly
  increase (`starts_lt`). It says nothing about the counters, so `ArenaFresh` follows only when
  their bounds are supplied (`arenaFresh_of_valid`, premise `ArenaCounters`).
* `ArenaFresh` does not give the gas contract. It holds in the layout of the pinned runner, where a
  segment starts where the previous one ends, and `Gas.Arena.Valid` fails there
  (`Gas.Arena.not_valid_of_adjacent`, `HostTests.empties_refute_gas_arena`).
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary
open HairyCairoSpec.Gas (Arena NewBound)

/-- The counter bounds of `ArenaContract`, which the gas contract does not state. -/
structure ArenaCounters (info count finalized : Felt) : Prop where
  /-- The next count is representable. -/
  countBound : count.val + 1 < PRIME
  /-- Finalization cannot precede allocation. -/
  ordered : finalized.val ≤ count.val
  /-- The address of the next info slot is representable. -/
  indexBound : info.val + count.val * 3 < PRIME

/-- In a validated table the starts strictly increase. -/
theorem starts_lt {A : Arena} {H : Heap} (ok : A.Valid H) {i j : Nat} (lt : i < j) (hj : j < A.size)
    {s t : Felt} (hs : H (A.row i) = some s) (ht : H (A.row j) = some t) : s.val < t.val := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    obtain ⟨u, e, hu, he, le⟩ := ok.rows j (by omega)
    have step := ok.next j e t hj he ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | rfl
    · have := ih h (by omega) hu
      omega
    · cases hs.symm.trans hu
      omega

/-- Row `i` of a table whose addresses do not wrap. -/
theorem row_eq {A : Arena} {i n : Nat} (le : i ≤ n) (fit : A.info.val + n * 3 < PRIME) :
    A.row i = A.info.val + i * 3 := by
  have small : i < PRIME := by omega
  have vi : (Felt.ofNat' i).val = i := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt small]
  have v3 : (3 : Felt).val = 3 := by decide
  unfold Arena.row
  rw [Felt.val_add, Felt.val_mul, vi, v3, Nat.mod_eq_of_lt (a := i * 3) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **From the gas contract to the arena conditions**, given the counter bounds. -/
theorem arenaContract_of_valid {A : Arena} {H : Heap} {info count finalized : Felt}
    (ok : A.Valid H) (table : info = A.info) (row : count.val < A.size)
    (counters : ArenaCounters info count finalized) : ArenaContract H info count finalized where
  countBound := counters.countBound
  ordered := counters.ordered
  indexBound := counters.indexBound
  distinct := by
    subst table
    intro i j x lt le hi hj
    have fit := counters.indexBound
    rw [← row_eq (Nat.le_trans (Nat.le_of_lt lt) le) fit] at hi
    rw [← row_eq le fit] at hj
    have := starts_lt ok lt (by omega) hi hj
    omega

/-- **`runtime.segment_arena` from `runtime.segment_arena_gas` and the counters.** At an allocation
that uses a row of a validated table, the counter bounds are all that is missing. -/
theorem arenaFresh_of_valid {A : Arena} {H : Heap} {vs : List Value} (ok : A.Valid H)
    (new : NewBound A H vs)
    (counters : ∀ p a info count finalized start, vs = [[p]] → Address p a →
      Allocation H a info count finalized start → ArenaCounters info count finalized) :
    ArenaFresh H vs := by
  intro p a info count finalized start hv addr alloc
  obtain ⟨table, row⟩ := new p a info count finalized start hv addr alloc
  exact arenaContract_of_valid ok table row (counters p a info count finalized start hv addr alloc)

end HairyCairoSpec.Trust
