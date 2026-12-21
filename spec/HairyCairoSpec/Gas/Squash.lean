import HairyCairoSpec.Sierra.Libfuncs.Squash

/-! # The gas a dictionary squash returns, indexed by entry count

`felt252_dict_squash` (`Sierra.dictSquash`) hands the counter back increased by a refund of
`4050` per *repeated* access (`Dictionary.Trace`: `endGas = gas + repeated · 4050`). Upstream
prepays that refund at every dictionary access, so a whole-program ledger needs an upper bound
on the refund in terms of the dictionary's entry count (the number of access records between the
dictionary's start and its final pointer).

This module proves that bound from the squash relation alone, by induction over the squash loop
(`Dictionary.Groups`): every nonempty squash has at least one key, so with `n` access records
the refund is at most `4050 · (n - 1)`, and the returned counter is at most the counter handed
in plus that amount (`squash_refund_le`). The record count is tied to the dictionary pointers
(`last = n · 3 + start`, `start` read from the segment arena by `Finalize`).

**Not yet composed.** The whole-program ledger (`Gas.Ledger`) does not use this bound: closing
`gas_metadata` for programs that squash dictionaries also needs a dictionary account (the
prepaid credit carried by each dictionary value from `felt252_dict_new` through every
access, call and join to the squash), the segment-arena reads in the ledger's level, and a
tariff for the squash fragment, whose step count is dynamic. Those remain open.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Sierra.Dictionary
open HairyCairoSpec.Sierra (Value)

/-- Every squash loop processes at least one key (induction over the groups). -/
theorem groups_keys_pos {H : Sierra.Heap} {start endMinusOne big rc out key endRc stop : Felt}
    {u : Usage} (h : Groups H start endMinusOne big rc out key endRc stop u) : 1 ≤ u.keys := by
  induction h with
  | last _ => simp [Usage.last]
  | more _ _ _ ih => simp only [Usage.push]; omega

/-- The core of a squash over `n` records: the record count fixes the final pointer, and the
repeated accesses are fewer than the records unless there are none. -/
theorem core_count {H : Sierra.Heap} {rc start last endRc out stop : Felt} {v : Usage}
    (h : Core H rc start last endRc out stop v) :
    last = Felt.ofNat' v.count * 3 + start ∧ (v.repeated + 1 ≤ v.count ∨ v.repeated = 0) := by
  rcases h with ⟨rfl, -, -, rfl⟩ | ⟨-, big, first, nextRc, w, -, groups, hl, rfl⟩
  · refine ⟨?_, Or.inr rfl⟩
    apply Fin.ext
    rw [Felt.val_add, Fin.val_mul, Felt.val_ofNat']
    simp [Usage.count, Nat.mod_eq_of_lt start.isLt]
  · have := groups_keys_pos groups
    refine ⟨by simpa [Usage.count] using hl, ?_⟩
    left
    simp only [Usage.count]
    omega

/-- **The squash refund is bounded by the entry count.** Every run of `felt252_dict_squash` on a
dictionary whose final pointer is `n` records past its start (as registered in the segment arena)
returns a counter at most the counter handed in plus `4050 · (n - 1)` (nothing for an empty
dictionary). -/
theorem squash_refund_le {H : Sierra.Heap} {rc gas arena last endRc endGas endArena out stop : Felt}
    {u : Usage} (h : Trace H rc gas arena last endRc endGas endArena out stop u) :
    ∃ start n, Finalize H rc arena last start ∧ last = Felt.ofNat' n * 3 + start ∧
      endGas.val ≤ gas.val + 4050 * (n - 1) := by
  obtain ⟨-, start, v, fin, core, hg, -, -⟩ := h
  obtain ⟨hl, hr⟩ := core_count core
  refine ⟨start, v.count, fin, hl, ?_⟩
  rw [hg, Felt.val_add]
  have hm : (Felt.ofNat' v.repeated * 4050).val ≤ v.repeated * 4050 := by
    rw [Fin.val_mul, Felt.val_ofNat']
    calc (v.repeated % PRIME * (4050 : Felt).val) % PRIME
        ≤ v.repeated % PRIME * (4050 : Felt).val := Nat.mod_le _ _
      _ ≤ v.repeated * 4050 := by
        apply Nat.mul_le_mul (Nat.mod_le _ _)
        rw [show (4050 : Felt) = Felt.ofNat' 4050 from rfl, Felt.val_ofNat']
        exact Nat.mod_le _ _
  have hrep : v.repeated ≤ v.count - 1 := by omega
  calc (gas.val + (Felt.ofNat' v.repeated * 4050).val) % PRIME
      ≤ gas.val + (Felt.ofNat' v.repeated * 4050).val := Nat.mod_le _ _
    _ ≤ gas.val + 4050 * (v.count - 1) := by
      have : v.repeated * 4050 ≤ 4050 * (v.count - 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hrep
      omega

/-- The same bound on the relation: the counter in result slot 1 of a squash is at most the
counter in argument slot 1 plus `4050 · (n - 1)`, for the record count `n` of the dictionary. -/
theorem dictSquash_gas_le {H : Sierra.RunContext} {b : Nat} {vals outs : List Value}
    (rel : (Sierra.dictSquash.atRun H).rel b vals outs) :
    ∃ r g a d g' start n, vals[1]? = some [g] ∧ outs[1]? = some [g'] ∧
      vals = [[r], [g], [a], [d]] ∧ Finalize H.heap r a d start ∧ d = Felt.ofNat' n * 3 + start ∧
      g'.val ≤ g.val + 4050 * (n - 1) := by
  obtain ⟨-, r, g, a, d, r', g', a', p, q, u, rfl, rfl, tr⟩ := rel
  obtain ⟨start, n, fin, hd, le⟩ := squash_refund_le tr
  exact ⟨r, g, a, d, g', start, n, rfl, rfl, rfl, fin, hd, le⟩

end HairyCairoSpec.Gas
