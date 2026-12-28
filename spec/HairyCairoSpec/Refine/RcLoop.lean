import HairyCairoSpec.Refine.Libfuncs.Squash
import HairyCairoSpec.Refine.Squash.Bounds
import HairyCairoSpec.Refine.RcExits
import HairyCairoSpec.Refine.RcSegment

/-! # The range-check pointer through a dictionary squash

`exitsOf` (`Refine/RcExits.lean`) follows forward control flow only. The code of
`felt252_dict_squash` contains an access loop and a recursion over the distinct keys, so how far
it advances the range-check pointer depends on the data, and so does its `ap` change. This file
supplies the pointer law of that code, from the code alone:

* `squashOf` recognizes the code: four pushes, decoded from the instructions, followed by
  exactly the checked body `Squash.body`. Nothing about the libfunc's name is consulted;
* `Trace.advance` is the invariant over both loops, from the protocol relation that the squash
  refinement proof extracts from the actual run: each group consumes one cell for its first
  index, one per repeated access and one for its slack, and each comparison one or four more.
  The pointer never moves backwards and moves by at most the run's `ap` growth;
* `squash_pointer` is the law the walk of a whole program uses (`Refine/RcFlow.lean`): a run
  through the code leaves at its end, in its frame, with the pointer in `[ap - 5]`, advanced by
  at least two cells and by at most one per step;
* `squash_checked` says what the segment premise gives for the squash itself: every range-check
  cell its map theorem (`dict_squash_correct`) relies on lies below the pointer it hands on.

The law assumes no range check, no hint and no property of the dictionary. It does not discharge
`external_squash`, whose other conditions concern the arena and the address ranges.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The buffer that the push at `ap` offset `d` reads, in the frame of the fragment's entry, if
the instruction has the shape of `Squash.put`. -/
def pushOf (d : Nat) (i : Instr) : Option (CellRef × Nat) :=
  match i.body with
  | .assertEq _ (.deref c) => some (toEntry d c, 0)
  | .assertEq _ (.binOp .add c (.imm n)) => some (toEntry d c, n.toNat)
  | _ => none

/-- The inputs of a squash, when the code is exactly the squash of those inputs. The decoding of
the pushes is a guess. The comparison with the emitted code decides. -/
def squashOf (code : List Instr) : Option Squash.Inputs :=
  match code with
  | i :: j :: k :: l :: _ => do
    let x : Squash.Inputs := ⟨← pushOf 0 i, (← pushOf 1 j).1, ← pushOf 2 k, ← pushOf 3 l⟩
    if code = x.push.emit 0 ++ Squash.body ∧ (x.push.emit 0).all Instr.valid = true then some x
    else none
  | _ => none

/-- Where a squash hands on the range-check pointer: the first of its five output cells. -/
def squashOut : CellRef × Nat := (⟨.ap, -5⟩, 0)

theorem squashOf_code {code : List Instr} {x : Squash.Inputs} (h : squashOf code = some x) :
    code = x.push.emit 0 ++ Squash.body ∧ (x.push.emit 0).all Instr.valid = true := by
  unfold squashOf at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    split at h
    case isFalse => cases h
    rename_i ok
    cases h
    exact ok
  · cases h

namespace Squash

open HairyCairoSpec.Sierra.Dictionary

/-- A run through the groups takes at least one step per cell of `ap` growth. -/
theorem groups_space {H : Heap} {start edge big rc out key endRc stop : Felt} {u : Usage}
    (h : Groups H start edge big rc out key endRc stop u) : u.space ≤ u.steps := by
  induction h with
  | last => simp only [Usage.last]; omega
  | @more _ _ _ _ _ _ _ route _ _ _ _ _ _ ih =>
    cases route <;> simp only [Usage.push, Comparison.space, Comparison.steps] <;> omega

/-- **The loop invariant, composed over a whole squash.** The pointer moves forward past the two
cells of the arena check and past every cell of the groups, by at most the `ap` growth, which is
at most the number of steps. -/
theorem trace_advance {H : Heap} {rc g a e endRc g' a' p q : Felt} {u : Usage}
    (h : Trace H rc g a e endRc g' a' p q u) (room : rc.val + u.steps < PRIME) :
    rc.val + 2 ≤ endRc.val ∧ endRc.val ≤ rc.val + u.space ∧ u.space ≤ u.steps := by
  obtain ⟨_, start, v, _, core, _, _, rfl⟩ := h
  dsimp only at room ⊢
  have two := plus_two (x := rc) (by omega)
  rcases core with ⟨_, rfl, _, rfl⟩ | ⟨_, big, first, next, z, entry, groups, _, rfl⟩
  · dsimp only
    omega
  have small := groups_space groups
  dsimp only at room ⊢
  have ptr : rc.val + 2 ≤ next.val ∧ next.val ≤ rc.val + 3 := by
    rcases entry with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · rw [plus_one (by omega)]; omega
    · omega
  have adv := groups_advance groups (by split at room <;> omega)
  split <;> omega

end Squash

/-- **The pointer law of a squash.** A run through code that `squashOf` recognizes, from a state
whose range-check buffer reads pointer `q`, leaves at the end of the code in the same frame, with
`ap` no lower. The pointer it hands on is at least `q + 2` and at most one cell per step
further. -/
theorem squash_pointer {code : List Instr} {x : Squash.Inputs} (h : squashOf code = some x)
    {mem : Memory} {s t : Registers} {n : Nat} (total : ∀ i, (mem i).isSome)
    (load : Loaded mem s.pc (wordsOf code)) (fit : s.pc + codeSize code < 2 ^ 64)
    (frame : s.fp < 2 ^ 64)
    (run : RunS mem (fun u => InRange s.pc (codeSize code) u.pc ∧ u.ap < 2 ^ 64) n s t)
    (exit : ¬ InRange s.pc (codeSize code) t.pc) {p : Felt} (read : x.rc.1.read mem s = some p)
    (room : p.val + x.rc.2 + n < PRIME) :
    t.pc = s.pc + codeSize code ∧ t.fp = s.fp ∧ s.ap ≤ t.ap ∧
      ∃ r : Felt, squashOut.1.read mem t = some r ∧
        p.val + x.rc.2 + 2 ≤ r.val ∧ r.val ≤ p.val + x.rc.2 + n := by
  obtain ⟨rfl, valid⟩ := squashOf_code h
  have size : codeSize (x.push.emit 0 ++ Squash.body) = x.width + 180 := Squash.size x
  rw [size] at fit run exit ⊢
  obtain ⟨front, tail⟩ := loaded_appendCode.mp load
  obtain ⟨m, rfl, pushed, rest⟩ := Squash.enter_body valid front run exit
  have lower := x.range
  let base := s.pc + x.width - 4
  have endEq : base + 184 = s.pc + (x.width + 180) := by unfold base; omega
  let w : Squash.Walk := ⟨mem, t, base, 184, by omega, by
    unfold InRange at *
    unfold base at *
    omega, total⟩
  have start : w.base + 4 = s.pc + x.width := by
    change base + 4 = _
    unfold base
    omega
  have layout : Squash.Layout w := Squash.Layout.of_loaded rfl (by rw [start]; exact tail)
  have exec : w.At m 4 (s.ap+4) s.fp := by
    unfold Squash.Walk.At
    rw [start]
    apply rest.mono
    intro v hv
    exact ⟨by change v.pc < base + 184; rw [endEq]; exact hv.1.2, hv.2⟩
  obtain ⟨b, u, steps, ap, trace, stop⟩ := layout.execute (a := s.ap) exec frame
  change t = ⟨base + 184, b+5, s.fp⟩ at stop
  have first : Squash.get mem s.ap = p + Felt.ofNat' x.rc.2 := by
    have eq := Squash.put_value (i := 0) (c := x.rc.1) (k := x.rc.2) pushed.1 read
    rwa [Nat.add_zero, Felt.ofInt_natCast] at eq
  have value : (Squash.get mem s.ap).val = p.val + x.rc.2 := by
    rw [first, Squash.plus_val (by omega)]
  have adv := Squash.trace_advance trace (by
    change (Squash.get mem s.ap).val + _ < _
    omega)
  change (Squash.get mem s.ap).val + 2 ≤ (Squash.get mem b).val ∧
    (Squash.get mem b).val ≤ (Squash.get mem s.ap).val + _ ∧ _ at adv
  refine ⟨by rw [stop]; exact endEq, by rw [stop], by rw [stop]; dsimp only; omega,
    Squash.get mem b, ?_, by omega, by omega⟩
  rw [stop]
  exact ((Squash.Slot.a 0).read mem _ b s.fp 5 0).trans (w.read b)

/-- **What the squash itself relies on.** The range checks its map theorem assumes, those of
`[q, r)` for the received pointer `q` and the pointer `r` it hands on, follow from any
range-checked segment that contains both pointers. No cell at or past `r` is needed. -/
theorem squash_checked {mem : Memory} {start stop : Nat} (seg : RcSegment mem start stop)
    {q r : Nat} (lo : start ≤ q) (hi : r ≤ stop) : Squash.Checked mem q r :=
  fun i h₁ h₂ v hv => seg.valid i (by omega) (by omega) v hv

end HairyCairoSpec.Refine
