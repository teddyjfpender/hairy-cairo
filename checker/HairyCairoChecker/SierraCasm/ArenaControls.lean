import HairyCairoChecker.SierraCasm.OwnershipAdversary
import HairyCairoSpec.Refine.ArenaLog

/-! # Controls for the arena check

`HairyCairoSpec.Refine.ArenaLog` proves what an accepted run of the wrapper's
`validate_segment_arena` gives a program's dictionaries. The kernel evaluates
the examples here.

* `dict_refused`: the run in which a new dictionary reads another one's value
  (`Adversary.dict_read`) cannot be completed. No memory with that run's last
  arena record and table has a run through the check.
* `pair_run`, `pair_log`, `pair_paired`, `pair_validated`: every premise of
  `Arena.Log.checked` holds in one concrete memory, with two dictionaries
  squashed in the opposite order.
* `alone_run`, `alone_starts`: the check by itself accepts a table in which
  two dictionaries have one start. The rows need the squashes of the log.
-/

namespace HairyCairoChecker.V1.Adversary

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.WriteOnce
open HairyCairoSpec.Refine.WriteOnce.Arena
open HairyCairoChecker.V1.Composed (traceB traceB_sound)
open HairyCairoChecker.V1.Own

/-! ## The dishonest dictionary run -/

/-- **The check refuses the dishonest dictionary run.** Take any memory that
holds the last arena record of `dict_read` (at 529) and the two cells of its
table that the check compares, the first end at 541 and the second start at
543. However the rest is chosen, and wherever the check is placed, it has no
run from the arena pointer 532 to its end. -/
theorem dict_refused {mem : Memory} {k : Int} {n : Nat} {s u : Registers}
    (record : mem 529 = dictMemory 529 ∧ mem 530 = dictMemory 530)
    (table : mem 541 = dictMemory 541 ∧ mem 543 = dictMemory 543)
    (code : Loaded mem s.pc (wordsOf (arenaCheck k))) (valid : (arenaCheck k).all Instr.valid = true)
    (small : s.pc + 24 < 2 ^ 64) (passed : CellRef.read mem s ⟨.ap, -k⟩ = some 532) :
    ¬(RunIn mem (InRange s.pc 24) n s u ∧ ¬InRange s.pc 24 u.pc) := by
  rintro ⟨run, out⟩
  obtain ⟨arena, count, ha, -, hn, -, -, -, sizes⟩ := arenaCheck_sound code valid small run out
  cases passed.symm.trans ha
  have two : dictMemory 530 = some 2 := by decide +kernel
  have at530 : mem 530 = some count := hn
  rw [record.2, two] at at530
  cases at530
  rcases sizes with ⟨zero, -⟩ | ⟨-, -, -, info, hi, links⟩
  · exact absurd zero (by decide)
  have base : dictMemory 529 = some 540 := by decide +kernel
  have at529 : mem 529 = some info := hi
  rw [record.1, base] at at529
  cases at529
  obtain ⟨e, he, hs, -⟩ := links
  have stop : dictMemory 541 = some 566 := by decide +kernel
  have start : dictMemory 543 = some 563 := by decide +kernel
  have he : mem 541 = some e := he
  have hs : mem 543 = some (e + 1) := hs
  rw [table.1, stop] at he
  rw [table.2, start] at hs
  cases he
  exact absurd hs (by decide)

/-- The record and table of `dict_read` are the ones named there: the program
returned the arena pointer 532, with two dictionaries made and two squashed. -/
theorem dict_record : dictMemory 529 = some 540 ∧ dictMemory 530 = some 2 ∧ dictMemory 531 = some 2 ∧
    (CellRef.read dictMemory (traceOf dictStates 178) ⟨.ap, -3⟩) = some 532 := by decide +kernel

/-! ## Runs of the check -/

/-- A trace that stays inside is a `RunIn`. -/
theorem runIn_of_trace {m : Memory} {inside : Nat → Prop} : ∀ {n : Nat} {tr : Nat → Registers},
    Trace m n tr → (∀ k, k < n → inside (tr k).pc) → RunIn m inside n (tr 0) (tr n)
  | 0, tr, _, _ => .done _
  | n + 1, tr, h, hin =>
    .step (hin 0 (Nat.succ_pos _)) (h 0 (Nat.succ_pos _))
      (runIn_of_trace (tr := fun k => tr (k + 1)) (fun k hk => h (k + 1) (by omega))
        fun k hk => hin (k + 1) (by omega))

/-- States of the check at word 1 on a table of two rows, with `ap = 40`. -/
def checkStates : List Registers :=
  [ ⟨1, 40, 40⟩, ⟨2, 41, 40⟩, ⟨3, 42, 40⟩, ⟨4, 42, 40⟩, ⟨8, 42, 40⟩, ⟨9, 43, 40⟩, ⟨11, 44, 40⟩,
    ⟨15, 44, 40⟩, ⟨16, 45, 40⟩, ⟨17, 46, 40⟩, ⟨19, 46, 40⟩, ⟨21, 47, 40⟩, ⟨23, 48, 40⟩,
    ⟨11, 48, 40⟩, ⟨13, 48, 40⟩, ⟨25, 48, 40⟩ ]

/-- The check at word 1 with the arena pointer in `[ap - 1]`. -/
def checkWords : List Int := wordsOf (arenaCheck 1)

/-- A table whose first row ends before it starts: `(10, 9)` and `(10, 20)`.
The arena record is at 26 and the table at 30. -/
def aloneMemory : Memory := memory checkWords
  [0, 30, 2, 2, 0, 10, 9, 0, 10, 20, 1, 0, 0, 0, 29, 2, 2, 30, 1, 9, 10, 33, 0]

set_option maxRecDepth 8000 in
/-- **The check alone accepts a backward row.** -/
theorem alone_run : Loaded aloneMemory 1 (wordsOf (arenaCheck 1)) ∧
    CellRef.read aloneMemory (traceOf checkStates 0) ⟨.ap, -1⟩ = some 29 ∧
    RunIn aloneMemory (InRange 1 24) 15 (traceOf checkStates 0) (traceOf checkStates 15) ∧
    ¬InRange 1 24 (traceOf checkStates 15).pc :=
  ⟨Automatic.loaded (by decide +kernel), by decide +kernel,
    runIn_of_trace (traceB_sound (by decide +kernel)) (by decide), by decide⟩

/-- Its two rows have the same start. So distinct starts do not follow from
the check without the squashes, which read forward from the start. -/
theorem alone_starts : aloneMemory 30 = some 10 ∧ aloneMemory 33 = some 10 := by decide +kernel

/-! ## Every premise at once -/

/-- Two empty dictionaries at 100 and 101. The program's arena records are at
50, behind the wrapper's first one, and the table is at 30. Squash 0 finishes
dictionary 1 and squash 1 finishes dictionary 0. The range-check cells of the
squashes are at 70 and 72. -/
def pairMemory : Memory := memory checkWords
  [0, 0, 0, 0, 0, 100, 100, 1, 101, 101, 0, 0, 0, 0, 65, 2, 2, 30, 1, 100, 101, 33, 0, 0, 0,
    30, 0, 0, 30, 1, 0, 30, 2, 0, 30, 2, 1, 30, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1]

set_option maxRecDepth 8000 in
/-- An accepted run of the check on that table. -/
theorem pair_run : Loaded pairMemory 1 (wordsOf (arenaCheck 1)) ∧
    CellRef.read pairMemory (traceOf checkStates 0) ⟨.ap, -1⟩ = some 65 ∧
    RunIn pairMemory (InRange 1 24) 15 (traceOf checkStates 0) (traceOf checkStates 15) ∧
    ¬InRange 1 24 (traceOf checkStates 15).pc :=
  ⟨Automatic.loaded (by decide +kernel), by decide +kernel,
    runIn_of_trace (traceB_sound (by decide +kernel)) (by decide), by decide⟩

private theorem small_cells {H : Sierra.Heap} {i : Nat} {x y : Felt} (hx : H i = some x)
    (hy : H (i + 1) = some y) (sx : x.val < 2 ^ 128) (sy : y.val < 2 ^ 128) :
    Squash.Checked H i (i + 2) := by
  intro j lo hi z hz
  rcases (by omega : j = i ∨ j = i + 1) with rfl | rfl
  · cases hx.symm.trans hz; exact sx
  · cases hy.symm.trans hz; exact sy

/-- The squash of an empty dictionary. -/
private theorem empty_squash {H : Sierra.Heap} {rc arena last : Felt}
    (fin : Sierra.Dictionary.Finalize H rc arena last last) :
    (Sierra.dictSquash H).rel 0 [[rc], [0], [arena], [last]] [[rc + 2], [0], [arena + 3], [0, 0]] :=
  ⟨rfl, _, _, _, _, _, _, _, _, _, _, rfl, rfl, by decide, last, ⟨0, 0, 7, 7⟩, fin,
    .inl ⟨rfl, rfl, rfl, rfl⟩, by decide, rfl, rfl⟩

/-- The arena history of the program: two allocations, then two squashes. -/
theorem pair_log : Log pairMemory 30 65 [100, 101] [(59, 101), (62, 100)] := by
  have l0 : Log pairMemory 30 53 [] [] :=
    .init (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l1 : Log pairMemory 30 56 [100] [] := l0.new (info' := 30) (count := 0) (closed := 0)
    (by decide +kernel) (by unfold Sierra.Dictionary.Allocation; decide +kernel)
  have l2 : Log pairMemory 30 59 [100, 101] [] := l1.new (info' := 30) (count := 1) (closed := 0)
    (by decide +kernel) (by unfold Sierra.Dictionary.Allocation; decide +kernel)
  have l3 : Log pairMemory 30 62 [100, 101] [(59, 101)] := l2.squash (rc := 70) (by decide +kernel)
    (small_cells (x := 1) (y := 0) (by decide +kernel) (by decide +kernel) (by decide) (by decide))
    (empty_squash ⟨30, 2, 0, 1, 0, by decide +kernel⟩)
  exact l3.squash (rc := 72) (by decide +kernel)
    (small_cells (x := 0) (y := 1) (by decide +kernel) (by decide +kernel) (by decide) (by decide))
    (empty_squash ⟨30, 2, 1, 0, 1, by decide +kernel⟩)

/-- Dictionary `d` goes to squash `1 - d`. -/
theorem pair_paired : Paired [100, 101] [(59, 101), (62, 100)] (fun d => 1 - d) where
  range := by decide
  once := by intro d e hd he; simp at hd he ⊢; omega
  advance := by
    intro d hd hf
    refine ⟨0, by decide, ?_⟩
    match d, hd with
    | 0, _ => rfl
    | 1, _ => rfl

/-- **The premises of `Arena.Log.checked` hold together**, and give each of
the two dictionaries its own start. -/
theorem pair_validated : Validated pairMemory 30 [100, 101] [(59, 101), (62, 100)] (fun d => 1 - d) :=
  pair_log.checked (s := traceOf checkStates 0) pair_run.1 (by decide) (by decide) pair_run.2.2.1
    pair_run.2.2.2 (by decide) pair_run.2.1 (by decide) pair_paired

end HairyCairoChecker.V1.Adversary
