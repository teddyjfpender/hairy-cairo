import HairyCairoChecker.SierraCasm.ArenaControls
import HairyCairoChecker.SierraCasm.Dictionaries

/-! # Controls for the whole-run dictionary theorem

The kernel evaluates the examples here.

* `twice_enforced`, `twice_track`: every premise of `DictFlow.explained` holds
  in one concrete memory, for a run that makes a dictionary, accesses one key
  twice and squashes it. `twice_reads` applies the theorem: the second read
  returns 5, the value the first access wrote.
* `dict_not_enforced`: the arena condition fails for the dishonest run
  `Adversary.dict_read`, whatever else the memory holds.
* `refuse_*`: the static check refuses a dictionary that is copied, dropped,
  read twice from one value, lost at a join or handed to another function's
  arena slot.
-/

namespace HairyCairoChecker.V1.Adversary

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.WriteOnce
open HairyCairoSpec.Refine.DictFlow
open HairyCairoSpec.Trust (ArenaCondition)
open HairyCairoChecker.V1.Composed (traceB traceB_sound)
open HairyCairoChecker.V1.Own

/-! ## Every premise at once -/

/-- The arena records start at 50 and the table is at 30. The dictionary is at
100, with the accesses `(7, 0, 5)` and `(7, 5, 9)`. Its squash uses the
range-check cells from 70 and writes its output at 80. -/
def twiceCells : Memory := memory checkWords
  [0, 0, 0, 0, 0, 100, 106, 0, 0, 0, 0, 0, 0, 0, 59, 1, 1, 30, 0, 0, 0, 0, 0, 0, 0,
    30, 0, 0, 30, 1, 0, 30, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 7, 0, 0, 2, 0, 0, 0, 0, 7, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    7, 0, 5, 7, 5, 9]

/-- The same cells, indexed by field elements. -/
def twiceMemory : Memory := fun a => twiceCells (a % PRIME)

/-- The operation of each statement. -/
def twiceOps (i : Nat) : Option Op := [Op.new, .get, .finalize, .get, .finalize, .squash][i]?

/-- The invocations of the run. -/
def twiceCalls : List Call :=
  [ ⟨0, [[53]], [[56], [100]]⟩, ⟨1, [[100], [7]], [[103], [0]]⟩, ⟨2, [[103], [5]], [[103]]⟩,
    ⟨3, [[103], [7]], [[106], [5]]⟩, ⟨4, [[106], [9]], [[106]]⟩,
    ⟨5, [[70], [0], [56], [106]], [[76], [4050], [59], [80, 83]]⟩ ]

/-- States of the check at word 1 on a table of one row, with `ap = 40`. -/
def oneStates : List Registers :=
  [ ⟨1, 40, 40⟩, ⟨2, 41, 40⟩, ⟨3, 42, 40⟩, ⟨4, 42, 40⟩, ⟨8, 42, 40⟩, ⟨9, 43, 40⟩, ⟨11, 44, 40⟩,
    ⟨13, 44, 40⟩, ⟨25, 44, 40⟩ ]

private theorem checked_of {H : Sierra.Heap} {i n : Nat}
    (h : ∀ j, j < n → (H (i + j)).all fun x => decide (x.val < 2 ^ 128)) : Squash.Checked H i (i + n) := by
  intro j lo hi z hz
  have := h (j - i) (by omega)
  rw [show i + (j - i) = j by omega, hz] at this
  simpa using this

set_option maxRecDepth 8000 in
/-- The arena condition holds of this run. -/
theorem twice_enforced : ArenaCondition twiceOps twiceMemory twiceCalls 53 59 where
  field a := by simp [twiceMemory]
  opened := ⟨30, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  accepted := ⟨1, 8, traceOf oneStates 0, traceOf oneStates 8, Automatic.loaded (by decide +kernel), by decide,
    by decide, runIn_of_trace (traceB_sound (by decide +kernel)) (by decide), by decide, by decide,
    by decide +kernel⟩
  real := by
    intro e he o ho
    simp only [twiceCalls, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ho
    · exact ⟨by decide, by decide⟩
    · show (100 : Felt).val < _; decide
    · trivial
    · show (103 : Felt).val < _; decide
    · trivial
    · exact ⟨by decide, by decide, by decide, by decide, checked_of (n := 6) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
/-- The squash of two accesses to one key. -/
private theorem twice_squash :
    (Sierra.dictSquash twiceMemory).rel 0 [[70], [0], [56], [106]] [[76], [4050], [59], [80, 83]] := by
  refine ⟨rfl, _, _, _, _, _, _, _, _, _, _, rfl, rfl, by decide, 100, ⟨1, 1, 46, 35⟩, ?_, ?_, by decide, rfl, rfl⟩
  · exact ⟨30, 1, 0, 0, 0, by decide, by decide +kernel⟩
  · refine .inr ⟨by decide, 0, 7, 73, _, .inl ⟨rfl, by decide +kernel, rfl⟩,
      .last (slackRc := 75) (r := 1) ⟨0, 5, 103, 9, 2, by decide +kernel, ?_, ?_, by decide +kernel, by decide, ?_⟩,
      by decide, rfl⟩
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact .next (gap := 0) (y := 9) (by decide +kernel)
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ .done
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The final ledger. -/
def twiceLedger : Ledger := ⟨59, [⟨100, [⟨7, 0, 5⟩, ⟨7, 5, 9⟩], .done 0⟩], [(56, 106)]⟩

private theorem at_small {a : Nat} (h : a < PRIME) : Sierra.Dictionary.Address ⟨a, h⟩ a :=
  ⟨(Nat.mod_eq_of_lt h).symm, Nat.lt_of_lt_of_le h (Nat.le_add_right ..)⟩

private theorem twice_new : (Sierra.dictNew twiceMemory).rel 0 [[53]] [[53 + Felt.ofNat' 3], [100]] :=
  ⟨rfl, 53, 53, 30, 0, 0, 100, rfl, at_small (by decide), by unfold Sierra.Dictionary.Allocation; decide +kernel, rfl⟩

private theorem twice_get {p key prev : Felt} (h : Sierra.Dictionary.Open twiceMemory p.val key prev) :
    (Sierra.dictGet twiceMemory).rel 0 [[p], [key]] [[p + Felt.ofNat' 3], [prev]] :=
  ⟨rfl, p, key, p.val, prev, rfl, at_small p.isLt, h, rfl⟩

private theorem twice_put {p value : Felt} (h : Sierra.Dictionary.Close twiceMemory p.val value) :
    (Sierra.dictFinalize twiceMemory).rel 0 [[p], [value]] [[p]] :=
  ⟨rfl, p, value, p.val, rfl, at_small p.isLt, h, rfl⟩

/-- The invocations act on the ledger. -/
theorem twice_track : Track twiceOps twiceMemory twiceCalls ⟨53, [], []⟩ twiceLedger := by
  refine .cons (o := .new) rfl (Step.new (L := ⟨53, [], []⟩) (start := 100) twice_new) ?_
  refine .cons (o := .get) rfl (Step.get (L := ⟨56, [⟨100, [], .idle⟩], []⟩) (d := 0) (D := ⟨100, [], .idle⟩)
    (key := 7) (previous := 0) rfl rfl
    (twice_get (p := 100) (by unfold Sierra.Dictionary.Open; decide +kernel))) ?_
  refine .cons (o := .finalize) rfl (Step.finalize (L := ⟨56, [⟨100, [], .inside 7 0⟩], []⟩) (d := 0)
    (D := ⟨100, [], .inside 7 0⟩) (value := 5) rfl rfl
    (twice_put (p := 103) (by unfold Sierra.Dictionary.Close; decide +kernel))) ?_
  refine .cons (o := .get) rfl (Step.get (L := ⟨56, [⟨100, [⟨7, 0, 5⟩], .idle⟩], []⟩) (d := 0)
    (D := ⟨100, [⟨7, 0, 5⟩], .idle⟩) (key := 7) (previous := 5) rfl rfl
    (twice_get (p := 103) (by unfold Sierra.Dictionary.Open; decide +kernel))) ?_
  refine .cons (o := .finalize) rfl (Step.finalize (L := ⟨56, [⟨100, [⟨7, 0, 5⟩], .inside 7 5⟩], []⟩) (d := 0)
    (D := ⟨100, [⟨7, 0, 5⟩], .inside 7 5⟩) (value := 9) rfl rfl
    (twice_put (p := 106) (by unfold Sierra.Dictionary.Close; decide +kernel))) ?_
  exact .cons (o := .squash) rfl (Step.squash (L := ⟨56, [⟨100, [⟨7, 0, 5⟩, ⟨7, 5, 9⟩], .idle⟩], []⟩) (d := 0)
    (D := ⟨100, [⟨7, 0, 5⟩, ⟨7, 5, 9⟩], .idle⟩) rfl rfl twice_squash) .nil

/-- **The premises hold together, and the theorem applies**: every invocation is explained. -/
theorem twice_explained : ∀ e ∈ twiceCalls, ∀ o, twiceOps e.site = some o → Explained twiceMemory twiceLedger o e :=
  explained twice_enforced twice_track (by intro D hD; cases List.mem_singleton.mp hD; exact ⟨0, rfl⟩)

/-- The reads return zero first, and then the value the first access wrote. -/
theorem twice_reads : lastWrite [] 7 = 0 ∧ lastWrite [⟨7, 0, 5⟩] 7 = 5 ∧ lastWrite [⟨7, 0, 5⟩] 8 = 0 := by
  decide +kernel

/-! ## The dishonest run -/

/-- **The arena condition excludes the dishonest dictionary run.** No memory
with the arena record and the two table cells of `dict_read` satisfies
`ArenaCondition` at the arena pointer that run returned. -/
theorem dict_not_enforced {op : Nat → Option Op} {mem : Memory} {es : List Call} {p : Felt}
    (record : mem 529 = dictMemory 529 ∧ mem 530 = dictMemory 530)
    (table : mem 541 = dictMemory 541 ∧ mem 543 = dictMemory 543) : ¬ArenaCondition op mem es p 532 := by
  intro env
  obtain ⟨k, n, s, u, code, valid, small, run, out, -, passed⟩ := env.accepted
  exact dict_refused record table code valid small passed ⟨run, out⟩

/-! ## Refused programs -/

/-- A plan with one claim per statement, for a function that returns the arena. -/
def planOf (op : Nat → Option Op) (widths : Nat → List (List Nat)) (ctx : List (Refine.Env Slot)) : Plan :=
  ⟨op, widths, fun i => ctx[i]?, fun _ => [(1, .cell .arena)]⟩

/-- An invocation with a relation the check never reads. -/
def step (args : List Nat) (brs : List (Nat × List Nat)) : PStmt :=
  .invoke (fun _ => Sierra.nothing) args brs

/-- The arena in variable 0 and a dictionary in variable 1. -/
def held : Refine.Env Slot := [(0, 1, .cell .arena), (1, 1, .cell .dict)]

/-- The check accepts moving the dictionary to variable 2. -/
theorem accept_store : (planOf (fun _ => some (.move .keep)) (fun _ => [[1]])
    [held, [(0, 1, .cell .arena), (2, 1, .cell .dict)]]).stmtOk 0 held (step [1] [(1, [2])]) = true := by
  decide +kernel

/-- It refuses a copy. -/
theorem refuse_dup : (planOf (fun _ => some (.move .other)) (fun _ => [[1, 1]])
    [held, [(0, 1, .cell .arena), (2, 1, .cell .dict), (3, 1, .cell .dict)]]).stmtOk 0 held
      (step [1] [(1, [2, 3])]) = false := by decide +kernel

/-- It refuses a drop. -/
theorem refuse_drop : (planOf (fun _ => some (.move .other)) (fun _ => [[]])
    [held, [(0, 1, .cell .arena)]]).stmtOk 0 held (step [1] [(1, [])]) = false := by decide +kernel

/-- It refuses to forget a dictionary at a branch target. -/
theorem refuse_forget : (planOf (fun _ => some (.move .keep)) (fun _ => [[1]])
    [held, [(0, 1, .cell .arena)]]).stmtOk 0 held (step [0] [(1, [0])]) = false := by decide +kernel

/-- It refuses to keep the old value of a dictionary after an access opened it. -/
theorem refuse_reuse : (planOf (fun _ => some .get) (fun _ => [[1, 1]])
    [held, [(0, 1, .cell .arena), (1, 1, .cell .dict), (2, 1, .cell .entry), (3, 1, .plain)]]).stmtOk 0
      (held ++ [(4, 1, .plain)]) (step [1, 4] [(1, [2, 3])]) = false := by decide +kernel

/-- It refuses to squash a dictionary whose access is open. -/
theorem refuse_open : Op.squash.outs [(1, .plain), (1, .plain), (1, .cell .arena), (1, .cell .entry)]
    [[1, 1, 1, 2]] = none := by decide +kernel

/-- It refuses to return with a dictionary left. -/
theorem refuse_leak : (planOf (fun _ => none) (fun _ => []) [held]).stmtOk 0 held (.ret [0]) = false := by
  decide +kernel

/-- It refuses to call a function with a dictionary it takes for an arena. -/
theorem refuse_call : (planOf (fun _ => none) (fun _ => [])
    [held, [(0, 1, .cell .arena), (5, 1, .cell .arena)], [(9, 1, .cell .arena)]]).stmtOk 0 held
      (.call 2 [9] [1] [5]) = false := by decide +kernel

end HairyCairoChecker.V1.Adversary
