import HairyCairoChecker.EndToEnd.CellsExamples

/-!
# Accepted runs of the compiled programs

The theorems of `CellsExamples` are about every accepted run. Here is one for `fib(3)`, and one for a function of
`array_ops` that makes an array at an address chosen by the prover. So all premises can hold together, `given` too.
-/

namespace HairyCairoChecker.EndToEnd.Cells.Runs

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.EndToEnd HairyCairoSpec.EndToEnd.Cells

/-! ## Runs by evaluation -/

private instance (i : Instruction) (s : Registers) (o : Operands) : Decidable (opcodeHolds i s o) := by
  unfold opcodeHolds
  split <;> exact inferInstance

/-- One step of an instruction without an opcode extension. -/
def next (mem : Memory) (s : Registers) : Option Registers := do
  let w ← mem s.pc
  let i ← decode w.val
  let a ← addr (s.base i.dstRegister) i.off0.val
  let b ← addr (s.base i.op0Register) i.off1.val
  let d ← mem a
  let x ← mem b
  let c ← op1Address i s x
  let y ← mem c
  let o : Operands := ⟨d, x, y, vmRes i.opcodeExtension i.res ⟨d, x, y, none⟩⟩
  if i.opcodeExtension = .stone ∧ opcodeHolds i s o then
    let pc ← nextPc i s o
    let ap ← nextAp i s o
    return ⟨pc, ap, nextFp i s o⟩
  else none

theorem next_step {mem : Memory} {s t : Registers} (h : next mem s = some t) : Casm.Step mem s t := by
  simp only [next, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, fetch, i, dec, a, dstAddr, b, op0Addr, d, dstVal, x, op0Val, c, op1Addr, y, op1Val, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i good
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨pc, eqPc, ap, eqAp, h⟩ := h
  cases h
  exact .mk fetch dec (by simp only [extensionHolds, good.1]) dstAddr op0Addr dstVal op0Val op1Addr op1Val
    (by cases i.opcodeExtension <;> rfl) good.2 eqPc eqAp rfl

/-- The run goes through these states and first reaches `halt` at the last one. -/
def follows (mem : Memory) (halt : Nat) (s : Registers) : List Registers → Bool
  | [] => s.pc = halt
  | t :: ts => s.pc ≠ halt && next mem s = some t && follows mem halt t ts

theorem run_of_follows {mem : Memory} {halt : Nat} {ts : List Registers} {s : Registers}
    (h : follows mem halt s ts = true) :
    RunS mem (fun x => x.pc ≠ halt) ts.length s (ts.getLastD s) ∧ (ts.getLastD s).pc = halt ∧
      ∀ j x, j ≤ ts.length → Run mem j s x → x ∈ s :: ts := by
  induction ts generalizing s with
  | nil =>
    refine ⟨.done _, of_decide_eq_true h, fun j x le run => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp le
    cases run
    exact List.mem_cons_self
  | cons t ts ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨more, step⟩, rest⟩ := h
    obtain ⟨run, stop, seen⟩ := ih rest
    rw [show (t :: ts).getLastD s = ts.getLastD t by cases ts <;> rfl]
    refine ⟨.step more (next_step step) run, stop, fun j x le r => ?_⟩
    cases r with
    | refl => exact List.mem_cons_self
    | step one r =>
      cases one.det (next_step step)
      exact List.mem_cons_of_mem _ (seen _ x (Nat.le_of_succ_le_succ le) r)

/-- A call of one function with word arguments, and no builtin. -/
def call (args : List Felt) : Entry Unit where
  index _ := 0
  args _ := args.map .word
  width _ := 0
  pointer _ := none
  room _ := 0
  finish _ _ := ⟨.returned [], 0⟩
  used _ _ _ := 0

/-- The memory with these words from address 1 and these cells, and 0 elsewhere. -/
def memory (ws : List Int) (cells : List (Nat × Felt)) : Memory := fun a =>
  some (match cells.lookup a with
    | some v => v
    | none => if a = 0 then 0 else (ws[a - 1]?.map Felt.ofInt).getD 0)

/-- What is computed about a run: the public cells, and the states. -/
theorem accepted {ws : List Int} {args : List Felt} {o n : Nat} {l : Placement} {cells : List (Nat × Felt)}
    {ts : List Registers} {t : Registers}
    (h : ((direct (call args)).cells ⟨ws, [some o]⟩ () l).all (fun c => memory ws cells c.1 = some c.2) = true)
    (r : follows (memory ws cells) l.halt ((call args).start ⟨ws, [some o]⟩ () l) ts = true)
    (e : ts.length = n ∧ ts.getLastD ((call args).start ⟨ws, [some o]⟩ () l) = t) :
    Accepts (direct (call args)) ⟨ws, [some o]⟩ () l (memory ws cells) n t := by
  obtain ⟨run, stop, -⟩ := run_of_follows r
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨fun _ => rfl, fun c mem => of_decide_eq_true (List.all_eq_true.mp h c mem), run, stop, fun _ _ h => nomatch h⟩

/-! ## `fib(3)` -/

/-- Code at 1, the frame at 45, the return address 300. -/
def fibPlace : Placement := ⟨1, 45, 41, 300, 200⟩

/-- The cells that the loader and the run write. -/
def fibCells : List (Nat × Felt) :=
  [(42, 3), (43, 41), (44, 300), (45, 1), (46, 2), (47, 2), (48, 45), (49, 19), (50, 1), (51, 1), (52, 1),
    (53, 50), (54, 19), (56, 0), (57, 1), (58, 0), (59, 50), (60, 24), (62, 0), (63, 1), (64, 1), (65, 45),
    (66, 24), (68, 0), (69, 1), (70, 2)]

/-- The registers after each step. -/
def fibStates : List Registers :=
  [⟨3, 46, 45⟩, ⟨8, 46, 45⟩, ⟨10, 47, 45⟩, ⟨15, 47, 45⟩, ⟨17, 48, 45⟩, ⟨1, 50, 50⟩, ⟨3, 51, 50⟩, ⟨8, 51, 50⟩,
    ⟨10, 52, 50⟩, ⟨15, 52, 50⟩, ⟨17, 53, 50⟩, ⟨1, 55, 55⟩, ⟨3, 56, 55⟩, ⟨8, 56, 55⟩, ⟨10, 57, 55⟩, ⟨12, 57, 55⟩,
    ⟨14, 58, 55⟩, ⟨19, 58, 50⟩, ⟨21, 59, 50⟩, ⟨22, 59, 50⟩, ⟨1, 61, 61⟩, ⟨3, 62, 61⟩, ⟨5, 62, 61⟩, ⟨7, 63, 61⟩,
    ⟨24, 63, 50⟩, ⟨25, 64, 50⟩, ⟨19, 64, 45⟩, ⟨21, 65, 45⟩, ⟨22, 65, 45⟩, ⟨1, 67, 67⟩, ⟨3, 68, 67⟩, ⟨8, 68, 67⟩,
    ⟨10, 69, 67⟩, ⟨12, 69, 67⟩, ⟨14, 70, 67⟩, ⟨24, 70, 45⟩, ⟨25, 71, 45⟩, ⟨300, 71, 41⟩]

theorem fib_accepted : Accepts (direct (call [3])) ⟨recursionFibWords, [some 0]⟩ () fibPlace
    (memory recursionFibWords fibCells) 38 ⟨300, 71, 41⟩ :=
  accepted (ts := fibStates) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **`fib_realizable` applies to it.** The result 2 is in the last cell of the stack. -/
theorem fib_named : Segmented.Realizable (· == .stone) (memory recursionFibWords fibCells) 38
      ((call [3]).start ⟨recursionFibWords, [some 0]⟩ () fibPlace) ⟨300, 71, 41⟩ 300 ∧
    memory recursionFibWords fibCells 70 = some 2 :=
  ⟨fib_realizable (f := 0) fib_accepted rfl (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide, by decide, by decide⟩ (by decide), by decide +kernel⟩

/-! ## A new array -/

/-- Code at 1, the frame at 260, the return address 600. -/
def arrayPlace : Placement := ⟨1, 260, 258, 600, 400⟩

/-- The word that the function puts into its new array. -/
def message : Felt := 155785504327651875780457110017927835511

/-- The prover puts the array at 500. -/
def arrayCells : List (Nat × Felt) :=
  [(258, 258), (259, 600), (260, message), (261, 260), (262, 255), (263, 500), (264, 500), (265, 501), (500, message)]

/-- The registers after each step. -/
def arrayStates : List Registers :=
  [⟨253, 261, 260⟩, ⟨244, 263, 263⟩, ⟨246, 264, 263⟩, ⟨247, 264, 263⟩, ⟨248, 265, 263⟩, ⟨250, 266, 263⟩, ⟨255, 266, 260⟩,
    ⟨600, 266, 258⟩]

theorem array_follows : follows (memory arrayOpsWords arrayCells) 600
    ((call []).start ⟨arrayOpsWords, [some 250]⟩ () arrayPlace) arrayStates = true := by decide +kernel

theorem array_accepted : Accepts (direct (call [])) ⟨arrayOpsWords, [some 250]⟩ () arrayPlace
    (memory arrayOpsWords arrayCells) 8 ⟨600, 266, 258⟩ :=
  accepted (ts := arrayStates) (by decide +kernel) array_follows (by decide +kernel)

/-- **`array_realizable` applies to it, and its premise `given` holds** with `top = 500`. -/
theorem array_named : Segmented.Realizable (· == .stone) (memory arrayOpsWords arrayCells) 8
    ((call []).start ⟨arrayOpsWords, [some 250]⟩ () arrayPlace) ⟨600, 266, 258⟩ 600 := by
  refine array_realizable (f := 8) (top := 500) array_accepted rfl (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide, by decide, by decide⟩ (by decide) (by decide) ?_
  intro j s le run o pc key mem x cell
  have there := (run_of_follows array_follows).2.2 j s le run
  have all : ∀ s ∈ ((call []).start ⟨arrayOpsWords, [some 250]⟩ () arrayPlace) :: arrayStates, ∀ p ∈ listedPlaces,
      s.pc = arrayPlace.base + p.1 →
      (memory arrayOpsWords arrayCells (p.2.addr s.ap s.fp).toNat).all (fun x => 0 < x.val && x.val ≤ 500) = true := by
    decide +kernel
  have := all s there (o, key) mem pc
  rw [cell] at this
  simpa using this

end HairyCairoChecker.EndToEnd.Cells.Runs
