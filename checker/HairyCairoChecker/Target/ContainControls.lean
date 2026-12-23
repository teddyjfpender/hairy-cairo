import HairyCairoChecker.Target.Length
import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # Controls for containment

`nested` meets every premise of `first_return` with a real call, so the theorem speaks about runs
that exist. The other three are runs of loaded code that break its claim: two reach the caller although
the entry frame has not returned, and one returns with an `ap` far above the bound. Of the three
checks on the instruction table, each run is refused by exactly one, so none is redundant.
-/

namespace HairyCairoChecker.V1.Target.Controls

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker.V1.Flow
open Automatic (memoryAt hop loadTest)

/-- Follow the VM until `fin`. The value is checked by evaluation. -/
def walk (m : Memory) (fin : Nat) : Nat → Registers → Option Registers
  | 0, _ => none
  | n + 1, s => if s.pc = fin then some s else (hop m s).bind fun t => walk m fin n t.1

theorem walk_run {m : Memory} {fin : Nat} : ∀ {n : Nat} {s z : Registers},
    walk m fin n s = some z → ∃ k, RunS m (·.pc ≠ fin) k s z ∧ z.pc = fin
  | 0, _, _, h => by cases h
  | n + 1, s, z, h => by
    unfold walk at h
    split at h
    · rename_i there
      cases h
      exact ⟨0, .done _, there⟩
    · rename_i away
      obtain ⟨t, _, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, run, there⟩ := walk_run rest
      exact ⟨k + 1, .step away t.2 run, there⟩

/-- An instruction as one word, without its immediate. -/
def word (i : Instr) : Felt := Felt.ofInt (i.words.headD 0)

/-- `call rel k`. -/
def callBy (k : Int) : Instr := ⟨.call (.imm k) true, false⟩

/-! ## A call that returns -/

/-- `call rel 3; ret; ret`: the entry calls the last instruction. -/
def nestedCode : List Int := (callBy 3).words ++ retInstr.words ++ retInstr.words
/-- The entry at 0 and two returns. -/
def nestedTable : Table :=
  #[some (callBy 3, none), none, some (retInstr, none), some (retInstr, none)]
/-- Code at 1, saved frame at 6 and 7, first frame at 8. The caller is at 20. -/
def nestedMemory : Memory :=
  memoryAt #[0, word (callBy 3), 3, word retInstr, word retInstr, 0, 30, 20, 8, 3]

theorem nested_checks : flowOk nestedCode nestedTable (fun o => o == 2 || o == 3) [0] = true ∧
    growthOk nestedTable 2 = true ∧ noTail nestedCode nestedTable = true := by decide

theorem nested : Loaded nestedMemory 1 nestedCode ∧
    ∃ n, RunS nestedMemory (·.pc ≠ 20) n ⟨1, 8, 8⟩ ⟨20, 10, 30⟩ := by
  refine ⟨Automatic.loaded (by decide), ?_⟩
  obtain ⟨n, run, _⟩ := walk_run (m := nestedMemory) (fin := 20) (n := 5) (s := ⟨1, 8, 8⟩)
    (z := ⟨20, 10, 30⟩) (by decide)
  exact ⟨n, run⟩

/-! ## A call into the word after the code -/

/-- `call rel 3; ret`: the target is the first word after the code. -/
def tailCode : List Int := (callBy 3).words ++ retInstr.words
/-- The entry at 0 and one return. -/
def tailTable : Table := #[some (callBy 3, none), none, some (retInstr, none)]
/-- `jmp rel 16`. -/
def hop16 : Instr := ⟨.jump (.imm 16) true, false⟩
/-- A prover puts a jump to the caller after the code. -/
def tailMemory : Memory :=
  memoryAt #[0, word (callBy 3), 3, word retInstr, word hop16, 16, 30, 20, 8, 3]

/-- **Why `noTail` is needed.** The code passes the other checks. The run reaches the caller in the
frame of the callee: `fp` is 10 and not the caller's 30, and the entry frame never returned. -/
theorem tail_escapes :
    flowOk tailCode tailTable (· == 2) [0] = true ∧ growthOk tailTable 2 = true ∧
      noTail tailCode tailTable = false ∧ Loaded tailMemory 1 tailCode ∧
      ∃ n, RunS tailMemory (·.pc ≠ 20) n ⟨1, 8, 8⟩ ⟨20, 10, 10⟩ := by
  refine ⟨by decide, by decide, by decide, Automatic.loaded (by decide), ?_⟩
  obtain ⟨n, run, _⟩ := walk_run (m := tailMemory) (fin := 20) (n := 5) (s := ⟨1, 8, 8⟩)
    (z := ⟨20, 10, 10⟩) (by decide)
  exact ⟨n, run⟩

/-! ## A dynamic `ap` -/

/-- `ap += [fp - 3]`. -/
def leap : Instr := ⟨.addAp (.deref ⟨.fp, -3⟩), false⟩
/-- Then `ret`. -/
def leapCode : List Int := leap.words ++ retInstr.words
/-- Both instructions. -/
def leapTable : Table := #[some (leap, none), some (retInstr, none)]
/-- The argument is `2 ^ 64`. -/
def leapMemory : Memory :=
  memoryAt #[0, word leap, word retInstr, 0, 0, Felt.ofNat' (2 ^ 64), 30, 20]

/-- **Why `growthOk` is needed.** Two steps take `ap` past `2 ^ 64`, so the length of a run would
not bound it. -/
theorem leap_escapes :
    flowOk leapCode leapTable (· == 1) [0] = true ∧ noTail leapCode leapTable = true ∧
      (∀ g, growthOk leapTable g = false) ∧ Loaded leapMemory 1 leapCode ∧
      ∃ n, RunS leapMemory (·.pc ≠ 20) n ⟨1, 8, 8⟩ ⟨20, 2 ^ 64 + 8, 30⟩ := by
  refine ⟨by decide, by decide, fun g => rfl, Automatic.loaded (by decide), ?_⟩
  obtain ⟨n, run, _⟩ := walk_run (m := leapMemory) (fin := 20) (n := 5) (s := ⟨1, 8, 8⟩)
    (z := ⟨20, 2 ^ 64 + 8, 30⟩) (by decide)
  exact ⟨n, run⟩

/-! ## A jump to an argument -/

/-- `jmp abs [fp - 3]`. -/
def away : Instr := ⟨.jump (.deref ⟨.fp, -3⟩) false, false⟩
/-- The argument is the caller's address. -/
def awayMemory : Memory := memoryAt #[0, word away, 0, 0, 0, 20, 30, 99]

/-- **Why `flowOk` is needed.** The run reaches the caller at once. The saved return address is 99
and plays no part. -/
theorem away_escapes :
    flowOk away.words #[some (away, none)] (fun _ => false) [0] = false ∧
      growthOk #[some (away, none)] 0 = true ∧ noTail away.words #[some (away, none)] = true ∧
      Loaded awayMemory 1 away.words ∧
      ∃ n, RunS awayMemory (·.pc ≠ 20) n ⟨1, 8, 8⟩ ⟨20, 8, 8⟩ := by
  refine ⟨by decide, by decide, by decide, Automatic.loaded (by decide), ?_⟩
  obtain ⟨n, run, _⟩ := walk_run (m := awayMemory) (fin := 20) (n := 5) (s := ⟨1, 8, 8⟩)
    (z := ⟨20, 8, 8⟩) (by decide)
  exact ⟨n, run⟩

/-! ## The bound on the length -/

/-- `nested` runs the call and two returns. Its table has the bound 3, and 2 is refused. -/
theorem nested_paced : paceOk nestedTable (fun o => if o = 0 then 3 else 1) = true ∧
    paceOk nestedTable (fun o => if o = 0 then 2 else 1) = false := by decide

/-- `jump rel 0`, which never leaves. **No numbers fit**: code with a loop has no such bound. -/
theorem loop_unpaced (w : Nat → Nat) :
    paceOk #[some (⟨.jump (.imm 0) true, false⟩, none), none] w = false := by
  have : ¬ w 0 + 1 ≤ w 0 := by omega
  simp [paceOk, Table.at, paceAt, target, List.range_succ, this]

end HairyCairoChecker.V1.Target.Controls
