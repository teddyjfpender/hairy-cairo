import HairyCairoSpec.Refine.Squash.Wrapper
import HairyCairoSpec.Refine.Equations

/-! # Specializing dictionary squash to its input references

Cairo permits an offset on each pointer. The four pushes therefore
occupy between four and seven words. The body is relocated after those
words. Its internal relative control transfers are unaffected.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The four input cells and the offsets on the buffer references. -/
structure Inputs where
  /-- Range check. -/
  rc : CellRef × Nat
  /-- Remaining gas. -/
  gas : CellRef
  /-- Segment arena. -/
  arena : CellRef × Nat
  /-- First cell after the dictionary entries. -/
  last : CellRef × Nat

/-- Read all four actual references. -/
def inputs : List RefExpr → Option Inputs
  | [rc, gas, arena, last] => do
    return ⟨← rc.asBuffer, ← gas.asDeref, ← arena.asBuffer, ← last.asBuffer⟩
  | _ => none

/-- Materialize a simple or offset pointer into a fresh temporary. -/
def put (i : Nat) (x : CellRef × Nat) : Check :=
  ⟨tmp i, if x.2 = 0 then .deref x.1 else .binOp .add x.1 (.imm x.2), true⟩

/-- Materialize the four inputs in their signature order. -/
def Inputs.push (x : Inputs) : Checks :=
  [put 0 x.rc, put 1 (x.gas, 0), put 2 x.arena, put 3 x.last]

/-- Length of the initial block in words. -/
def Inputs.width (x : Inputs) : Nat := codeSize (x.push.emit 0)

private theorem length_bound (xs : List Instr) : xs.length ≤ codeSize xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [List.length_cons, codeSize_cons]
    have := i.size_pos
    omega

theorem Inputs.range (x : Inputs) : 4 ≤ x.width := length_bound (x.push.emit 0)

/-- A pushed pointer holds the value of its cell plus its offset. -/
theorem put_value {mem : Memory} {s : Registers} {i k : Nat} {c : CellRef} {v : Felt}
    (h : (put i (c,k)).Holds mem s) (read : c.read mem s = some v) :
    get mem (s.ap+i) = v + Felt.ofInt k := by
  obtain ⟨u, hu, eq⟩ := h
  have ptr : (tmp i).read mem s = mem (s.ap+i) := by
    simp only [CellRef.read, CellRef.addr, Registers.base]
    rw [addr_eq (by omega)]
    rfl
  have dest : (tmp i).read mem s = some u := hu
  rw [ptr] at dest
  rw [get_eq dest]
  change (if k = 0 then ResOperand.deref c else .binOp .add c (.imm k)).eval mem s = _ at eq
  split at eq
  · rename_i hk; subst k
    simp only [Int.natCast_zero, int0, Fin.add_zero]
    exact Option.some.inj (eq.symm.trans read)
  simp only [ResOperand.eval, read, DerefOrImm.eval, Option.bind_some, Option.map_some,
    Option.some.injEq, Operation.apply] at eq
  exact eq.symm

theorem inputs_values {ins : List RefExpr} {x : Inputs} {mem : Memory} {s : Registers}
    {vs : List Value} (shape : inputs ins = some x) (read : evalRefs mem s ins = some vs)
    (pushed : x.push.Holds mem s) :
    vs = [[get mem s.ap], [get mem (s.ap+1)], [get mem (s.ap+2)], [get mem (s.ap+3)]] := by
  unfold inputs at shape
  split at shape
  case h_2 => cases shape
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at shape
  obtain ⟨⟨r, kr⟩, hr, g, hg, ⟨a, ka⟩, ha, ⟨d, kd⟩, hd, rfl⟩ := shape
  obtain ⟨_, _, rp, tail, rfl⟩ := inputBuffer hr read
  obtain ⟨_, _, gp, tail', rfl⟩ := inputCell hg tail
  obtain ⟨_, _, ap, tail'', rfl⟩ := inputBuffer ha tail'
  obtain ⟨_, _, dp, done, rfl⟩ := inputBuffer hd tail''
  cases done
  obtain ⟨r', g', a', d', _⟩ := pushed
  rw [put_value a' ap, put_value d' dp, put_value g' gp, Int.natCast_zero, int0, Fin.add_zero]
  have eq := put_value r' rp
  simp only [Nat.add_zero] at eq
  rw [eq]
  rfl

/-- Execute the four pushes, preserving the AP bound throughout the suffix. -/
theorem enter_body {x : Inputs} {s t : Registers} {mem : Memory} {n : Nat}
    (valid : (x.push.emit 0).all Instr.valid = true)
    (load : Loaded mem s.pc (wordsOf (x.push.emit 0)))
    (run : RunS mem (fun u => InRange s.pc (x.width + 180) u.pc ∧ u.ap < 2 ^ 64) n s t)
    (exit : ¬ InRange s.pc (x.width + 180) t.pc) :
    ∃ m, n = m+4 ∧ x.push.Holds mem s ∧
      RunS mem (fun u => InRange s.pc (x.width + 180) u.pc ∧ u.ap < 2 ^ 64)
        m ⟨s.pc+x.width, s.ap+4, s.fp⟩ t := by
  obtain ⟨m, u, le, preRun, suffix, h⟩ := run.split fun v => InRange s.pc x.width v.pc
  have out : ¬ InRange s.pc x.width u.pc := by
    rcases h with out | ⟨rfl, _⟩
    · exact out
    unfold InRange at *
    omega
  obtain ⟨eqs, k, count, stop⟩ := RunIn.asserts (x.push.isAssert 0) valid load
    (fun j hj => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩)
    (preRun.toRunIn fun _ h => h.1) out
  obtain ⟨rfl, rfl⟩ := stop.stop (by
    simp only [InRange, Registers.afterAsserts_pc, Inputs.width]; omega)
  have len : m = 4 := count
  have state : s.afterAsserts (x.push.emit 0) = ⟨s.pc+x.width, s.ap+4, s.fp⟩ := by
    generalize h : s.afterAsserts (x.push.emit 0) = endState
    have pc := Registers.afterAsserts_pc s (x.push.emit 0)
    have ap := Registers.afterAsserts_ap s (x.push.emit 0)
    have fp := Registers.afterAsserts_fp s (x.push.emit 0)
    rw [h] at pc ap fp
    cases endState
    dsimp only at pc ap fp
    subst_vars
    rfl
  rw [state] at suffix
  exact ⟨n-m, by omega, Checks.of_run rfl rfl eqs, suffix⟩

end HairyCairoSpec.Refine.Squash
