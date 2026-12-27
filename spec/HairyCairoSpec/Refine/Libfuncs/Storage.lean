import HairyCairoSpec.Refine.Libfuncs.Interval
import HairyCairoSpec.Sierra.Libfuncs.Storage

/-! # Reduction to a Starknet storage base address

The high path subtracts the bound and proves the result is below
PRIME - bound. The low path proves the unchanged value is below the
bound with a guarded linear split. A zero guard would execute a
contradictory assertion. No property of the split hints is assumed.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace Storage

/-- One subtraction suffices because PRIME is below twice the modulus. -/
theorem reduce {x : Felt}
    (h : (x - Felt.ofInt storageBound).val < PRIME - storageBound) :
    x - Felt.ofInt storageBound = Felt.ofNat' (x.val % storageBound) := by
  have ge := complement (v := x) (shift := 0) (len := storageBound) (Nat.zero_le _)
    (by decide) h
  rw [show Felt.ofInt (0 : Nat) = 0 by decide, Fin.add_zero] at ge
  have lim := x.isLt
  have upper : PRIME < storageBound + storageBound := by decide
  have small : storageBound < PRIME := by decide
  apply Fin.ext
  rw [Felt.val_sub, Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt small,
    Felt.val_ofNat', Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (show x.val - storageBound < storageBound by omega),
    show PRIME - storageBound + x.val = PRIME + (x.val - storageBound) by omega,
    Nat.add_mod_left]


theorem unchanged {x : Felt} (h : x.val < storageBound) :
    x = Felt.ofNat' (x.val % storageBound) := by
  apply Fin.ext
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt x.isLt]

/-- Subtract the bound and perform a split using M = 2^128 - 1. -/
def high (rc : CellRef) (k : Nat) (a : CellRef) : Checks :=
  diff (tmp 6) a (.imm storageBound) :: splitOne rc k (tmp 6) (PRIME - storageBound) true

/-- Copy the value and use the split with M = 2^128 - 2. -/
def low (rc : CellRef) (k : Nat) (a : CellRef) : Checks :=
  ⟨tmp 6, .deref a, true⟩ :: splitTwo rc k (tmp 6) storageBound 0

/-- TestLessThan places the flag in cell five. -/
def test : Instr := ⟨.jnz (.imm 14) (tmp 5), true⟩

/-- The high path skips the entire low path. -/
def skip : Instr := ⟨.jump (.imm 17) true, false⟩

/-- The low path's final jump must skip the panic. -/
def guardSplit : Instr := ⟨.jnz (.imm 4) ((tmp 4).shift 7), false⟩

/-- Compare both the opcodes and every immediate against this layout. -/
def code (rc : CellRef) (k : Nat) (a : CellRef) : List Instr :=
  test :: ((high rc k a).emit 1 ++ (skip :: ((low rc k a).emit 1 ++ [guardSplit, unsafePanicInstr])))

/-- Both paths produce the same reference pair. -/
def outs (rc : CellRef) (k : Nat) : List RefExpr := [advance rc k 3, [.deref (tmp 6)]]

theorem result {rc : CellRef} {k : Nat} {mem : Memory} {s : Registers} {p x : Felt}
    (ptr : rc.read mem s = some p)
    (val : (tmp 6).read mem s = some (Felt.ofNat' (x.val % storageBound))) :
    Result mem s storageBase 0 [[p + Felt.ofInt k], [x]] (outs rc k) := by
  refine ⟨_, ?_, rfl, p + Felt.ofInt k, x, rfl, rfl⟩
  simp [outs, evalRefs, eval_advance _ _ ptr]
  simp [RefExpr.eval, CellExpr.eval, val]

end Storage

open Storage

/-- The flag selects either nine or ten instructions. -/
def storageBaseImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let left := (Storage.high rc k a).emit 1
    let right := (Storage.low rc k a).emit 1
    guard ((Storage.code rc k a).all Instr.valid && codeSize left == 10 && codeSize right == 11 &&
      apIncs left == 6 && apIncs right == 6 && left.length == 7 && right.length == 8)
    pure ⟨Storage.code rc k a,
      [⟨.fallthrough, 7, .test (tmp 5) 9 10, (Storage.outs rc k).map (RefExpr.shift 7)⟩],
      3, some (rc, k)⟩
  | _ => none

theorem storageBaseImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : storageBaseImpl ins = some c) : c.Implements storageBase ins := by
  unfold storageBaseImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, _, checked, built⟩ := h
  unfold guard at checked
  split at checked
  case isFalse => cases checked
  rename_i ok
  cases built
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨valid, sizeH⟩, sizeL⟩, apH⟩, apL⟩, lenH⟩, lenL⟩ := ok
  have over : codeSize ((high rc k a).emit 1 ++ [skip]) = 12 := by rw [size_append, sizeH]; rfl
  have rest : codeSize ((low rc k a).emit 1 ++ [guardSplit, unsafePanicInstr]) = 15 := by
    rw [size_append, sizeL]; rfl
  refine Follow.implements (sem := fun _ => storageBase) valid fun mem s vs e => ?_
  obtain ⟨p, vs, hp, hv, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, endVs, rfl⟩ := inputCell ha hv
  cases endVs
  refine .test _ (dest := (low rc k a).emit 1 ++ [guardSplit, unsafePanicInstr])
    (List.append_cons _ _ _) (by rw [over]; rfl) (by rw [over]; decide) ?_ ?_ <;>
    rw [CellRef.back_zero]
  · refine fun z => Follow.at_ (d := 1) (.block (high rc k a) fun checks =>
      .jump _ (List.append_nil _).symm rfl (by rw [rest]; rfl) (by rw [rest, sizeH]; decide) (.fall ?_))
      rfl rfl rfl
    have val := read_diff checks.1 hx rfl
    rw [Storage.reduce (splitOne_bound e hp val checks.2)] at val
    rw [apH, lenH]
    exact Compiled.leaves 0 rfl (by simp only [StepCount.eval, z, ↓reduceIte]) (Storage.result hp val)
  · refine fun f hf nz => Follow.at_ (d := 1) (.block (low rc k a) fun checks =>
      .fork [unsafePanicInstr] rfl rfl
      (by rw [over, sizeL]; decide) (fun _ => .assert fun dead => (panic_false dead).elim)
      fun w hw split => .fall ?_) rfl rfl rfl
    have val : (tmp 6).read mem s = some x := by
      simpa [Check.Holds, ResOperand.eval, hx] using checks.1
    rw [Storage.unchanged (splitTwo_bound e hp val checks.2 (by rw [hw]; simpa using split))] at val
    rw [lenL]
    exact Compiled.leaves 0 rfl (by simp only [StepCount.eval, hf, Option.some.injEq, nz, ↓reduceIte])
      (Storage.result hp val)

end HairyCairoSpec.Refine
