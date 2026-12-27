import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Sierra.Libfuncs.Signed
import HairyCairoSpec.Sierra.Libfuncs.Boolean

/-! # Boolean operations and small control-flow primitives

Upstream boolean.rs, ec.rs and unsafe_panic.rs in cairo-lang-sierra-to-casm 2.22.0.
The truth-table proofs include subtraction modulo the Cairo prime. The
unsafe_panic lowering emits an assertion no field element can satisfy.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The final Boolean expression is deferred to the consuming instruction. -/
def boolBinaryImpl (op : BoolOp) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra, rb] => do
    let a ← ra.asDeref
    let b ← rb.asDeref
    match op with
    | .conj => linear [] [[.binOp .mul a (.deref b)]]
    | .disj =>
      linear [plus (tmp 0) a (.deref b), times (tmp 1) a (.deref b)]
        [[.binOp .sub (tmp 0) (.deref (tmp 1))]]
    | .xor =>
      linear [diff (tmp 0) a (.deref b)] [[.binOp .mul (tmp 0) (.deref (tmp 0))]]
  | _ => none

theorem boolBinaryImpl_sound {op : BoolOp} {ins : List RefExpr} {c : Compiled}
    (h : boolBinaryImpl op ins = some c) : c.Implements (boolBinary op) ins := by
  unfold boolBinaryImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  cases op <;> apply linear_sound (sem := fun _ => boolBinary _) h <;>
    intro mem s vs e holds <;>
    obtain ⟨v, vs, hv, h₁, rfl⟩ := inputCell ha e.inputs <;>
    obtain ⟨w, vs, hw, h₂, rfl⟩ := inputCell hb h₁ <;>
    obtain ⟨x, y, he⟩ := e.typed <;>
    simp only [List.cons.injEq, and_true] at he <;>
    obtain ⟨rfl, rfl, rfl⟩ := he
  · refine ⟨[[bit x * bit y]], ?_, rfl, x, y, rfl, ?_⟩
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hv, hw]
    · cases x <;> cases y <;> decide
  · have hsum := read_plus holds.1 hv hw
    have hprod := read_times holds.2.1 hv hw
    refine ⟨[[bit x + bit y - bit x * bit y]], ?_, rfl, x, y, rfl, ?_⟩
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hsum, hprod]
    · cases x <;> cases y <;> decide
  · have hd := read_diff holds.1 hv hw
    refine ⟨[[(bit x - bit y) * (bit x - bit y)]], ?_, rfl, x, y, rfl, ?_⟩
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hd]
    · cases x <;> cases y <;> decide

/-- Load the constant one, then return the deferred difference 1 - x. -/
def boolNotImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra] => do
    let a ← ra.asDeref
    linear [⟨tmp 0, .imm 1, true⟩] [[.binOp .sub (tmp 0) (.deref a)]]
  | _ => none

theorem boolNotImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : boolNotImpl ins = some c) : c.Implements boolNot ins := by
  unfold boolNotImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  apply linear_sound (sem := fun _ => boolNot) h
  intro mem s vs e holds
  obtain ⟨v, vs, hv, _, rfl⟩ := inputCell ha e.inputs
  obtain ⟨x, he⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨[[Felt.ofInt 1 - bit x]], ?_, rfl, x, rfl, ?_⟩
  · simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, read_imm holds.1, hv]
  · cases x <;> decide

/-- Negation of either a point or a nonzero point. -/
def ecNegImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let (a, b) ← r.asArray
    linear [] [[.deref a, .binOp .mul b (.imm (-1))]]
  | _ => none

theorem mul_minus_one (x : Felt) : x * Felt.ofInt (-1) = 0 - x := by
  rw [asInt_mul, asInt_ofInt (by decide) (by decide), Int.mul_neg_one]
  apply Fin.ext
  rw [Felt.val_ofInt, asInt_sub, show asInt 0 = 0 by decide, Int.zero_sub]

theorem ecNegImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : ecNegImpl ins = some c) : c.Implements ecNeg ins := by
  unfold ecNegImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨a, b⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  apply linear_sound (sem := fun _ => ecNeg) h
  intro mem s vs e _
  obtain ⟨x, y, vs, hx, hy, hvs, rfl⟩ := inputPair ha e.inputs
  cases hvs
  refine ⟨[[x, 0 - y]], ?_, rfl, x, y, rfl, rfl⟩
  simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, hy, mul_minus_one]

/-- A single conditional jump on y. -/
def ecIsZeroImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let (a, b) ← r.asArray
    let test : Test := ⟨[], b, [], [[.deref a, .deref b]]⟩
    test.build T
  | _ => none

theorem ecIsZeroImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : ecIsZeroImpl T ins = some c) : c.Implements ecIsZero ins := by
  unfold ecIsZeroImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨a, b⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  apply Test.sound (sem := fun _ => ecIsZero) h
  intro mem s vs e _ flag hf
  obtain ⟨x, y, vs, hx, hy, _, rfl⟩ := inputPair ha e.inputs
  obtain ⟨_, _, he, zero⟩ := e.typed
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
  cases hf.symm.trans hy
  constructor
  · intro z
    exact ⟨[], rfl, Or.inl ⟨rfl, by rw [zero z, z], rfl⟩⟩
  · intro nz
    exact ⟨[[x, flag]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hx, hy],
      Or.inr ⟨rfl, by simp [nz], rfl⟩⟩

/-- The impossible equality [fp - 1] = [fp - 1] + 1. -/
def unsafePanicInstr : Instr :=
  ⟨.assertEq ⟨.fp, -1⟩ (.binOp .add ⟨.fp, -1⟩ (.imm 1)), false⟩

/-- Refuse any exit from this statement. -/
def unsafePanicImpl (ins : List RefExpr) : Option Compiled :=
  if ins = [] then some ⟨[unsafePanicInstr], [], 0, none⟩ else none

/-- The equation of `unsafe_panic` has no solution. -/
theorem panic_false {mem : Memory} {s : Registers} {inc : Bool}
    (h : Check.Holds mem s ⟨⟨.fp, -1⟩, .binOp .add ⟨.fp, -1⟩ (.imm 1), inc⟩) : False := by
  obtain ⟨x, hx, eq⟩ := h
  simp only [ResOperand.eval, hx, DerefOrImm.eval, Option.bind_some, Option.map_some,
    Option.some.injEq, Operation.apply] at eq
  have hval := congrArg Fin.val eq
  rw [Felt.val_add, show (Felt.ofInt 1).val = 1 by decide] at hval
  have hlt := x.isLt
  generalize x.val = v at hval hlt
  rw [PRIME_eq] at hval hlt
  omega

/-- No VM step can execute unsafe_panic, whatever values the hints chose. -/
theorem panic_absurd {mem : Memory} {s t : Registers} {n : Nat} {inside : Nat → Prop}
    (hin : inside s.pc) (loaded : Loaded mem s.pc unsafePanicInstr.words)
    (run : RunIn mem inside n s t) (exit : ¬ inside t.pc) : False := by
  obtain ⟨_, _, _, ⟨holds, _⟩, _⟩ :=
    run.stepAt (ins := unsafePanicInstr) hin exit (by decide) loaded
  exact panic_false (inc := false) holds

theorem unsafePanicImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : unsafePanicImpl ins = some c) : c.Implements unsafePanic ins := by
  unfold unsafePanicImpl at h
  split at h
  case isFalse => cases h
  cases h
  exact Follow.implements (sem := fun _ => unsafePanic) (by decide) fun _ _ _ _ =>
    .assert fun h => (panic_false h).elim

end HairyCairoSpec.Refine
