import HairyCairoSpec.Math.GasRead
import HairyCairoSpec.Refine.MathRedeposit
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.Libfuncs.Mem

/-! # A gas token and a distinct, ordinary u128 observation

Both queries read the same direct cell, consume no machine instructions,
and preserve the resource. Only the second result includes a reserve.
-/

namespace HairyCairoSpec.Refine.MathGasRead

open HairyCairoSpec.Math.GasRead Casm Sierra MathUnsigned
open MathRedeposit (refs Placed)
open TypedFlow (Cell Typed scalar Rule)

variable {op : Op} {g : Felt} {cell : CellRef}

/-- Available gas compiles as a duplicate with distinct output domains. -/
def sem : Op → LibfuncSem
  | .available => duplicate
  | .unspent k => unspentGas k

/-- The observation is computed in naturals before encoding. -/
def answer (op : Op) (g : Felt) : Answer :=
  ⟨0,[[g],[Felt.ofNat' (observe op g.val)]]⟩

theorem no_wrap (fits : Fits op) (h : Cell.gas.ok g) :
    (Felt.ofNat' (observe op g.val)).val = observe op g.val ∧
    g + Felt.ofNat' op.extra = Felt.ofNat' (observe op g.val) := by
  have law : Law op g.val g.val (observe op g.val) := (exact_read fits).mpr ⟨h,rfl,rfl⟩
  have val := read_nat law.2.2.1 (by decide)
  exact ⟨val,Fin.ext ((TypedFlow.gas_read h fits).1.trans val.symm)⟩

private theorem same : Felt.ofNat' (observe .available g.val) = g :=
  Fin.ext ((Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt g.isLt))

theorem exact_result (fits : Fits op) (h : Cell.gas.ok g) :
    Exact (sem op) [[g]] (answer op g) := by
  cases op with
  | available =>
    refine ⟨⟨[g],rfl⟩, by change 0 < 1; decide, ⟨rfl,[g],rfl,?_⟩, duplicate_det⟩
    simp only [answer,same]
  | unspent k =>
    refine ⟨⟨g,rfl⟩, by change 0 < 1; decide, ⟨rfl,g,rfl,?_⟩, unspentGas_det k⟩
    rw [answer,← (no_wrap fits h).2]
    rfl

/-- The same typed rules used by automatic whole-function evaluation. -/
def rule (op : Op) (fits : Fits op) : Rule (fun _ => sem op) := by
  cases op with
  | available => exact TypedFlow.availableGas
  | unspent k => exact TypedFlow.unspent k fits

theorem typed (fits : Fits op) (h : Cell.gas.ok g) :
    Typed [scalar .gas] [[g]] ∧
    Typed [scalar .gas, scalar (.word 128)] (answer op g).outputs ∧
    Law op g.val g.val (Felt.ofNat' (observe op g.val)).val ∧
    (rule op fits).eval [[g]] = (0,(answer op g).outputs) := by
  have ob := (exact_read fits).mpr ⟨h,rfl,(no_wrap fits h).1⟩
  refine ⟨.cons (.cons h .nil) .nil,.cons (.cons h .nil) (.cons (.cons ob.2.2.1 .nil) .nil),ob,?_⟩
  cases op with
  | available => rw [answer,same]; rfl
  | unspent k => rw [answer,← (no_wrap fits h).2]; rfl

/-- A zero reserve is folded into the original dereference. -/
def output (c : CellRef) (op : Op) : List RefExpr :=
  [[.deref c],[if op.extra = 0 then .deref c else .binOp .add c (.imm op.extra)]]

/-- Empty code and a single fallthrough, with both cells returned. -/
def fragment (c : CellRef) (op : Op) : Compiled :=
  ⟨[],[⟨.fallthrough,0,0,output c op⟩],0,none⟩

theorem built (c : CellRef) (op : Op) :
    (match op with
      | .available => dupImpl
      | .unspent k => unspentGasImpl k) (refs c) = some (fragment c op) := by
  cases op <;> rfl

theorem sound (c : CellRef) (op : Op) :
    (fragment c op).Implements (sem op) (refs c) := by
  cases op with
  | available => exact dupImpl_sound (built c .available)
  | unspent k => exact unspentGasImpl_sound (built c (.unspent k))

/-- All actual executions agree on both output cells. -/
theorem exited {mem : Memory} {s t : Registers} {n : Nat}
    (fits : Fits op) (h : Cell.gas.ok g)
    (setup : (fragment cell op).Setting (sem op) (refs cell) mem s [[g]])
    (run : RunIn mem (InRange s.pc (fragment cell op).size) n s t) :
    t = s ∧ n = 0 ∧ evalRefs mem t (output cell op) = some (answer op g).outputs ∧
      (fragment cell op).Outcome (sem op) mem s t n [[g]] 0 (answer op g).outputs := by
  have out : ¬ InRange s.pc (fragment cell op).size s.pc := by
    simp [fragment, InRange, Compiled.size, codeSize]
  obtain ⟨rfl,rfl⟩ := run.stop out
  obtain ⟨b, ys, br, hb, pc, ap, fp, ticks, result, rel⟩ :=
    sound cell op mem _ _ 0 [[g]] setup (.done _) out
  obtain ⟨atZero,rfl⟩ := ((exact_result fits h).iff b ys).mp rel
  change b = 0 at atZero
  subst b
  cases hb
  exact ⟨rfl,rfl,result,_,rfl,pc,ap,fp,ticks,result,rel⟩

theorem setting_placed {mem : Memory} {s : Registers}
    (setup : (fragment cell op).Setting (sem op) (refs cell) mem s [[g]]) : Placed cell s := by
  refine ⟨setup.pcBound,setup.apBound,fun missing => ?_⟩
  have inputs := setup.inputs
  simp [refs,evalRefs,RefExpr.eval,CellExpr.eval,CellRef.read,missing] at inputs

/-- A realized setting and outcome, even for the largest admissible input. -/
def Realized (c : CellRef) (op : Op) (g : Felt) (s : Registers) : Prop :=
  ∃ mem, (fragment c op).Setting (sem op) (refs c) mem s [[g]] ∧
    RunIn mem (InRange s.pc (fragment c op).size) 0 s s ∧
    ¬ InRange s.pc (fragment c op).size s.pc ∧
    (fragment c op).Outcome (sem op) mem s s 0 [[g]] 0 (answer op g).outputs

theorem realized {s : Registers} (place : Placed cell s) (fits : Fits op) (h : Cell.gas.ok g) :
    Realized cell op g s := by
  let mem : Memory := fun _ => some g
  have read : cell.read mem s = some g := by
    obtain ⟨_, ok⟩ := Option.ne_none_iff_exists'.mp place.2.2
    rw [CellRef.read,ok]
    rfl
  have outside (pc : Nat) : ¬ InRange s.pc (fragment cell op).size pc := by
    simp only [fragment, Compiled.size, codeSize_nil, InRange]
    omega
  have setup : (fragment cell op).Setting (sem op) (refs cell) mem s [[g]] := by
    refine ⟨?_,place.1,place.2.1,fun _ _ => outside _,?_,(exact_result fits h).1,?_,fun _ => rfl⟩
    · intro i hi
      cases hi
    · simp [refs,evalRefs,RefExpr.eval,CellExpr.eval,read]
    · intro _ _ none
      cases none
  exact ⟨mem,setup,.done _,outside _,(exited fits h setup (.done _)).2.2.2⟩

end HairyCairoSpec.Refine.MathGasRead
