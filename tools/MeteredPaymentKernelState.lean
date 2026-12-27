import MeteredPaymentFlow
import Lean.Elab.Tactic.Delta

/-! The public statement is the success of the existing Flow.prove
checker. Every step rule below it constructs a proof of this exact predicate.
The tactic expands private reader definitions by their original source names. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredExit MeteredPayment
namespace MeteredPaymentKernel

open Lean Lean.Elab.Tactic in
/-- Delta expansion by source name, without spelling the generated module prefix.
The kernel checks every expansion by definitional equality. -/
elab "unfold_payment_reader " n:ident : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let next ← Lean.Meta.deltaExpand target fun name => privateToUserName? name == some n.getId
  if next == target then throwError "no matching definition: {n}"
  replaceMainGoal [← (← getMainGoal).replaceTargetDefEq next]

set_option maxRecDepth 4096
/-- Arguments of the original symbolic control-flow reader, excluding fuel. -/
structure State where
  pc : Nat
  ap : Nat
  f : Nat
  ks : Flow.Frames
  fs : List Fact
  deriving DecidableEq

def State.Valid (s : State) (c : Class) (t : Flow.Goal) (n : Nat) :=
  (Flow.prove c t n s.pc s.ap s.f s.ks s.fs).isSome = true

def position (s : State) := reg s.pc s.ap s.f
def atOffset (s : State) (i : DecodedInstruction) :=
  ((registerAddress (position s) i.dstRegister).offset + i.off0).toNat
def baseOffset (s : State) (i : DecodedInstruction) :=
  ((registerAddress (position s) i.op0Register).offset + i.off1).toNat

def Local (s : State) (i : DecodedInstruction) (d x : Nat) :=
  atOffset s i = d ∧ (registerAddress (position s) i.dstRegister).segment = 1 ∧
  baseOffset s i = x ∧ (registerAddress (position s) i.op0Register).segment = 1
instance (s : State) (i : DecodedInstruction) (d x : Nat) : Decidable (Local s i d x) := by
  unfold Local
  infer_instance

structure Decoded (q : Class) (s : State) (i : DecodedInstruction) : Prop where
  valid : s.pc < (code q).size
  read : (decodeInstruction ((code q)[s.pc]?.getD 0).val).toOption = some i

variable {s : State} {i : DecodedInstruction} {q : Class} {d x : Nat}
theorem Decoded.op (h : Decoded q s i) : opcode (code q) s.pc = i := by
  simp only [opcode,h.read,Option.getD_some]

theorem Decoded.view (h : Decoded q s i) (ok : Local s i d x) :
    (window (code q) s.pc s.ap s.f d x).isSome := by
  obtain ⟨dst,a,op0,b⟩ := ok
  have hd : ((registerAddress (position s) i.dstRegister).offset + i.off0).toNat = d ∧
      (registerAddress (position s) i.dstRegister).segment = 1 := ⟨dst,a⟩
  have hx : ((registerAddress (position s) i.op0Register).offset + i.off1).toNat = x ∧
      (registerAddress (position s) i.op0Register).segment = 1 := ⟨op0,b⟩
  unfold position at hd hx
  simp only [window,ensure,h.valid,h.op,h.read,hd,hx,dif_pos]
  rfl

theorem literal (sz : s.pc+1 < (code q).size) :
    (imm q (s.pc+1) (nextWord q s.pc)).isSome := by
  have value : (code q)[s.pc+1] = Felt.ofNat (nextWord q s.pc) := by
    simp only [nextWord,getElem?_pos (code q) (s.pc+1) sz,Option.getD_some,Felt.ofNat]
    exact Fin.ext (Nat.mod_eq_of_lt ((code q)[s.pc+1].isLt)).symm
  simp only [imm,ensure,sz,dif_pos,value]
  rfl

#print axioms Decoded.op
#print axioms Decoded.view
#print axioms literal
end MeteredPaymentKernel
