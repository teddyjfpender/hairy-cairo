import MeteredPaymentCalculation

/-! Local symbolic execution for the constructive proof. Every successful
result includes a proof of the original VM's finish operation. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


def triple (x : Data) (d a b : Cell) : Operands := ⟨d.eval x,a.eval x,b.eval x⟩

def Finishes (p : Path) (r : Registers) (i : DecodedInstruction)
    (d a b : Cell) (t : Registers) :=
  ∀ x, Ready p x → finish r i (triple x d a b) = .ok t

private theorem asserted {r t : Registers} {i : DecodedInstruction} (o : Operands)
    (op : i.opcode = .assertEq) (f : i.fpUpdate = .regular) (pc : i.pcUpdate = .regular)
    (a : i.apUpdate ≠ .add)
    (eqn : Execution.Base.result i o.op0 o.op1 = .ok (some o.dst))
    (advance : updateRegisters r i ⟨word 0,word 0,word 0⟩ none = .ok t) :
    finish r i o = .ok t := by
  have check : assertOpcode r i o (some o.dst) = .ok () := by simp [assertOpcode,op]; rfl
  have same : updateRegisters r i o (some o.dst) = updateRegisters r i
      ⟨word 0,word 0,word 0⟩ none := by
    cases how : i.apUpdate <;>
      simp [updateRegisters,nextAp,nextFp,nextPc,pc,f,how]
    contradiction
  simp [finish,eqn,check,same,advance,bind,Except.bind]

private theorem jnz {r : Registers} {i : DecodedInstruction} (d v a b : Value)
    (op : i.opcode = .nop) (f : i.fpUpdate = .regular) (pc : i.pcUpdate = .jnz)
    (same : d = .felt 0 ↔ v = .felt 0) :
    finish r i ⟨d,a,b⟩ = finish r i ⟨v,a,b⟩ := by
  simp only [finish,assertOpcode,op,updateRegisters,nextFp,nextPc,pc,f,same]

private def boundJump (p : Path) (r : Registers) (i : DecodedInstruction)
    (a b : Value) (t : Registers) :
    Test (Finishes p r i (.sym .gap) (.fixed a) (.fixed b) t) := do
  let ⟨entered⟩ ← ensure (p ≠ .init ∧ p ≠ .balances)
  let ⟨shape⟩ ← ensure (i.opcode = .nop ∧ i.fpUpdate = .regular ∧ i.pcUpdate = .jnz)
  let v := if p = .wrong then word 1 else word 0
  let ⟨jump⟩ ← ensure ((finish r i ⟨v,a,b⟩).toOption = some t)
  return ⟨by
    intro x h
    have agrees : (Cell.sym .gap).eval x = .felt 0 ↔ v = .felt 0 := by
      have yes : word 0 = .felt 0 := rfl
      have no : word 1 ≠ .felt 0 := by decide
      simp only [Cell.eval,Term.eval,Value.felt.injEq,gap_zero x h entered]
      by_cases k : p = .wrong <;> simp [v,k,no,yes]
    exact (jnz (r := r) _ _ a b shape.1 shape.2.1 shape.2.2 agrees).trans
      (fromOption jump)⟩

def finishStep (p : Path) (r : Registers) (i : DecodedInstruction)
    (d a b : Cell) (t : Registers) : Test (Finishes p r i d a b t) := do
  if op : i.opcode = .assertEq then
    let ⟨how⟩ ← ensure (i.fpUpdate = .regular ∧ i.pcUpdate = .regular ∧ i.apUpdate ≠ .add)
    let ⟨eqn⟩ ← calculates p i d a b
    let ⟨update⟩ ← ensure
      ((updateRegisters r i ⟨word 0,word 0,word 0⟩ none).toOption = some t)
    return ⟨fun x h => asserted (triple x d a b) op how.1 how.2.1 how.2.2
      (eqn x h) (fromOption update)⟩
  match d,a,b with
  | .fixed u,.fixed v,.fixed w =>
    let ⟨yes⟩ ← ensure ((finish r i ⟨u,v,w⟩).toOption = some t)
    return ⟨fun _ _ => fromOption yes⟩
  | .sym .gap,.fixed v,.fixed w => boundJump p r i v w t
  | _,_,_ => none

#print axioms asserted
#print axioms jnz
end MeteredPayment.Progress
