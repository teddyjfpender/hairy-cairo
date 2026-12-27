import MeteredOZWideTape

/-! Symbolic ASSERT_EQ and JNZ. The verifier may copy a word, compare
affine coefficients for an addition or use a proved branch fact.
Fully fixed instructions use the ordinary VM finish operation. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress (fromOption)
open private asserted jnz from MeteredPaymentStep

namespace MeteredOZ.Wide

def Cell.asForm (c : Cell) : Option {f : Expr // ∀ x : Data, c.eval x = .felt (f.eval x.env)} :=
  match c with
  | .fixed (.felt v) => some ⟨.const v,fun x => by simp [eval]⟩
  | .sym f => some ⟨f,fun _ => rfl⟩
  | _ => none

def triple (x : Data) (d a b : Cell) : Operands := ⟨d.eval x,a.eval x,b.eval x⟩

def equation (i : DecodedInstruction) (d a b : Cell) :
    Test (∀ x, Execution.Base.result i (a.eval x) (b.eval x) = .ok (some (d.eval x))) := do
  if copy : i.res = .op1 then
    let ⟨ok⟩ ← ensure (b = d)
    return ⟨by subst b; simp [Execution.Base.result,copy]⟩
  let ⟨how⟩ ← ensure (i.res = .add)
  let ⟨l,le⟩ ← a.asForm
  let ⟨r,re⟩ ← b.asForm
  let ⟨s,se⟩ ← d.asForm
  let ⟨add⟩ ← ensure (s = l.plus r)
  return ⟨by
    intro x
    rw [le,re,se,add,Form.run_plus]
    simp only [Execution.Base.result,how]
    rfl⟩

def Advance (u : Branch) (r : Registers) (i : DecodedInstruction)
    (d a b : Cell) (t : Registers) :=
  ∀ x, Fits u x → finish r i (triple x d a b) = .ok t

def advance (u : Branch) (r : Registers) (i : DecodedInstruction)
    (d a b : Cell) (t : Registers) : Test (Advance u r i d a b t) := do
  match d,a,b with
  | .fixed z,.fixed l,.fixed v =>
    let ⟨ok⟩ ← ensure ((finish r i ⟨z,l,v⟩).toOption = some t)
    return ⟨fun _ _ => fromOption ok⟩
  | d,a,b =>
    if op : i.opcode = .assertEq then
      let ⟨how⟩ ← ensure (i.fpUpdate = .regular ∧ i.pcUpdate = .regular ∧ i.apUpdate ≠ .add)
      let ⟨eq⟩ ← equation i d a b
      let ⟨go⟩ ← ensure ((updateRegisters r i ⟨word 0,word 0,word 0⟩ none).toOption = some t)
      return ⟨fun x _ => asserted _ op how.1 how.2.1 how.2.2 (eq x) (fromOption go)⟩
    match d,a,b with
    | .sym f,.fixed l,.fixed v =>
      let ⟨how⟩ ← ensure (i.opcode = .nop ∧ i.fpUpdate = .regular ∧ i.pcUpdate = .jnz)
      let ⟨nz⟩ ← ensure (Tag.nz f ∈ u.tags)
      let ⟨ok⟩ ← ensure ((finish r i ⟨word 1,l,v⟩).toOption = some t)
      return ⟨by
        intro x h
        have ne : f.eval x.env ≠ 0 := facts h _ nz
        have iff : Cell.eval x (.sym f) = .felt 0 ↔ word 1 = .felt 0 := by
          simp [Cell.eval,ne,show word 1 ≠ .felt 0 from by decide]
        exact (jnz (r := r) _ _ l v how.1 how.2.1 how.2.2 iff).trans (fromOption ok)⟩
    | _,_,_ => none

def narrow (u : Branch) : Cell → Bool
  | .fixed (.felt v) => decide (v.val < MeteredPayment.B)
  | .sym f => decide (Tag.small f ∈ u.tags)
  | _ => false

theorem narrow_ok {u : Branch} {x : Data} (h : Fits u x) {c : Cell} (ok : narrow u c) :
    ∃ f : Felt, c.eval x = .felt f ∧ f.val < MeteredPayment.B := by
  rcases c with (_|_) | f
  · exact ⟨_,rfl,of_decide_eq_true ok⟩
  · contradiction
  · exact ⟨_,rfl,facts h (.small f) (of_decide_eq_true ok)⟩

#print axioms narrow_ok
end MeteredOZ.Wide
