import MeteredOZPayTape

/-! Check the two transfer-specific arithmetic branches. Low all-ones
alone does not grant unlimited authority. It causes the real program
to test the high word, costing an extra 90 units on the finite path. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredPayment.Progress
open private asserted jnz from MeteredPaymentStep

namespace MeteredOZ.Pay
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem grant_test {b : Branch} {x : Data} (h : Fits b x) :
    diff x.caller x.spender = 0 ↔ b.maxLow := by
  have ca : x.caller < feltModulus := h.ready.caller.trans (by decide)
  have sp : x.spender < feltModulus := h.ready.spender.trans (by decide)
  have eq : diff x.caller x.spender = 0 ↔ x.caller = x.spender := by
    change Felt.toZMod (diff _ _) = 0 ↔ _
    rw [diff,Felt.toZMod_sub,sub_eq_zero]
    change Felt.ofNat _ = Felt.ofNat _ ↔ _
    simp [Fin.ext_iff,Felt.ofNat,Nat.mod_eq_of_lt ca,Nat.mod_eq_of_lt sp]
  rw [eq,h.source,h.cap,h.max]

def Sums (u : Branch) (d a b : Cell) :=
  ∀ x, Fits u x → (a.eval x).add (b.eval x) = .ok (d.eval x)

private def extra (u : Branch) (d a b : Cell) : Test (Sums u d a b) := do
  match d,a,b with
  | .sym .grant,.sym .gap,.fixed w =>
    let ⟨right⟩ ← ensure (w = word (MeteredPayment.B-1))
    return ⟨by
      intro x h
      rw [right,← h.cap]
      exact congrArg (fun z => Except.ok (Value.felt z)) ((diff_add x.caller x.spender).trans (congrArg Felt.ofNat h.source))⟩
  | .sym .credit,.sym .lowCredit,.fixed w =>
    let ⟨how⟩ ← ensure (¬u.route.panic ∧ u.carry ∧ w = word MeteredPayment.B)
    return ⟨by
      intro x h
      rw [how.2.2]
      have le := (h.credit how.1).mpr how.2.1
      exact congrArg (fun z => Except.ok (Value.felt z)) (add_nat (Nat.sub_add_cancel le))⟩
  | _,_,_ => none

def Advance (u : Branch) (r : Registers) (i : DecodedInstruction)
    (d a b : Cell) (t : Registers) :=
  ∀ x, Fits u x → finish r i (triple x d a b) = .ok t

private def alternate (u : Branch) (r : Registers) (i : DecodedInstruction)
    (d a b : Cell) (t : Registers) : Test (Advance u r i d a b t) := do
  match d,a,b with
  | .fixed z,.fixed l,.fixed v =>
    let ⟨ok⟩ ← ensure ((finish r i ⟨z,l,v⟩).toOption = some t)
    return ⟨fun _ _ => fromOption ok⟩
  | .sym .gap,.fixed l,.fixed v =>
    let ⟨how⟩ ← ensure (i.opcode = .nop ∧ i.fpUpdate = .regular ∧ i.pcUpdate = .jnz)
    let value := if u.maxLow then word 0 else word 1
    let ⟨ok⟩ ← ensure ((finish r i ⟨value,l,v⟩).toOption = some t)
    return ⟨by
      intro x h
      have iff : (Cell.sym .gap).eval x = .felt 0 ↔ value = .felt 0 := by
        have yes : word 0 = .felt 0 := rfl
        have no : word 1 ≠ .felt 0 := by decide
        simp only [Cell.eval,Term.eval,Value.felt.injEq,grant_test h]
        cases e : u.maxLow <;> simp [value,e,no,yes]
      exact (jnz (r := r) _ _ l v how.1 how.2.1 how.2.2 iff).trans (fromOption ok)⟩
  | d,a,b =>
    let ⟨how⟩ ← ensure (i.opcode = .assertEq ∧ i.fpUpdate = .regular ∧ i.pcUpdate = .regular ∧
      i.apUpdate ≠ .add ∧ i.res = .add)
    let ⟨eq⟩ ← extra u d a b
    let ⟨go⟩ ← ensure ((updateRegisters r i ⟨word 0,word 0,word 0⟩ none).toOption = some t)
    return ⟨by
      intro x h
      obtain ⟨op,fp,pc,ap,add⟩ := how
      apply asserted _ op fp pc ap _ (fromOption go)
      simp only [triple,Execution.Base.result,add,eq x h]
      rfl⟩

def advance (u : Branch) (r : Registers) (i : DecodedInstruction)
    (d a b : Cell) (t : Registers) : Test (Advance u r i d a b t) :=
  match finishStep u.path r i d a b t with
  | some ⟨ok⟩ => some ⟨fun x h => ok x h.ready⟩
  | none => alternate u r i d a b t

#print axioms grant_test
end MeteredOZ.Pay
