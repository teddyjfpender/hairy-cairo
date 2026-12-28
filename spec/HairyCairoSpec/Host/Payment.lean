import HairyCairoSpec.Host.Spending

/-! # Economics of the Payment contract

Economics of the single-owner Payment contract in the allowance example.
This decision uses the prestate only. It does not predict that the host will
admit or fund an authorized transfer.
-/
namespace HairyCairoSpec.Host.Payment
open CallJournal

/-- Storage and event selectors of the published example, in Spending order. -/
def layout : Spending.Layout where
  payer := 1609748827557858643220556137913467239481017002753450207192192589881013201790
  recipient := 481506958218566513675233166801347705112923467945809017419619237370886181141
  grant := 1273202716184110461309950588744971371786343523615484140556571829139478425878
  spender := 768139312953206009183092385431564846054673785046734057712532480226259221964
  topic := 208060771214654909133643381312168173520076686812586925836012006591526276905

/-- The financial checks include the validity of each observed storage word.
The credit bound also bounds the recipient's prior balance. -/
def Permitted (s : World) (caller amount : Nat) : Prop :=
  caller < 2^251 ∧ caller = get s layout.spender ∧
  get s layout.payer < 2^128 ∧ get s layout.grant < 2^128 ∧
  amount ≤ get s layout.grant ∧ amount ≤ get s layout.payer ∧
  get s layout.recipient + amount < 2^128

instance (s : World) (caller amount : Nat) : Decidable (Permitted s caller amount) := by
  unfold Permitted
  infer_instance

/-- The only financially permitted committed success, if any. Even an allowed
call may panic. In that case the caller retains the complete starting world. -/
def decision (s : World) (caller amount : Nat) : Option World :=
  if Permitted s caller amount then some (Spending.paid layout s amount) else none

variable {s t : World} {who n : Nat}

/-- The exact decision including all prior writes and the publication prefix. -/
theorem decision_iff : decision s who n = some t ↔
    Permitted s who n ∧ t = Spending.paid layout s n := by
  by_cases h : Permitted s who n <;> simp [decision,h,eq_comm]

/-- A legal transfer updates three distinct keys. The write order deliberately
puts the grant last, including when the amount is zero. -/
theorem effects (ok : decision s who n = some t) :
    get t layout.payer + n = get s layout.payer ∧
    get t layout.recipient = get s layout.recipient + n ∧
    get t layout.grant + n = get s layout.grant ∧
    get t layout.spender = get s layout.spender ∧
    t.events = s.events ++ [([layout.topic],[n])] := by
  obtain ⟨⟨_,_,_,_,grant,payer,_⟩,rfl⟩ := decision_iff.mp ok
  have pg : (layout.payer == layout.grant) = false := by decide
  have pr : (layout.payer == layout.recipient) = false := by decide
  have rg : (layout.recipient == layout.grant) = false := by decide
  have sg : (layout.spender == layout.grant) = false := by decide
  have sr : (layout.spender == layout.recipient) = false := by decide
  have sp : (layout.spender == layout.payer) = false := by decide
  unfold CallJournal.get at grant payer
  simp [Spending.paid,CallJournal.get,List.lookup,pg,pr,rg,sg,sr,sp,
    Nat.sub_add_cancel payer,Nat.sub_add_cancel grant]

/-- The former independent monitor is a consequence of this decision.
It is unnecessary to assume separately that the final balances were checked. -/
theorem monitor (ok : decision s who n = some t) :
    Spending.check layout s t who n ⟨false,[]⟩ = true := by
  obtain ⟨⟨_,caller,_,_,grant,payer,credit⟩,eq⟩ := decision_iff.mp ok
  obtain ⟨p,r,g,a,_⟩ := effects ok
  simp only [Spending.check,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,
    Spending.authorized,decide_eq_true_eq]
  exact ⟨⟨caller,grant,payer,credit⟩,trivial,eq,by omega,r,by omega,a⟩

/-- Two authorized payments debit the same grant cumulatively, conserve the
combined balance and publish in order even for repeated identical amounts. -/
theorem successive {u : World} {other k : Nat}
    (first : decision s who n = some t) (second : decision t other k = some u) :
    other = who ∧ get u layout.grant + (n + k) = get s layout.grant ∧
    get u layout.payer + get u layout.recipient = get s layout.payer + get s layout.recipient ∧
    u.events = s.events ++ [([layout.topic],[n]),([layout.topic],[k])] := by
  obtain ⟨a,b,c,d,e⟩ := effects first
  obtain ⟨f,g,h,_,i⟩ := effects second
  have x := (decision_iff.mp first).1.2.1
  have y := (decision_iff.mp second).1.2.1
  exact ⟨by rw [y,d,← x],by omega,by omega,by simp [i,e,List.append_assoc]⟩

end HairyCairoSpec.Host.Payment
