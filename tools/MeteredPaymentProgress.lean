import MeteredPaymentFrame

/-! Callable funded progress on arbitrary ABI inputs. The application decision
predicts success of the generated execution. Failed executions include their
actual error words and preserve the complete prestate. This proves existence,
leaving uniqueness of all possible CPU witnesses as a different question. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open HairyCairoSpec.Host

abbrev Table := List (Entry × MeteredABI.Signature)

def target (table : Table) (cls : Class) :=
  MeteredABI.validate table && decide (cls.entries = table.map Prod.fst) && supported cls

structure Call where
  before : World
  caller : Nat
  address : Nat
  budget : Nat
  stepLimit : Nat

def Call.funded (c : Call) (minimum length : Nat) :=
  c.caller < 2^251 && c.address < 2^251 && minimum ≤ c.budget && c.budget < 2^64 &&
  length ≤ c.stepLimit && c.before.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)

def typed (s : World) :=
  s.get layout.spender < 2^251 && s.get layout.payer < B &&
  s.get layout.recipient < B && s.get layout.grant < B

def Call.read (c : Call) (amount : Nat) : Data :=
  ⟨c.caller,c.address,c.before.get layout.spender,c.before.get layout.payer,
    c.before.get layout.recipient,c.before.get layout.grant,amount,c.budget⟩

def Call.initial (c : Call) (spender payer grant : Nat) : Data :=
  ⟨c.caller,c.address,spender,payer,0,grant,0,c.budget⟩

def build (cls : Class) (c : Call) (p : Path) (x : Data) : Evidence :=
  ⟨request p cls c.before x c.stepLimit,p.entry,receipt p c.before x,
   witness p cls c.before x c.stepLimit⟩

def pay (cls : Class) (c : Call) (amount : Nat) :=
  build cls c (Path.select (c.read amount)) (c.read amount)

def balances (cls : Class) (c : Call) :=
  build cls c .balances (c.read 0)

def createPayment (cls : Class) (c : Call) (spender payer grant : Nat) :=
  build cls c .init (c.initial spender payer grant)

def accepted (table : Table) (ev : Evidence) :=
  MeteredABI.accepts table ev.request ev.entry ev.result ev.witness &&
  Metered.check ev.request ev.entry ev.result ev.witness

variable {c : Call} {cls : Class} {table : Table} {p : Path} {x : Data}
  {spender payer grant amount : Nat}

private theorem constructed (compiled : target table cls) (ok : Ready p x)
    (loaded : Loaded p c.before x)
    (valid : c.before.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus))
    (steps : p.steps ≤ c.stepLimit) : accepted table (build cls c p x) := by
  obtain ⟨header,code⟩ := Bool.and_eq_true_iff.mp compiled
  have checked := complete code ok loaded valid steps
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨header,(Bool.and_eq_true_iff.mp checked).2⟩,checked⟩

/-- The supported paid constructor always has this accepted execution. It
takes exactly 73 steps and installs all three parameters at their own keys. -/
theorem constructor_progress (compiled : target table cls) (funded : c.funded 52620 73)
    (address : spender < 2^251) (balance : payer < B) (allowance : grant < B) :
    let ev := createPayment cls c spender payer grant
    accepted table ev ∧ ev.entry = constructorEntry ∧
    ev.request.args = #[Felt.ofNat spender,Felt.ofNat payer,Felt.ofNat grant] ∧
    ev.result.outcome = ⟨false,[]⟩ ∧ ev.result.steps = 73 ∧
    ev.result.remaining = c.budget - 52620 ∧ ev.result.after =
      ⟨(layout.grant,grant)::(layout.payer,payer)::(layout.spender,spender)::c.before.cells,
       c.before.events⟩ := by
  simp only [Call.funded,Bool.and_eq_true,decide_eq_true_eq] at funded
  obtain ⟨⟨⟨⟨⟨who,owner⟩,paid⟩,budget⟩,limit⟩,valid⟩ := funded
  have ready : Ready .init (c.initial spender payer grant) :=
    ⟨who,owner,address,balance,by change 0 < B; decide,allowance,
      by change 0 < B; decide,budget,paid,.inl rfl⟩
  exact ⟨constructed compiled ready (.inl rfl) valid limit,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A funded getter has a concrete execution returning the three latest
values, including implicit zeroes. It does not write any storage or events. -/
theorem getter_progress (compiled : target table cls) (funded : c.funded 53920 70)
    (valid : typed c.before) :
    let ev := balances cls c
    accepted table ev ∧ ev.entry = getterEntry ∧ ev.request.args = #[] ∧
    ev.result.outcome = ⟨false,[c.before.get layout.payer,c.before.get layout.recipient,
      c.before.get layout.grant]⟩ ∧ ev.result.steps = 70 ∧
    ev.result.remaining = c.budget - 52300 ∧ ev.result.after = c.before := by
  simp only [Call.funded,typed,Bool.and_eq_true,decide_eq_true_eq] at funded valid
  obtain ⟨⟨⟨⟨⟨who,owner⟩,paid⟩,budget⟩,limit⟩,cells⟩ := funded
  obtain ⟨⟨⟨ad,py⟩,r⟩,g⟩ := valid
  have ready : Ready .balances (c.read 0) :=
    ⟨who,owner,ad,py,r,g,by change 0 < B; decide,budget,paid,.inr (.inl rfl)⟩
  exact ⟨constructed compiled ready (.inr ⟨rfl,rfl,rfl,rfl⟩) cells limit,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem transfer_path (x : Data) : Path.select x ≠ .init ∧ Path.select x ≠ .balances := by
  unfold Path.select
  split_ifs <;> decide

theorem allowed (funded : c.funded 145500 176) (valid : typed c.before) :
    Path.select (c.read amount) = .success ↔ Permitted (host c.before) c.caller amount := by
  simp only [Call.funded,typed,Bool.and_eq_true,decide_eq_true_eq] at funded valid
  change _ ↔ c.caller < 2^251 ∧ c.caller = c.before.get layout.spender ∧
    c.before.get layout.payer < B ∧ c.before.get layout.grant < B ∧
    amount ≤ c.before.get layout.grant ∧ amount ≤ c.before.get layout.payer ∧
    c.before.get layout.recipient + amount < B
  simp only [Path.select,Call.read]
  split_ifs <;> constructor <;> intro h <;> first | contradiction | rfl | omega

theorem funded_execution (compiled : target table cls) (funded : c.funded 145500 176)
    (valid : typed c.before) (size : amount < B) :
    let ev := pay cls c amount
    accepted table ev ∧ ev.entry = transfer ∧ ev.request.args = #[Felt.ofNat amount] := by
  simp only [Call.funded,typed,Bool.and_eq_true,decide_eq_true_eq] at funded valid
  obtain ⟨⟨⟨⟨⟨who,owner⟩,paid⟩,budget⟩,limit⟩,cells⟩ := funded
  obtain ⟨⟨⟨ad,py⟩,r⟩,g⟩ := valid
  let x := c.read amount
  let p := Path.select x
  obtain ⟨external,sent⟩ : p ≠ .init ∧ p ≠ .balances := transfer_path x
  have common (t : Path) (h : t ≠ .init) (sent : t ≠ .balances) : t.entry = transfer ∧ t.prepay = 145500 := by
    cases t <;> first | contradiction | exact ⟨rfl,rfl⟩
  have enough : p.prepay ≤ x.budget := by
    rw [(common p external sent).2]
    exact paid
  have steps : p.steps ≤ c.stepLimit := by
    apply Nat.le_trans _ limit
    cases p <;> decide
  have ready : Ready p x := ⟨who,owner,ad,py,r,g,size,budget,enough,.inr (.inr rfl)⟩
  refine ⟨constructed compiled ready (.inr ⟨rfl,rfl,rfl,rfl⟩) cells steps,?_,?_⟩
  · exact (common p external sent).1
  · change (request p cls c.before x c.stepLimit).args = _
    simp [request,external,sent]
    rfl

/-- For every adequately funded typed input this explicit witness passes both
the typed and closed frame checks. The open-world soundness theorem additionally
covers witnesses from other producers without assuming these input ranges. -/
theorem transfer_progress (compiled : target table cls) (funded : c.funded 145500 176)
    (valid : typed c.before) (size : amount < B) :
    let ev := pay cls c amount
    accepted table ev ∧ ev.entry = transfer ∧ ev.request.args = #[Felt.ofNat amount] ∧
    if Permitted (host c.before) c.caller amount then
      ev.result.outcome = ⟨false,[]⟩ ∧ ev.result.steps = 176 ∧
      ev.result.remaining = c.budget-145490 ∧
      decision (host c.before) c.caller amount = some (host ev.result.after)
    else ev.result.outcome.panic = true ∧ ev.result.after = c.before ∧
      ev.result.outcome.words = (Path.select (c.read amount)).error := by
  obtain ⟨ok,entry,args⟩ := funded_execution compiled funded valid size
  refine ⟨ok,entry,args,?_⟩
  split
  · rename_i legal
    unfold pay
    rw [(allowed funded valid).mpr legal]
    exact ⟨rfl,rfl,rfl,decision_iff.mpr ⟨legal,rfl⟩⟩
  · rename_i bad
    have refused := mt (allowed (amount := amount) funded valid).mp bad
    obtain ⟨entered,sent⟩ := transfer_path (c.read amount)
    unfold pay
    generalize Path.select (c.read amount) = path at *
    cases path <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩

#print axioms constructor_progress
#print axioms getter_progress
#print axioms transfer_path
#print axioms allowed
#print axioms funded_execution
#print axioms transfer_progress
end MeteredPayment.Progress
