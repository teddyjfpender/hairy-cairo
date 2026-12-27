import MeteredPaymentHistory

/-! The funded lifecycle starts at empty contract storage. A constructor,
an arbitrary finite list of delegated transfers, and a final balances query
must form one accepted execution. All public amounts and readback words
refer to this one lifecycle at the owner's address. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host.Payment
open MeteredHistory MeteredPayment.Progress

namespace MeteredPayment.History
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Constructor, transfers and final query share an owner. The caller of the
query can differ from both the caller of the constructor and the spender. -/
structure Account where
  owner : Nat
  deployer : Nat
  reader : Nat
  spender : Nat
  payer : Nat
  grant : Nat
  initialGas : Nat
  initialLimit : Nat
  queryGas : Nat
  queryLimit : Nat

def blank : World := ⟨[],[]⟩

def Account.opening (d : Account) : Progress.Call :=
  ⟨blank,d.deployer,d.owner,d.initialGas,d.initialLimit⟩

def Account.query (d : Account) (s : World) : Progress.Call :=
  ⟨s,d.reader,d.owner,d.queryGas,d.queryLimit⟩

/-- Single-call bounds for the opening and closing entries. The query on
`blank` tests its public bounds only. Storage at readback is proved valid. -/
def Account.valid (d : Account) :=
  d.opening.funded 52620 73 && d.spender < 2^251 && d.payer < B && d.grant < B &&
    (d.query blank).funded 53920 70

def Account.initial (d : Account) : World :=
  ⟨[(layout.grant,d.grant),(layout.payer,d.payer),(layout.spender,d.spender)],[]⟩

def Account.create (d : Account) (cls : Class) :=
  fromEvidence (createPayment cls d.opening d.spender d.payer d.grant)

def Account.observe (d : Account) (cls : Class) (s : World) :=
  fromEvidence (Progress.balances cls (d.query s))

def Account.script (d : Account) (cls : Class) (bills : List Bill) :=
  d.create cls :: (actions cls d.owner d.initial bills ++
    [d.observe cls (closing d.initial bills)])

variable {d : Account} {cls : Class} {table : MeteredHistory.Table}
  {s t u : World} {owner : Nat} {as bs : List Action}

private theorem follow (before : run cls table owner s as = some u)
    (after : run cls table owner u bs = some t) :
    run cls table owner s (as ++ bs) = some t := by
  induction as generalizing s with
  | nil => cases before; exact after
  | cons a rest ih =>
    rw [run] at before
    split at before <;> try contradiction
    rename_i ok
    rw [List.cons_append,run,if_pos ok]
    exact ih before

private theorem initialized (ok : d.valid) :
    Healthy d.initial ∧ d.initial.get layout.payer = d.payer ∧
    d.initial.get layout.recipient = 0 ∧ d.initial.get layout.grant = d.grant ∧
    d.initial.get layout.spender = d.spender := by
  simp only [Account.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,ad⟩,payer⟩,grant⟩,_⟩ := ok
  have pg : (layout.payer == layout.grant) = false := by decide
  have rp : (layout.recipient == layout.payer) = false := by decide
  have rg : (layout.recipient == layout.grant) = false := by decide
  have rs : (layout.recipient == layout.spender) = false := by decide
  have sg : (layout.spender == layout.grant) = false := by decide
  have sp : (layout.spender == layout.payer) = false := by decide
  have cells : d.initial.get layout.payer = d.payer ∧
      d.initial.get layout.recipient = 0 ∧ d.initial.get layout.grant = d.grant ∧
      d.initial.get layout.spender = d.spender := by
    simp [Account.initial,World.get,List.lookup,pg,rp,rg,rs,sg,sp]
  refine ⟨⟨?_,?_⟩,cells⟩
  · obtain ⟨p,r,g,a⟩ := cells
    simp only [typed,p,r,g,a,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨ad,payer⟩,by decide⟩,grant⟩
  · have size : B < feltModulus := by decide
    have low : 2^251 < feltModulus := by decide
    simp only [Account.initial,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨by decide,grant.trans size⟩,⟨by decide,payer.trans size⟩,
      ⟨by decide,ad.trans low⟩,rfl⟩

/-- All intermediate states and witnesses are built, never supplied. The
amount used in the final return words is the sum of the independent host
decisions. Denials cannot change the next caller's balance or allowance. -/
theorem lifecycle (compiled : target table cls) (law : recognized cls) (ok : d.valid)
    (bills : List Bill) (paid : ∀ b ∈ bills, b.valid) :
    let final := closing d.initial bills
    let payments := charges d.initial bills
    let n := total payments
    run cls table d.owner blank (d.script cls bills) = some final ∧
    (d.create cls).result.outcome = ⟨false,[]⟩ ∧
    (d.create cls).result.after = d.initial ∧
    credited (actions cls d.owner d.initial bills) = payments ∧
    Healthy final ∧ Settled d.initial final payments ∧
    (∀ a ∈ payments, a.1 = d.spender) ∧
    n ≤ d.payer ∧ n ≤ d.grant ∧ final.events = log payments ∧
    (d.observe cls final).result.outcome = ⟨false,[d.payer-n,n,d.grant-n]⟩ ∧
    (d.observe cls final).result.after = final := by
  obtain ⟨start,p,r,g,w⟩ := initialized ok
  simp only [Account.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨opening,ad⟩,payer⟩,grant⟩,query⟩ := ok
  obtain ⟨init,_,_,created,_,_,state⟩ := constructor_progress compiled opening ad payer grant
  have installed : one cls table d.owner blank (d.create cls) := by
    obtain ⟨typed,closed⟩ := Bool.and_eq_true_iff.mp init
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp closed).1,typed⟩
  have funds : (d.create cls).result.after = d.initial := state
  have address : d.owner < 2^251 := by
    simp only [Account.opening,Call.funded,Bool.and_eq_true,decide_eq_true_eq] at opening
    exact opening.1.1.1.1.2
  let final := closing d.initial bills
  let payments := charges d.initial bills
  obtain ⟨checked,credited,healthy,settled⟩ := funded_history compiled law address start bills paid
  have fuel : (d.query final).funded 53920 70 :=
    Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp query).1,healthy.2⟩
  obtain ⟨read,_,_,values,_,_,endState⟩ := getter_progress compiled fuel healthy.1
  have observed : one cls table d.owner final (d.observe cls final) := by
    obtain ⟨typed,closed⟩ := Bool.and_eq_true_iff.mp read
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp closed).1,typed⟩
  have finalStep : run cls table d.owner final [d.observe cls final] = some final := by
    rw [run,if_pos observed,run]
    exact congrArg some endState
  refine ⟨?_,created,funds,credited,healthy,settled,?_,?_,?_,?_,?_,endState⟩
  · rw [Account.script,run,if_pos installed,funds]
    exact follow checked finalStep
  · exact fun a mem => (settled.authorized a mem).trans w
  · exact p ▸ settled.bounds.2.1
  · exact g ▸ settled.bounds.1
  · exact settled.published
  · have debit : final.get layout.payer + total payments = d.payer := settled.payer.trans p
    have cutoff : final.get layout.grant + total payments = d.grant := settled.grant.trans g
    have credit : final.get layout.recipient = total payments := by
      simpa [r] using settled.recipient
    have x : final.get layout.payer = d.payer - total payments := by omega
    have y : final.get layout.grant = d.grant - total payments := by omega
    change (d.observe cls final).result.outcome = ⟨false,[final.get layout.payer,
      final.get layout.recipient,final.get layout.grant]⟩ at values
    rw [x,credit,y] at values
    exact values

/-- At the largest addresses and u128 values, check the actual seven-row
script and reject an otherwise identical script with false readback. -/
def lifecycleControls (table : MeteredHistory.Table) (cls : Class) : Except String Nat := do
  let a := 2^251-1
  let m := B-1
  let d : Account := ⟨77,19,1,a,m,m,52620,73,53920,70⟩
  let bills : List Bill :=
    [⟨a,m-1,145500,176⟩,⟨0,1,145500,176⟩,⟨a,2,145500,176⟩,
      ⟨a,1,145500,176⟩,⟨a,0,145500,176⟩]
  let rows := d.script cls bills
  let some final := run cls table d.owner blank rows | throw "constructor-to-query history refused"
  let read := d.observe cls final
  unless d.valid && bills.all Bill.valid && decide (final = closing d.initial bills) &&
      rows.map (·.result.outcome.panic) == [false,false,true,true,false,false,false] &&
      read.result.outcome.words == [0,m,0] && final.get layout.recipient == m &&
      final.events == log [(a,m-1),(a,1),(a,0)] do
    throw "constructor-to-query history changed"
  let forged := {read with result := {read.result with outcome := ⟨false,[0,m,1]⟩}}
  if (run cls table d.owner blank (rows.dropLast ++ [forged])).isSome then
    throw "accepted a forged grant at final readback"
  return rows.length

#print axioms lifecycle
end MeteredPayment.History
