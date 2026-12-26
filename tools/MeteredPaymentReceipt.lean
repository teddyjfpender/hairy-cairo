import MeteredPaymentMemory

/-! Executable requests, receipts and witnesses for a funded call. The
constructor leaves any existing recipient slot alone. Every panic settles to
the prior sparse storage and publication log, including a late rejection
after both balance writes and the tentative event. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


def Path.ctx (p : Path) (x : Data) : Context := ⟨x.caller,x.address,p.entry.selector,false⟩

def request (p : Path) (cls : Class) (s : World) (x : Data) (limit : Nat) : Request :=
  let args := if p = .init then #[Felt.ofNat x.spender,Felt.ofNat x.payer,Felt.ofNat x.grant]
    else if p = .balances then #[] else #[Felt.ofNat x.amount]
  ⟨.cairoTesting222,cls,p.entry.kind,p.ctx x,args,x.budget,s,limit⟩

def Path.count : Path → Nat
  | .init | .balances => 3
  | .wrong => 2
  | .funds => 4
  | .overflow => 6
  | .allowance => 8
  | .success => 9

def Path.ops (p : Path) (x : Data) : List Op :=
  let gas := fun n => x.budget-n
  if p = .init then
    [.write (gas 37620) layout.spender x.spender,.write (gas 42620) layout.payer x.payer,
     .write (gas 47620) layout.grant x.grant]
  else if p = .balances then
    [.read (gas 38920) layout.payer x.payer,.read (gas 43920) layout.recipient x.recipient,
      .read (gas 48920) layout.grant x.grant]
  else
    ([.info (gas 108500) x.caller x.address transfer.selector,
      .read (gas 109500) layout.spender x.spender,.read (gas 114500) layout.grant x.grant,
      .read (gas 119500) layout.payer x.payer,
      .write (gas 124500) layout.payer (x.payer-x.amount),
      .read (gas 129500) layout.recipient x.recipient,
      .write (gas 134500) layout.recipient (x.recipient+x.amount),
      .emit (gas 139500) [layout.topic] [x.amount],
      .write (gas 140500) layout.grant (x.grant-x.amount)] : List Op).take p.count

def Path.after (s : World) (x : Data) : Path → World
  | .init => ⟨(layout.grant,x.grant)::(layout.payer,x.payer)::(layout.spender,x.spender)::s.cells,
    s.events⟩
  | .success => ⟨(layout.grant,x.grant-x.amount)::(layout.recipient,x.recipient+x.amount)::
    (layout.payer,x.payer-x.amount)::s.cells,s.events ++ [([layout.topic],[x.amount])]⟩
  | _ => s

def receipt (p : Path) (s : World) (x : Data) : Receipt :=
  ⟨⟨!p.error.isEmpty,p.returned x⟩,x.budget-p.cost,p.ops x,p.after s x,p.steps,[p.used]⟩

def witness (p : Path) (cls : Class) (s : World) (x : Data) (limit : Nat) : Witness :=
  let q := request p cls s x limit
  let raw : Fixture := ⟨⟨"starknet",by decide⟩,#[Port.rc.name],.base,⟨0,0⟩,image cls,
    initial p.entry,p.rows.toArray,cells p cls x,inputs q p.entry,#[],.executed⟩
  let w : Witness := ⟨raw,⟨p.start,0⟩,⟨p.start,(p.returned x).length⟩⟩
  {w with fixture := {raw with publicOutput := outputs p.entry (receipt p s x) w}}

/-- Exact pre-state cells exposed to the body. The constructor never reads. -/
def Loaded (p : Path) (s : World) (x : Data) :=
  p = .init ∨ (s.get layout.spender = x.spender ∧ s.get layout.grant = x.grant ∧
    s.get layout.payer = x.payer ∧ s.get layout.recipient = x.recipient)

theorem closed {p : Path} {s : World} {x : Data} (reads : Loaded p s x) :
    close s (p.ops x) (receipt p s x).outcome = some (p.after s x) := by
  rcases reads with rfl | ⟨spender,grant,payer,recipient⟩
  · rfl
  have separate : (layout.recipient == layout.payer) = false := by decide
  have later : World.get {s with cells := (layout.payer,x.payer-x.amount)::s.cells}
      layout.recipient = x.recipient := by
    simp [World.get,List.lookup,separate,← recipient]
  cases p <;>
    simp [close,Path.ops,Path.count,List.take,replay,receipt,settle,Path.error,
      Path.after,spender,grant,payer,recipient,later]

theorem stop (p : Path) (s : World) (x : Data) : (receipt p s x).stop = p.stop :=
  by cases p <;> rfl

theorem top (p : Path) (cls : Class) (s : World) (x : Data) (limit : Nat) :
    (witness p cls s x limit).fixture.final.ap = p.height :=
  by cases p <;> rfl

theorem shape_ok {p : Path} {limit : Nat} (cls : Class) (s : World) (x : Data)
    (steps : p.steps ≤ limit) :
    shape (request p cls s x limit) p.entry (receipt p s x) (witness p cls s x limit) := by
  have eq : shape (request p cls s x limit) p.entry (receipt p s x) (witness p cls s x limit) =
      (true && decide (p.steps ≤ limit) && true && decide (x.budget-p.cost ≤ x.budget) &&
        true && true && true && true) := by cases p <;> rfl
  rw [eq]
  simp [steps]

#print axioms closed
#print axioms stop
#print axioms top
#print axioms shape_ok
end MeteredPayment.Progress
