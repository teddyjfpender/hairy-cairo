import MeteredOZMemory

/-! Explicit public request, recorded reads and return span. The symbolic
budget is translated back to the actual testing counter before dispatch. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def View.ctx (p : View) (x : Data) : Context := ⟨x.caller,x.address,p.entry.selector,false⟩

def request (p : View) (cls : Class) (s : World) (x : Data) (limit : Nat) : Request :=
  ⟨.cairoTesting222,cls,.external,p.ctx x,#[],x.budget-p.shift,s,limit⟩

def View.ops (p : View) (x : Data) : List Op :=
  let gas := x.budget-p.shift
  if p = .owner then [.read (gas-14280) ownerKey x.spender]
  else [.read (gas-27850) supplyKey x.payer,.read (gas-32850) (supplyKey+1) x.recipient]

def View.returned (p : View) (x : Data) : List Nat :=
  if p = .owner then [x.spender] else [x.payer,x.recipient]

def receipt (p : View) (s : World) (x : Data) : Receipt :=
  ⟨⟨false,p.returned x⟩,x.budget-p.shift-p.cost,p.ops x,s,p.steps,[p.used]⟩

def witness (p : View) (cls : Class) (s : World) (x : Data) (limit : Nat) : Witness :=
  let q := request p cls s x limit
  let raw : Fixture := ⟨⟨"starknet",by decide⟩,#[Port.rc.name],.base,⟨0,0⟩,image cls,
    initial p.entry,p.rows.toArray,cells p cls x,inputs q p.entry,#[],.executed⟩
  let w : Witness := ⟨raw,⟨35,0⟩,⟨35,(p.returned x).length⟩⟩
  {w with fixture := {raw with publicOutput := outputs p.entry (receipt p s x) w}}

def Loaded (p : View) (s : World) (x : Data) :=
  if p = .owner then s.get ownerKey = x.spender
  else s.get supplyKey = x.payer ∧ s.get (supplyKey+1) = x.recipient

def View.stop (p : View) := if p = .owner then 7 else 14

theorem closed {p : View} {s : World} {x : Data} (reads : Loaded p s x) :
    close s (p.ops x) (receipt p s x).outcome = some s := by
  unfold Loaded at reads
  split at reads
  · rename_i eq
    simp [close,View.ops,replay,receipt,settle,eq,reads]
  · rename_i eq
    simp [close,View.ops,replay,receipt,settle,eq,reads]

theorem stop (p : View) (s : World) (x : Data) : (receipt p s x).stop = p.stop :=
  by cases p <;> rfl

theorem top (p : View) (cls : Class) (s : World) (x : Data) (limit : Nat) :
    (witness p cls s x limit).fixture.final.ap = p.height :=
  by cases p <;> rfl

theorem shape_ok {p : View} {limit : Nat} (cls : Class) (s : World) (x : Data)
    (steps : p.steps ≤ limit) :
    shape (request p cls s x limit) p.entry (receipt p s x) (witness p cls s x limit) := by
  have eq : shape (request p cls s x limit) p.entry (receipt p s x) (witness p cls s x limit) =
      (true && decide (p.steps ≤ limit) && true &&
        decide (x.budget-p.shift-p.cost ≤ x.budget-p.shift) &&
        true && true && true && true) := by cases p <;> rfl
  rw [eq]
  simp [steps]

#print axioms closed
#print axioms shape_ok
end MeteredOZ
