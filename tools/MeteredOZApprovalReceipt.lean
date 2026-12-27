import MeteredOZApprovalMemory

/-! The receipt and concrete witness are functions of the chosen actors
and public inputs. Supply the same caller, token, grant and amount on
both paths. The event charge is the sole difference in admission. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Trace
open MeteredPayment.Progress MeteredTrace MeteredOZ.Spend

namespace MeteredOZ.Approval.Plan
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def gas (p : Plan) (x : Data) (n : Nat) := x.budget - (p.shift+n)
def ctx (p : Plan) (x : Data) : Context := ⟨p.payer.val,x.address,approveEntry.selector,false⟩

def request (p : Plan) (cls : Class) (s : World) (x : Data) (limit : Nat) : Request :=
  ⟨.cairoTesting222,cls,.external,p.ctx x,
    #[Felt.ofNat p.spender.val,Felt.ofNat x.payer,Felt.ofNat x.recipient],
    x.budget-p.shift,s,limit⟩

def keys (p : Plan) := [approved,p.payer.val,p.spender.val]

def ops (p : Plan) (x : Data) : List Op :=
  [.info (p.gas x 64440) p.payer.val x.address approveEntry.selector,
   .write (p.gas x 65440) p.key x.payer,.write (p.gas x 70440) (p.key+1) x.recipient,
   if p.late then .eventFailure (p.gas x 75440) p.keys [x.payer,x.recipient]
   else .emit (p.gas x 75440) p.keys [x.payer,x.recipient]]

def assigned (p : Plan) (s : World) (x : Data) :=
  World.mk ((p.key+1,x.recipient)::(p.key,x.payer)::s.cells)
    (s.events ++ [(p.keys,[x.payer,x.recipient])])

def receipt (p : Plan) (s : World) (x : Data) : Receipt :=
  ⟨⟨p.late,[p.answer]⟩,p.gas x p.cost,p.ops x,if p.late then s else p.assigned s x,p.steps,[6,9]⟩

def witness (p : Plan) (cls : Class) (s : World) (x : Data) (limit : Nat) : Witness :=
  let q := p.request cls s x limit
  let raw : Fixture := ⟨⟨"starknet",by decide⟩,#[Port.pedersen.name,Port.rc.name],.base,⟨0,0⟩,
    image cls,initial approveEntry,p.rows.toArray,p.cells cls x,inputs q approveEntry,#[],.executed⟩
  let w : Witness := ⟨raw,⟨35,0⟩,⟨35,1⟩⟩
  {w with fixture := {raw with publicOutput := outputs approveEntry (p.receipt s x) w}}

structure Funded (p : Plan) (x : Data) : Prop where
  ready : Ready .success x
  low : p.late → x.budget - p.shift < 76440

variable {p : Plan} {x : Data} {s : World} {cls : Class} {limit : Nat}

theorem available (ok : p.Funded x) : p.floor ≤ x.budget-p.shift := by
  have enough : 145500 ≤ x.budget := ok.ready.paid
  unfold shift floor
  cases p.late <;> simp <;> omega

theorem closed (p : Plan) (s : World) (x : Data) :
    close s (p.ops x) (p.receipt s x).outcome = some (p.receipt s x).after := by
  rcases p with ⟨u,_|_⟩ <;> rfl

theorem stop_eq (p : Plan) (s : World) (x : Data) : (p.receipt s x).stop = p.stop := by
  rcases p with ⟨u,_|_⟩ <;> rfl

theorem height (p : Plan) (cls : Class) (s : World) (x : Data) (limit : Nat) :
    (p.witness cls s x limit).fixture.final.ap = p.top := by
  unfold witness
  simp [Fixture.final,rows,exitReg]

theorem shape_ok (cls : Class) (s : World) (x : Data) (steps : p.steps ≤ limit) :
    shape (p.request cls s x limit) approveEntry (p.receipt s x) (p.witness cls s x limit) := by
  have first : 2*approveEntry.ports.length+11 ≤ p.top := by unfold top; split <;> decide
  have second : p.top < 65536 := by unfold top; split <;> decide
  have count : 0 < p.steps := by unfold Plan.steps; split <;> omega
  have sys : p.stop < 65536 := by unfold stop; split <;> decide
  have n : (p.witness cls s x limit).fixture.successors.size = p.steps := by
    simp [witness,row_count]
  have spent : (p.receipt s x).remaining ≤ (p.request cls s x limit).budget := by
    change x.budget - (p.shift+p.cost) ≤ x.budget-p.shift
    omega
  unfold shape
  rw [height,n,stop_eq]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first,second⟩,rfl⟩,rfl⟩,rfl⟩,count⟩,steps⟩,sys⟩,spent⟩,rfl⟩,rfl⟩,rfl⟩,
    by change 1 ≤ 4096; decide⟩

#print axioms closed
#print axioms stop_eq
#print axioms height
#print axioms shape_ok
end MeteredOZ.Approval.Plan
