import MeteredOZRotationMemory

/-! Requests, committed results and tentative journals for the three
constructed executions. In particular a failed event follows two writes,
and discards both assignments as well as the attempted publication. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace MeteredPayment.Progress

namespace MeteredOZ.Rotation.Track
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def ctx (x : Data) : Context := ⟨x.caller,x.address,entry.selector,false⟩

def request (p : Track) (cls : Class) (s : World) (x : Data) (limit : Nat) : Request :=
  ⟨.cairoTesting222,cls,.external,ctx x,#[Felt.ofNat p.replacement],x.budget-p.shift,s,limit⟩

def gas (p : Track) (x : Data) (cost : Nat) := x.budget-(p.shift+cost)

def ops (p : Track) (x : Data) : List Op :=
  let reads := [Op.read (p.gas x 76510) ownerKey x.spender,
    .info (p.gas x 81510) x.caller x.address entry.selector]
  let writes := [Op.write (p.gas x 82510) pendingKey 0,
    .read (p.gas x 87510) ownerKey x.spender,.write (p.gas x 92510) ownerKey p.replacement]
  let keys := [topic,x.spender,p.replacement]
  match p.route with
  | .denied => reads
  | .success => reads ++ writes ++ [.emit (p.gas x 97220) keys []]
  | .late => reads ++ writes ++ [.eventFailure (p.gas x 97220) keys []]

def receipt (p : Track) (s : World) (x : Data) : Receipt :=
  ⟨⟨decide (p.route ≠ .success),p.answer⟩,p.gas x p.cost,p.ops x,
    if p.route = .success then rotate s p.replacement else s,p.steps,[p.used]⟩

def witness (p : Track) (cls : Class) (s : World) (x : Data) (limit : Nat) : Witness :=
  let q := p.request cls s x limit
  let raw : Fixture := ⟨⟨"starknet",by decide⟩,#[Port.rc.name],.base,⟨0,0⟩,image cls,
    initial entry,p.rows.toArray,p.cells cls x,inputs q entry,#[],.executed⟩
  let w : Witness := ⟨raw,⟨35,0⟩,⟨35,p.answer.length⟩⟩
  {w with fixture := {raw with publicOutput := outputs entry (p.receipt s x) w}}

structure Funded (p : Track) (x : Data) : Prop where
  ready : Ready p.law x
  typed : p.replacement < 2^251
  low : p.route = .late → x.budget-p.shift < 98220

variable {p : Track} {x : Data} {s : World} {cls : Class} {limit : Nat}

theorem closed (p : Track) (live : s.get ownerKey = x.spender) :
    close s (p.ops x) (p.receipt s x).outcome = some (p.receipt s x).after := by
  have same : ({s with cells := (pendingKey,0)::s.cells} : World).get ownerKey =
      s.get ownerKey := by
    simp [World.get,List.lookup,show (ownerKey == pendingKey) = false by decide]
  rcases p with ⟨_|_|_,n⟩ <;> simp [close,ops,replay,receipt,settle,rotate,same,live]

theorem stop_eq (p : Track) (s : World) (x : Data) : (p.receipt s x).stop = p.stop := by
  rcases p with ⟨_|_|_,n⟩ <;> rfl

theorem top (p : Track) (cls : Class) (s : World) (x : Data) (limit : Nat) :
    (p.witness cls s x limit).fixture.final.ap = p.height := by
  rcases p with ⟨_|_|_,n⟩ <;> rfl

theorem shape_ok (cls : Class) (s : World) (x : Data) (steps : p.steps ≤ limit) :
    shape (p.request cls s x limit) entry (p.receipt s x) (p.witness cls s x limit) := by
  have eq : shape (p.request cls s x limit) entry (p.receipt s x) (p.witness cls s x limit) =
      (true && decide (p.steps ≤ limit) && true &&
        decide (p.gas x p.cost ≤ x.budget-p.shift) && true && true && true && true) := by
    rcases p with ⟨_|_|_,n⟩ <;> rfl
  rw [eq]
  simp [steps,gas,← Nat.sub_sub]

#print axioms closed
#print axioms stop_eq
#print axioms top
#print axioms shape_ok
end MeteredOZ.Rotation.Track
