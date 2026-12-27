import MeteredOZPayReplay
import MeteredOZPayPorts

/-! Construct one closed metered call, including exact steps and public
outcome. Dispatch, storage validity and the public limit are checked
separately from the tape. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Trace CairoVM.Execution.Base
open MeteredPayment.Progress MeteredOZ.Spend

namespace MeteredOZ.Pay.Plan
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def resultSeg (p : Plan) : Int :=
  if p.b.route.panic then if p.b.route = .rollback then 35 else 33
  else if p.b.route.finite then 37 else 35

def receipt (p : Plan) (s : World) (x : Data) : Receipt :=
  ⟨p.answer,p.b.remaining,p.ops x,p.committed s x,p.count,[p.hashes,p.rc]⟩

def witness (p : Plan) (cls : Class) (s : World) (x : Data) (limit : Nat) : Witness :=
  let q := p.request cls s x limit
  let e := p.b.route.entry
  let raw : Fixture := ⟨⟨"starknet",by decide⟩,#[Port.pedersen.name,Port.rc.name],.base,⟨0,0⟩,
    image cls,initial e,p.rows.toArray,p.cells cls x,inputs q e,#[],.executed⟩
  let w : Witness := ⟨raw,⟨p.resultSeg,0⟩,⟨p.resultSeg,1⟩⟩
  {w with fixture := {raw with publicOutput := outputs e (p.receipt s x) w}}

def dispatch (p : Plan) (cls : Class) : Bool :=
  let e := p.b.route.entry
  decide (cls.entries.filter (fun j => j.kind == .external &&
    j.selector == e.selector) = [e]) && e.offset < cls.code.size &&
  cls.sites.all (fun site => site.pc < cls.code.size)

def endOK (p : Plan) :=
  decide (p.rows.getLast?.getD (initial p.b.route.entry) = MeteredTrace.exitReg p.top)

def sized (p : Plan) : Bool :=
  decide (15 ≤ p.top ∧ p.top < 65536 ∧ p.hashes < 65536 ∧ p.rc < 65536 ∧
    0 < p.count ∧ p.count ≤ 1024 ∧ p.stop < 65536 ∧ p.b.remaining ≤ 1000000)

variable {p : Plan} {x : Data} {s : World} {cls : Class} {limit : Nat}
local notation "q" => p.request cls s x limit
local notation "r" => p.receipt s x
local notation "w" => p.witness cls s x limit

theorem order (p : Plan) : p.b.route.entry.ports = spendPorts := by
  unfold Route.entry
  split <;> rfl

theorem stop_eq (p : Plan) (s : World) (x : Data) : (p.receipt s x).stop = p.stop := by
  simp [Receipt.stop,receipt,ops,stop,List.map_map,Function.comp_def,Packet.size_eq]

theorem height (p : Plan) (cls : Class) (s : World) (x : Data) (limit : Nat) :
    (p.witness cls s x limit).fixture.final.ap = p.top := by
  simp [witness,Fixture.final,top]

theorem admission_ok (ok : p.dispatch cls)
    (given : Opening p.a p.b s x) : admitCall q = .enter p.b.route.entry (q).gas := by
  simp only [dispatch,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rows,offset⟩,sites⟩ := ok
  have caller : (q).ctx.caller < 2^251 := by
    change (if p.b.route.direct then p.a.payer.val else p.a.spender.val) < 2^251
    split <;> exact Fin.isLt _
  have sel : p.b.route.entry.selector < 2^250 := by unfold Route.entry; split <;> decide
  have ports : p.b.route.entry.ports.Nodup := by rw [order]; decide
  have rcPort : p.b.route.entry.ports.contains .rc := by rw [order]; rfl
  refine admission.mpr ⟨rows,?_,show 10000 ≤ 1000000 by decide,rfl⟩
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨caller,p.a.token.isLt⟩,sel⟩,offset⟩,ports⟩,rcPort⟩,
    show 1000000 < 2^64 by decide⟩,sites⟩,given.valid⟩

theorem shape_ok (sz : p.sized) (fuel : 1024 ≤ limit) :
    shape q p.b.route.entry r w := by
  obtain ⟨bottom,high,hashes,rc,nz,cap,stop,refund⟩ := of_decide_eq_true sz
  have counted : (w).fixture.successors.size = p.count := by simp [witness,count]
  have result : p.resultSeg ≥ 32 := by unfold resultSeg; split_ifs <;> decide
  unfold shape
  rw [height,counted,stop_eq,order]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bottom,high⟩,rfl⟩,?_⟩,rfl⟩,nz⟩,cap.trans fuel⟩,stop⟩,
    refund⟩,rfl⟩,rfl⟩,?_⟩,show 1 ≤ 4096 by decide⟩
  · simp [receipt,hashes,rc]
  · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true result))

theorem header (fin : p.endOK) :
    (statement q p.b.route.entry r w).header (w).fixture := by
  let c := statement q p.b.route.entry r w
  have names : (w).fixture.builtins.toList = c.builtins.map Prod.fst := by
    change [Port.pedersen.name,Port.rc.name] = (bindings p.b.route.entry r (w).fixture.final.ap).map Prod.fst
    rw [bindings,order]; rfl
  have nodup : (c.builtins.map Prod.fst).Nodup := by
    rw [← names]
    exact show [Port.pedersen.name,Port.rc.name].Nodup by decide
  have start : RegistersValid c.initial := by
    change RegistersValid (initial p.b.route.entry)
    unfold Route.entry
    split <;> decide
  have zero : Address.Valid64 ⟨0,0⟩ := by decide
  have ends : (w).fixture.final = c.final := by
    unfold c statement
    rw [height]
    have h := of_decide_eq_true fin
    simpa [witness,Fixture.final,MeteredTrace.exitReg] using h
  have apart : c.separate := by
    unfold c statement Statement.separate bindings
    rw [order]; rfl
  unfold Statement.header
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,names⟩,nodup⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ends⟩,start⟩,zero⟩,apart⟩

#print axioms order
#print axioms stop_eq
#print axioms height
#print axioms admission_ok
#print axioms shape_ok
#print axioms header
end MeteredOZ.Pay.Plan
