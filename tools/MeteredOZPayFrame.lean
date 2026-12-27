import MeteredOZPayIO
import MeteredOZPayRecords

/-! Exact VM acceptance for all amounts and initial balances satisfying
a route. The plan is tested once, on no specific query or receipt. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Trace MeteredPayment.Progress

namespace MeteredOZ.Pay.Plan
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def sightings (p : Plan) (cls : Class) : Places :=
  (initial p.b.route.entry :: p.rows).dropLast.flatMap fun r =>
    (cls.sites.filter fun s => r.pc.segment == 0 && s.pc == r.pc.offset).map (Site.atStep r)

def sys (p : Plan) (cls : Class) :=
  (p.cols 3).size ≤ p.stop &&
    issuedCheck (p.tape cls) (p.b.route.context p.a) p.stop 0 (p.sightings cls) p.packets

def checked (p : Plan) (cls : Class) : Bool :=
  p.dispatch cls && p.sized && p.endOK && p.fits cls &&
    scheduled p.a p.b [] p.packets && p.io cls && p.sys cls &&
    p.rangeCheck cls && p.hashesCheck cls && p.cpu cls

variable {p : Plan} {x : Data} {cls : Class} {m : Store} {s : World} {limit : Nat}
local notation "q" => p.request cls s x limit
local notation "r" => p.receipt s x
local notation "w" => p.witness cls s x limit

private theorem seen : visits cls.sites (w).fixture = p.sightings cls := by
  change (initial p.b.route.entry :: p.rows.toArray.toList).dropLast.flatMap _ = _
  rw [List.toList_toArray]
  rfl

theorem boundary_ok (fit : Fits p.b x) (pub : p.io cls) (ok : p.sys cls)
    (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) : boundary q r w m := by
  simp only [sys,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [boundary,within,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,stop_eq]
  refine ⟨⟨⟨?_,?_⟩,returned pub view⟩,?_⟩
  · rintro ⟨⟨seg,i⟩,v⟩ mem hs
    change seg = 6 at hs
    subst seg
    exact bound view mem
  · rintro ⟨⟨seg,i⟩,v⟩ mem
    have hi := bound view mem
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
    refine ⟨⟨or_iff_not_imp_left.mpr ?_,or_iff_not_imp_left.mpr ?_⟩,or_iff_not_imp_left.mpr ?_⟩
    · intro hs
      change ¬seg ≠ 0 at hs
      rw [not_not.mp hs] at hi
      change i < cls.code.size+2
      simpa [segment,image,base] using hi
    · intro hs
      change ¬seg ≠ 4 at hs
      rw [not_not.mp hs] at hi
      change i < (p.args x).size
      simp [segment,base] at hi
      unfold args
      cases hd : p.b.route.direct <;> rw [hd] at hi <;> exact hi
    · intro hs
      change ¬seg ≠ 3 at hs
      rw [not_not.mp hs] at hi
      exact lt_of_lt_of_le (by simpa [segment,pieces,base] using hi) ok.1
  · change issued m (p.b.route.context p.a) p.stop 0 (visits cls.sites (w).fixture) (p.ops x) = true
    rw [seen]
    exact issued_ok fit view ok.2

theorem complete (valid : p.checked cls) (fit : Fits p.b x) (given : Opening p.a p.b s x)
    (fuel : 1024 ≤ limit) : Metered.check q p.b.route.entry r w := by
  simp only [checked,Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨entry,sz⟩,fin⟩,mem⟩,clear⟩,pub⟩,host⟩,rc⟩,ped⟩,cpu⟩ := valid
  obtain ⟨store,write,view⟩ := install (p := p) (cls := cls) (x := x) (f := (w).fixture) mem rfl
  unfold Metered.check frame
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨closed p x,⟨⟨admission_ok entry given,shape_ok sz fuel⟩,settlement_ok given clear⟩,?_⟩
  unfold checkWith
  rw [write]
  simp only [Bool.and_eq_true]
  refine ⟨header fin,⟨⟨⟨⟨program view _ rfl rfl,input pub view⟩,output pub view⟩,
    ports fit rc ped view⟩,?_⟩,boundary_ok fit pub host view⟩
  change checkSteps (statement q p.b.route.entry r w) store (initial p.b.route.entry)
    p.rows.toArray.toList = true
  rw [List.toList_toArray]
  exact cpu_sound cpu x fit _ _ rfl rfl view (by unfold statement; rw [height]; rfl)

#print axioms boundary_ok
#print axioms complete
end MeteredOZ.Pay.Plan
