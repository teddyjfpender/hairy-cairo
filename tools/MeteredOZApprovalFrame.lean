import MeteredOZApprovalIO
import MeteredOZApprovalJournal

/-! A constructive closed metered execution. Static checking depends on
the original class and actors alone, prior to any state or amount. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace MeteredPayment.Progress
open MeteredOZ.Spend (approveEntry)

namespace MeteredOZ.Approval.Plan
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def dispatch (cls : Class) : Bool :=
  decide (cls.entries.filter (fun e => e.kind == approveEntry.kind &&
    e.selector == approveEntry.selector) = [approveEntry]) && approveEntry.offset < cls.code.size &&
  cls.sites.all (fun site => site.pc < cls.code.size)

def confirms (p : Plan) (cls : Class) :=
  dispatch cls && p.fits cls && p.bounded && decide (p.sightings cls = places) && p.cpu cls

variable {p : Plan} {x : Data} {cls : Class} {m : Store} {s : World} {limit : Nat}
local notation "q" => p.request cls s x limit
local notation "r" => p.receipt s x
local notation "w" => p.witness cls s x limit

theorem admission_ok (ok : p.Funded x) (dispatchOk : dispatch cls)
    (valid : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)) :
    admitCall q = .enter approveEntry (q).gas := by
  simp only [dispatch,Bool.and_eq_true,decide_eq_true_eq] at dispatchOk
  obtain ⟨⟨rows,offset⟩,sites⟩ := dispatchOk
  have enough : 10000 ≤ x.budget-p.shift :=
    Nat.le_trans (show 10000 ≤ p.floor by unfold floor; split <;> decide) (available ok)
  have small : x.budget-p.shift < 2^64 := (Nat.sub_le _ _).trans_lt ok.ready.budget
  refine admission.mpr ⟨rows,?_,enough,rfl⟩
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq]
  have sel : approveEntry.selector < 2^250 := by decide
  have distinct : approveEntry.ports.Nodup := by decide
  exact ⟨⟨⟨⟨⟨⟨⟨⟨p.payer.isLt,ok.ready.owner⟩,sel⟩,offset⟩,distinct⟩,rfl⟩,small⟩,sites⟩,valid⟩

private theorem returned (view : m.read = read (p.tape cls) x) :
    words m 35 0 1 = some [p.answer] := by
  have cell : scalar m ⟨35,0⟩ = some p.answer :=
    numeric (by rw [view]; rfl) (by unfold answer; split <;> decide)
  simp [words,cell]

theorem boundary_ok (ok : p.Funded x) (view : m.read = read (p.tape cls) x)
    (found : p.sightings cls = places) : boundary q r w m := by
  simp only [boundary,within,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,stop_eq]
  refine ⟨⟨⟨?_,?_⟩,returned view⟩,?_⟩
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
      exact hi
    · intro hs
      change ¬seg ≠ 3 at hs
      rw [not_not.mp hs] at hi
      rcases p with ⟨u,_|_⟩ <;> exact hi
  · change issued m (p.ctx x) p.stop 0 (visits cls.sites (w).fixture) (p.ops x) = true
    rw [seen s limit found]
    exact visits_ok ok view

theorem complete (conf : p.confirms cls) (ok : p.Funded x)
    (valid : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus))
    (steps : p.steps ≤ limit) : Metered.check q approveEntry r w := by
  simp only [confirms,Bool.and_eq_true,decide_eq_true_eq] at conf
  obtain ⟨⟨⟨⟨dispatchOk,mem⟩,splitOK⟩,found⟩,verified⟩ := conf
  obtain ⟨store,write,view⟩ := install (p := p) (cls := cls) (x := x) (f := (w).fixture) mem rfl
  unfold Metered.check frame
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,⟨⟨admission_ok ok dispatchOk valid,shape_ok cls s x steps⟩,closed p s x⟩,?_⟩
  · rcases p with ⟨u,_|_⟩ <;> rfl
  · unfold checkWith
    rw [write]
    simp only [Bool.and_eq_true]
    refine ⟨header s limit,⟨⟨⟨⟨program view _ rfl rfl,input s limit view⟩,
      output s limit view⟩,ports s limit ok splitOK view⟩,?_⟩,boundary_ok ok view found⟩
    change checkSteps (statement q approveEntry r w) store (initial approveEntry) p.rows.toArray.toList = true
    rw [List.toList_toArray]
    exact cpu_sound verified x ok.ready _ _ rfl rfl view (by unfold statement; rw [height]; rfl)

#print axioms admission_ok
#print axioms boundary_ok
#print axioms complete
end MeteredOZ.Approval.Plan
