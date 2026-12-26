import MeteredOZIO
import MeteredOZVisits

/-! Single-store VM acceptance from dispatch, the candidate CPU paths,
exact range checks, public input and output, and the checked host journal. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def Dispatch (p : View) (cls : Class) : Bool :=
  decide (cls.entries.filter (fun e => e.kind == p.entry.kind &&
    e.selector == p.entry.selector) = [p.entry]) && p.entry.offset < cls.code.size &&
  cls.sites.all (fun site => site.pc < cls.code.size)

def confirms (cls : Class) (p : View) :=
  Dispatch p cls && fits p cls && decide (sightings cls p = p.places) && cpu p cls

variable {p : View} {x : Data} {cls : Class} {m : Store} {s : World} {limit : Nat}
local notation "q" => request p cls s x limit
local notation "r" => receipt p s x
local notation "w" => witness p cls s x limit

theorem admission_ok (ok : Ready .balances x) (dispatch : Dispatch p cls)
    (valid : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)) :
    admitCall q = .enter p.entry (q).gas := by
  simp only [Dispatch,Bool.and_eq_true,decide_eq_true_eq] at dispatch
  obtain ⟨⟨rows,offset⟩,sites⟩ := dispatch
  have selector : p.entry.selector < 2^250 := by cases p <;> decide
  have ports : p.entry.ports = [.rc] := by cases p <;> rfl
  have kind : p.entry.kind = .external := by cases p <;> rfl
  rw [kind] at rows
  have enough : 10000 ≤ x.budget-p.shift := by
    have paid : 53920 ≤ x.budget := ok.paid
    have bound : p.shift ≤ 34640 := by cases p <;> decide
    omega
  have small : x.budget-p.shift < 2^64 := (Nat.sub_le _ _).trans_lt ok.budget
  refine admission.mpr ⟨rows,?_,enough,rfl⟩
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq,ports]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨ok.caller,ok.owner⟩,selector⟩,offset⟩,by simp⟩,rfl⟩,small⟩,sites⟩,valid⟩

private theorem payload (ready : Ready .balances x) (view : m.read = MeteredPayment.Progress.read (tape p cls) x) :
    words m 35 0 (p.returned x).length = some (p.returned x) := by
  by_cases h : p = .owner
  · subst p
    have a : scalar m ⟨35,0⟩ = some x.spender :=
      numeric (by rw [view]; rfl) (ready.spender.trans (by decide))
    change words m 35 0 1 = some [x.spender]
    simp [words,a]
  · have a : scalar m ⟨35,0⟩ = some x.payer :=
      numeric (by rw [view]; cases p <;> first | contradiction | rfl)
        (ready.payer.trans (by decide))
    have b : scalar m ⟨35,1⟩ = some x.recipient :=
      numeric (by rw [view]; cases p <;> first | contradiction | rfl)
        (ready.recipient.trans (by decide))
    simp [View.returned,h,words,a,b]

theorem boundary_ok (ok : Ready .balances x) (view : m.read = MeteredPayment.Progress.read (tape p cls) x)
    (found : sightings cls p = p.places) :
    boundary q r w m := by
  simp only [boundary,within,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,stop]
  refine ⟨⟨⟨?_,?_⟩,payload ok view⟩,?_⟩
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
      simpa [View.segment,image] using hi
    · intro hs
      change ¬seg ≠ 4 at hs
      rw [not_not.mp hs] at hi
      cases p <;> exact hi
    · intro hs
      change ¬seg ≠ 3 at hs
      rw [not_not.mp hs] at hi
      cases p <;> exact hi
  · change Metered.issued m (p.ctx x) p.stop 0 (visits cls.sites (w).fixture) (p.ops x) = true
    rw [seen s limit found]
    exact visits_ok ok view

/-- Constructive progress for this funded entry. The witness is supplied here
by a total function of the class and public inputs. No accepted trace,
storage monitor, honest hint execution or successor invariant is assumed. -/
theorem complete (conf : confirms cls p) (ok : Ready .balances x) (loaded : Loaded p s x)
    (valid : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus))
    (steps : p.steps ≤ limit) :
    Metered.check q p.entry r w := by
  simp only [confirms,Bool.and_eq_true,decide_eq_true_eq] at conf
  obtain ⟨⟨⟨dispatch,mem⟩,found⟩,verified⟩ := conf
  obtain ⟨store,write,view⟩ := install (p := p) (cls := cls) (x := x) (f := (w).fixture) mem rfl
  unfold Metered.check frame
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,⟨⟨admission_ok ok dispatch valid,shape_ok cls s x steps⟩,closed loaded⟩,?_⟩
  · cases p <;> rfl
  · unfold checkWith
    rw [write]
    simp only [Bool.and_eq_true]
    refine ⟨header s limit,⟨⟨⟨⟨program view _ rfl rfl,input s limit view⟩,
      output s limit view⟩,ports s limit ok view⟩,?_⟩,boundary_ok ok view found⟩
    change checkSteps (statement q p.entry r w) store (initial p.entry) p.rows.toArray.toList = true
    rw [List.toList_toArray]
    exact cpu_sound verified x ok _ _ rfl rfl view (by unfold statement; rw [top]; rfl)

#print axioms admission_ok
#print axioms boundary_ok
#print axioms complete
end MeteredOZ
