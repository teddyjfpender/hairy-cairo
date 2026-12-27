import MeteredPaymentIO
import MeteredPaymentVisits

/-! The same memory and trajectory discharge the CPU, builtin, public-IO
and host checks. Class obligations are input independent. Constructor and
getter and all five transfer paths are checked before selecting a single call. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


def Dispatch (p : Path) (cls : Class) : Bool :=
  decide (cls.entries.filter (fun e => e.kind == p.entry.kind &&
    e.selector == p.entry.selector) = [p.entry]) && p.entry.offset < cls.code.size &&
  cls.sites.all (fun site => site.pc < cls.code.size)

def confirms (cls : Class) (p : Path) :=
  Dispatch p cls && fits p cls && decide (sightings cls p = p.places) && cpu p cls

def paths : List Path := [.init,.success,.wrong,.funds,.overflow,.allowance,.balances]

def supported (cls : Class) := paths.all (confirms cls)

variable {p : Path} {x : Data} {cls : Class} {m : Store} {s : World} {limit : Nat}
local notation "q" => request p cls s x limit
local notation "r" => receipt p s x
local notation "w" => witness p cls s x limit

theorem admission_ok (ok : Ready p x) (dispatch : Dispatch p cls)
    (valid : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)) :
    admitCall q = .enter p.entry (q).gas := by
  simp only [Dispatch,Bool.and_eq_true,decide_eq_true_eq] at dispatch
  obtain ⟨⟨rows,offset⟩,sites⟩ := dispatch
  have selector : p.entry.selector < 2^250 := by cases p <;> decide
  have ports : p.entry.ports = [.rc] := by cases p <;> rfl
  have enough : 10000 ≤ x.budget := Nat.le_trans (by cases p <;> decide : 10000 ≤ p.prepay) ok.paid
  refine admission.mpr ⟨rows,?_,enough,rfl⟩
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq,ports]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨ok.caller,ok.owner⟩,selector⟩,offset⟩,by simp⟩,rfl⟩,ok.budget⟩,sites⟩,valid⟩

private theorem payload (ready : Ready p x) (view : m.read = read (tape p cls) x) :
    words m p.start 0 (p.returned x).length = some (p.returned x) := by
  by_cases h : p = .balances
  · subst p
    have a : scalar m ⟨36,0⟩ = some x.payer :=
      numeric (by rw [view]; rfl) (ready.payer.trans (by decide))
    have b : scalar m ⟨36,1⟩ = some x.recipient :=
      numeric (by rw [view]; rfl) (ready.recipient.trans (by decide))
    have c : scalar m ⟨36,2⟩ = some x.grant :=
      numeric (by rw [view]; rfl) (ready.grant.trans (by decide))
    change words m 36 0 3 = some [x.payer,x.recipient,x.grant]
    simp [words,a,b,c]
  · rw [Path.returned,if_neg h]
    cases p <;> first | contradiction | skip
    all_goals simp only [Path.error,List.length_nil,List.length_cons,words,scalar,Nat.zero_add,view]
    all_goals rfl

theorem boundary_ok (ok : Ready p x) (view : m.read = read (tape p cls) x)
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
      simpa [base,Path.segment,image] using hi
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
theorem complete (target : supported cls) (ok : Ready p x) (loaded : Loaded p s x)
    (valid : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus))
    (steps : p.steps ≤ limit) :
    Metered.check q p.entry r w := by
  have conf : confirms cls p := List.all_eq_true.mp target p (by cases p <;> simp [paths])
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
end MeteredPayment.Progress
