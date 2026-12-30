import HairyCairoChecker.Starknet.OsLoaderReplay
import HairyCairoSpec.Trust.OsLoaderTimeline

/-! # Time the direct schedule at the physical rows of a replay

The count guard in the PC search is an optimization. Even for an arbitrary
proposal without that guard, successful verification and CPU validity imply
the same bound. The clock here consists of the actual checked row offsets.
-/

namespace HairyCairoChecker.V1.OsLoaderTiming

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust
open OsLoaderCuts OsLoaderPlan OsLoaderReplay OsLoaderTimeline

/-- Offset from the loader's split preparation to a proposed OS entry. -/
def clock (p : Plan) (i : Nat) : Nat := (p.visit i).enter - p.first

variable {m : Memory} {tr : Nat → Registers} {n i last : Nat} {p : Plan} {s : String}

private theorem initial (cpu : Casm.Trace m n tr) (im : code m = true)
    (setup : header m tr n p = true) (checked : calls m tr n p = true) :
    p.first ≤ (p.visit 0).enter ∧ 227 ≤ clock p 0 ∧
    RunIn m loader (clock p 0) ⟨671,(tr p.first).ap,p.frame tr⟩ (OsLoaderRun.entry (p.task tr 0)) := by
  obtain ⟨pos,trace⟩ := schedule cpu im setup checked
  simp only [header,Bool.and_eq_true,decide_eq_true_eq] at setup
  obtain ⟨⟨⟨order,early⟩,init⟩,loop⟩ := setup
  obtain ⟨_,_,le,j,k,fit,_,_,_,_,_,start,_,atLoop,away⟩ := order
  have one := cut cpu (by omega) early
  have two := cut cpu (by omega) init
  have three := cut cpu fit loop
  rw [atLoop] at three
  obtain ⟨cost,eq⟩ := OsLoaderRun.first_exit trace pos three away
  rw [← atLoop,eq] at three
  rw [start] at one
  have joined := (one.append two).append three
  unfold clock
  refine ⟨by omega,by omega,?_⟩
  rw [show p.init-p.first + (p.loop-p.init) + ((p.visit 0).enter-p.loop) =
    (p.visit 0).enter-p.first by omega] at joined
  exact joined

/-- The clock of the checked row positions realizes the entire abstract
timeline. The final registers are those of the supplied terminal row. -/
theorem timeline (cpu : Casm.Trace m n tr) (im : code m = true)
    (setup : header m tr n p = true) (checked : calls m tr n p = true)
    (count : p.visits.size = last+1) :
    Timeline m 1 (p.frame tr) (p.base tr) last (p.task tr)
      (tr p.first).ap (clock p) (n-p.first) (tr n) := by
  have trace := (schedule cpu im setup checked).2
  obtain ⟨first,bound,started⟩ := initial cpu im setup checked
  have move : ∀ j, j < last → (p.visit j).enter + 608 ≤ (p.visit (j+1)).enter ∧
      OsLoaderRun.Through m 1 (OsLoaderSchedule.origin (p.base tr) (p.task tr) j)
        (p.task tr j) ((p.visit (j+1)).enter - (p.visit j).enter)
        (OsLoaderRun.entry (p.task tr (j+1))) := by
    intro j hj
    have hi : j+1 < p.visits.size := by omega
    have w := (observed cpu im setup checked (show j < p.visits.size by omega)).through
    obtain ⟨gap,eq⟩ := w.successor trace hi
    rw [eq, Plan.stop, ite_eq_left hi] at w
    rw [Plan.stop, ite_eq_left hi] at gap
    exact ⟨by omega,w⟩
  have lo : ∀ j, j ≤ last → p.first ≤ (p.visit j).enter := by
    intro j hj
    induction j with
    | zero => exact first
    | succ j ih =>
      have := (move j hj).1
      have := ih (by omega)
      omega
  have w := (observed cpu im setup checked (show last < p.visits.size by omega)).through
  rw [Plan.stop, ite_eq_right (show ¬last+1 < p.visits.size by omega)] at w
  rw [count] at trace
  obtain ⟨finish,check⟩ := w.last trace
  refine ⟨started,bound,?_,?_,check⟩
  · intro j hj
    obtain ⟨cost,body⟩ := move j hj
    have := lo j (by omega)
    unfold clock
    refine ⟨by omega,?_⟩
    rw [show (p.visit (j+1)).enter-p.first-((p.visit j).enter-p.first) =
      (p.visit (j+1)).enter-(p.visit j).enter by omega]
    exact body
  · have := lo last (Nat.le_refl last)
    unfold clock
    refine ⟨by omega,?_⟩
    rw [show n-p.first-((p.visit last).enter-p.first) = n-(p.visit last).enter by omega]
    exact w

/-- The replay identifies a clock on the supplied CPU trace and
bounds the output count by the actual remaining CPU budget. -/
theorem measured (cpu : OsTrace.mismatch m tr 0 n = none) (ok : OsLoaderReplay.check m tr n = .ok s) :
    ∃ (p : Plan) (last : Nat), s = report m tr n p ∧ p.visits.size = last+1 ∧
      p.visits.size ≤ (n-p.first-8)/608 ∧
      Timeline m 1 (p.frame tr) (p.base tr) last (p.task tr)
        (tr p.first).ap (clock p) (n-p.first) (tr n) := by
  obtain ⟨p,reported,h⟩ := checked ok
  simp only [accept,Bool.and_eq_true] at h
  obtain ⟨⟨⟨im,setup⟩,visits⟩,_⟩ := h
  have valid := OsTrace.trace cpu
  have pos := (schedule valid im setup visits).1
  have count : p.visits.size = p.visits.size-1+1 := by omega
  have t := timeline valid im setup visits count
  exact ⟨p,_,reported,count,by have := t.budget.2; omega,t⟩

end HairyCairoChecker.V1.OsLoaderTiming
