import HairyCairoSpec.Trust.OsLoaderRun
import HairyCairoSpec.Casm.Access

/-! # Direct tasks occupy ordered intervals in a single VM run

The schedule supplies local execution cuts in one memory. We derive a
clock for the task entries, carry every body through its actual return
and join all the cuts. Any CPU trace in that memory with the same entry
registers and enough steps must visit the derived rows. Locating that
entry in the registered proof remains a separate obligation.
-/

namespace HairyCairoSpec.Trust.OsLoaderTimeline

open HairyCairoSpec.Casm OsLoaderSchedule OsLoaderRun

/-- Timing of the loader from word 670 through its final exit for a
positive task count. Index `lastIndex` is the last task, not a sentinel. -/
structure Timeline (m : Memory) (b g x lastIndex : Nat) (tasks : Nat → Task)
    (a : Nat) (clock : Nat → Nat) (steps : Nat) (u : Registers) : Prop where
  /-- Initialization and the first OS call. -/
  first : RunIn m (InRange b 1182) (clock 0) ⟨b+670,a,g⟩ (entry (tasks 0))
  /-- Setup and the call alone require at least 227 steps. -/
  setup : 227 ≤ clock 0
  /-- Each following task starts at the first loader exit after the preceding return. -/
  next : ∀ i, i < lastIndex → clock i + 608 ≤ clock (i+1) ∧
    Through m b (origin x tasks i) (tasks i) (clock (i+1) - clock i) (entry (tasks (i+1)))
  /-- The last validation runs before the loader exits. -/
  finish : clock lastIndex + 389 ≤ steps ∧
    Through m b (origin x tasks lastIndex) (tasks lastIndex) (steps - clock lastIndex) u
  /-- The same exit follows the final bit check. -/
  check : ∃ l, RunIn m (InRange b 1182) l ⟨b+752,(tasks lastIndex).z+345,g⟩ u

variable {m : Memory} {b g x a i j k n steps : Nat} {received : Felt} {tasks : Nat → Task}
  {clock : Nat → Nat} {u : Registers}

private theorem entries (h : OsLoaderSchedule.Trace m b g x (n+1) received tasks) (hi : i ≤ n) :
    ∃ a, ∃ t : Nat → Nat, RunIn m (InRange b 1182) (t 0) ⟨b+670,a,g⟩ (entry (tasks 0)) ∧
      227 ≤ t 0 ∧ ∀ j, j < i → t j + 608 ≤ t (j+1) ∧
        Through m b (origin x tasks j) (tasks j) (t (j+1) - t j) (entry (tasks (j+1))) := by
  induction i with
  | zero =>
    obtain ⟨a,d,bound,run⟩ := start h (by omega)
    exact ⟨a,fun _ => d,run,bound,fun j hj => by omega⟩
  | succ i ih =>
    obtain ⟨a,t,run,bound,next⟩ := ih (by omega)
    obtain ⟨d,cost,body⟩ := successor h (show i+1 < n+1 by omega)
    let t' := fun j => if j ≤ i then t j else t i+d
    have old : ∀ j, j ≤ i → t' j = t j := fun _ hj => ite_eq_left hj
    refine ⟨a,t',by rw [old 0 (by omega)]; exact run,by rw [old 0 (by omega)]; exact bound,?_⟩
    intro j hj
    rw [old j (by omega)]
    by_cases eq : j = i
    · subst j
      rw [show t' (i+1) = t i + d from ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact ⟨by omega,body⟩
    · rw [old (j+1) (by omega)]
      exact next j (by omega)

/-- Extract one schedule of exact times. The input has no clock and
contains no hypothesis equating a loader exit with the next task entry. -/
theorem connected (h : OsLoaderSchedule.Trace m b g x (n+1) received tasks) :
    ∃ a clock steps u, Timeline m b g x n tasks a clock steps u := by
  obtain ⟨a,t,run,bound,next⟩ := entries h (Nat.le_refl n)
  obtain ⟨d,u,cost,done,check⟩ := last h
  refine ⟨a,t,t n+d,u,run,bound,next,⟨by omega,?_⟩,check⟩
  rwa [Nat.add_sub_cancel_left]

namespace Timeline

variable (h : Timeline m b g x n tasks a clock steps u)
include h

/-- Consecutive intervals are disjoint, with at least 608 steps between
each pair of adjacent entries, including repeated OS images. -/
theorem spacing (lo : i ≤ j) (hi : j ≤ n) : clock i + 608*(j-i) ≤ clock j := by
  induction lo with
  | refl => simp
  | @step j le ih =>
    have := ih (by omega)
    have bound := (h.next j hi).1
    rw [Nat.succ_sub le, Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right this _) bound

/-- The exact run from the loader start to each task's main. -/
theorem to_entry (hi : i ≤ n) :
    Run m (clock i) ⟨b+670,a,g⟩ (entry (tasks i)) := by
  induction i with
  | zero => exact h.first.toRun
  | succ i ih =>
    obtain ⟨cost,through⟩ := h.next i hi
    have path := (ih (by omega)).trans through.run
    rwa [Nat.add_sub_of_le (show clock i ≤ clock (i+1) by omega)] at path

/-- A single connected run from word 670 through the final task and the
last loader exit, with its exact duration and terminal registers. -/
theorem run : Run m steps ⟨b+670,a,g⟩ u ∧ ¬InRange b 1182 u.pc := by
  obtain ⟨bound,through⟩ := h.finish
  have path := (h.to_entry (Nat.le_refl n)).trans through.run
  rw [Nat.add_sub_of_le (show clock n ≤ steps by omega)] at path
  obtain ⟨_,_,_,_,_,_,_,out⟩ := through
  exact ⟨path,out⟩

/-- The CPU budget of the run bounds the number of direct OS tasks.
The final task does not dispatch another task. -/
theorem budget : 616 + 608*n ≤ steps ∧ n+1 ≤ (steps-8)/608 := by
  have := h.setup
  have := h.spacing (Nat.zero_le n) (Nat.le_refl n)
  have := h.finish.1
  omega

/-- The entry-to-exit suffix belongs to the same loader run. -/
theorem suffix (hi : i ≤ n) :
    clock i + 608*(n-i) + 389 ≤ steps ∧ Run m (steps - clock i) (entry (tasks i)) u := by
  have := h.spacing hi (Nat.le_refl n)
  have := h.finish.1
  exact ⟨by omega,(h.to_entry hi).prefix h.run.1 (by omega)⟩

/-- The exact subrun between any two ordered entries, with no
assumption that their code addresses differ. -/
theorem interval (lo : i ≤ j) (hi : j ≤ n) :
    Run m (clock j - clock i) (entry (tasks i)) (entry (tasks j)) := by
  have := h.spacing lo hi
  exact (h.to_entry (Nat.le_trans lo hi)).prefix (h.to_entry hi) (by omega)

end Timeline

variable {q N d : Nat} {tr : Nat → Registers} {s v : Registers} {region : Nat → Prop}

private theorem placed (cpu : HairyCairoSpec.Casm.Trace m N tr)
    (atStart : tr q = s) (path : Run m d s v) (fits : q+d ≤ N) : tr (q+d) = v := by
  have short : HairyCairoSpec.Casm.Trace m (q+d) tr := fun i lt => cpu i (by omega)
  have path' := short.run (j := q) (by omega)
  rw [Nat.add_sub_cancel_left,atStart] at path'
  exact path'.det path

private theorem inside (cpu : HairyCairoSpec.Casm.Trace m N tr)
    (atStart : tr q = s) (path : RunIn m region d s v) (fits : q+d ≤ N) :
    ∀ j, q ≤ j → j < q+d → region (tr j).pc := by
  induction path generalizing q with
  | done => intro j lo hi; omega
  | step here next _ ih =>
    intro j lo hi
    by_cases eq : j = q
    · rw [eq,atStart]
      exact here
    · have one := cpu q (by omega)
      rw [atStart] at one
      exact ih (q := q+1) (one.det next) (by omega) j (by omega) (by omega)

private theorem positive (path : Run m d s v) (different : s ≠ v) : 0 < d := by
  cases path with
  | refl => exact absurd rfl different
  | step => omega

namespace Timeline

variable (h : Timeline m b g x n tasks a clock steps u)
include h

/-- A supplied trace starting at the derived loader frame must visit
every task's main at its derived time and reach the same final exit.
The CPU trace can include arbitrary earlier and later execution. -/
theorem aligned (cpu : HairyCairoSpec.Casm.Trace m N tr)
    (atStart : tr q = ⟨b+670,a,g⟩) (fits : q+steps ≤ N) :
    tr (q+steps) = u ∧ ∀ i, i ≤ n → tr (q+clock i) = entry (tasks i) := by
  refine ⟨placed cpu atStart h.run.1 fits,fun i hi => ?_⟩
  have := (h.suffix hi).1
  exact placed cpu atStart (h.to_entry hi) (by omega)

/-- End of the caller continuation, measured from word 670. -/
def boundary (clock : Nat → Nat) (steps n i : Nat) : Nat :=
  if i < n then clock (i+1) else steps

/-- Locate the OS closing PC, its return to the saved caller and the
first subsequent exit from the loader. All offsets use the same trace.
The OS body itself may execute additional code outside the OS image. -/
theorem visits (cpu : HairyCairoSpec.Casm.Trace m N tr)
    (atStart : tr q = ⟨b+670,a,g⟩) (fits : q+steps ≤ N) (hi : i ≤ n) :
    let stop := q + boundary clock steps n i
    ∃ close back, q+clock i < close ∧ close < back ∧ back < stop ∧ stop ≤ q+steps ∧
      tr close = ⟨(tasks i).os+16148,(tasks i).z,(tasks i).a+154⟩ ∧
      tr back = ⟨b+631,(tasks i).z+21,origin x tasks i+28⟩ ∧
      (∀ j, close ≤ j → j < back → InRange (tasks i).os 16376 (tr j).pc) ∧
      (∀ j, back ≤ j → j < stop → InRange b 1182 (tr j).pc) ∧
      ¬InRange b 1182 (tr stop).pc := by
  have next : ∃ d v, boundary clock steps n i = clock i + d ∧
      boundary clock steps n i ≤ steps ∧ Through m b (origin x tasks i) (tasks i) d v := by
    by_cases lt : i < n
    · obtain ⟨bound,body⟩ := h.next i lt
      have := (h.suffix (i := i+1) lt).1
      rw [boundary,ite_eq_left lt]
      exact ⟨_,_,by omega,by omega,body⟩
    · have eq : i = n := by omega
      subst i
      have := h.finish.1
      rw [boundary,ite_eq_right lt]
      exact ⟨_,_,by omega,by omega,h.finish.2⟩
  obtain ⟨d,v,stop,bound,j,l,r,rfl,body,close,back,away⟩ := next
  have e := (h.aligned cpu atStart fits).2 i hi
  have c := placed cpu e body (by omega)
  have f := placed cpu c close.toRun (by omega)
  have t := placed cpu f back.toRun (by omega)
  have pj : 0 < j := positive body (by
    intro eq
    have := congrArg Registers.pc eq
    simp [entry] at this)
  have pl : 0 < l := positive close.toRun (by
    intro eq
    have := congrArg Registers.ap eq
    simp at this)
  have pr : 0 < r := positive back.toRun (by
    intro eq
    rw [← eq] at away
    exact away ⟨by simp,by simp⟩)
  dsimp only
  rw [stop,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  refine ⟨q+clock i+j,q+clock i+j+l,by omega,by omega,by omega,by omega,c,f,
    inside cpu c close (by omega),inside cpu f back (by omega),?_⟩
  rw [t]
  exact away

end Timeline

end HairyCairoSpec.Trust.OsLoaderTimeline
