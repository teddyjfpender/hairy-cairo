import HairyCairoSpec.Trust.OsLoaderSchedule
import HairyCairoSpec.Casm.Deterministic

/-! # Joining the loader cuts in execution order

Two runs starting with the same registers and memory must agree up to
the first exit from the same code region. Here this identifies the
initializer's exit and every continuing loader exit with the corresponding
OS entry. Each intervening run contains a full OS body and return.
The resulting VM run still needs to be located in the accepted proof. -/

namespace HairyCairoSpec.Trust.OsLoaderRun

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsLoaderSelect OsLoaderSchedule

variable {m : Memory} {b g x n i p k : Nat} {tasks : Nat → Task} {received : Felt} {t : Task}
    {u : Registers}

/-- A first exit from a fixed region is unique in both duration and registers. -/
theorem unique {inside : Nat → Prop} {s v : Registers} {l : Nat}
    (left : RunIn m inside k s u) (away : ¬inside u.pc)
    (right : RunIn m inside l s v) (out : ¬inside v.pc) : k = l ∧ u = v := by
  induction left generalizing l with
  | done =>
    obtain ⟨rfl,rfl⟩ := right.stop away
    exact ⟨rfl,rfl⟩
  | step here step _ ih =>
    cases right with
    | done => exact absurd here out
    | step _ other tail =>
      have eq := step.det other
      subst eq
      obtain ⟨rfl,rfl⟩ := ih away tail
      exact ⟨rfl,rfl⟩

/-- Registers at an actual OS entry. -/
def entry (t : Task) : Registers := ⟨t.os+16090,t.a+154,t.a+154⟩

/-- From this task's main through the closing cut and the loader, up to
the next exit from the loader region. -/
def Through (m : Memory) (b p : Nat) (t : Task) (k : Nat) (u : Registers) : Prop :=
  ∃ j l r, k = j+l+r ∧
    Run m j (entry t) ⟨t.os+16148,t.z,t.a+154⟩ ∧
    RunIn m (InRange t.os 16376) l ⟨t.os+16148,t.z,t.a+154⟩ ⟨b+631,t.z+21,p+28⟩ ∧
    RunIn m (InRange b 1182) r ⟨b+631,t.z+21,p+28⟩ u ∧ ¬InRange b 1182 u.pc

/-- Forget the intermediate cuts without changing the duration. -/
theorem Through.run (w : Through m b p t k u) : Run m k (entry t) u := by
  obtain ⟨_,_,_,rfl,body,close,back,_⟩ := w
  exact (body.trans close.toRun).trans back.toRun

private theorem arrival (h : Trace m b g x n received tasks) (hi : i < n) :
    ∃ j, 200 ≤ j ∧ RunIn m (InRange b 1182) j
      ⟨b+587,origin x tasks i+28,origin x tasks i+28⟩ (entry (tasks i)) ∧
      ¬InRange b 1182 (entry (tasks i)).pc := by
  have e := h.executions i hi
  obtain ⟨_,j,k,load,copy⟩ := e.load
  have apart := e.apart
  exact ⟨j+k+200,by omega,(load.append copy).append (link h hi).2.2.call,
    by unfold entry InRange; simp only; omega⟩

/-- Any loader exit after setup reaches the first main. Apply this to
the row index found by a replay checker, without choosing another run. -/
theorem first_exit (h : Trace m b g x n received tasks) (pos : 0 < n)
    (setup : RunIn m (InRange b 1182) k ⟨b+723,x,g⟩ u)
    (out : ¬InRange b 1182 u.pc) : 227 ≤ k ∧ u = entry (tasks 0) := by
  have prime := two_pow_251_lt_PRIME
  obtain ⟨small,low,frame⟩ := h.room
  obtain ⟨ptr,c,read,num,hc⟩ := h.count
  have nz : c ≠ 0 := by intro eq; subst c; change 0 = n at hc; omega
  have bound : x+57 < 2^64 := (h.executions 0 pos).room.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cost,load⟩ :=
    first_frames h.image.setup h.image.caller.helper h.image.loop (by omega) ⟨low,by omega⟩
      (by omega) read num nz setup out
  obtain ⟨_,minimum,actual,away⟩ := arrival h pos
  obtain ⟨rfl,rfl⟩ := unique load out actual away
  exact ⟨by omega,rfl⟩

/-- The first loader exit is at task zero's main entry, including both
saved registers. The lower bound counts 27 setup steps and 200 call steps. -/
theorem start (h : Trace m b g x n received tasks) (pos : 0 < n) :
    ∃ a k, 227 ≤ k ∧ RunIn m (InRange b 1182) k ⟨b+670,a,g⟩ (entry (tasks 0)) := by
  obtain ⟨a,_,j,k,l,u,early,init,setup,out⟩ := h.setup
  obtain ⟨cost,rfl⟩ := first_exit h pos setup out
  exact ⟨a,j+k+l,by omega,(early.append init).append setup⟩

private theorem through (h : Trace m b g x n received tasks) (hi : i < n) :
    ∃ k u, Through m b (origin x tasks i) (tasks i) k u := by
  have d := (dispatch h hi).2.2.2
  have task := (link h hi).2.2
  obtain ⟨j,body⟩ := task.body
  obtain ⟨l,close⟩ := task.resume
  obtain ⟨_,_,_,k,_,v,u,_,_,_,endRun,out,back,away⟩ := d.trace
  have apart := d.apart
  have ext : ¬InRange (tasks i).os 16376 (b+631) := by unfold InRange; omega
  obtain ⟨_,rfl⟩ := unique endRun out close ext
  exact ⟨j+l+k,u,j,l,k,rfl,body,close,back,away⟩

private theorem validation_tail (h : Trace m b g x n received tasks) (hi : i < n)
    (w : Through m b (origin x tasks i) (tasks i) k u) :
    ∃ l, 389+l ≤ k ∧ RunIn m (InRange b 1182) l ⟨b+656,(tasks i).z+329,origin x tasks i+28⟩ u ∧
      ¬InRange b 1182 u.pc := by
  have d := (dispatch h hi).2.2.2
  obtain ⟨_,_,_,rfl,_,_,back,away⟩ := w
  have prime := two_pow_251_lt_PRIME
  have small := h.room.1
  have frame := d.frame.2.1
  have initBound := d.frame.2.2
  have room := d.stack.2.2
  obtain ⟨_,_,_,init,done⟩ := d.init
  have tables := OsLoaderTables.tables d.loader.init (by omega) init done
  obtain ⟨_,chosen⟩ := d.chosen
  obtain ⟨_,_,_,r,cost,tail⟩ :=
    verified (a := (tasks i).z+10) d.loader.select d.loader.helper d.loader.result d.loader.validator
      (by omega) (by omega) ⟨by omega,by omega⟩ d.names d.self chosen d.num d.start d.widths
      tables back away
  exact ⟨r,by omega,tail,away⟩

/-- Any observed continuation after a nonfinal task reaches the next
main, after validation, dispatch and a fresh 200-step call. -/
theorem Through.successor (h : Trace m b g x n received tasks) (hi : i+1 < n)
    (w : Through m b (origin x tasks i) (tasks i) k u) :
    608 ≤ k ∧ u = entry (tasks (i+1)) := by
  have lt : i < n := by omega
  obtain ⟨count,save,pc,d⟩ := dispatch h lt
  have nz : Felt.ofNat' (n-i) + Felt.ofInt (-1) ≠ 0 := by
    obtain ⟨_,c,_,_,hc⟩ := h.count
    have := c.isLt
    rw [show n-i = n-(i+1)+1 by omega,Felt.ofNat'_add,Felt.add_assoc',
      show Felt.ofNat' 1 + Felt.ofInt (-1) = 0 by decide +kernel,Fin.add_zero]
    intro eq
    have val := congrArg Fin.val eq
    rw [Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)] at val
    change n-(i+1) = 0 at val
    omega
  have prime := two_pow_251_lt_PRIME
  have small := h.room.1
  have frame := d.frame.2.1
  have stack := d.stack.2.2
  obtain ⟨_,spent,tail,out⟩ := validation_tail h lt w
  obtain ⟨_,_,_,_,_,_,_,cost,load⟩ :=
    next_task (a := (tasks i).z+328) (f := origin x tasks i+28)
      (parent := origin x tasks i+19) h.image.finish h.image.loop (by omega) (by omega)
      ⟨by omega,by omega⟩ (by omega) d.self (link h lt).2.2.continuation.1 save pc count nz tail out
  obtain ⟨_,minimum,actual,away⟩ := arrival h hi
  obtain ⟨rfl,rfl⟩ := unique load out actual away
  exact ⟨by omega,rfl⟩

/-- Consecutive entries are connected by the OS body, return and caller.
The 608 steps include 389 for validation, 19 for dispatch and 200 for
the next call, independently of the program load and the OS body cost. -/
theorem successor (h : Trace m b g x n received tasks) (hi : i+1 < n) :
    ∃ k, 608 ≤ k ∧ Through m b (origin x tasks i) (tasks i) k (entry (tasks (i+1))) := by
  obtain ⟨k,u,body⟩ := through h (show i < n by omega)
  obtain ⟨cost,rfl⟩ := body.successor h hi
  exact ⟨k,cost,body⟩

/-- An observed continuation after the last task includes validation
and reaches the same endpoint as the final bit check. -/
theorem Through.last (h : Trace m b g x (i+1) received tasks)
    (w : Through m b (origin x tasks i) (tasks i) k u) :
    389 ≤ k ∧ ∃ l, RunIn m (InRange b 1182) l ⟨b+752,(tasks i).z+345,g⟩ u := by
  obtain ⟨_,spent,tail,out⟩ := validation_tail h (Nat.lt_succ_self i) w
  exact ⟨by omega,(last_check h tail out).2.2.2⟩

/-- The final loader exit has the same terminal registers as the run from
the bit check following the last task. -/
theorem last (h : Trace m b g x (i+1) received tasks) :
    ∃ k u, 389 ≤ k ∧ Through m b (origin x tasks i) (tasks i) k u ∧
      ∃ l, RunIn m (InRange b 1182) l ⟨b+752,(tasks i).z+345,g⟩ u := by
  obtain ⟨k,u,body⟩ := through h (Nat.lt_succ_self i)
  exact ⟨k,u,(body.last h).1,body,(body.last h).2⟩

end HairyCairoSpec.Trust.OsLoaderRun
