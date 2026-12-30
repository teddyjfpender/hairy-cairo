import HairyCairoSpec.Trust.OsLoaderLink

/-! # A positive number of ordinary OS tasks in one simple loader

The input count is the value at the simple loader's output pointer. Each
program load supplies cuts in the frame selected by the preceding loop.
The program identity, the body runs, the range cost of each load and the
public interval surrounding the invocation remain external evidence.

The proof reconstructs the saved frames, both table arguments, all range
pointers, the empty branch, the return stack and the relocation check.
The same memory is used for the entire sequence. -/

namespace HairyCairoSpec.Trust.OsLoaderSchedule

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsLoaderSelect OsLoaderLink

/-- Code needed in addition to the direct call itself. -/
structure Image (m : Memory) (b : Nat) : Prop where
  /-- Selection, OS call, validation and table initialization. -/
  caller : OsLoaderLink.Image m b
  /-- Copy of the provisional split. -/
  split : Loaded m (b+670) splitWords
  /-- Arguments of the first loop invocation. -/
  setup : Loaded m (b+723) setupWords
  /-- Copy of the incoming task range pointer. -/
  carry : Loaded m (b+612) carryWords
  /-- Task finalization. -/
  finish : Loaded m (b+656) finishWords
  /-- Task dispatch, recursive call and both returns. -/
  loop : Loaded m (b+785) loopWords
  /-- Use of the final task vector. -/
  closing : Loaded m (b+746) closingWords
  /-- Equality of the provisional and final split. -/
  move : Loaded m (b+663) relocateWords
  /-- Entry to the 64-bit check. -/
  site : Loaded m (b+752) OsLoader.beginWords
  /-- Recursive bit check. -/
  test : Loaded m (b+769) OsLoader.testWords

/-- Task-specific locations and charge for the program load. -/
structure Task where
  /-- Base of this ordinary OS image. -/
  os : Nat
  /-- AP at loader word 621. -/
  a : Nat
  /-- AP at OS word 16148. -/
  z : Nat
  /-- Loader range cells before the eleven validation rows. -/
  gap : Nat

/-- Frame offsets use a common origin. The loop FP is at +19 and the
task FP is at +28. The next task FP is the current OS closing AP plus 346. -/
def origin (x : Nat) (tasks : Nat → Task) : Nat → Nat
  | 0 => x
  | i+1 => (tasks i).z + 318

/-- The initial relocated split or the preceding task's returned range slot. -/
def address (g x : Nat) (tasks : Nat → Task) : Nat → Nat
  | 0 => g
  | i+1 => origin x tasks i + 49

/-- A range boundary in the common memory. The proof shows that all the
used cells are present, including the endpoint after the final task. -/
def point (m : Memory) (g x : Nat) (tasks : Nat → Task) (i : Nat) : Felt :=
  (m (address g x tasks i)).getD 0

/-- The loader's own cursor immediately before a load. -/
def cursor (received : Felt) (tasks : Nat → Task) : Nat → Felt
  | 0 => received
  | i+1 => cursor received tasks i + Felt.ofNat' (tasks i).gap + Felt.ofNat' 11

/-- The loader's pointer on entry to the validator. -/
def validation (received : Felt) (tasks : Nat → Task) (i : Nat) : Felt :=
  cursor received tasks i + Felt.ofNat' (tasks i).gap

/-- Input still required for each direct invocation. The load must run
from the frame created by dispatch, through the range copy to word 621.
The body and closing runs share registers with the call and its return. -/
structure Execution (m : Memory) (b p : Nat) (t : Task) : Prop where
  /-- Closing instructions of the ordinary OS. -/
  image : OsExit.Image m t.os
  /-- The loader and OS occupy distinct regions. -/
  apart : b+1182 ≤ t.os ∨ t.os+16376 ≤ b
  /-- The OS code and task frame fit. -/
  room : t.os+16376 < 2^64 ∧ p+57 < 2^64
  /-- Bounds on the body and validation stack. -/
  stack : t.a+154 < 2^64 ∧ 3 ≤ t.z ∧ t.z+328 < 2^64
  /-- Actual range consumption during the program load. -/
  charge : ∀ c, m (p+21) = some c → m (p+28) = some (c + Felt.ofNat' t.gap)
  /-- Local frame pointer at the call site. -/
  self : m (p+30) = some (Felt.ofNat' (p+28))
  /-- Address of the list of declared builtins. -/
  chosen : ∃ d, m (p+32) = some d
  /-- The task uses all eleven rows. -/
  num : m (p+33) = some (Felt.ofNat' 11)
  /-- The absolute target names the ordinary OS main. -/
  target : m (p+34) = some (Felt.ofNat' (t.os+16090))
  /-- Program load in this task frame. -/
  load : ∃ ap j k,
    RunIn m (InRange b 1182) j ⟨b+587,p+28,p+28⟩ ⟨b+612,ap,p+28⟩ ∧
    RunIn m (InRange b 1182) k ⟨b+612,ap,p+28⟩ ⟨b+621,t.a,p+28⟩
  /-- Caller, body, closing code and caller continuation. -/
  trace : ∃ j k l n s v u,
    RunIn m (InRange b 1182) j ⟨b+621,t.a,p+28⟩ s ∧ ¬InRange b 1182 s.pc ∧
    Run m k s ⟨t.os+16148,t.z,t.a+154⟩ ∧
    RunIn m (InRange t.os 16376) l ⟨t.os+16148,t.z,t.a+154⟩ v ∧ ¬InRange t.os 16376 v.pc ∧
    RunIn m (InRange b 1182) n v u ∧ ¬InRange b 1182 u.pc

/-- Loader inputs and execution cuts. Only indices below the header count
are used. No list of task endpoints or saved loop frames is required. -/
structure Trace (m : Memory) (b g x n : Nat) (received : Felt) (tasks : Nat → Task) : Prop where
  /-- Common loader fragments. -/
  image : Image m b
  /-- Code and initializer bounds. -/
  room : b+1182 < 2^64 ∧ 13 ≤ g ∧ g+33 < 2^64
  /-- Canonical count read at the output pointer. -/
  count : ∃ ptr c : Felt, m (g-13) = some ptr ∧ m ptr.val = some c ∧ c.val = n
  /-- Incoming range cursor. -/
  incoming : m (g-11) = some received
  /-- The setup runs pass the split copy and table initializer. -/
  setup : ∃ ai aj j k l u,
    RunIn m (InRange b 1182) j ⟨b+670,ai,g⟩ ⟨b+679,aj,g⟩ ∧
    RunIn m (InRange b 1182) k ⟨b+679,aj,g⟩ ⟨b+723,x,g⟩ ∧
    RunIn m (InRange b 1182) l ⟨b+723,x,g⟩ u ∧ ¬InRange b 1182 u.pc
  /-- A full-width ordinary OS execution in every dispatched task frame. -/
  executions : ∀ i, i < n → Execution m b (origin x tasks i) (tasks i)

variable {m : Memory} {b g x n i p : Nat} {tasks : Nat → Task} {received : Felt} {t : Task}

private theorem at_copy (e : Execution m b p t) :
    ∃ ap k u, RunIn m (InRange b 1182) k ⟨b+612,ap,p+28⟩ u ∧ ¬InRange b 1182 u.pc := by
  obtain ⟨ap,_,_,_,copy⟩ := e.load
  obtain ⟨_,_,_,_,u,_,_,start,away,_⟩ := e.trace
  exact ⟨ap,_,u,copy.append start,away⟩

private theorem direct (h : Trace m b g x n received tasks) (hi : i < n)
    (names : m (origin x tasks i + 23) = some (Felt.ofNat' (g+12)))
    (widths : m (origin x tasks i + 24) = some (Felt.ofNat' (g+23)))
    (cur : m (origin x tasks i + 21) = some (cursor received tasks i)) :
    Direct m b (tasks i).os (tasks i).a (origin x tasks i + 28) g (tasks i).z
      (validation received tasks i) := by
  have e := h.executions i hi
  obtain ⟨_,aj,_,_,_,u,_,init,loop,out⟩ := h.setup
  exact ⟨h.image.caller,e.image,e.apart,⟨h.room.1,e.room.1⟩,⟨by omega,e.room.2,h.room.2.2⟩,
    e.stack,⟨aj,_,u,init.append loop,out⟩,names,widths,e.charge _ cur,e.self,e.chosen,e.num,e.target,e.trace⟩

/-- The stack above this loop frame returns through exactly i+1 copies of
word 807. No cell at the current AP is touched by these returns. -/
private def Unwind (m : Memory) (b g p i : Nat) : Prop :=
  ∀ a k u, RunIn m (InRange b 1182) k ⟨b+807,a,p+19⟩ u → ¬InRange b 1182 u.pc →
    ∃ l, k = l+(i+1) ∧ RunIn m (InRange b 1182) l ⟨b+746,a,g⟩ u

private structure Stage (m : Memory) (b g x n : Nat) (received : Felt)
    (tasks : Nat → Task) (i : Nat) : Prop where
  names : m (origin x tasks i + 14) = some (Felt.ofNat' (g+12))
  widths : m (origin x tasks i + 15) = some (Felt.ofNat' (g+23))
  count : m (origin x tasks i + 16) = some (Felt.ofNat' (n-i))
  save : m (origin x tasks i + 26) = some (Felt.ofNat' (origin x tasks i + 19))
  resume : m (origin x tasks i + 27) = some (Felt.ofNat' (b+801))
  input : m (origin x tasks i + 37) = m (address g x tasks i)
  unwind : Unwind m b g (origin x tasks i) i
  call : Direct m b (tasks i).os (tasks i).a (origin x tasks i + 28) g (tasks i).z
    (validation received tasks i)

private theorem first (h : Trace m b g x n received tasks) (pos : 0 < n) :
    Stage m b g x n received tasks 0 := by
  have prime := two_pow_251_lt_PRIME
  obtain ⟨small,low,frame⟩ := h.room
  obtain ⟨ptr,c,read,num,hc⟩ := h.count
  have nz : c ≠ 0 := by intro eq; subst c; change 0 = n at hc; omega
  obtain ⟨_,_,_,_,_,u,early,init,setup,out⟩ := h.setup
  have e : Execution m b x (tasks 0) := h.executions 0 pos
  have bound := e.room.2
  obtain ⟨names,widths,count,save,ret,vec,cur,args,sizes,old,pc,_⟩ :=
    first_frames h.image.setup h.image.caller.helper h.image.loop (by omega) ⟨low,by omega⟩
      (by omega) read num nz setup out
  obtain ⟨_,_,_,copy,away⟩ := at_copy e
  have input := first_input h.image.split h.image.carry (by omega) vec
    (early.append (init.append setup)) out copy away
  refine ⟨names,widths,?_,old,pc,input,?_,direct h pos args sizes (cur.trans h.incoming)⟩
  · rw [Nat.sub_zero,← hc,Felt.ofNat'_val]
    exact count
  · intro a k u run away
    exact loop_return (x := x) h.image.loop (by omega) (by omega) save ret run away

private theorem decrement (k : Nat) :
    Felt.ofNat' (k+1) + Felt.ofInt (-1) = Felt.ofNat' k := by
  rw [Felt.ofNat'_add,Felt.add_assoc',show Felt.ofNat' 1 + Felt.ofInt (-1) = 0 by decide +kernel]
  exact Fin.add_zero _

private theorem advance (h : Trace m b g x n received tasks)
    (hi : i+1 < n) (s : Stage m b g x n received tasks i) :
    Stage m b g x n received tasks (i+1) := by
  have prime := two_pow_251_lt_PRIME
  have small := h.room.1
  have bound := s.call.frame.2.1
  have stack := s.call.stack.2.2
  have dec : Felt.ofNat' (n-i) + Felt.ofInt (-1) = Felt.ofNat' (n-(i+1)) := by
    rw [show n-i = n-(i+1)+1 by omega,decrement]
  have nz : Felt.ofNat' (n-i) + Felt.ofInt (-1) ≠ 0 := by
    obtain ⟨_,c,_,_,hc⟩ := h.count
    have := c.isLt
    rw [dec]
    intro eq
    have val := congrArg Fin.val eq
    rw [Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)] at val
    change n-(i+1) = 0 at val
    omega
  obtain ⟨B,T,E,task⟩ := linked s.call
  obtain ⟨after,_,_,run,out⟩ := task.continuation
  obtain ⟨names,widths,count,save,ret,vec,cur,args,sizes,old,pc,_⟩ :=
    next_frames (a := (tasks i).z+328) (f := origin x tasks i+28)
      (parent := origin x tasks i+19) h.image.finish h.image.loop (by omega) (by omega)
      ⟨by omega,by omega⟩ (by omega) s.call.self after s.save s.resume s.count nz run out
  rw [dec] at count
  obtain ⟨_,_,_,copy,away⟩ := at_copy (h.executions (i+1) hi)
  have input := carry (f := origin x tasks (i+1)+28) (previous := origin x tasks i+28)
    h.image.carry (by omega) (by omega) vec copy away
  refine ⟨names.trans s.names,widths.trans s.widths,count,old,pc,input,?_,
    direct h hi (args.trans s.names) (sizes.trans s.widths) cur⟩
  intro a k u steps outside
  obtain ⟨l,cost,tail⟩ := loop_return (x := origin x tasks (i+1)) h.image.loop
    (by omega) (by omega) save ret steps outside
  obtain ⟨j,spent,done⟩ := s.unwind _ _ _ tail outside
  exact ⟨j,by omega,done⟩

private theorem stage (h : Trace m b g x n received tasks) (hi : i < n) :
    Stage m b g x n received tasks i := by
  induction i with
  | zero => exact first h hi
  | succ i ih => exact advance h hi (ih (by omega))

/-- OS split obtained from the actual closing length and returned endpoint.
The link proof below also identifies it with the split used in the exit frame. -/
def osSplit (m : Memory) (g x : Nat) (tasks : Nat → Task) (i : Nat) : Felt :=
  point m g x tasks (i+1) - (m (point m g x tasks i).val).getD 0

/-- The loop at each index has the canonical remaining count. Its arguments
and the task's saved frame come from executed instructions. -/
theorem dispatch (h : Trace m b g x n received tasks) (hi : i < n) :
    m (origin x tasks i + 16) = some (Felt.ofNat' (n-i)) ∧
    m (origin x tasks i + 26) = some (Felt.ofNat' (origin x tasks i + 19)) ∧
    m (origin x tasks i + 27) = some (Felt.ofNat' (b+801)) ∧
    Direct m b (tasks i).os (tasks i).a (origin x tasks i + 28) g (tasks i).z
      (validation received tasks i) := by
  have s := stage h hi
  exact ⟨s.count,s.save,s.resume,s.call⟩

/-- Both boundary reads are present. Each call uses the point returned by
its predecessor, starting with the split in the initializer frame. -/
theorem link (h : Trace m b g x n received tasks) (hi : i < n) :
    m (address g x tasks i) = some (point m g x tasks i) ∧
    m (address g x tasks (i+1)) = some (point m g x tasks (i+1)) ∧
    Linked m b (tasks i).os (tasks i).a (origin x tasks i + 28) (tasks i).z
      (validation received tasks i) (Felt.ofNat' (g+23))
      (point m g x tasks i) (osSplit m g x tasks i) (point m g x tasks (i+1)) := by
  have s := stage h hi
  obtain ⟨B,T,E,task⟩ := linked s.call
  obtain ⟨_,_,_,_,_,_,_,first,last,_⟩ := task.check
  have prime := two_pow_251_lt_PRIME
  have bound := s.call.frame.2.1
  change m (Felt.ofNat' (origin x tasks i+35) + Felt.ofNat' 2).val = some B at first
  change m (Felt.ofNat' (origin x tasks i+47) + Felt.ofNat' 2).val = some E at last
  rw [← Felt.ofNat'_add,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)] at first last
  rw [s.input] at first
  change m (address g x tasks (i+1)) = some E at last
  have beginAt : point m g x tasks i = B := by rw [point,first]; rfl
  have endAt : point m g x tasks (i+1) = E := by rw [point,last]; rfl
  have mid : osSplit m g x tasks i = T := by
    rw [osSplit,beginAt,endAt,task.length.2]
    change E - (E-T) = T
    grind
  rw [beginAt,mid,endAt]
  exact ⟨first,last,task⟩

/-- Starting with the continuation of the last validation, the empty
branch and every intervening loop return preserve its terminal state. -/
theorem last_check {k : Nat} {u : Registers} (h : Trace m b g x (i+1) received tasks)
    (run : RunIn m (InRange b 1182) k ⟨b+656,(tasks i).z+329,origin x tasks i+28⟩ u)
    (out : ¬InRange b 1182 u.pc) :
    m g = some (cursor received tasks (i+1)) ∧
    m ((tasks i).z+338) = some (cursor received tasks (i+1)) ∧
    m ((tasks i).z+344) = some (point m g x tasks (i+1)) ∧
    ∃ l, RunIn m (InRange b 1182) l ⟨b+752,(tasks i).z+345,g⟩ u := by
  have s := stage h (Nat.lt_succ_self i)
  obtain ⟨_,stop,task⟩ := link h (Nat.lt_succ_self i)
  have prime := two_pow_251_lt_PRIME
  obtain ⟨small,_,room⟩ := h.room
  have frame := s.call.frame.2.1
  have one := s.count
  rw [show i+1-i = 1 by omega,show Felt.ofNat' 1 = 1 by rfl] at one
  obtain ⟨ptr,cur,_,tail⟩ := last_frame (x := origin x tasks i) (a := (tasks i).z+328)
    h.image.finish h.image.loop (by omega) (by omega) one s.save s.resume s.call.self
    task.continuation.1 run out
  obtain ⟨_,_,close⟩ := s.unwind _ _ _ tail out
  obtain ⟨split,returned,steps⟩ := relocation (a := (tasks i).z+328) (f := origin x tasks i+28)
    h.image.closing h.image.move (by omega) (by omega) (by omega) ptr cur stop close out
  exact ⟨split,cur,returned,steps⟩

/-- The last task executes the empty branch. Popping all the saved loop
frames and executing relocation identifies the original split with the
loader cursor and yields the two slots of the subsequent bit check. -/
theorem finish (h : Trace m b g x n received tasks) (pos : 0 < n) :
    m g = some (cursor received tasks n) ∧
    m (address g x tasks n) = some (point m g x tasks n) ∧
    ∃ a k u, (7 ≤ a ∧ a + 452 < PRIME) ∧
      m (a-7) = some (cursor received tasks n) ∧ m (a-1) = some (point m g x tasks n) ∧
      RunIn m (InRange (b+752) 33) k ⟨b+752,a,g⟩ u ∧ ¬InRange (b+752) 33 u.pc := by
  cases n with
  | zero => omega
  | succ i =>
    obtain ⟨_,stop,task⟩ := link h (Nat.lt_succ_self i)
    have prime := two_pow_251_lt_PRIME
    have stack := (h.executions i (Nat.lt_succ_self i)).stack.2.2
    obtain ⟨_,_,_,run,out⟩ := task.continuation
    obtain ⟨split,cur,returned,_,check⟩ := last_check h run out
    obtain ⟨k,u,_,steps,_,done⟩ := check.split (InRange (b+752) 33)
    refine ⟨split,stop,(tasks i).z+345,k,u,⟨by omega,by omega⟩,cur,returned,
      steps.mono (fun _ h => h.1),?_⟩
    rcases done with done | ⟨rfl,_⟩
    · exact done
    · intro here
      apply out
      unfold InRange at *
      omega

/-- Range charges for program loads in loop order. -/
def gaps (tasks : Nat → Task) (i : Nat) : Nat := (tasks i).gap

/-- Validator vectors selected by the actual task frames. -/
def rows (g x : Nat) (tasks : Nat → Task) (i : Nat) : OsTaskRange.Vectors :=
  vectors (origin x tasks i + 28) (Felt.ofNat' (g+23))

/-- The range assignment extracted from the loop and its memory. -/
def ranges (m : Memory) (g x n : Nat) (base stop received : Felt) (tasks : Nat → Task) :
    OsRange :=
  ⟨base,stop,received,point m g x tasks n,point m g x tasks 0,point m g x tasks,
    fun i => point m g x tasks (i+1),OsTaskRange.cell (cursor received tasks) (gaps tasks) 2⟩

/-- Public interval and remaining costs outside the task bodies. The last
pointer is read from the last returned vector. The supplied postprocessing
charge relates that pointer to the public stop. -/
structure Public (m : Memory) (g x n : Nat) (base stop received : Felt) (tasks : Nat → Task)
    (pre post : Nat) : Prop where
  /-- Public range guarantee, including the stop bound. -/
  outer : RcSegment m base.val stop.val
  /-- Range use before the simple loader. -/
  enter : received = base + Felt.ofNat' pre
  /-- Further range checks after the final task. -/
  leave : ∀ e, m (address g x tasks n) = some e → stop = e + Felt.ofNat' post
  /-- Independent budget preventing wraparound of the enclosing charges. -/
  budget : base.val + pre + total (OsTaskRange.cost (gaps tasks)) n + 2^64 + post ≤ PRIME

variable {base stop : Felt} {pre post : Nat}

/-- Construct the complete loader schedule for a positive count. The
caller supplies neither pointer order nor count-cell positions. -/
theorem frames (h : Trace m b g x n received tasks) (pos : 0 < n)
    (pub : Public m g x n base stop received tasks pre post) :
    OsTaskRange.Frames m b n (ranges m g x n base stop received tasks)
      (cursor received tasks) (gaps tasks) pre post (rows g x tasks) := by
  obtain ⟨eq,returned,a,k,u,room,split,last,run,out⟩ := finish h pos
  have start : point m g x tasks 0 = cursor received tasks n := by
    rw [point,address,eq]
    rfl
  refine ⟨pub.outer,h.room.1,pub.enter,pub.leave _ returned,pub.budget,rfl,start.symm,rfl,
    fun _ _ => rfl,rfl,h.image.caller.validator,fun i hi => (link h hi).2.2.check,
    h.image.site,h.image.test,⟨a,g,k,u,room,?_,last,run,out⟩⟩
  rw [← start] at split
  exact split

/-- Each linked task gets both the range order and the inherited value
guarantee. Its first cell is the actual closing length from the OS run. -/
theorem task_range (h : Trace m b g x n received tasks)
    (pub : Public m g x n base stop received tasks pre post) (hi : i < n) :
    RcSegment m (point m g x tasks i).val (point m g x tasks (i+1)).val ∧
    point m g x tasks i ≠ point m g x tasks (i+1) ∧
    m (point m g x tasks i).val = some (point m g x tasks (i+1) - osSplit m g x tasks i) :=
  ⟨OsTaskRange.task_range (frames h (by omega) pub) hi,(link h hi).2.2.length⟩

/-- The same execution yields an OS range chain for any task whose internal
updates, final handoff and per-call ports have been identified. -/
theorem range_chain (h : Trace m b g x n received tasks)
    (pub : Public m g x n base stop received tasks pre post) (hi : i < n)
    {cnt : Nat} {uses : Nat → Nat} {sizes : Felt} {p q out : Nat → Felt} {calls : Nat → OsCall}
    (split : osSplit m g x tasks i = OsComposition.cursor (point m g x tasks i) uses cnt)
    (last : point m g x tasks (i+1) = OsComposition.prior (osSplit m g x tasks i) out cnt)
    (checks : OsComposition.Updates m (tasks i).os (point m g x tasks i) cnt uses sizes p q)
    (handoff : ∀ j, j < cnt → m (p j + 1).val = some (OsComposition.prior (osSplit m g x tasks i) out j) ∧
      m (q j + 1).val = some (out j))
    (ports : ∀ j, j < cnt → OsComposition.PortsAgree m (calls j) (calls j).range (p j+1) (q j+1)) :
    OsChain m cnt calls (OsComposition.ranges (point m g x tasks i) (point m g x tasks (i+1)) uses cnt out) :=
  OsLoaderLink.range_chain (link h hi).2.2 (frames h (by omega) pub) hi rfl split last checks handoff ports

end HairyCairoSpec.Trust.OsLoaderSchedule
