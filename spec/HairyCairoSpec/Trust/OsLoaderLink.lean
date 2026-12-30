import HairyCairoSpec.Trust.OsLoaderSelect

/-! # From one full-width outer call to the ordinary OS range chain

The direct path has a common memory, a single saved frame and a common return
point. We require a run from the addressed main to the closing code in that same
frame. We derive the argument addresses, the restored registers, the selected
pointer cells and the validator run. The public proof does not identify this
path or supply the schedule of tasks and calls. -/

namespace HairyCairoSpec.Trust.OsLoaderLink

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsLoaderSelect

/-- Outer words used to move between the loader and an eleven-builtin task. -/
structure Image (m : Memory) (b : Nat) : Prop where
  /-- The allocation-pointer helper. -/
  helper : Loaded m (b+6) OsValidateFrame.apWords
  /-- The recursive selector. -/
  select : Loaded m (b+12) words
  /-- The wrapper preparing the call arguments. -/
  wrapper : Loaded m (b+41) inputWords
  /-- The eleven-row validator. -/
  validator : Loaded m (b+58) OsValidate.words
  /-- The caller preparing to invoke the task. -/
  site : Loaded m (b+621) siteWords
  /-- The absolute call to the selected program. -/
  invoke : Loaded m (b+630) callWords
  /-- The returning task's caller. -/
  result : Loaded m (b+631) resultWords
  /-- The name and width assertions. -/
  init : Loaded m (b+679) OsLoaderTables.words

/-- Execution evidence still needed to identify a direct call. The loader
base is b and the OS base is os. The task frame f refers to the initializer
frame g. The allocation pointers at the two cuts are a and z respectively. -/
structure Direct (m : Memory) (b os a f g z : Nat) (rc : Felt) : Prop where
  /-- All loader fragments are in this memory. -/
  loader : Image m b
  /-- The ordinary 16,376-word version's closing code. -/
  image : OsExit.Image m os
  /-- The loader and the task have separate code ranges. -/
  apart : b+1182 ≤ os ∨ os+16376 ≤ b
  /-- Both regions lie below the address bound. -/
  bounded : b+1182 < 2^64 ∧ os+16376 < 2^64
  /-- The two loader frames fit. -/
  frame : 5 ≤ f ∧ f+29 < 2^64 ∧ g+33 < 2^64
  /-- Space for the arguments, closing code and validator. -/
  stack : a+154 < 2^64 ∧ 3 ≤ z ∧ z+328 < 2^64
  /-- A run from the table assertions until leaving the loader. -/
  init : ∃ x n u, RunIn m (InRange b 1182) n ⟨b+679,x,g⟩ u ∧ ¬InRange b 1182 u.pc
  /-- The name argument aliases the initializer's first table. -/
  names : m (f-5) = some (Felt.ofNat' (g+12))
  /-- The width argument aliases the second table. -/
  widths : m (f-4) = some (Felt.ofNat' (g+23))
  /-- The pre-validation range pointer. -/
  start : m f = some rc
  /-- The caller's local frame pointer. -/
  self : m (f+2) = some (Felt.ofNat' f)
  /-- The selected-name vector exists. -/
  chosen : ∃ d, m (f+4) = some d
  /-- The task uses the full builtin list. -/
  num : m (f+5) = some (Felt.ofNat' 11)
  /-- The target names the ordinary OS main entry. -/
  target : m (f+6) = some (Felt.ofNat' (os+16090))
  /-- Consecutive runs with shared endpoints. The body may enter other
  programs. It reaches the exit with the task frame intact. -/
  trace : ∃ j k l n s t u,
    RunIn m (InRange b 1182) j ⟨b+621,a,f⟩ s ∧ ¬InRange b 1182 s.pc ∧
    Run m k s ⟨os+16148,z,a+154⟩ ∧
    RunIn m (InRange os 16376) l ⟨os+16148,z,a+154⟩ t ∧ ¬InRange os 16376 t.pc ∧
    RunIn m (InRange b 1182) n t u ∧ ¬InRange b 1182 u.pc

/-- Facts derived at the two sides of this call, including the actual loader
row for each of the OS kinds. The modular rows concern headers only. -/
structure Linked (m : Memory) (b os a f z : Nat) (rc w B T E : Felt) : Prop where
  /-- The executed call reaches main with both registers at the stack head. -/
  call : RunIn m (InRange b 1182) 200 ⟨b+621,a,f⟩ ⟨os+16090,a+154,a+154⟩
  /-- The body starts at that actual entry and ends at the closing cut. -/
  body : ∃ k, Run m k ⟨os+16090,a+154,a+154⟩ ⟨os+16148,z,a+154⟩
  /-- The OS returns to the original caller, restoring the saved frame. -/
  resume : ∃ l, RunIn m (InRange os 16376) l ⟨os+16148,z,a+154⟩ ⟨b+631,z+21,f⟩
  /-- O6 for the task endpoints and relocated split. -/
  length : B ≠ E ∧ m B.val = some (E-T)
  /-- A check at the exact pre- and post-execution range pointers. -/
  check : OsTaskRange.Check m b rc (rc + Felt.ofNat' 11) B E (vectors f w)
  /-- The task's validation returns the cursor at the start of the loop suffix. -/
  continuation : m (z+328) = some (rc + Felt.ofNat' 11) ∧
    ∃ n u, RunIn m (InRange b 1182) n ⟨b+656,z+329,f⟩ u ∧ ¬InRange b 1182 u.pc
  /-- The corresponding width and loader cells for every non-range chain. -/
  slot : ∀ K x y, m (OsComposition.argument (a+154) K) = some x →
    m (OsComposition.source z (a+154) K) = some y →
    OsTaskRange.Slot m K (vectors f w) x y
  /-- The remaining closing conditions concern the split and final handoff. -/
  closes : ∀ gap n post, T = OsComposition.cursor B gap n →
    E = OsComposition.prior T post n →
    OsComposition.Closes m os B E gap n post z (a+154) ⟨b+631,z+21,f⟩

variable {m : Memory} {b os a f g z : Nat} {rc w B T E : Felt}

private theorem output {u : Nat} (h : OsExit.Outputs m z (a+154) u) (K : Kind) :
    m (u - (11 - OsTaskRange.index K)) = m (OsComposition.source z (a+154) K) := by
  cases K with
  | pedersen => exact h.pedersen
  | bitwise => exact h.bitwise
  | ecOp => exact h.ecOp
  | poseidon => exact h.poseidon
  | rc96 => exact h.rc96
  | addMod => exact h.addMod
  | mulMod => exact h.mulMod

/-- Match both directions of the loader call. No separate premise supplies
the saved FP, saved PC, result buffer, OS endpoints, or validation rows. -/
theorem linked (h : Direct m b os a f g z rc) :
    ∃ B T E, Linked m b os a f z rc (Felt.ofNat' (g+23)) B T E := by
  have p : 2^64 < PRIME := by decide
  obtain ⟨lo,hi⟩ := h.bounded
  obtain ⟨lower,upper,initSize⟩ := h.frame
  obtain ⟨room,space,limit⟩ := h.stack
  have apart := h.apart
  obtain ⟨x,r,v,init,done⟩ := h.init
  have tables := OsLoaderTables.tables h.loader.init (by omega) init done
  obtain ⟨d,selected⟩ := h.chosen
  obtain ⟨j,k,l,n,s,t,u,entry,away,body,exit,out,back,finish⟩ := h.trace
  obtain ⟨input,save,pc,rest,cost,tail⟩ :=
    enter h.loader.select h.loader.wrapper h.loader.helper h.loader.site h.loader.invoke
      (by omega) (by omega) ⟨lower,by omega⟩ h.names h.self selected h.num h.target entry away
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (show os+16090 < PRIME by omega)] at tail
  obtain ⟨rfl,rfl⟩ := tail.stop (by change ¬ InRange b 1182 (os+16090); unfold InRange; omega)
  have ext : ¬InRange os 16376 (Felt.ofNat' (b+631)).val := by
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold InRange
    omega
  obtain ⟨B,T,E,first,split,_,last,ap,stop,ret,outputs,ne,len,saved,fp,old⟩ :=
    OsExit.exit_frame h.image hi room (by omega) space exit out pc ext
  change m (a+152) = some saved at fp
  rw [save] at fp
  cases fp
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at old ret
  have link : t = ⟨b+631,z+21,f⟩ := by
    cases t
    simp only at ret ap old
    rw [ret,ap,old]
  subst t
  obtain ⟨result,valid,rcAfter,l2,_,tail⟩ :=
    verified (a := z+10) h.loader.select h.loader.helper h.loader.result h.loader.validator
      (by omega) (by omega) ⟨lower,by omega⟩ h.names h.self selected h.num h.start h.widths tables
      back finish
  have row : m (f+9) = some B := (input 2 (by decide)).trans first
  refine ⟨B,T,E,?_,⟨k,body⟩,⟨l,exit⟩,⟨ne,len⟩,valid B E row stop,
    ⟨rcAfter,l2,u,tail,finish⟩,?_,?_⟩
  · rw [cost] at entry
    exact entry
  · intro K x y given returned
    have bound : OsTaskRange.index K < 11 := by cases K <;> decide
    apply OsLoaderTables.slot (names := Felt.ofNat' (g+12)) tables
    · change m (Felt.ofNat' (f+7) + Felt.ofNat' (OsTaskRange.index K)).val = some x
      rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega), input _ bound]
      unfold OsComposition.argument at given
      rw [show a+141+OsTaskRange.index K = a+154-(13-OsTaskRange.index K) by omega]
      exact given
    · change m (Felt.ofNat' (f+19) + Felt.ofNat' (OsTaskRange.index K)).val = some y
      rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega), result _ bound]
      rw [show z+10+OsTaskRange.index K = z+21-(11-OsTaskRange.index K) by omega]
      exact (output outputs K).trans returned
  · intro gap n post ht he
    refine ⟨l,_,h.image,hi,room,by omega,space,exit,out,pc,ext,first,?_,?_,stop⟩
    · rw [← ht]
      exact split
    · rw [← ht, ← he]
      exact last

/-- The caller of the current task has a further iteration. It supplies the
saved loop frame and count. The next load must reach word 612 in the frame
entered by the loop. Program identity and hash costs of that load are open. -/
structure Following (m : Memory) (b f z : Nat) : Prop where
  /-- Return and recursive loop instructions. -/
  finish : Loaded m (b+656) finishWords
  /-- Loop branch and calls. -/
  loop : Loaded m (b+785) loopWords
  /-- The range argument initializer. -/
  carry : Loaded m (b+612) carryWords
  /-- Addresses for the suffix and next frame fit. -/
  small : b+1182 < 2^64 ∧ 2 ≤ f ∧ f+21 < 2^64 ∧ z+355 < 2^64
  /-- The local frame base points to this same task. -/
  self : m (f+2) = some (Felt.ofNat' f)
  /-- Its saved parent has at least one additional iteration. -/
  caller : ∃ p count, 5 ≤ p ∧ p < 2^64 ∧ m (f-2) = some (Felt.ofNat' p) ∧
    m (f-1) = some (Felt.ofNat' (b+801)) ∧ m (p-3) = some count ∧ count + Felt.ofInt (-1) ≠ 0
  /-- The load reaches the pointer copy and progresses beyond it. -/
  load : ∃ n k ap u, RunIn m (InRange b 1182) n ⟨b+587,z+346,z+346⟩ ⟨b+612,ap,z+346⟩ ∧
    RunIn m (InRange b 1182) k ⟨b+612,ap,z+346⟩ u ∧ ¬InRange b 1182 u.pc

/-- A following task receives the current endpoint. The loader's separate
range cursor at the beginning of the next load includes all eleven checks. -/
theorem handoff (h : Linked m b os a f z rc w B T E) (more : Following m b f z) :
    m (z+339) = some (rc + Felt.ofNat' 11) ∧ m (z+355) = some E := by
  have p := two_pow_251_lt_PRIME
  obtain ⟨small,lower,frame,stack⟩ := more.small
  obtain ⟨parent,count,lo,hi,save,ret,tasks,nonzero⟩ := more.caller
  obtain ⟨after,k,u,run,out⟩ := h.continuation
  obtain ⟨vec,cur,_⟩ := next_task (a := z+328) more.finish more.loop (by omega) lower
    ⟨lo, by omega⟩ (by omega) more.self after save ret tasks nonzero run out
  obtain ⟨_,_,ap,u,_,load,away⟩ := more.load
  have eq := carry (f := z+346) (previous := f) more.carry (by omega) (by omega) vec load away
  obtain ⟨_,_,_,_,_,_,_,_,last,_⟩ := h.check
  change m (Felt.ofNat' (f+19) + Felt.ofNat' 2).val = some E at last
  rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at last
  exact ⟨cur,eq.trans last⟩

/-- The next OS task's actual input agrees with the previous task's return.
No range validity or bound on the pointer values is needed for this equality. -/
theorem adjacent (h : Linked m b os a f z rc w B T E) (more : Following m b f z)
    {other a' z' : Nat} {rc' w' B' T' E' : Felt}
    (next : Linked m b other a' (z+346) z' rc' w' B' T' E') : B' = E := by
  have p := two_pow_251_lt_PRIME
  have small := more.small.2.2.2
  obtain ⟨_,_,_,_,_,_,_,first,_⟩ := next.check
  change m (Felt.ofNat' (z+346+7) + Felt.ofNat' 2).val = some B' at first
  rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at first
  exact Option.some.inj (first.symm.trans (handoff h more).2)

variable {n pre post i : Nat} {r : OsRange} {cursor : Nat → Felt}
    {gap : Nat → Nat} {vs : Nat → OsTaskRange.Vectors}

/-- A matching schedule uses the task's actual range endpoints. Identifying
the vector addresses suffices because both checks read the same memory. -/
theorem task_range (h : Linked m b os a f z rc w B T E)
    (schedule : OsTaskRange.Frames m b n r cursor gap pre post vs)
    (lt : i < n) (same : vs i = vectors f w) :
    r.before i = B ∧ r.after i = E ∧ RcSegment m B.val E.val := by
  have observed := schedule.check i lt
  rw [same] at observed
  obtain ⟨_,_,_,_,_,_,_,x,y,_⟩ := observed
  obtain ⟨_,_,_,_,_,_,_,before,after,_⟩ := h.check
  have first := Option.some.inj (x.symm.trans before)
  have last := Option.some.inj (y.symm.trans after)
  refine ⟨first,last,?_⟩
  rw [← first,← last]
  exact OsTaskRange.task_range schedule lt

/-- Apply the public schedule and OS update lemmas to the same linked task.
The remaining OS trace evidence is the split, final handoff, executed updates
and per-call ABI bindings in the order selected for this schedule. -/
theorem range_chain (h : Linked m b os a f z rc w B T E)
    (schedule : OsTaskRange.Frames m b n r cursor gap pre post vs)
    (lt : i < n) (same : vs i = vectors f w)
    {cnt : Nat} {uses : Nat → Nat} {sizes : Felt} {p q out : Nat → Felt} {calls : Nat → OsCall}
    (split : T = OsComposition.cursor B uses cnt)
    (last : E = OsComposition.prior T out cnt)
    (checks : OsComposition.Updates m os B cnt uses sizes p q)
    (handoff : ∀ j, j < cnt → m (p j + 1).val = some (OsComposition.prior T out j) ∧
      m (q j + 1).val = some (out j))
    (ports : ∀ j, j < cnt → OsComposition.PortsAgree m (calls j) (calls j).range (p j+1) (q j+1)) :
    OsChain m cnt calls (OsComposition.ranges B E uses cnt out) := by
  have task := (task_range h schedule lt same).2.2
  have exit := h.closes uses cnt out split last
  rw [split] at handoff
  exact OsComposition.range_chain task checks exit handoff ports

/-! ## A single ordinary OS task in the simple loader -/

/-- Additional trace evidence for the one-task case. Task count comes from
the simple loader's input, independently of any unpacked page count. The
program load still has its own range cost, which can depend on its hash. -/
structure Single (m : Memory) (b a x g : Nat) (received : Felt) (used : Nat) : Prop where
  /-- Bounds on the simple-loader input slots. -/
  room : 13 ≤ g
  /-- The loop count read from the output header is one. -/
  count : ∃ ptr : Felt, m (g-13) = some ptr ∧ m ptr.val = some 1
  /-- The loader's range cursor on entry. -/
  incoming : m (g-11) = some received
  /-- Range consumption in the actual load, before task validation. -/
  load : ∀ t, m (x+21) = some t → m (x+28) = some (t + Felt.ofNat' used)
  /-- Consecutive steps with shared registers ending at the call preparation. -/
  prefixRun : ∃ ai ap n k l,
    RunIn m (InRange b 1182) n ⟨b+670,ai,g⟩ ⟨b+723,x,g⟩ ∧
    RunIn m (InRange b 1182) k ⟨b+723,x,g⟩ ⟨b+612,ap,x+28⟩ ∧
    RunIn m (InRange b 1182) l ⟨b+612,ap,x+28⟩ ⟨b+621,a,x+28⟩
  /-- The initial provisional pointer copy. -/
  provisional : Loaded m (b+670) splitWords
  /-- Preparation for the loop. -/
  setup : Loaded m (b+723) setupWords
  /-- Copying the task's range input. -/
  carry : Loaded m (b+612) carryWords
  /-- Returning from the task. -/
  finish : Loaded m (b+656) finishWords
  /-- Branches and calls of the loop. -/
  loop : Loaded m (b+785) loopWords
  /-- Reading the final task vector. -/
  closing : Loaded m (b+746) closingWords
  /-- Relocating the split. -/
  move : Loaded m (b+663) relocateWords
  /-- The 64-bit check site. -/
  site : Loaded m (b+752) OsLoader.beginWords
  /-- The recursive 64-bit check. -/
  test : Loaded m (b+769) OsLoader.testWords

private theorem join {region : Nat → Prop} {s t u : Registers} {j k : Nat}
    (left : RunIn m region j s t) (right : RunIn m region k t u) : RunIn m region (k+j) s u := by
  induction left with
  | done => exact right
  | step inside step _ ih => exact RunIn.step inside step (ih right)

variable {x used : Nat} {base stop received : Felt}

private theorem endpoints (h : Direct m b os a (x+28) g z rc)
    (one : Single m b a x g received used)
    (task : Linked m b os a (x+28) z rc (Felt.ofNat' (g+23)) B T E) :
    rc = received + Felt.ofNat' used ∧ B = rc + Felt.ofNat' 11 ∧ m (x+49) = some E ∧
    m (z+338) = some B ∧ m (z+344) = some E ∧
    ∃ k u, RunIn m (InRange (b+752) 33) k ⟨b+752,z+345,g⟩ u ∧ ¬InRange (b+752) 33 u.pc := by
  have p := two_pow_251_lt_PRIME
  obtain ⟨_,bound,frame⟩ := h.frame
  have small := h.bounded.1
  obtain ⟨ptr,read,count⟩ := one.count
  obtain ⟨_,_,_,_,_,_,_,start,away,_⟩ := h.trace
  obtain ⟨_,_,_,_,_,early,init,copy⟩ := one.prefixRun
  have before := join copy start
  have setup := join init before
  obtain ⟨tasks,save,ret,vec,cur,_,_,old,pc,_⟩ :=
    first_task one.setup h.loader.helper one.loop (by omega) ⟨one.room,by omega⟩
      (by omega) read count (by decide) setup away
  have initial := first_input one.provisional one.carry (by omega) vec (join early setup)
    away before away
  have gap := Option.some.inj (h.start.symm.trans (one.load received (cur.trans one.incoming)))
  obtain ⟨_,_,_,_,_,_,_,first,last,_⟩ := task.check
  change m (Felt.ofNat' (x+28+7) + Felt.ofNat' 2).val = some B at first
  change m (Felt.ofNat' (x+28+19) + Felt.ofNat' 2).val = some E at last
  rw [← Felt.ofNat'_add, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at first last
  obtain ⟨after,k,u,run,out⟩ := task.continuation
  obtain ⟨split,left,right,l,tail⟩ := single_end (x := x) (a := z+328)
    one.finish one.loop one.closing one.move (by omega) (by omega) (by omega)
    tasks save ret old pc h.self after last run out
  have eq := Option.some.inj (first.symm.trans (initial.trans split))
  obtain ⟨cut,t,_,steps,_,finish⟩ := tail.split (InRange (b+752) 33)
  refine ⟨gap,eq,last,by rw [eq]; exact left,right,cut,t,steps.mono (fun _ h => h.1),?_⟩
  rcases finish with done | ⟨rfl,_⟩
  · exact done
  · intro here
    apply out
    unfold InRange at *
    omega

/-- In this one-task case no `Frames`, pointer order, task length or bit
check witness is supplied. The public range guarantee and surrounding
non-task consumption bounds remain explicit. The returned vector must
still be related to the final public stop by the later output processing. -/
theorem single (h : Direct m b os a (x+28) g z rc)
    (one : Single m b a x g received used)
    (outer : RcSegment m base.val stop.val)
    (enter : received = base + Felt.ofNat' pre)
    (leave : ∀ e, m (x+49) = some e → stop = e + Felt.ofNat' post)
    (budget : base.val + pre + (used+11) + 2^64 + post ≤ PRIME) :
    ∃ B T E, Linked m b os a (x+28) z rc (Felt.ofNat' (g+23)) B T E ∧
      B = rc + Felt.ofNat' 11 ∧ RcSegment m B.val E.val := by
  obtain ⟨B,T,E,task⟩ := linked h
  obtain ⟨gap,split,last,left,right,k,u,steps,out⟩ := endpoints h one task
  let r : OsRange := ⟨base,stop,received,E,B,fun i => if i = 0 then B else E,fun _ => E,
    fun _ => (rc + Felt.ofNat' 2).val⟩
  have frames : OsTaskRange.Frames m b 1 r (fun i => if i = 0 then received else B)
      (fun _ => used) pre post (fun _ => vectors (x+28) (Felt.ofNat' (g+23))) := by
    have p := two_pow_251_lt_PRIME
    have room := h.stack.2.2
    refine ⟨outer,h.bounded.1,enter,leave E last,?_,rfl,rfl,rfl,fun i _ => ?_,rfl,
      h.loader.validator,?_,one.site,one.test,
      ⟨z+345,g,k,u,⟨by omega,by omega⟩,left,right,steps,out⟩⟩
    · simpa only [r,total,OsTaskRange.cost,Nat.zero_add] using budget
    · rfl
    · intro i lt
      have : i = 0 := by omega
      subst i
      change OsTaskRange.Check m b (received + Felt.ofNat' used) B B E _
      rw [← gap]
      have check := task.check
      rw [← split] at check
      exact check
  exact ⟨B,T,E,task,split,OsTaskRange.task_range frames (i := 0) (by decide)⟩

end HairyCairoSpec.Trust.OsLoaderLink
