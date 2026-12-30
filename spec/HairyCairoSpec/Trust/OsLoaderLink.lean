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

end HairyCairoSpec.Trust.OsLoaderLink
