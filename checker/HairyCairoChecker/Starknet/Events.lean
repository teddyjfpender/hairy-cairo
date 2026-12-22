import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoChecker.Starknet.Bounded
import HairyCairoChecker.Starknet.Tail

/-! # The system calls of a Sierra program as host events

`callAt` finds the system calls of a program from its declarations. `events` turns the logged
invocations of an execution into the trace that chapter 19 speaks about. `threadOk` checks that the
System pointer goes through all of them, and `sameTrace` concludes that the reader of the CASM side
finds the same trace in memory: every call, in order, with its selector, gas and contents. Only a
garbled reply can differ, and the host contract excludes it. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.EndToEnd HairyCairoSpec.Starknet
open HairyCairoSpec.Sierra (Heap RunContext ExecSem SystemCall syscallFrame)
open HairyCairoChecker.V1.Host (Traced Guard Inst Logged)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-! ## Finding them -/

/-- The system call at a statement, if the reader has it. -/
def callAt (p : Sierra) (md : Meta) (i : Nat) : Option SystemCall :=
  match sourceAt p md i with
  | some (.syscallFrame op, _, _) => if op ∈ calls ∧ appendsAt p i = false then some op else none
  | _ => none

/-- The pointer is the second operand and the second result of a system call. -/
def port (p : Sierra) (md : Meta) : Port := fun i => (callAt p md i).map fun _ => 1

/-- Statements that move a value without changing it. -/
def keep (p : Sierra) (md : Meta) : Keep := fun i k =>
  match sourceAt p md i with
  | some (.storeTemp, _, _) | some (.rename, _, _) =>
    if k = 0 ∧ appendsAt p i = false then some 0 else none
  | some (.storeLocal, _, _) => if k = 1 ∧ appendsAt p i = false then some 0 else none
  | _ => none

/-- Log the system calls and nothing else. -/
def logged (p : Sierra) (md : Meta) : Nat → Option Guard := fun i =>
  (callAt p md i).map fun _ _ _ _ _ => True

variable {p : Sierra} {md : Meta} {i : Nat}

private theorem recorded_plain {st : PStmt} (plain : appendsAt p i = false)
    (h : strictMeaning p md i = some st) : recordedStrict p md i = some st := by
  simp only [recordedStrict, recordedProgram, h, plain, Option.map_some]
  cases st <;> rfl

/-- An ordinary statement has the relation of its implementation. -/
theorem at_source {op : Impl} {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (op, args, brs)) (plain : appendsAt p i = false)
    (hd : deferredAt p md i = none) (hi : op ≠ .inverse) :
    recordedStrict p md i = some (.invoke op.sem args (branchTargets i brs)) :=
  recorded_plain plain (Automatic.ordinary src hd hi)

/-- The statement is that system call, and its relation is the frame of the call. -/
theorem callAt_sound {op : SystemCall} (h : callAt p md i = some op) :
    op ∈ calls ∧ ∃ args brs, recordedStrict p md i = some (.invoke (Impl.syscallFrame op).sem args brs) := by
  unfold callAt at h
  split at h
  · rename_i src
    split at h
    · rename_i ok
      cases h
      exact ⟨ok.1, _, _, at_source src ok.2 (by simp [deferredAt, src]) (by simp)⟩
    · cases h
  · cases h

theorem keep_moves {H : RunContext} {k j : Nat} {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (on : keep p md i k = some j) (stmt : recordedStrict p md i = some (.invoke sem args brs)) {b : Nat}
    {vals outs : List Value} (rel : (sem H).rel b vals outs) : outs[j]? = vals[k]? := by
  unfold keep at on
  split at on <;> try cases on
  all_goals
    rename_i src
    split at on <;> cases on
    rename_i ok
    cases (at_source src ok.2 (by simp [deferredAt, src]) (by simp)).symm.trans stmt
    obtain ⟨rfl, rest⟩ := ok
  · obtain ⟨_, v, rfl, rfl⟩ := rel; rfl
  · obtain ⟨_, v, rfl, rfl⟩ := rel; rfl
  · obtain ⟨_, u, a, rfl, rfl⟩ := rel; rfl

theorem port_means {H : RunContext} : (port p md).Means (keep p md) (recordedStrict p md) H where
  uses {i k sem args brs} on stmt b vals outs rel := by
    obtain ⟨op, at_, rfl⟩ := Option.map_eq_some_iff.mp on
    obtain ⟨_, _, _, same⟩ := callAt_sound at_
    cases same.symm.trans stmt
    obtain ⟨gas, ptr, args, a, r, rfl, -, -, -, -, rfl⟩ := rel
    exact ⟨ptr, _, rfl, rfl⟩
  moves on stmt _ _ _ rel := keep_moves on stmt rel

/-! ## Their contents -/

/-- One logged invocation by content. -/
def eventOf (p : Sierra) (md : Meta) (H : Heap) (x : Inst) : Option (Event Request Reply) := do
  let op ← callAt p md x.1
  match x.2.2.1, x.2.2.2 with
  | [gas] :: _ :: args, [left] :: _ :: data => exchange H op gas args left (shownFlag x.2.1) data
  | _, _ => none

/-- The trace of an execution, from its values. -/
def events (p : Sierra) (md : Meta) (H : Heap) (L : List Inst) : Option (Trace Request Reply) :=
  L.mapM (eventOf p md H)

/-- Equal events, or a reply that no host may give. -/
inductive Alike : Trace Request Reply → Trace Request Reply → Prop where
  /-- Both ended. -/
  | nil : Alike [] []
  /-- One more event. -/
  | cons {e e' : Event Request Reply} {t t' : Trace Request Reply} :
      e' = e ∨ e'.response.answer = .garbled → Alike t t' → Alike (e :: t) (e' :: t')

/-- **No other difference is left** once the host keeps its contract. -/
theorem Alike.eq {I : Type} {shape : I → Trace Request Reply → Request → List (List Felt) → Prop}
    {cap : Nat} {i : I} {t t' : Trace Request Reply} (h : Alike t t') :
    ∀ {past}, (hosted shape cap).Conforms i past t' → t = t' := by
  induction h with
  | nil => intro _ _; rfl
  | cons one _ ih =>
    intro past c
    rcases one with rfl | bad
    · rw [ih c.2]
    · have := c.1.2
      rw [bad] at this
      exact this.elim

/-- Every invocation in a chain of system calls is one record behind the other. -/
theorem linked_chain {H : RunContext} (total : ∀ a, (H.heap a).isSome) (field : FieldMemory H.heap)
    {a z : Felt} {L : List Inst} (link : Linked (port p md) a L z)
    (all : ∀ x ∈ L, Logged (recordedStrict p md) (logged p md) H x) :
    ∃ t t', events p md H.heap L = some t ∧ Chain H.heap a t' z ∧ Alike t t' := by
  induction link with
  | nil => exact ⟨[], [], rfl, .nil, .nil⟩
  | @skip _ _ x _ no _ _ =>
    obtain ⟨_, _, _, _, _, on, _⟩ := all x List.mem_cons_self
    simp only [port, logged, Option.map_eq_none_iff, Option.map_eq_some_iff] at no on
    obtain ⟨_, on, _⟩ := on
    rw [no] at on; cases on
  | @step a q z k x L on ha hq rest ih =>
    obtain ⟨t, t', read, chain, alike⟩ := ih fun y m => all y (List.mem_cons_of_mem _ m)
    obtain ⟨op, at_, rfl⟩ := Option.map_eq_some_iff.mp on
    obtain ⟨mem, _, _, same⟩ := callAt_sound at_
    obtain ⟨_, _, _, _, stmt, _, rel⟩ := all x List.mem_cons_self
    cases same.symm.trans stmt
    obtain ⟨gas, ptr, args, left, next, data, e, e', vals, outs, _, _, own, record, one⟩ :=
      record_read mem total field rel
    rw [vals] at ha
    rw [outs] at hq
    cases ha
    cases hq
    refine ⟨e :: t, e' :: t', ?_, .cons record chain, .cons one alike⟩
    have here : eventOf p md H.heap x = some e := by
      simp only [eventOf, at_, vals, outs, Option.bind_eq_bind, Option.bind_some, own]
    simp only [events] at read ⊢
    simp only [List.mapM_cons, here, read, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem alike_length {t t' : Trace Request Reply} (h : Alike t t') : t.length = t'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

private theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, _, rest, rfl⟩ := h
    rw [List.length_cons, List.length_cons, mapM_length rest]

/-- Every system call advances the pointer by a few cells. -/
theorem logged_advances {H : RunContext} {L : List Inst}
    (all : ∀ x ∈ L, Logged (recordedStrict p md) (logged p md) H x) : Advances (port p md) L := by
  intro x m k a q on ha hq
  obtain ⟨op, at_, rfl⟩ := Option.map_eq_some_iff.mp on
  obtain ⟨mem, _, _, same⟩ := callAt_sound at_
  obtain ⟨_, _, _, _, stmt, _, rel⟩ := all x m
  cases same.symm.trans stmt
  obtain ⟨gas, ptr, args, _, r, vals, -, -, -, -, outs⟩ := rel
  rw [vals] at ha
  rw [outs] at hq
  cases ha
  cases hq
  have small : ∀ op ∈ calls, ∀ b < 2, op.cells b ≤ 2 ^ 6 := by decide
  exact ⟨op.cells r.branch, by simp only [SystemCall.cells, SystemCall.request]; omega,
    small op mem _ (by unfold SystemCall.Reply.branch; split <;> decide), rfl⟩

/-! ## The check -/

/-- Every reachable statement of the program keeps to the plan for a pointer. -/
def threadOk (p : Sierra) (md : Meta) (port : Port) (plan : Array (Option Place)) : Bool :=
  (List.range plan.size).all fun i =>
    match (plan[i]?).join, recordedStrict p md i with
    | some here, some st => stmtOk (fun i => (plan[i]?).join) port (keep p md) i here st
    | _, _ => true

theorem threadOk_sound {port : Port} {plan : Array (Option Place)} (h : threadOk p md port plan = true) :
    ∀ i here st, (plan[i]?).join = some here → recordedStrict p md i = some st →
      stmtOk (fun i => (plan[i]?).join) port (keep p md) i here st = true := by
  intro i here st at_ stmt
  have lt : i < plan.size := by
    apply Nat.lt_of_not_le
    intro le
    rw [Array.getElem?_eq_none le] at at_
    cases at_
  have := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  simpa [at_, stmt] using this

/-- **One trace on both sides.** Take a logged execution of the backend theorem that enters with the
System pointer `a` in the planned variable. Its last pointer `z` is among the results, and the reader
finds the events of the execution between `a` and `z`, up to garbled replies. -/
theorem sameTrace {A : Annot} {mem : Casm.Memory} {base N limit x out entry : Nat} {s u : Casm.Registers}
    {V : Refine.Env Value} {vs : List Value} {L : List Inst} {plan : Array (Option Place)} {a : Felt}
    (ok : threadOk p md (port p md) plan = true) (enter : (plan[entry]?).join = some ⟨some x, out⟩)
    (strong : Strengthens A.stmt (recordedStrict p md))
    (run : Casm.RunS mem (A.Live mem true base s.fp) N s u) (stop : ¬ A.Live mem true base s.fp u)
    (small : (N + 1) * A.n < 2 ^ 128) (total : ∀ a, (mem a).isSome) (field : FieldMemory mem)
    (t : Traced (A.seen mem true base s) (logged p md) ⟨mem, limit⟩ entry V vs L)
    (here : V.find? x = some [a]) :
    Traced (recordedStrict p md) (logged p md) ⟨mem, limit⟩ entry V vs L ∧
      ∃ z tr tr', vs[out]? = some [z] ∧ events p md mem L = some tr ∧
        records mem z (z - a).val a = (tr', true) ∧ Alike tr tr' := by
  have source := t.unseen.strengthen strong
  refine ⟨source, ?_⟩
  have kept := source.linked (threadOk_sound ok) port_means
    (fun i on => by
      simp only [port, logged, Option.isSome_map] at on ⊢
      exact on) _ enter
  obtain ⟨z, last, link⟩ := kept a here
  obtain ⟨tr, tr', read, chain, alike⟩ := linked_chain (H := ⟨mem, limit⟩) total field link source.logged
  have few := link.few (logged_advances source.logged) run stop t.arrives small
  have all : uses (port p md) L = L := by
    refine List.filter_eq_self.mpr fun x m => ?_
    obtain ⟨_, _, _, _, _, on, _⟩ := source.logged x m
    simp only [port, logged, Option.isSome_map] at on ⊢
    obtain ⟨_, on, _⟩ := Option.map_eq_some_iff.mp on
    rw [on]; rfl
  rw [all] at few
  have len : tr'.length = L.length := by rw [← alike_length alike, mapM_length read]
  exact ⟨z, tr, tr', last, read, chain.read (by rw [len]; exact Nat.lt_of_le_of_lt few small), alike⟩

end HairyCairoChecker.V1.Starknet
