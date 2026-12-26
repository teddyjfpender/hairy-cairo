import MeteredABI

/-! Single-owner histories checked against one class and one typed dispatch
table. For a nested application use the separate pair rule. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredHistory

/-- Everything the caller fixes for an individual invocation. Class, owner
and starting state come from the enclosing history, never from this row. -/
structure Input where
  caller : Nat
  kind : Kind
  selector : Nat
  args : Array Felt
  budget : Nat
  limit : Nat
  emptyDeployments : Bool := false

structure Action where
  input : Input
  entry : Entry
  result : Receipt
  witness : Witness

def fromEvidence (a : Evidence) : Action :=
  let q := a.request
  ⟨⟨q.ctx.caller,q.kind,q.ctx.selector,q.args,q.budget,q.stepLimit,q.ctx.emptyDeployments⟩,a.entry,a.result,a.witness⟩

def Input.request (i : Input) (cls : Class) (owner : Nat) (s : World) : Request :=
  ⟨.cairoTesting222,cls,i.kind,⟨i.caller,owner,i.selector,i.emptyDeployments⟩,i.args,i.budget,s,i.limit⟩

/-- Reconstruction preserves the chosen deployment map as well as every
other part of the original request when replayed at its actual starting state. -/
theorem fromEvidence_request (a : Evidence) :
    (fromEvidence a).input.request a.request.cls a.request.ctx.address a.request.before = a.request := by
  rcases a with ⟨⟨⟨⟩,cls,kind,ctx,args,gas,initial,limit⟩,entry,result,witness⟩
  rfl

abbrev Table := List (Entry × MeteredABI.Signature)

def one (cls : Class) (table : Table) (owner : Nat) (s : World) (a : Action) : Bool :=
  (a.result.ops.filter Op.edge).isEmpty &&
  MeteredABI.accepts table (a.input.request cls owner s) a.entry a.result a.witness

def run (cls : Class) (table : Table) (owner : Nat) : World → List Action → Option World
  | s, [] => some s
  | s, a :: rest =>
    if one cls table owner s a then run cls table owner a.result.after rest else none

/-- Successful operations in chronological order, with failed frames removed. -/
def committed (a : Action) := if a.result.outcome.panic then [] else a.result.ops

def write : Op → Option (Nat × Nat)
  | .write _ k v => some (k,v)
  | _ => none

variable {cls : Class} {table : Table} {owner : Nat} {s t : World} {a : Action}
  {as : List Action}

private theorem writes {ops : List Op} (ok : replay s ops = some t) :
    t.cells = (ops.filterMap write).reverse ++ s.cells := by
  induction ops generalizing s with
  | nil => cases ok; simp
  | cons x xs ih =>
    cases x with
    | read =>
      simp only [replay] at ok
      split at ok
      · simpa [write] using ih ok
      · contradiction
    | write g k v =>
      simpa [write] using ih (s := {s with cells := (k,v)::s.cells}) ok
    | emit g keys data =>
      simpa [write] using ih (s := {s with events := s.events ++ [(keys,data)]}) ok
    | info | invoke | libraryMiss | storageFailure | eventFailure | contractMiss =>
      simpa [write] using ih (s := s) ok

theorem sound (ok : one cls table owner s a) :
    (∃ sig, (a.entry,sig) ∈ table ∧ MeteredABI.Matches sig a.entry) ∧
    (∃ m, Certified (a.input.request cls owner s) a.entry a.result a.witness m) ∧
    a.result.ops.filter Op.edge = [] ∧ replay s (committed a) = some a.result.after := by
  obtain ⟨localCall,typed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨m,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp typed).2
  refine ⟨MeteredABI.signature typed,⟨m,cert⟩,List.isEmpty_iff.mp localCall,?_⟩
  unfold committed
  split
  · rename_i failed
    rw [(cert.onPanic failed).1]
    rfl
  · rename_i success
    exact (cert.onSuccess (by simpa using success)).1

/-- Every call uses the post-state of its predecessor, including on failure.
Each supplied witness gives a typed VM execution at its actual point in the
history. No row can replace the previous state with an isolated test state. -/
theorem reached (ok : run cls table owner s as = some t) (mem : a ∈ as) :
    ∃ before m, Certified (a.input.request cls owner before) a.entry a.result a.witness m ∧
      (∃ sig, (a.entry,sig) ∈ table ∧ MeteredABI.Matches sig a.entry) ∧
      a.result.ops.filter Op.edge = [] := by
  induction as generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    rw [run] at ok
    split at ok
    · rename_i checked
      rcases List.mem_cons.mp mem with rfl | tail
      · obtain ⟨sig,⟨m,cert⟩,closed,_⟩ := sound checked
        exact ⟨s,m,cert,sig,closed⟩
      · exact ih ok tail
    · contradiction

/-- Exact storage log (newest first) and publication order (oldest first)
over arbitrarily many accepted frames. Even a panic after a write and an
event contributes neither to this history. Subsequent successes still count. -/
theorem settlement (ok : run cls table owner s as = some t) :
    t.cells = ((as.flatMap committed).filterMap write).reverse ++ s.cells ∧
    t.events = s.events ++ (as.flatMap committed).filterMap Op.publication := by
  induction as generalizing s with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [run] at ok
    split at ok
    · rename_i checked
      have applied := (sound checked).2.2.2
      obtain ⟨cells,events⟩ := ih ok
      rw [writes applied] at cells
      rw [(replay_frame applied).1] at events
      simp [cells,events,List.filterMap_append,List.append_assoc]
    · contradiction

/-- A state invariant only needs a preservation proof for successful
actions. The VM proves the panic case, including late failures. -/
theorem preserves (P : World → Prop) (ok : run cls table owner s as = some t)
    (init : P s)
    (step : ∀ before a, P before → one cls table owner before a →
      a.result.outcome.panic = false → P a.result.after) : P t := by
  induction as generalizing s with
  | nil => cases ok; exact init
  | cons x xs ih =>
    rw [run] at ok
    split at ok
    · rename_i checked
      apply ih ok
      cases failed : x.result.outcome.panic with
      | false => exact step s x init checked failed
      | true =>
        obtain ⟨_,⟨_,cert⟩,_⟩ := sound checked
        rw [(cert.onPanic failed).1]
        exact init
    · contradiction

/-- This includes arbitrary, noncanonical private witnesses. The system
site projection must be authenticated with the supplied image. -/
theorem inert (ok : run cls table owner s as = some t) (sites : cls.sites = []) : t = s := by
  apply preserves (· = s) ok rfl
  intro before a eq checked _
  obtain ⟨_,⟨_,cert⟩,_⟩ := sound checked
  exact (cert.noEffects sites).2.1.trans eq

/-- The state at a specified index is the checked prefix result. This also
covers duplicate calls, where membership alone cannot identify the index. -/
theorem atIndex {first rest : List Action}
    (ok : run cls table owner s (first ++ a :: rest) = some t) :
    ∃ before, run cls table owner s first = some before ∧
      one cls table owner before a ∧ run cls table owner a.result.after rest = some t := by
  induction first generalizing s with
  | nil =>
    rw [List.nil_append,run] at ok
    split at ok
    · exact ⟨s,rfl,by assumption,ok⟩
    · contradiction
  | cons x xs ih =>
    rw [List.cons_append,run] at ok
    split at ok
    · rename_i valid
      obtain ⟨before,past,step,tail⟩ := ih ok
      exact ⟨before,by rw [run,if_pos valid,past],step,tail⟩
    · contradiction

/-- A read after the history returns the last committed assignment to the
key, or the original value when no successful frame wrote it. -/
theorem readback (ok : run cls table owner s as = some t) (key : Nat) :
    t.get key = (((as.flatMap committed).filterMap write).reverse.lookup key).getD
      (s.get key) := by
  unfold World.get
  rw [(settlement ok).1,List.lookup_append]
  cases ((as.flatMap committed).filterMap write).reverse.lookup key <;> rfl

/-- The minimal entry supplies a constructive progress instance for any
finite list of funded callers, gas budgets and representable calldata. -/
structure Paid where
  caller : Nat
  data : Array Felt
  budget : Nat
  callerFits : caller < 2^251
  spanFits : data.size < 2^64
  gasFits : budget < 2^64
  funded : 10000 ≤ budget

def Paid.action (owner : Nat) (s : World) (i : Paid) : Action :=
  let q := Minimal.request i.caller owner s i.data i.budget
  ⟨⟨i.caller,.external,Minimal.entry.selector,i.data,i.budget,4096,false⟩,Minimal.entry,
    MeteredABI.expected q,MeteredABI.constructed q⟩

theorem minimal (typed : MeteredABI.validate table) (entries : table.map Prod.fst = [Minimal.entry])
    (addr : owner < 2^251) (store : ∀ kv ∈ s.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus)
    (calls : List Paid) :
    run Minimal.contract table owner s (calls.map (Paid.action owner s)) = some s := by
  induction calls with
  | nil => rfl
  | cons i rest ih =>
    have ok := Minimal.complete i.caller owner s i.data i.budget
      ((Minimal.valid_iff ..).mpr ⟨i.callerFits,addr,i.gasFits,store⟩)
      i.funded i.gasFits i.spanFits rfl
    have step : one Minimal.contract table owner s (i.action owner s) := by
      obtain ⟨closed,frame⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨closed,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨typed,decide_eq_true entries.symm⟩,frame⟩⟩
    rw [List.map_cons,run,if_pos step]
    exact ih

#print axioms fromEvidence_request
#print axioms sound
#print axioms reached
#print axioms settlement
#print axioms preserves
#print axioms inert
#print axioms atIndex
#print axioms readback
#print axioms minimal
end MeteredHistory
