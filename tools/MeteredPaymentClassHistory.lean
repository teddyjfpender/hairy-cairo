import MeteredPaymentClassProgress

/-! A mixed Payment history keeps the deployment separate from calls on
the installed policy. Every row is replayed at its actual point in the
history. Erasing observations is justified by balances_all, even on panic. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host HairyCairoSpec.Host.Payment
open MeteredHistory MeteredPayment.Progress MeteredPayment.History

namespace MeteredPayment.API

abbrev Row := Message × Reply

def emitted (r : Row) := r.1.action r.2

def payments (rows : List Row) : List Action :=
  rows.filterMap fun r => match r.1.method with
    | .transferFrom _ => some (emitted r)
    | _ => none

/-- The checker never silently filters an unsupported message. Only already
installed accounts enter here. A second constructor cannot reset a grant. -/
def replayLive (cls : Class) (table : Dispatch) (owner : Nat) (s : World) (rows : List Row) :=
  if rows.all (fun r => r.1.method.live && r.1.method.typed) then
    run cls table owner s (rows.map emitted)
  else none

/-- A property at every call, indexed by its actual incoming state. -/
def Each (P : Message → World → Reply → Prop) : World → List Row → Prop
  | _, [] => True
  | s, (m,a)::rs => P m s a ∧ Each P a.result.after rs

variable {P : Message → World → Reply → Prop} {cls : Class} {table : Dispatch} {owner : Nat}
  {s t : World} {m : Message} {a : Reply} {rows : List Row}

/-- Multiple equal payments are not collapsed. The prefix specifies which
occurrence is being audited, including any intermediate reverted calls. -/
theorem Each.after_prefix {before rest : List Row} (h : Each P s (before ++ (m,a)::rest)) :
    P m (before.foldl (fun _ r => r.2.result.after) s) a := by
  induction before generalizing s with
  | nil => exact h.1
  | cons x xs ih => exact ih h.2

private theorem live_step (runRows : replayLive cls table owner s ((m,a)::rows) = some t) :
    m.method.live ∧ m.accept cls table owner s a ∧
    replayLive cls table owner a.result.after rows = some t := by
  simp only [replayLive,List.all_cons,Bool.and_eq_true,List.map_cons,run] at runRows
  split at runRows <;> try contradiction
  rename_i shape
  split at runRows <;> try contradiction
  rename_i ok
  refine ⟨shape.1.1,Bool.and_eq_true_iff.mpr ⟨shape.1.2,ok⟩,?_⟩
  unfold replayLive
  rw [if_pos shape.2]
  exact runRows

private theorem readOnly (h : Safe m s a) (getter : m.method = .balances) : a.result.after = s := by
  cases tag : a.result.outcome.panic with
  | false => simpa only [Message.next,getter] using (h.success tag).2.1
  | true => exact h.rollback tag

/-- Erasure preserves the exact committed sparse world, not just the three read values. -/
theorem Rules.erase_reads (rules : Rules cls table) (h : replayLive cls table owner s rows = some t) :
    Transfers (payments rows) ∧ run cls table owner s (payments rows) = some t := by
  induction rows generalizing s with
  | nil => exact ⟨by simp [Transfers,payments],h⟩
  | cons x xs ih =>
    obtain ⟨⟨c,g,l,method⟩,reply⟩ := x
    obtain ⟨live,checked,tail⟩ := live_step h
    obtain ⟨shape,ran⟩ := ih tail
    cases method with
    | deploy => contradiction
    | balances =>
      have unchanged := readOnly (rules.safe checked) rfl
      rw [unchanged] at ran
      exact ⟨shape,ran⟩
    | transferFrom n =>
      refine ⟨?_,?_⟩
      · intro a mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨rfl,Felt.ofNat n,rfl⟩
        · exact shape _ later
      · have next := (Bool.and_eq_true_iff.mp checked).2
        simp only [payments,List.filterMap_cons,emitted] at ran ⊢
        rw [run,if_pos next]
        exact ran

/-- Every read can be audited against its actual prefix. No funding
hypothesis is needed for arbitrary checked responses. -/
structure Audited (cls : Class) (table : Dispatch) (owner : Nat)
    (s : World) (rows : List Row) (t : World) : Prop where
  executed : run cls table owner s (rows.map emitted) = some t
  each : Each (fun m state a =>
    Healthy state ∧ m.accept cls table owner state a ∧ Safe m state a) s rows
  healthy : Healthy t
  settlement : Settled s t (credited (payments rows))

private theorem kept (ok : Healthy s) (live : m.method.live) (h : Safe m s a) :
    Healthy a.result.after := by
  cases tag : a.result.outcome.panic with
  | true => rwa [h.rollback tag]
  | false =>
    rw [(h.success tag).2.1]
    unfold Message.next
    split <;> first | exact ok | exact preserved ok _ | simp_all [Method.live]

theorem Rules.audit (rules : Rules cls table) (valid : Healthy s)
    (h : replayLive cls table owner s rows = some t) : Audited cls table owner s rows t := by
  obtain ⟨shape,ran⟩ := rules.erase_reads h
  refine ⟨?_,?_,healthy_after rules.transfer valid shape ran,all_histories rules.transfer shape ran⟩
  · unfold replayLive at h
    split at h <;> first | exact h | contradiction
  · clear ran shape
    induction rows generalizing s with
    | nil => trivial
    | cons r rs ih =>
      obtain ⟨m,a⟩ := r
      obtain ⟨live,step,tail⟩ := live_step h
      have safe := rules.safe step
      exact ⟨⟨valid,step,safe⟩,ih (kept valid live safe) tail⟩

/-- Fixed public messages and tags determine the entire committed world.
Private memory, gas and panic words are not fixed by this theorem. -/
def observed (r : Row) := (r.1,r.2.result.outcome.panic)

theorem Rules.same_state (rules : Rules cls table) {other : List Row} {u : World}
    (left : replayLive cls table owner s rows = some t)
    (right : replayLive cls table owner s other = some u)
    (tags : rows.map observed = other.map observed) : t = u := by
  induction rows generalizing s other with
  | nil =>
    cases other with
    | nil => exact Option.some.inj (left.symm.trans right)
    | cons => contradiction
  | cons x xs ih =>
    cases other with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨m,a⟩ := x
      obtain ⟨n,b⟩ := y
      simp only [List.map_cons,List.cons.injEq,observed,Prod.mk.injEq] at tags
      obtain ⟨⟨rfl,tag⟩,rest⟩ := tags
      obtain ⟨_,step,suffix⟩ := live_step left
      obtain ⟨_,step',suffix'⟩ := live_step right
      have eq := ((rules.safe step).agree (rules.safe step') tag).1
      rw [eq] at suffix
      exact ih suffix suffix' rest

#print axioms Each.after_prefix
#print axioms Rules.erase_reads
#print axioms Rules.audit
#print axioms Rules.same_state
end MeteredPayment.API
