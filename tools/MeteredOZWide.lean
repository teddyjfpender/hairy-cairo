import MeteredOZWideProgress
import MeteredOZWidePolicy

/-! The application-level theorem on full u256 values. A failure in the
ledger has a checked metered execution. Different admitted witnesses can
never turn it into a successful commit. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors positions)

namespace MeteredOZ.Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {a : Actors} {q : Query} {table : Table} {cls : Class} {xs : Index}

def Ledger (a : Actors) (q : Query) (t : World) : Prop :=
  let allowance := amountAt q.before a.authority
  amountAt t a.source + q.amount.value = amountAt q.before a.source ∧
  amountAt t a.sink = amountAt q.before a.sink + q.amount.value ∧
  if q.delegated ∧ allowance ≠ 2^256-1 then
    amountAt t a.authority + q.amount.value = allowance
  else amountAt t a.authority = allowance

private theorem credit_bound {s t : World} {src dst : Nat} {n : Amount}
    (paid : sendDecision s src dst n = some t) : amountAt t (balance dst) < 2^256 := by
  obtain ⟨_,_,_,_,_,bound,rfl⟩ := send_ok paid
  exact (set_here _ _ _).trans_lt bound

theorem ledger {t : World} (cls : Class) (apart : a.separate)
    (paid : (q.command a).decision q.before (q.request a cls).ctx.caller = some t) :
    Funded a q ∧ Ledger a q t := by
  obtain ⟨ap,bp,ab⟩ := positions apart
  rw [a.grant_key,a.from_key] at ap
  rw [a.grant_key,a.to_key] at bp
  rw [a.from_key,a.to_key] at ab
  unfold Funded Ledger
  rw [a.from_key,a.to_key,a.grant_key]
  by_cases delegated : q.delegated
  · have z : spendDecision q.before a.payer.val a.recipient.val a.spender.val q.amount = some t := by
      simpa only [Query.command,Query.request,delegated,↓reduceIte,Command.decision] using paid
    obtain ⟨enough,granted,_,both⟩ := spend_ledger z ap bp
    obtain ⟨left,right⟩ := both ab
    obtain ⟨_,_,sent⟩ := Option.bind_eq_some_iff.mp z
    have bound := credit_bound sent
    rw [right] at bound
    have max : maximum.value = 2^256-1 := by decide
    rw [max] at granted
    refine ⟨⟨fun _ => enough,?_,bound⟩,left,right,?_⟩
    · omega
    · split at granted
      · rename_i full
        rw [if_neg (fun h => h.2 full),full]
        exact granted
      · rename_i regular
        rw [if_pos ⟨delegated,regular⟩]
        exact granted
  · have z : sendDecision q.before a.payer.val a.recipient.val q.amount = some t := by
      simpa only [Query.command,Query.request,delegated,↓reduceIte,Command.decision] using paid
    obtain ⟨left,right⟩ := send_balances z ab
    have bound := credit_bound z
    rw [right] at bound
    refine ⟨⟨fun h => False.elim (delegated h),?_,bound⟩,left,right,?_⟩
    · omega
    · rw [if_neg (fun h => delegated h.1)]
      exact send_away z ap.symm bp.symm

theorem any_success (ok : certified table cls a xs) {r : Receipt} {w : Witness}
    (accepted : MeteredABI.accepts table (q.request a cls) (q.command a).entry r w)
    (paid : r.outcome.panic = false) :
    r.outcome.words = [1] ∧
    (q.command a).decision q.before (q.request a cls).ctx.caller = some r.after ∧
    Funded a q ∧ Ledger a q r.after := by
  obtain ⟨image,apart,_⟩ := static ok q
  obtain ⟨out,state⟩ := successful (q := q.request a cls) (c := q.command a)
    image rfl accepted paid
  exact ⟨out,state,ledger cls apart state⟩

theorem payable_iff (ok : certified table cls a xs) (valid : q.valid a) :
    (∃ r w, MeteredABI.accepts table (q.request a cls) (q.command a).entry r w ∧
      r.outcome.panic = false) ↔ Funded a q := by
  constructor
  · rintro ⟨r,w,received,paid⟩
    exact (any_success ok received paid).2.2.1
  · intro yes
    exact ⟨_,_,(progress ok valid).1,(funded_iff valid).mpr yes⟩

theorem refusal (ok : certified table cls a xs) (valid : q.valid a) (failed : ¬Funded a q) :
    let req := q.request a cls
    let ev := build cls a xs q
    MeteredABI.accepts table req (q.command a).entry ev.result ev.witness ∧
    ev.result.outcome = ⟨true,[failureWord a q]⟩ ∧ ev.result.after = q.before ∧
    ev.result.ops.filterMap Op.key = (q.branch a).writes a ∧
    ev.result.ops.filterMap topics = (q.branch a).events a ∧
    ∀ r w, MeteredABI.accepts table req (q.command a).entry r w →
      RolledBack req (q.command a) r w := by
  obtain ⟨image,apart,_⟩ := static ok q
  have no : (q.command a).decision q.before (q.request a cls).ctx.caller = none := by
    cases h : (q.command a).decision q.before (q.request a cls).ctx.caller with
    | none => rfl
    | some t => exact False.elim (failed (ledger cls apart h).1)
  have forced := fun r w h => denied (q := q.request a cls) (c := q.command a)
    (r := r) (w := w) image rfl h no
  obtain ⟨ev,_,out,_,_,_,attempts⟩ := progress ok valid
  have panic : (q.branch a).panic := by
    cases h : (q.branch a).panic
    · exact False.elim (failed ((funded_iff valid).mp h))
    · rfl
  rw [panic,failed_word valid failed] at out
  exact ⟨ev,out,(forced _ _ ev).2.1,attempts.1,attempts.2,forced⟩

theorem success (ok : certified table cls a xs) (valid : q.valid a) (paid : Funded a q) :
    let req := q.request a cls
    let ev := build cls a xs q
    MeteredABI.accepts table req (q.command a).entry ev.result ev.witness ∧
    ev.result.outcome.panic = false ∧ ev.result.outcome.words = [1] ∧
    Ledger a q ev.result.after ∧
    ∀ r w, MeteredABI.accepts table req (q.command a).entry r w →
      RolledBack req (q.command a) r w ∨
      (r.outcome.panic = false ∧ r.outcome.words = [1] ∧ r.after = ev.result.after) := by
  have accepted := (progress ok valid).1
  have yes : (build cls a xs q).result.outcome.panic = false := (funded_iff valid).mpr paid
  obtain ⟨out,state,_,law⟩ := any_success ok accepted yes
  refine ⟨accepted,yes,out,law,?_⟩
  intro r w other
  rcases all_witnesses (q := q.request a cls) (c := q.command a) (static ok q).1 rfl other with
    rollback | ⟨paid',words,after⟩
  · exact .inl rollback
  exact .inr ⟨paid',words,Option.some.inj (after.symm.trans state)⟩

#print axioms ledger
#print axioms any_success
#print axioms payable_iff
#print axioms refusal
#print axioms success
end MeteredOZ.Wide
