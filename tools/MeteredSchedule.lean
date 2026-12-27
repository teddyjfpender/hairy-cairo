import MeteredHistory

/-! Lift an exact metered receipt law to any finite sequence of public
requests. The model computes receipts without using private traces.
The other side of the equivalence is the existing history checker. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredHistory

namespace MeteredSchedule

structure Call where
  input : Input
  entry : Entry
  result : World → Receipt

def Call.fits (c : Call) (s : World) : Prop :=
  10000 ≤ c.input.budget ∧ (c.result s).steps ≤ c.input.limit

/-- Local proof obligations. The no-edge condition excludes an unpaired
successful child call. Refused calls can have an explicit failure reply. -/
structure Exact (cls : Class) (table : Table) (owner : Nat) (P : World → Prop)
    (c : Call) : Prop where
  receipt : ∀ s, P s → ∀ r, (∃ w, MeteredABI.accepts table
    (c.input.request cls owner s) c.entry r w) ↔ c.fits s ∧ r = c.result s
  localOps : ∀ s, P s → ((c.result s).ops.filter Op.edge).isEmpty
  preserves : ∀ s, P s → P (c.result s).after
  rollback : ∀ s, P s → (c.result s).outcome.panic = true → (c.result s).after = s

/-- Only public invocation data is compared here. No result, trace or
invariant check is smuggled into the request correspondence. -/
def aligns : List Call → List Action → Prop
  | [], [] => True
  | c :: cs, a :: actions =>
    c.input = a.input ∧ c.entry = a.entry ∧ aligns cs actions
  | _, _ => False

def observed (cls : Class) (table : Table) (owner : Nat) (s : World)
    (cs : List Call) (rs : List Receipt) (t : World) : Prop :=
  ∃ actions, aligns cs actions ∧ actions.map Action.result = rs ∧
    MeteredHistory.run cls table owner s actions = some t

/-- A denied admission or an insufficient step limit blocks the history.
A panic is a receipt and the following call sees the rolled-back state. -/
def model : World → List Call → Option (List Receipt × World)
  | s, [] => some ([],s)
  | s, c :: cs =>
    if 10000 ≤ c.input.budget ∧ (c.result s).steps ≤ c.input.limit then
      (model (c.result s).after cs).map fun pair => (c.result s :: pair.1, pair.2)
    else none

variable {cls : Class} {table : Table} {owner : Nat} {P : World → Prop}
  {s t : World} {c : Call} {cs : List Call} {rs : List Receipt}

theorem model_cons : model s (c :: cs) = some (rs,t) ↔
    c.fits s ∧ ∃ rest, rs = c.result s :: rest ∧ model (c.result s).after cs = some (rest,t) := by
  rw [model]
  split
  · rename_i h
    cases e : model (c.result s).after cs with
    | none => simp
    | some pair =>
      rcases pair with ⟨xs,u⟩
      simp [Call.fits,h,eq_comm]
  · rename_i h
    simp [Call.fits,h]

theorem observed_cons (law : Exact cls table owner P c) (valid : P s) :
    observed cls table owner s (c :: cs) rs t ↔
    c.fits s ∧ ∃ rest, rs = c.result s :: rest ∧
      observed cls table owner (c.result s).after cs rest t := by
  constructor
  · rintro ⟨_ | ⟨⟨i,e,r,w⟩,tail⟩,agree,results,run⟩
    · exact False.elim agree
    obtain ⟨rfl,rfl,tailOk⟩ : c.input = i ∧ c.entry = e ∧ aligns cs tail := agree
    rw [MeteredHistory.run] at run
    split at run
    · rename_i ok
      obtain ⟨fits,eq⟩ := (law.receipt s valid r).mp ⟨w,(Bool.and_eq_true_iff.mp ok).2⟩
      subst r
      exact ⟨fits,_,results.symm,tail,tailOk,rfl,run⟩
    · contradiction
  · rintro ⟨fits,rest,rfl,tail,tailOk,results,run⟩
    obtain ⟨w,ok⟩ := (law.receipt s valid _).mpr ⟨fits,rfl⟩
    let a : Action := ⟨c.input,c.entry,c.result s,w⟩
    have accepts : one cls table owner s a := Bool.and_eq_true_iff.mpr ⟨law.localOps s valid,ok⟩
    refine ⟨a :: tail,⟨rfl,rfl,tailOk⟩,congrArg (List.cons _) results,?_⟩
    rw [MeteredHistory.run,if_pos accepts]
    exact run

/-- For any list of proved entries, construct an accepted history for
every model result. Conversely, recover *all* public receipts and the
final state from any accepted history, with the invariant at every prefix. -/
theorem history (laws : ∀ c ∈ cs, Exact cls table owner P c) (valid : P s) :
    observed cls table owner s cs rs t ↔ model s cs = some (rs,t) := by
  induction cs generalizing s rs with
  | nil =>
    constructor
    · rintro ⟨_ | ⟨a,tail⟩,agree,results,run⟩
      · have eq : s = t := Option.some.inj run
        subst t
        exact congrArg (fun xs => some (xs,s)) results
      · exact False.elim agree
    · intro eq
      obtain ⟨rfl,rfl⟩ : [] = rs ∧ s = t := Prod.mk.inj (Option.some.inj eq)
      exact ⟨[],True.intro,rfl,rfl⟩
  | cons c cs ih =>
    have law := laws c (by simp)
    have tail := fun x hx => laws x (List.mem_cons_of_mem c hx)
    rw [observed_cons law valid,model_cons]
    exact and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => ih tail (law.preserves s valid)

theorem invariant (laws : ∀ c ∈ cs, Exact cls table owner P c) (valid : P s)
    (ok : observed cls table owner s cs rs t) : P t := by
  induction cs generalizing s rs with
  | nil =>
    have reached := (history laws valid).mp ok
    have h : s = t := congrArg Prod.snd (Option.some.inj reached)
    exact h ▸ valid
  | cons c cs ih =>
    have law := laws c (by simp)
    obtain ⟨_,_,_,rest⟩ := (observed_cons law valid).mp ok
    exact ih (fun x hx => laws x (List.mem_cons_of_mem c hx)) (law.preserves s valid) rest

#print axioms model_cons
#print axioms observed_cons
#print axioms history
#print axioms invariant
end MeteredSchedule
