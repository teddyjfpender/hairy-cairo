import HairyCairoSpec.Improve.Values

/-!
# What a program can ask the host

A run stays in a set of statements that has the first one and with each statement all those that it can
lead to. So every request to the host comes from an operation of this set. The theorems hold for
every meaning of the operations, for honest and dishonest provers, for all hosts, prices and
budgets, and for a run that has not ended.
-/

namespace HairyCairoSpec.Improve.Reach

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Lts Row Listing)

variable {V : Type}

/-- Where the statement `i` can lead. A return leads back to a statement after a call, and the call
has that one here. -/
def leads (i : Nat) : Row → List Nat
  | .op _ _ _ brs => brs.map (·.1)
  | .call entry .. => [entry, i + 1]
  | .ret _ => []
  | .skip to => [to]

/-- The statements of `S` only lead to statements of `S`. -/
def Closed (p : Listing) (S : Nat → Prop) : Prop :=
  ∀ i r, S i → p.rows[i]? = some r → ∀ j ∈ leads i r, S j

/-- Here and in all suspended callers, the next statement is in `S`. -/
def Within (S : Nat → Prop) (s : State V) : Prop := S s.pc ∧ ∀ f ∈ s.stack, S f.pc

/-- The request `q` comes from an operation in `S`. -/
def Asked (M : Model V) (p : Listing) (S : Nat → Prop) (q : Request) : Prop :=
  ∃ i lib site args brs request reply vs, S i ∧ p.rows[i]? = some (.op lib site args brs) ∧
    M lib = some (.ask request reply) ∧ request vs = some (q.selector, q.args)

variable {M : Model V} {decode : List V → Ending} {m : Mode} {host : EndToEnd.Env Request Reply}
  {price : Nat → Nat} {p : Listing} {S : Nat → Prop}

theorem step_within (closed : Closed p S) {s t : State V} {e : List Mark}
    (h : Step M m host price p s e t) (w : Within S s) : Within S t := by
  obtain ⟨here, above⟩ := w
  cases h with
  | op row _ _ _ br _ =>
    exact ⟨closed _ _ here row _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? br, rfl⟩), above⟩
  | call row _ _ =>
    refine ⟨closed _ _ here row _ (by simp [leads]), fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact closed _ _ here row _ (by simp [leads])
    · exact above f hf
  | ret _ _ st _ =>
    rw [st] at above
    exact ⟨above _ (List.mem_cons_self ..), fun f hf => above f (List.mem_cons_of_mem _ hf)⟩
  | skip row => exact ⟨closed _ _ here row _ (by simp [leads]), above⟩

theorem step_asked {s t : State V} {e : List Mark} (h : Step M m host price p s e t)
    (w : Within S s) {q : Request} {r : Reply} (asks : .ask q r ∈ e) : Asked M p S q := by
  cases h with
  | op row act _ does _ _ =>
    cases does with
    | ask req _ _ =>
      cases List.mem_singleton.mp asks
      exact ⟨_, _, _, _, _, _, _, _, w.1, row, act, req⟩
    | short _ => cases List.mem_singleton.mp asks
    | _ => cases asks
  | _ => cases asks

/-- **Every request of a run comes from an operation in the closed set where the run starts.** -/
theorem asked_within (closed : Closed p S) {n : Nat} {s t : State V} {es : List Mark}
    (run : (values M decode m host price p).Steps n s es t) (w : Within S s) {q : Request}
    {r : Reply} (asks : .ask q r ∈ es) : Asked M p S q := by
  induction run with
  | refl => cases asks
  | cons a _ ih =>
    rcases List.mem_append.mp asks with h | h
    · exact step_asked a w h
    · exact ih (step_within closed a w) h

/-! ## A check -/

/-- The statements marked in `inside`. -/
def Marked (inside : Array Bool) (i : Nat) : Prop := inside[i]? = some true

/-- The marked statements only lead to marked ones. -/
def closed (p : Listing) (inside : Array Bool) : Bool :=
  (List.range p.rows.size).all fun i => inside[i]? != some true ||
    match p.rows[i]? with
    | some r => (leads i r).all fun j => inside[j]? == some true
    | none => true

theorem closed_sound {inside : Array Bool} (h : closed p inside = true) :
    Closed p (Marked inside) := by
  intro i r hi hr j hj
  have := List.all_eq_true.mp h i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hr).1)
  rw [show inside[i]? = some true from hi, hr] at this
  simp only [bne_self_eq_false, Bool.false_or] at this
  exact beq_iff_eq.mp (List.all_eq_true.mp this j hj)

end HairyCairoSpec.Improve.Reach
