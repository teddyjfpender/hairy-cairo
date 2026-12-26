import MeteredPaymentKernelState

/-! A return either resumes the saved continuation or discharges the
original successful-exit facts. A proven panic tag rules out success. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredExit MeteredPayment
namespace MeteredPaymentKernel

theorem gate {P : Prop} {a : Type} {x : Test P} {f : PLift P → Option a}
    (ok : x.isSome) (k : ∀ h : P, (f ⟨h⟩).isSome) : (x >>= f).isSome := by
  rcases x with _|⟨h⟩
  · contradiction
  · exact k h.down

theorem okOf {P : Prop} [Decidable P] (h : P) : (ensure P).isSome := by
  simp [ensure,h]

def ret (s : State) (i : DecodedInstruction) :=
  decide (Local s i (s.f-2) (s.f-2+1) ∧
    source (position s) i = some (.cell ⟨1,s.f-2+1⟩) ∧
    Uses i .op1 .ret .dst .regular .jump)

def done (s : State) (t : Flow.Goal) :=
  decide (Fact.lit (s.ap-3) 1 ∈ s.fs) ||
    (s.ap == t.top && Flow.covers s.fs t.common && (Flow.covers s.fs t.left || Flow.covers s.fs t.right))

def retKids (s : State) (t : Flow.Goal) : Option (List State) :=
  match s.ks with
  | [] => if done s t then some [] else none
  | (k,b)::tail => some [⟨k,s.ap,b,tail,s.fs⟩]

variable {q : Class} {t : Flow.Goal} {s : State} {n : Nat} {i : DecodedInstruction}
  {kids : List State}

theorem checkReturn (h : Decoded q s i) (ok : ret s i) :
    (back q s.pc s.ap s.f (s.f-2)).isSome := by
  obtain ⟨win,src,how⟩ := of_decide_eq_true ok
  unfold back
  refine gate (h.view win) ?_
  intro _
  apply gate
  · apply okOf
    rw [h.op]
    exact src
  intro _
  apply gate
  · apply okOf
    rw [h.op]
    exact how
  intro _
  rfl

theorem return_valid (h : Decoded q s i) (op : i.opcode = .ret)
    (ok : ret s i) (path : retKids s t = some kids) (below : ∀ c ∈ kids, State.Valid c q t n) :
    State.Valid s q t (n+1) := by
  rw [State.Valid,Flow.prove]
  unfold_payment_reader MeteredPayment.Flow.inspect
  simp only [h.op,op]
  unfold_payment_reader MeteredPayment.Flow.unwind
  refine gate (checkReturn h ok) ?_
  intro _
  unfold retKids at path
  cases hk : s.ks with
  | nil =>
    rw [hk] at path
    have complete : done s t := by
      by_contra bad
      simp [bad] at path
    apply gate
    · unfold_payment_reader MeteredPayment.Flow.discharge
      by_cases bad : Fact.lit (s.ap-3) 1 ∈ s.fs
      · rw [dif_pos bad]
        rfl
      rw [dif_neg bad]
      simp only [done,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at complete
      obtain ⟨⟨eq,all⟩,choice⟩ := complete.resolve_left bad
      refine gate (okOf eq) ?_
      intro _
      refine gate (okOf all) ?_
      intro _
      dsimp only
      by_cases no : Flow.covers s.fs t.left = true
      · rw [dif_pos no]
        rfl
      · rw [dif_neg no]
        refine gate (okOf (choice.resolve_left no)) ?_
        intro _
        rfl
    · intro _; rfl
  | cons pair tail =>
    obtain ⟨k,b⟩ := pair
    simp only [hk,Option.some.injEq] at path
    subst kids
    refine gate (below _ List.mem_cons_self) ?_
    intro _
    rfl

#print axioms gate
#print axioms okOf
#print axioms checkReturn
#print axioms return_valid
end MeteredPaymentKernel
