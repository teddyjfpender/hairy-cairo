import MeteredPaymentKernelBranch

/-! Recover exactly the ASSERT_EQ fact accepted by MeteredPaymentEquation.
A normal edge adds the fact to the stack transcript. The impossible edge
is closed by the original noSuccessor test. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredExit MeteredPayment
namespace MeteredPaymentKernel

variable {q : Class} {t : Flow.Goal} {s : State} {n : Nat} {i : DecodedInstruction}

def oneOf {α : Type} (r : Option α) (p : α → Prop) := ∃ a, r=some a ∧ p a

theorem pass {P : Prop} {a : Type} {x : Test P} {f : PLift P → Option a} {prop : a → Prop}
    (ok : x.isSome) (k : ∀ h : P, oneOf (f ⟨h⟩) prop) : oneOf (x >>= f) prop := by
  rcases x with _|⟨h⟩
  · contradiction
  · exact k h.down

theorem choose {α β : Type} {x : Option α} {f : α → Option β} {prop : α → Prop}
    (has : oneOf x prop) (k : ∀ a, prop a → (f a).isSome) : (x >>= f).isSome := by
  obtain ⟨a,rfl,ok⟩ := has
  exact k a ok

def direct (s : State) (i : DecodedInstruction) :=
  ((Int.ofNat (if i.op1Addr == .ap then s.ap else s.f)) + i.off2).toNat

def equation (s : State) (i : DecodedInstruction) (k : Nat) : Fact :=
  let d := atOffset s i
  let x := baseOffset s i
  if i.res == .mul then .scale d x k
  else if i.op1Addr = .op0 then .load d x i.off2.toNat
  else if i.op1Addr = .imm then
    if i.res == .add then .plus d x k else .lit d k
  else if i.res == .add then .sum d x (direct s i) else .copy d (direct s i)

def encoded (s : State) (i : DecodedInstruction) :=
  decide (Local s i (atOffset s i) (baseOffset s i) ∧
    Uses i i.res .assertEq .regular (if i.apUpdate == .add1 then .add1 else .regular) .regular) &&
  if i.res == .mul then
    decide ((i.opcode = .assertEq ∧ i.res = .mul) ∧ here s i)
  else
    decide (i.opcode = .assertEq ∧ i.res = (if i.res == .add then .add else .op1)) &&
    if i.op1Addr = .op0 then decide (i.off2 = Int.ofNat i.off2.toNat ∧ (i.res == .add) = false)
    else if i.op1Addr = .imm then decide (here s i)
    else decide (source (position s) i = some (.cell ⟨1,direct s i⟩))

def recordAt (q : Class) (s : State) (i : DecodedInstruction) :=
  if i.res == .mul then scaled q s.pc s.ap s.f else asserted q s.pc s.ap s.f

theorem record_ok (h : Decoded q s i) (sz : s.pc + 1 < (code q).size) (ok : encoded s i) :
    oneOf (recordAt q s i) (fun row => row.fact = equation s i (nextWord q s.pc)) := by
  have eq := h.op
  subst i
  unfold encoded at ok
  obtain ⟨base,form⟩ := Bool.and_eq_true_iff.mp ok
  have win := h.view (of_decide_eq_true base).1
  unfold recordAt equation
  split
  · rename_i mul
    rw [if_pos mul] at form
    obtain ⟨operation,address⟩ := of_decide_eq_true form
    unfold scaled
    refine pass win ?_
    intro _
    refine pass (okOf operation) ?_
    intro _
    refine pass (okOf address) ?_
    intro _
    refine pass (literal sz) ?_
    intro _
    exact ⟨_,rfl,rfl⟩
  · rename_i notMul
    rw [if_neg notMul] at form
    obtain ⟨mode,operand⟩ := Bool.and_eq_true_iff.mp form
    unfold asserted
    refine pass win ?_
    intro _
    refine pass (okOf (of_decide_eq_true mode)) ?_
    intro _
    dsimp only
    unfold_payment_reader MeteredPayment.operand
    dsimp only
    by_cases indirect : (opcode (code q) s.pc).op1Addr = .op0
    · rw [dif_pos indirect]
      rw [if_pos indirect] at operand
      obtain ⟨off,plain⟩ := of_decide_eq_true operand
      rw [bind_assoc]
      refine pass (okOf off) ?_
      intro _
      dsimp only
      rw [bind_assoc]
      refine pass (okOf plain) ?_
      intro _
      rw [if_pos indirect]
      exact ⟨_,rfl,rfl⟩
    rw [dif_neg indirect]
    rw [if_neg indirect] at operand
    simp only [pure_bind]
    by_cases absolute : (opcode (code q) s.pc).op1Addr = .imm
    · rw [dif_pos absolute]
      rw [if_pos absolute] at operand
      rw [bind_assoc]
      refine pass (okOf (of_decide_eq_true operand)) ?_
      intro _
      dsimp only
      rw [bind_assoc]
      refine pass (literal sz) ?_
      intro _
      rw [if_neg indirect,if_pos absolute]
      exact ⟨_,rfl,rfl⟩
    rw [dif_neg absolute]
    rw [if_neg absolute] at operand
    rw [bind_assoc]
    refine pass (okOf (of_decide_eq_true operand)) ?_
    intro _
    rw [if_neg indirect,if_neg absolute]
    exact ⟨_,rfl,rfl⟩

def lift (s : State) (i : DecodedInstruction) (k : Nat) : State :=
  {s with pc := s.pc + i.size, ap := incr s i, fs := equation s i k :: s.fs}

def trap (s : State) := Fact.plus (s.f-1) (s.f-1) 1

theorem valid_equation (h : Decoded q s i) (sz : s.pc+1 < (code q).size)
    (op : i.opcode = .assertEq) (ok : encoded s i)
    (below : equation s i (nextWord q s.pc) ≠ trap s → (lift s i (nextWord q s.pc)).Valid q t n) :
    s.Valid q t (n+1) := by
  rw [State.Valid,Flow.prove]
  unfold_payment_reader MeteredPayment.Flow.inspect
  simp only [h.op,op]
  unfold_payment_reader MeteredPayment.Flow.eqStep
  have eq := h.op
  subst i
  obtain ⟨win,how⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  apply gate
  · unfold assertion
    refine gate (h.view win) ?_
    intro _
    refine gate (okOf how) ?_
    intro _
    refine gate (okOf rfl) ?_
    intro _
    rfl
  intro _
  have present := record_ok h sz ok
  unfold recordAt at present
  dsimp only
  split <;> (
    first | rw [if_pos (by assumption)] at present | rw [if_neg (by assumption)] at present
    refine choose present ?_
    intro row step
    split
    · rfl
    · rename_i safe
      have good := below (fun bad => safe (step.trans bad))
      apply gate
      · rw [step]
        exact good
      intro _
      rfl)

#print axioms pass
#print axioms choose
#print axioms record_ok
#print axioms valid_equation
end MeteredPaymentKernel
