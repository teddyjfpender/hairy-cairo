import MeteredPaymentKernelReturn

/-! Only validated CALL, jump, AP-reservation and JNZ transitions proceed.
Both conditional successors are obligations, except when a stored one
already prevents the zero successor. Negative CALL offsets use the field. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredExit MeteredPayment
namespace MeteredPaymentKernel

variable {q : Class} {t : Flow.Goal} {s : State} {n : Nat} {i : DecodedInstruction}
  {kids : List State}

def here (s : State) (i : DecodedInstruction) := source (position s) i = some (.cell ⟨0,s.pc+1⟩)
instance (s : State) (i : DecodedInstruction) : Decidable (here s i) := by
  unfold here
  infer_instance

def allowsCall (s : State) (i : DecodedInstruction) :=
  decide (Local s i s.ap (s.ap+1) ∧ here s i ∧ Uses i .op1 .call .apPlus2 .add2 .jumpRel ∧ i.size=2)

def plus (x y : Nat) := (Fin.ofNat feltModulus x + Felt.ofNat y).val

def inward (s : State) (k : Nat) : State :=
  ⟨plus s.pc k,s.ap+2,s.ap+2,(s.pc+2,s.f)::s.ks,s.fs⟩

theorem valid_call (h : Decoded q s i) (sz : s.pc + 1 < (code q).size)
    (op : i.opcode = .call) (ok : allowsCall s i)
    (below : (inward s (nextWord q s.pc)).Valid q t n) :
    s.Valid q t (n+1) := by
  obtain ⟨win,src,how,size⟩ := of_decide_eq_true ok
  rw [State.Valid,Flow.prove]
  unfold_payment_reader MeteredPayment.Flow.inspect
  simp only [h.op,op]
  unfold_payment_reader MeteredPayment.Flow.enter
  refine gate (h.view win) ?_
  intro _
  apply gate
  · apply okOf
    rw [h.op]
    exact src
  intro _
  refine gate (literal sz) ?_
  intro _
  apply gate
  · apply okOf
    rw [h.op]
    exact how
  intro _
  apply gate
  · apply okOf
    rw [h.op]
    exact size
  intro _
  refine gate below ?_
  intro _
  rfl

def allowsJump (s : State) (i : DecodedInstruction) (k : Nat) :=
  decide (Local s i (s.f-1) (s.f-1) ∧ here s i ∧
    Uses i .op1 .nop .regular .regular .jumpRel ∧ plus s.pc k = s.pc+k)

theorem valid_jump (h : Decoded q s i) (sz : s.pc + 1 < (code q).size)
    (op : i.opcode = .nop) (how : i.pcUpdate = .jumpRel) (ok : allowsJump s i (nextWord q s.pc))
    (below : State.Valid {s with pc := s.pc+nextWord q s.pc} q t n) :
    s.Valid q t (n+1) := by
  obtain ⟨win,src,uses,offset⟩ := of_decide_eq_true ok
  rw [State.Valid,Flow.prove]
  unfold_payment_reader MeteredPayment.Flow.inspect
  simp only [h.op,op,how]
  apply gate
  · unfold jump
    refine gate (h.view win) ?_
    intro _
    apply gate
    · apply okOf
      rw [h.op]
      exact src
    intro _
    refine gate (literal sz) ?_
    intro _
    apply gate
    · apply okOf
      rw [h.op]
      exact uses
    intro _
    refine gate (okOf offset) ?_
    intro _
    rfl
  intro _
  refine gate below ?_
  intro _
  rfl

def allowsSpace (s : State) (i : DecodedInstruction) (k : Nat) :=
  decide (Local s i (s.f-1) (s.f-1) ∧ here s i ∧
    Uses i .op1 .nop .regular .add .regular ∧ i.size = 2 ∧ plus s.ap k = s.ap+k)

theorem valid_space (h : Decoded q s i) (sz : s.pc + 1 < (code q).size)
    (op : i.opcode = .nop) (how : i.pcUpdate = .regular) (ok : allowsSpace s i (nextWord q s.pc))
    (below : State.Valid {s with pc := s.pc+2, ap:= s.ap+nextWord q s.pc} q t n) :
    s.Valid q t (n+1) := by
  obtain ⟨win,src,uses,size,offset⟩ := of_decide_eq_true ok
  rw [State.Valid,Flow.prove]
  unfold_payment_reader MeteredPayment.Flow.inspect
  simp only [h.op,op,how]
  apply gate
  · unfold space
    refine gate (h.view win) ?_
    intro _
    apply gate
    · apply okOf
      rw [h.op]
      exact src
    intro _
    refine gate (literal sz) ?_
    intro _
    apply gate
    · apply okOf
      rw [h.op]
      exact uses
    intro _
    apply gate
    · apply okOf
      rw [h.op]
      exact size
    intro _
    refine gate (okOf offset) ?_
    intro _
    rfl
  intro _
  refine gate below ?_
  intro _
  rfl

def incr (s : State) (i : DecodedInstruction) := s.ap + (i.apUpdate == .add1).toNat

def allowsBranch (s : State) (i : DecodedInstruction) (k : Nat) :=
  decide (Local s i (atOffset s i) (baseOffset s i) ∧ here s i ∧
    Uses i .unconstrained .nop .regular (if i.apUpdate == .add1 then .add1 else .regular) .jnz ∧
    i.size = 2 ∧ plus s.pc k = s.pc+k)

def branchA (s : State) (i : DecodedInstruction) (k : Nat) : State :=
  {s with pc:=s.pc+k,ap:=incr s i}
def branchB (s : State) (i : DecodedInstruction) : State :=
  {s with pc:=s.pc+2,ap:=incr s i,fs:= .lit (atOffset s i) 0 :: s.fs}

theorem valid_branch (h : Decoded q s i) (sz : s.pc + 1 < (code q).size)
    (op : i.opcode = .nop) (how : i.pcUpdate = .jnz) (ok : allowsBranch s i (nextWord q s.pc))
    (taken : (branchA s i (nextWord q s.pc)).Valid q t n)
    (fall : Fact.lit (atOffset s i) 1 ∉ s.fs → (branchB s i).Valid q t n) :
    s.Valid q t (n+1) := by
  obtain ⟨win,src,uses,size,offset⟩ := of_decide_eq_true ok
  rw [State.Valid,Flow.prove]
  unfold_payment_reader MeteredPayment.Flow.inspect
  simp only [h.op,op,how]
  unfold_payment_reader MeteredPayment.Flow.branch
  have eq := h.op
  subst i
  refine gate (h.view win) ?_
  intro _
  refine gate (okOf src) ?_
  intro _
  refine gate (literal sz) ?_
  intro _
  refine gate (okOf uses) ?_
  intro _
  refine gate (okOf size) ?_
  intro _
  refine gate (okOf offset) ?_
  intro _
  refine gate taken ?_
  intro _
  apply gate
  · split
    · rfl
    · exact fall (by assumption)
  intro _
  rfl

#print axioms valid_call
#print axioms valid_jump
#print axioms valid_space
#print axioms valid_branch
end MeteredPaymentKernel
