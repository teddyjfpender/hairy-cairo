import MeteredPaymentEntryFacts

/-! All accepted constructor executions. Success forces the three public
arguments to be in range, writes exactly those values and leaves all prior
events alone. No assumption that a competing execution uses the honest
address-splitting hints or the constructor produced by the progress proof. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace HairyCairoSpec.Host.Payment
open MeteredPayment.Progress

namespace MeteredPayment.Entries
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {q : Request} {r : Receipt} {w : Witness} {m : Store} {u y z : Felt}

private theorem arg (c : Certified q constructorEntry r w m) {i : Nat} {a : Felt}
    (present : q.args[i]? = some a) : m.read ⟨4,i⟩ = some (word a.val) := by
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp present
  have reduce : word q.args[i].val = .felt q.args[i] := by
    simp [word,Felt.ofNat,Nat.mod_eq_of_lt q.args[i].isLt]
  rw [reduce]
  apply c.execution.inputs ⟨⟨4,i⟩,.felt q.args[i]⟩
  refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
    (.inl (Array.mem_append.mpr (.inr ?_)))))))
  refine Array.mem_mapIdx.mpr ⟨i,by simpa using hi,?_⟩
  simp

private structure Inputs (m : Store) (u y z : Felt) : Prop where
  spender : slot m 10 = word u.val
  payer : slot m 19 = word y.val
  grant : slot m 24 = word z.val
  system : slot m 2 = ptr 3 0

private theorem inputs (c : Certified q constructorEntry r w m) (args : q.args = #[u,y,z])
    (top : w.fixture.final.ap = 51) (facts : All m createArgs) :
    Inputs m u y z ∧ r.stop = 21 ∧ r.outcome.words = [] := by
  have sys := slot_eq (inputFor c rfl 2 _ rfl)
  have start := slot_eq (inputFor c rfl 3 _ rfl)
  simp only [createArgs,head,Fact.Holds] at facts
  obtain ⟨a,b,d,e,f,last,lo,hi,_⟩ := facts
  rw [start] at a b
  rw [plusOne b] at d e
  rw [plusOne e] at f
  have system := slot_eq c.system
  have first := slot_eq c.start
  have final := slot_eq c.finish
  rw [top] at system first final
  rw [sys,system] at last
  have ends : w.lo = w.hi :=
    Value.relocatable.inj (first.symm.trans (lo.trans (hi.symm.trans final)))
  have count := c.span.2
  rw [ends] at count
  exact ⟨⟨fixed a (arg c (i := 0) (by rw [args]; rfl)),
          fixed d (arg c (i := 1) (by rw [args]; rfl)),
          fixed f (arg c (i := 2) (by rw [args]; rfl)),sys⟩,
         stop21 (r := r) last,List.length_eq_zero_iff.mp (by omega)⟩

private theorem types (c : Certified q constructorEntry r w m) (data : Inputs m u y z)
    (facts : All m createTypes) : u.val < 2^251 ∧ y.val < B ∧ z.val < B := by
  have rc := slot_eq (inputFor c rfl 0 _ rfl)
  have range := narrowFor c rfl
  simp only [createTypes,head,Fact.Holds] at facts
  obtain ⟨⟨coefficient,source,scaled⟩,sum,hi,lo,biased,bump,payer,grant,_⟩ := facts
  rw [rc] at hi lo bump payer grant
  obtain ⟨upper,hu⟩ := range 1 _ hi
  obtain ⟨lower,hl⟩ := range 2 _ lo
  obtain ⟨shift,hs⟩ := range 3 _ bump
  obtain ⟨py,hp⟩ := range 4 _ payer
  obtain ⟨amount,hg⟩ := range 5 _ grant
  refine ⟨?_,?_,?_⟩
  · have fits : lower.val + bias < feltModulus := by
      have bound : lower.val < B := lower.isLt
      have : B + bias < feltModulus := by decide
      omega
    rw [hl,hs] at biased
    have narrowLow : lower.val < limb := by
      have := val (small shift) fits (appendWord fits biased)
      have eq : bias + limb = B := by decide
      have lt : shift.val < B := shift.isLt
      omega
    have narrowUpper : upper.val * limb + lower.val < 2^251 := by
      have := upper.isLt
      unfold limb at *
      omega
    have same : coefficient = Felt.ofNat upper.val := Value.felt.inj (source.symm.trans hu)
    rw [same] at scaled
    have product : slot m 13 = word (upper.val * limb) := by
      rw [scaled]
      apply congrArg Value.felt
      apply Fin.ext
      simp only [Felt.ofNat,Fin.val_mul]
      exact (Nat.mul_mod ..).symm
    rw [data.spender,product,hl] at sum
    have enough : upper.val * limb + lower.val < feltModulus := narrowUpper.trans (by decide)
    rw [val u.isLt enough (appendWord enough sum)]
    exact narrowUpper
  · rw [val y.isLt (small py) (data.payer.symm.trans hp)]
    exact py.isLt
  · rw [val z.isLt (small amount) (data.grant.symm.trans hg)]
    exact amount.isLt

private theorem constructor_success (ok : covered q.cls) (args : q.args = #[u,y,z])
    (c : Certified q constructorEntry r w m) (success : r.outcome.panic = false) :
    u.val < 2^251 ∧ y.val < B ∧ z.val < B ∧ r.outcome.words = [] ∧
    r.after = ⟨(layout.grant,z.val)::(layout.payer,y.val)::(layout.spender,u.val)::q.before.cells,
      q.before.events⟩ ∧
    ∃ a b d, r.ops = [.write a layout.spender u.val,.write b layout.payer y.val,
      .write d layout.grant z.val] := by
  have target := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨top,common,_⟩ := path (g := createGoal) c rfl target success
  simp only [createGoal,append] at common
  obtain ⟨header,widths,first,second,third⟩ := common
  obtain ⟨data,stop,empty⟩ := inputs c args top header
  obtain ⟨spender,bal,grant⟩ := types c data widths
  have journal := c.journal
  rw [stop] at journal
  obtain ⟨x,xs,_,eq,h,t⟩ := pop journal (by decide)
  obtain ⟨a,rfl⟩ := writeAt data.system first (by decide) u.isLt data.spender h
  obtain ⟨y',ys,_,eq',h',t'⟩ := pop (i := 7) t (by decide)
  obtain ⟨b,rfl⟩ := writeAt data.system second (by decide) y.isLt data.payer h'
  obtain ⟨z',zs,_,eq'',h'',t''⟩ := pop (i := 14) t' (by decide)
  obtain ⟨d,rfl⟩ := writeAt data.system third (by decide) z.isLt data.grant h''
  rw [eq',eq'',done t''] at eq
  have state := (c.onSuccess success).1
  rw [eq] at state
  exact ⟨spender,bal,grant,empty,(Option.some.inj state).symm,a,b,d,eq⟩

/-- Every accepted three-word constructor either rolls back or initializes
the entire designated-spender policy and leaves unrelated storage intact. -/
theorem constructor_all {table : List (Entry × MeteredABI.Signature)} (ok : covered q.cls) (args : q.args = #[u,y,z])
    (accepted : MeteredABI.accepts table q constructorEntry r w) :
    (r.outcome.panic = true ∧ r.after = q.before) ∨
    (r.outcome.panic = false ∧ u.val < 2^251 ∧ y.val < B ∧ z.val < B ∧ r.outcome.words = [] ∧
     r.after = ⟨(layout.grant,z.val)::(layout.payer,y.val)::(layout.spender,u.val)::q.before.cells,
       q.before.events⟩ ∧
     ∃ a b d, r.ops = [.write a layout.spender u.val,.write b layout.payer y.val,
       .write d layout.grant z.val]) := by
  obtain ⟨m,c⟩ := frame_sound (Bool.and_eq_true_iff.mp accepted).2
  cases success : r.outcome.panic with
  | false => exact .inr ⟨rfl,constructor_success ok args c success⟩
  | true => exact .inl ⟨rfl,(c.onPanic success).1⟩

#print axioms constructor_all
end MeteredPayment.Entries
