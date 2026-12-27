import MeteredOZApprovalReceipt

/-! All range cells and both complete Pedersen rows live in precisely
the declared segments, with their checked stops on the return stack. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress
open MeteredOZ.Spend (approveEntry grantBase grant_lt)

namespace MeteredOZ.Approval.Plan
open private k g lo hi from MeteredOZApprovalTape

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {p : Plan} {x : Data} {m : Store} {cls : Class}

/-- The specialization checks the split produced for this grant key.
Amounts and budgets need no specialization. -/
def bounded (p : Plan) : Bool := p.high < 2^128 && p.low < 2^128 && p.shifted < 2^128

private theorem narrow (ok : p.Funded x) (splitOK : p.bounded) (c : Cell) (member : c ∈ p.range) :
    ∃ f : Felt, c.eval x = .felt f ∧ f.val < 2^128 := by
  have first : p.spender.val / 2^123 < 2^128 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^123)).mpr p.spender.isLt
  have second : p.spender.val % 2^123 < 2^123 := Nat.mod_lt _ (by decide)
  have cap := ok.ready.budget
  have xlo : x.payer < 2^128 := ok.ready.payer
  have xhi : x.recipient < 2^128 := ok.ready.recipient
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at splitOK
  simp only [range,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [k,g,lo,hi,Cell.eval,Term.eval,word,Felt.ofNat,Value.felt.injEq]
  all_goals refine ⟨_,rfl,?_⟩
  all_goals apply (Nat.mod_le _ feltModulus).trans_lt
  all_goals try split_ifs
  all_goals omega

theorem range_ok (ok : p.Funded x) (splitOK : p.bounded)
    (view : m.read = read (p.tape cls) x) :
    (Port.rc.binding 9 (p.top-5-2+1)).Valid m.read := by
  let a : Builtin.Allocation := ⟨2,9,9,some ⟨1,p.top-5-2+1⟩⟩
  apply (Builtin.Binding.validate_iff _ _).mp
  rw [show Port.rc.binding 9 (p.top-5-2+1) = Builtin.RangeCheck.binding .standard a from rfl]
  rw [Builtin.RangeCheck.validate_iff]
  refine ⟨?_,⟨?_,.inr ?_⟩,?_,?_⟩
  · exact show (Builtin.RangeCheck.binding .standard ⟨2,9,9,none⟩).Fits from by decide
  · rintro ⟨s,i⟩ v h hs
    change s = 2 at hs
    subst s
    exact bound view (Store.mem_bindings_iff.mpr h)
  · rw [view]; rfl
  · unfold Builtin.Binding.StopMatches
    rw [Builtin.RangeCheck.stop,view]
    rcases p with ⟨u,_|_⟩ <;> rfl
  · intro i h
    have len : p.range.length = 9 := rfl
    have hi : i < p.range.length := len.symm ▸ (show i < 9 from h)
    obtain ⟨f,eq,small⟩ := narrow ok splitOK _ (List.getElem_mem hi)
    refine ⟨f,?_,small⟩
    rw [← eq,view]
    change (MeteredPayment.Progress.read (p.tape cls) x ⟨2,i⟩) = _
    simp [MeteredPayment.Progress.read,tape,Plan.segment,Plan.payload,base,hi]

theorem pedersen_stop (slot : Nat) : (Port.pedersen.binding 6 slot).stop = ⟨8,6⟩ := by
  let a : Builtin.Allocation := ⟨8,6,6,some ⟨1,slot⟩⟩
  change (⟨8,(Builtin.Pedersen.binding a).stop.offset⟩ : Address) = ⟨8,6⟩
  rw [Builtin.Pedersen.stop_offset]
  simp [a]

theorem pedersen_ok (view : m.read = read (p.tape cls) x) :
    (Port.pedersen.binding 6 (p.top-5-2+0)).Valid m.read := by
  let a : Builtin.Allocation := ⟨8,6,6,some ⟨1,p.top-5-2+0⟩⟩
  apply (Builtin.Binding.validate_iff _ _).mp
  rw [show Port.pedersen.binding 6 (p.top-5-2+0) = Builtin.Pedersen.binding a from rfl]
  rw [Builtin.Pedersen.validate_iff]
  refine ⟨?_,⟨?_,.inr ?_⟩,?_,?_⟩
  · exact show (Builtin.Pedersen.binding ⟨8,6,6,none⟩).Fits from by decide
  · rintro ⟨s,i⟩ v h hs
    change s = 8 at hs
    subst s
    exact bound view (Store.mem_bindings_iff.mpr h)
  · rw [view]; rfl
  · have stop : (Builtin.Pedersen.binding a).stop = ⟨8,6⟩ := pedersen_stop _
    unfold Builtin.Binding.StopMatches
    rw [view,stop]
    rcases p with ⟨u,_|_⟩ <;> rfl
  · rw [view]
    rintro ⟨i,h⟩
    change i < (6-0+(3-1))/3 at h
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl|rfl
    · exact ⟨Felt.ofNat grantBase,Felt.ofNat p.payer.val,rfl,
        fun _ h => (Option.some.inj h).symm.trans (congrArg Value.felt p.first)⟩
    · exact ⟨p.lowHash,Felt.ofNat p.spender.val,rfl,
        fun _ h => (Option.some.inj h).symm.trans (congrArg Value.felt p.second)⟩

theorem ports (s : World) (limit : Nat) (ok : p.Funded x) (splitOK : p.bounded)
    (view : m.read = read (p.tape cls) x) :
    let c := statement (p.request cls s x limit) approveEntry (p.receipt s x)
      (p.witness cls s x limit)
    Builtin.validateAll (c.builtins.map Prod.snd) m := by
  simp only [statement,height]
  change Builtin.validateAll [Port.pedersen.binding 6 (p.top-5-2+0),
    Port.rc.binding 9 (p.top-5-2+1)] m
  rw [Builtin.validateAll_iff]
  refine ⟨show [8,2].Nodup by decide,?_⟩
  intro b member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact pedersen_ok view
  exact range_ok ok splitOK view

#print axioms range_ok
#print axioms pedersen_stop
#print axioms pedersen_ok
#print axioms ports
end MeteredOZ.Approval.Plan
