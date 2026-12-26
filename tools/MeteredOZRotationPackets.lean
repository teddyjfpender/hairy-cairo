import MeteredOZRotationFlow

/-! Read the actual System transcript at the addresses the CPU supplied.
No preselected allocation or event payload is trusted. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPayment
open private scalarOf ofScalar ofPointer from MeteredPaymentPackets

namespace MeteredOZ.Rotation
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m : Store} {ctx : Context} {op : Op}

theorem permission (sys : slot m 21 = ptr 3 0) (facts : All m permissionFacts)
    (h : record m ctx 7 = some op) :
    ∃ g, op = .info g ctx.caller ctx.address ctx.selector ∧ slot m 29 = word ctx.caller := by
  simp only [permissionFacts,head,Fact.Holds] at facts
  obtain ⟨value,kind,addr,who,eq,zero,_⟩ := facts
  rw [sys,value] at kind
  rw [sys] at addr
  have command : scalar m ⟨3,7⟩ = some (ascii "GetExecutionInfo") := scalarOf kind (by decide)
  simp [record,command,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,_,_,_,_,v,ptrAt,caller,_,_,⟨⟨⟨off,_⟩,_⟩,_⟩,tag⟩ := h
  have anchor : slot m 38 = .relocatable v := fixed addr (ofPointer ptrAt)
  rw [anchor] at who
  simp only [Fetch,off,Nat.zero_add] at who
  have actual := fixed who (ofScalar caller)
  rw [zero,actual] at eq
  refine ⟨g,tag.symm,?_⟩
  cases val : slot m 29 with
  | relocatable =>
    rw [val] at eq
    obtain ⟨_,_,bad⟩ := eq
    contradiction
  | felt f =>
    rw [val] at eq
    have same : Felt.ofNat ctx.caller = Felt.ofNat 0 + f := Value.felt.inj eq
    simp only [word,same,show Felt.ofNat 0 = 0 from rfl,zero_add]

variable {base offset cursor kind key tag data location value : Nat}

/-- Include the actual storage reply rather than an expected payload. -/
theorem readPacket (addr : slot m base = ptr 3 offset)
    (facts : All m (storageAt base false cursor kind key tag data location))
    (loc : location < feltModulus) (h : record m ctx (offset+cursor) = some op) :
    ∃ g v, op = .read g location v ∧ slot m data = word v ∧ v < feltModulus := by
  simp only [storageAt,head,Fact.Holds,Bool.false_eq_true,↓reduceIte] at facts
  obtain ⟨cmd,k,idx,b,zero,t,d,_⟩ := facts
  rw [addr,cmd] at k
  rw [addr,idx] at b
  rw [addr,zero] at t
  rw [addr] at d
  simp only [Fetch,ptr,← Nat.add_assoc] at k b t d
  have hk := scalarOf k (by decide)
  have hb := scalarOf b loc
  have ht := scalarOf t (by decide)
  simp [record,hk,hb,ht,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,_,_,_,reply⟩ := h
  split at reply
  · simp [Option.bind_eq_some_iff,storageError,ht] at reply
  · simp [Option.bind_eq_some_iff] at reply
    obtain ⟨_,v,hv,tagged⟩ := reply
    refine ⟨g,v,tagged.symm,fixed d (ofScalar hv),?_⟩
    unfold scalar at hv
    obtain ⟨x,_,hx⟩ := Option.bind_eq_some_iff.mp hv
    cases x with
    | relocatable => contradiction
    | felt f => exact (Option.some.inj hx : f.val = v) ▸ f.isLt

theorem writePacket (addr : slot m base = ptr 3 offset)
    (facts : All m (storageAt base true cursor kind key tag data location))
    (loc : location < feltModulus) (small : value < feltModulus)
    (valueAt : slot m data = word value) (h : record m ctx (offset+cursor) = some op) :
    ∃ g, op = .write g location value := by
  simp only [storageAt,head,Fact.Holds,↓reduceIte] at facts
  obtain ⟨cmd,k,idx,b,zero,t,d,_⟩ := facts
  rw [addr,cmd] at k
  rw [addr,idx] at b
  rw [addr,zero] at t
  rw [addr,valueAt] at d
  simp only [Fetch,ptr,← Nat.add_assoc] at k b t d
  have hk := scalarOf k (by decide)
  have hb := scalarOf b loc
  have ht := scalarOf t (by decide)
  have hd := scalarOf d small
  simp [record,hk,hb,ht,hd,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,_,_,_,reply⟩ := h
  split at reply
  · simp [Option.bind_eq_some_iff,storageError,ht] at reply
  · simp [Option.bind_eq_some_iff] at reply
    exact ⟨g,reply.2.symm⟩

private theorem keys {x y : Value} {a b : Nat} (base : m.read ⟨3,35⟩ = some x)
    (endAt : m.read ⟨3,36⟩ = some y) (step : ValueSum x (word 3) y)
    (cell : Fetch m x 0 (word topic)) (ha : Fetch m x 1 (word a)) (hb : Fetch m x 2 (word b))
    (small : a < feltModulus) (fits : b < feltModulus) :
    span m 3 35 = some [topic,a,b] := by
  cases x with
  | felt => contradiction
  | relocatable u =>
    obtain ⟨v,h,rfl⟩ := step
    have bound : u.offset < 2^64 := h.1.2.2
    have eq : (Fin.ofNat feltModulus u.offset + Felt.ofNat 3).val = u.offset+3 := by
      have lt : u.offset+3 < feltModulus := by
        have : 2^64+3 < feltModulus := by decide
        omega
      simp [Felt.ofNat,Fin.val_add,Fin.ofNat,Nat.mod_eq_of_lt lt,
        Nat.mod_eq_of_lt (show u.offset < feltModulus by omega)]
    rw [← h.2.2,eq] at endAt
    simp only [Fetch,Nat.add_zero] at cell ha hb
    have t := scalarOf cell (by decide)
    have av := scalarOf ha small
    have bv := scalarOf hb fits
    simp [span,pointer,base,endAt,words,t,av,bv,show u.offset+3 ≤ 4096+u.offset by omega]

theorem publication {a b : Nat} (sys : slot m 70 = ptr 3 33)
    (old : slot m 58 = word a) (new : slot m 45 = word b)
    (small : a < feltModulus) (fits : b < feltModulus)
    (facts : All m publishedFacts) (h : record m ctx 33 = some op) :
    ∃ g, op = .emit g [topic,a,b] [] := by
  simp only [publishedFacts,head,Fact.Holds] at facts
  obtain ⟨av,bv,t,k,ka,kb,lo,step,dl,dh,cmd,kind,ks,ke,ds,de,zero,tag,_⟩ := facts
  rw [t] at k
  rw [av,old] at ka
  rw [bv,new] at kb
  rw [sys,cmd] at kind
  rw [sys,lo] at ks
  rw [sys] at ke
  rw [sys,dl] at ds
  rw [sys,dh] at de
  rw [sys,zero] at tag
  have code : scalar m ⟨3,33⟩ = some (ascii "EmitEvent") := scalarOf kind (by decide)
  have pub := keys ks ke step k ka kb small fits
  have flag : scalar m ⟨3,40⟩ = some 0 := scalarOf tag (by decide)
  have left : m.read ⟨3,37⟩ = some (slot m 80) := ds
  have right : m.read ⟨3,38⟩ = some (slot m 80) := de
  simp [record,code,pub,flag,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,_,reply⟩ := h
  split at reply
  · simp [eventError,flag,Option.bind_eq_some_iff] at reply
  · cases v : slot m 80 <;> rw [v] at left right <;>
      simp [span,pointer,left,right,words,Option.bind_eq_some_iff] at reply
    exact ⟨g,reply.2.2.symm⟩

#print axioms permission
#print axioms readPacket
#print axioms writePacket
#print axioms publication
end MeteredOZ.Rotation
