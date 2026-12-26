import MeteredPaymentArithmetic

/-! From memory equations to the actual Starknet requests. Every operation
comes from the VM's record decoder. Failed storage requests cannot be
reinterpreted as successful reads or writes, even with matching data. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace
open HairyCairoSpec.Host.Payment

namespace MeteredPayment

variable {m : Store} {i : Nat} {ctx : Context} {op : Op} {a : Felt}

private theorem scalarOf {x : Nat} {addr : Address} (cell : m.read addr = some (word x))
    (small : x < feltModulus) : scalar m addr = some x := by
  simp [scalar,cell,word,Felt.ofNat,Nat.mod_eq_of_lt small]

private theorem ofScalar {x : Nat} {addr : Address} (h : scalar m addr = some x) :
    m.read addr = some (word x) := by
  unfold scalar at h
  obtain ⟨v,read,yes⟩ := Option.bind_eq_some_iff.mp h
  cases v with
  | relocatable => contradiction
  | felt f =>
    have hx : f.val = x := Option.some.inj yes
    rw [← hx]
    simpa [word,Felt.ofNat,Nat.mod_eq_of_lt f.isLt] using read

private theorem ofPointer {p : Address} {addr : Address} (h : pointer m addr = some p) :
    m.read addr = some (.relocatable p) := by
  unfold pointer at h
  obtain ⟨v,read,yes⟩ := Option.bind_eq_some_iff.mp h
  cases v with
  | felt => contradiction
  | relocatable x =>
    have hx : x = p := Option.some.inj yes
    exact hx ▸ read

/-- The spender was compared to the caller read from the pointer
validated by the host's GetExecutionInfo reply. -/
theorem infoPacket (p : Ports m a) (facts : All m compareCaller)
    (h : record m ctx 0 = some op) :
    ∃ g, op = .info g ctx.caller ctx.address ctx.selector ∧ slot m 28 = word ctx.caller := by
  simp only [compareCaller,head,Fact.Holds] at facts
  obtain ⟨value,kind,addr,who,eq,zero,_⟩ := facts
  rw [p.system,value] at kind
  rw [p.system] at addr
  have command : scalar m ⟨3,0⟩ = some (ascii "GetExecutionInfo") := scalarOf kind (by decide)
  simp [record,command,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,_,_,_,_,v,ptrAt,caller,_,_,⟨⟨⟨off,_⟩,_⟩,_⟩,tag⟩ := h
  have anchor : slot m 34 = .relocatable v := fixed addr (ofPointer ptrAt)
  rw [anchor] at who
  simp only [Fetch,off,Nat.zero_add] at who
  have actual := fixed who (ofScalar caller)
  rw [zero,actual] at eq
  refine ⟨g,tag.symm,?_⟩
  cases val : slot m 28 with
  | relocatable =>
    rw [val] at eq
    obtain ⟨_,_,bad⟩ := eq
    contradiction
  | felt f =>
    rw [val] at eq
    have same : Felt.ofNat ctx.caller = Felt.ofNat 0 + f := Value.felt.inj eq
    simp only [word,same,show Felt.ofNat 0 = 0 from rfl,zero_add]

variable {cursor kind key tag data location value : Nat}

variable {base : Nat}

private theorem storageFields {write : Bool} (address : slot m base = ptr 3 0)
    (facts : All m (storageAt base write cursor kind key tag data location))
    (loc : location < feltModulus) (small : value < feltModulus) (eq : slot m data = word value) :
    scalar m ⟨3,cursor⟩ = some (ascii (if write then "StorageWrite" else "StorageRead")) ∧
    scalar m ⟨3,cursor+3⟩ = some location ∧
    scalar m ⟨3,cursor + if write then 6 else 5⟩ = some 0 ∧
    scalar m ⟨3,cursor + if write then 4 else 6⟩ = some value := by
  simp only [storageAt,head,Fact.Holds] at facts
  obtain ⟨cmd,k,idx,b,zero,t,d,_⟩ := facts
  rw [address,cmd] at k
  rw [address,idx] at b
  rw [address,zero] at t
  rw [address,eq] at d
  simp only [Fetch,ptr,Nat.zero_add] at k b t d
  exact ⟨scalarOf k (by cases write <;> decide),scalarOf b loc,
    scalarOf t (by decide),scalarOf d small⟩

/-- CPU's zero tag selects the successful branch of the storage decoder. -/
theorem readAt (address : slot m base = ptr 3 0)
    (facts : All m (storageAt base false cursor kind key tag data location))
    (loc : location < feltModulus) (small : value < feltModulus) (eq : slot m data = word value)
    (h : record m ctx cursor = some op) :
    ∃ g, op = .read g location value := by
  obtain ⟨hk,hb,ht,hd⟩ := storageFields address facts loc small eq
  simp only [Bool.false_eq_true,↓reduceIte] at hk ht hd
  simp [record,hk,hb,ht,hd,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,_,_,_,reply⟩ := h
  split at reply
  · simp [Option.bind_eq_some_iff,storageError,ht] at reply
  · simp [Option.bind_eq_some_iff] at reply
    exact ⟨g,reply.2.symm⟩

theorem writeAt (address : slot m base = ptr 3 0)
    (facts : All m (storageAt base true cursor kind key tag data location))
    (loc : location < feltModulus) (small : value < feltModulus) (eq : slot m data = word value)
    (h : record m ctx cursor = some op) :
    ∃ g, op = .write g location value := by
  obtain ⟨hk,hb,ht,hd⟩ := storageFields address facts loc small eq
  simp only [↓reduceIte] at hk ht hd
  simp [record,hk,hb,ht,hd,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,_,_,_,reply⟩ := h
  split at reply
  · simp [Option.bind_eq_some_iff,storageError,ht] at reply
  · simp [Option.bind_eq_some_iff] at reply
    exact ⟨g,reply.2.symm⟩

theorem readPacket (p : Ports m a)
    (facts : All m (storage false cursor kind key tag data location))
    (loc : location < feltModulus) (small : value < feltModulus) (eq : slot m data = word value)
    (h : record m ctx cursor = some op) :
    ∃ g, op = .read g location value :=
  readAt p.system facts loc small eq h

theorem writePacket (p : Ports m a)
    (facts : All m (storage true cursor kind key tag data location))
    (loc : location < feltModulus) (small : value < feltModulus) (eq : slot m data = word value)
    (h : record m ctx cursor = some op) :
    ∃ g, op = .write g location value :=
  writeAt p.system facts loc small eq h

/-- A span of precisely one assigned felt. Allocation is entirely untrusted. -/
private theorem singleton {x y : Value} (base : m.read ⟨3,i⟩ = some x)
    (endAt : m.read ⟨3,i+1⟩ = some y) (step : ValueSum x (word 1) y)
    (cell : Fetch m x 0 (word value)) (small : value < feltModulus) :
    span m 3 i = some [value] := by
  cases x with
  | felt => contradiction
  | relocatable u =>
    rw [plusOne step] at endAt
    simp only [Fetch,Nat.add_zero] at cell
    have item := scalarOf cell small
    have within : u.offset+1 ≤ 4096+u.offset := by omega
    simp [span,pointer,base,endAt,ptr,words,item,within]

/-- The failed publication record would have its first error pointer at 55.
The success equations force a scalar write selector at that very address. -/
theorem eventPacket (p : Ports m a) (facts : All m publication)
    (following : All m (storage true 55 104 103 105 94 layout.grant))
    (h : record m ctx 47 = some op) : ∃ g, op = .emit g [layout.topic] [a.val] := by
  simp only [publication,head,Fact.Holds] at facts
  obtain ⟨amount,topic,k,d,lo,shift,start,step,cmd,kind,key,ke,data,de,_⟩ := facts
  rw [amount,p.argument] at d
  rw [topic] at k
  rw [p.system,cmd] at kind
  rw [p.system,lo] at key
  rw [p.system,start] at data
  rw [p.system] at ke de
  have code : scalar m ⟨3,47⟩ = some (ascii "EmitEvent") := scalarOf kind (by decide)
  have keys : span m 3 (47+2) = some [layout.topic] := singleton key ke shift k (by decide)
  have payload : span m 3 (47+4) = some [a.val] := singleton data de step d a.isLt
  simp only [storage,storageAt,head,Fact.Holds] at following
  obtain ⟨command,writeCell,_⟩ := following
  rw [p.system,command] at writeCell
  simp only [Fetch,ptr,Nat.zero_add] at writeCell
  have boundary : pointer m ⟨3,55⟩ = none := by simp [pointer,writeCell,word]
  have noError : span m 3 55 = none := by simp [span,boundary]
  simp [record,code,keys,payload,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,_,reply⟩ := h
  split at reply
  · simp [eventError,noError,Option.bind_eq_some_iff] at reply
  · simp [Option.bind_eq_some_iff] at reply
    obtain ⟨_,_,_,eq⟩ := reply
    exact ⟨g,eq.symm⟩

end MeteredPayment
