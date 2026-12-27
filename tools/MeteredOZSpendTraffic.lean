import MeteredOZSpendGoals

/-! Decode only from the System segment of the checked call. The CPU facts
specify the command, arguments and success tag. The VM record checker
additionally enforces the request gas, replies and site alignment. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPayment
open private scalarOf ofScalar ofPointer from MeteredPaymentPackets

namespace MeteredOZ.Spend

/-- At each offset retain the exact gas the verified request contained. -/
def gasAt (m : Store) (i : Nat) := (scalar m ⟨3,i+1⟩).getD 0

/-- Each packet is the only possible decoding at its offset. The full
length and actual existence come separately from the VM transcript. -/
inductive Traffic (m : Store) (ctx : Context) : Nat → List Op → Nat → Prop
  | endAt {i} : Traffic m ctx i [] i
  | step {i j x xs} (one : ∀ y, record m ctx i = some y → y = x)
      (tail : Traffic m ctx (i+x.size) xs j) : Traffic m ctx i (x::xs) j

variable {m : Store} {ctx : Context} {xs ys : List Op} {i j k : Nat}

theorem Traffic.append (a : Traffic m ctx i xs j) (b : Traffic m ctx j ys k) :
    Traffic m ctx i (xs++ys) k := by
  induction a with
  | endAt => exact b
  | step one _ ih => exact .step one (ih b)

private theorem Traffic.le (a : Traffic m ctx i xs j) : i ≤ j := by
  induction a with
  | endAt => exact le_rfl
  | step _ _ ih => exact (Nat.le_add_right _ _).trans ih

theorem Traffic.actual {sites} (a : Traffic m ctx i xs j) (h : Transcript m ctx j i sites ys) :
    ys = xs := by
  induction a generalizing sites ys with
  | endAt => exact done h
  | @step i j x xs one tail ih =>
    have le := tail.le
    have pos : 0 < x.size := by cases x <;> simp [Op.size]; split <;> decide
    obtain ⟨v,vs,_,rfl,hv,rest⟩ := pop h (by omega)
    obtain rfl := one v hv
    rw [ih rest]

variable {q : Request} {e : Entry} {r : Receipt} {w : Witness} {table : Table}
  {op : Op} {idx who : Nat}

/-- A successful wrapper reads a System packet at zero. That read must
be inside the issued extent, in the same private memory as the CPU. -/
private theorem issued_first (accepted : MeteredABI.accepts table q e r w)
    (c : Certified q e r w m) {v} (read : m.read ⟨3,0⟩ = some v) : 0 < r.stop := by
  have fr := (Bool.and_eq_true_iff.mp accepted).2
  obtain ⟨mem,ok,extra⟩ := Trace.checkWith_sound (Bool.and_eq_true_iff.mp fr).2
  have found := (ok.witness _ _).mpr ((c.execution.witness _ _).mp read)
  simp only [boundary,Bool.and_eq_true,List.all_eq_true] at extra
  have bound := extra.1.1.2 _ (Store.mem_bindings_iff.mpr found)
  simpa using bound

private theorem info_record (sys : slot m 3 = ptr 3 0)
    (facts : All m (infoRows idx who)) (h : record m ctx 0 = some op) :
    op = .info (gasAt m 0) ctx.caller ctx.address ctx.selector ∧
    slot m who = word ctx.caller := by
  simp only [infoRows,head,Fact.Holds] at facts
  obtain ⟨value,kind,addr,caller,_⟩ := facts
  rw [sys,value] at kind
  rw [sys] at addr
  have command : scalar m ⟨3,0⟩ = some (ascii "GetExecutionInfo") := scalarOf kind (by decide)
  simp [record,command,ascii,Option.bind_eq_some_iff] at h
  obtain ⟨g,hg,_,_,_,_,v,ptrAt,reply,_,_,⟨⟨⟨off,_⟩,_⟩,_⟩,tag⟩ := h
  have anchor : slot m (idx+2) = .relocatable v := fixed addr (ofPointer ptrAt)
  rw [anchor] at caller
  simp only [Fetch,off,Nat.zero_add] at caller
  exact ⟨by simpa [gasAt,hg] using tag.symm, fixed caller (ofScalar reply)⟩

theorem caller (accepted : MeteredABI.accepts table q e r w) (c : Certified q e r w m)
    (start : Inputs m) (facts : All m (infoRows idx who)) :
    slot m who = word q.ctx.caller ∧ q.ctx.caller < 2^251 ∧
    Traffic m q.ctx 0 [.info (gasAt m 0) q.ctx.caller q.ctx.address q.ctx.selector] 5 := by
  have packet : Fetch m (slot m 3) 0 (slot m idx) := facts (.load idx 3 0) (by simp [infoRows])
  rw [start.system] at packet
  obtain ⟨_,_,_,_,row,_⟩ := pop c.journal (issued_first accepted c packet)
  have valid := c.valid
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact ⟨(info_record start.system facts row).2,valid.1.1.1.1.1.1.1.1,
    .step (fun _ h => (info_record start.system facts h).1) .endAt⟩

variable {sys key data cmd tag cursor offset loc v : Nat}

private theorem storage {write : Bool} (address : slot m sys = ptr 3 offset)
    (facts : All m (storageRows sys key data cmd tag cursor write))
    (keyAt : slot m key = word loc) (locSmall : loc < feltModulus)
    (dataAt : slot m data = word v) (dataSmall : v < feltModulus)
    (h : record m ctx (offset+cursor) = some op) :
    op = if write then .write (gasAt m (offset+cursor)) loc v else
      .read (gasAt m (offset+cursor)) loc v := by
  simp only [storageRows,head,Fact.Holds] at facts
  obtain ⟨opcode,kind,base,zero,flag,payload,_⟩ := facts
  rw [address,opcode] at kind
  rw [address,keyAt] at base
  rw [address,zero] at flag
  rw [address,dataAt] at payload
  simp only [Fetch,ptr,← Nat.add_assoc] at kind base flag payload
  have hk := scalarOf kind (by cases write <;> decide)
  have hb := scalarOf base locSmall
  have ht := scalarOf flag (by decide)
  have hd := scalarOf payload dataSmall
  cases write <;> simp only [Bool.false_eq_true,↓reduceIte] at hk ht hd ⊢
  · simp [record,hk,hb,ht,hd,ascii,Option.bind_eq_some_iff] at h
    obtain ⟨g,hg,_,_,_,reply⟩ := h
    split at reply
    · simp [Option.bind_eq_some_iff,storageError,ht] at reply
    · simp [Option.bind_eq_some_iff] at reply
      simpa only [gasAt,hg,Option.getD_some] using reply.2.symm
  · simp [record,hk,hb,ht,hd,ascii,Option.bind_eq_some_iff] at h
    obtain ⟨g,hg,_,_,_,reply⟩ := h
    split at reply
    · simp [Option.bind_eq_some_iff,storageError,ht] at reply
    · simp [Option.bind_eq_some_iff] at reply
      simpa only [gasAt,hg,Option.getD_some] using reply.2.symm

def readsAt (gas : Nat → Nat) (i k : Nat) (x : Amount) : List Op :=
  [.read (gas i) k x.lo.val,.read (gas (i+7)) (k+1) x.hi.val]

def writesAt (gas : Nat → Nat) (i k : Nat) (x : Amount) : List Op :=
  [.write (gas i) k x.lo.val,.write (gas (i+7)) (k+1) x.hi.val]

theorem read_pair (rows : (readPair i).Holds m)
    (base : slot m (i+2) = ptr 3 offset) (whereAt : slot m (i+3) = word loc)
    (fits : loc < bound) (cells : Range m i) (narrow : Narrow m) :
    Range m (i+35) ∧ slot m (i+37) = ptr 3 (offset+14) ∧
    ∃ x : Amount, x.At m (i+39) (i+40) ∧
      Traffic m ctx offset (readsAt (gasAt m) offset loc x) (offset+14) := by
  simp only [readPair,Need.Holds,head,Fact.Holds] at rows
  obtain ⟨first,second,lo,hi,plus,rc,sys,copyA,copyB,_⟩ := rows
  obtain ⟨l,hl⟩ := cells.residue lo narrow
  obtain ⟨h,hh⟩ := cells.residue hi narrow
  rw [whereAt] at plus
  rw [base] at sys
  have limit : loc+1 < feltModulus := (show loc+1 ≤ bound by omega).trans_lt (by decide)
  refine ⟨cells.add rc (by decide),advance sys (by decide),⟨l,h⟩,
    ⟨copyA.trans hl,copyB.trans hh⟩,.step (fun _ h => ?_) (.step (fun _ h => ?_) .endAt)⟩
  · exact storage base first whereAt (fits.trans (by decide)) hl (small l) h
  · exact storage base second (appendWord limit plus) limit hh (small _) h

theorem write_pair {lo hi : Nat} {x : Amount} (rows : (writePair i sys key lo hi).Holds m)
    (base : slot m sys = ptr 3 offset) (whereAt : slot m key = word loc)
    (fits : loc < bound) (words : x.At m lo hi) :
    Traffic m ctx offset (writesAt (gasAt m) offset loc x) (offset+14) := by
  simp only [writePair,Need.Holds,head,Fact.Holds] at rows
  obtain ⟨first,⟨plus,_⟩,second⟩ := rows
  rw [whereAt] at plus
  have limit : loc+1 < feltModulus := (show loc+1 ≤ bound by omega).trans_lt (by decide)
  refine .step (fun _ h => ?_) (.step (fun _ h => ?_) .endAt)
  · exact storage base first whereAt (fits.trans (by decide)) words.1 (small x.lo) h
  · exact storage base second (appendWord limit plus) limit words.2 (small x.hi) h

#print axioms Traffic.actual
#print axioms caller
#print axioms read_pair
#print axioms write_pair
end MeteredOZ.Spend
