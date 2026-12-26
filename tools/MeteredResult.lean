import MeteredTrace

/-! Uniqueness of the public result for arbitrary accepted executions of
the original metered minimal class. The proof consumes CPU equations from
the actual supplied memory, including the comparison and allocation hints. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredResult
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m : Store} {g n last count : Nat}

local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

structure Inputs (m : Store) (g n : Nat) : Prop where
  program : Program m (image Minimal.contract)
  rc : Read m 0 (ptr 2 0)
  gas : Read m 1 (word g)
  system : Read m 2 (ptr 3 0)
  start : Read m 3 (ptr 4 0)
  stop : Read m 4 (ptr 4 n)
  frame : Read m 5 (ptr 1 0)
  returnPc : Read m 6 (ptr 5 0)
  bound : g < 2^64
  span : n < 2^64
  checked : ∀ v, m.read ⟨2,0⟩ = some v → Builtin.RangeCheck.Accepts .standard (some v)

private theorem paidBranch (ctx : Inputs m g n) (run : Walk m last count (reg 0 7 7)) :
    ∃ k, Walk m last k (reg 7 8 7) ∧ count = k+1 := by
  have p := ctx.program
  obtain ⟨flag,k,_,tail,len⟩ := jumpIf p run 7 6 7 true win rfl
    (immediate p 1 7 (by decide) rfl) rfl rfl rfl
  split at tail
  · obtain ⟨dst,left,k',rd,rl,sum,rest,_⟩ := addCell p tail 8 1 ⟨0,3⟩ win rfl
      (immediate p 3 (2^128) (by decide) rfl) rfl 4 rfl
    rw [stack rl ctx.gas] at sum
    have small : g + 2^128 < feltModulus := by
      have : 2^64 + 2^128 < feltModulus := by decide
      have := ctx.bound
      omega
    rw [appendWord small sum] at rd
    obtain ⟨a,_,ptrCell,cell,_⟩ := indirect p rest 8 0 win rfl rd rfl rfl
    have ha : a = ⟨2,0⟩ := Value.relocatable.inj (stack ptrCell ctx.rc)
    subst a
    obtain ⟨f,eq,range⟩ := ctx.checked _ cell
    have same := Value.felt.inj (Option.some.inj eq)
    subst f
    change (g+2^128) % feltModulus < 2^128 at range
    rw [Nat.mod_eq_of_lt small] at range
    omega
  · exact ⟨k,tail,len⟩

private theorem unchanged {v : Value} (h : ValueSum v (word 0) (word g)) : v = word g := by
  cases v with
  | relocatable => obtain ⟨_,_,bad⟩ := h; contradiction
  | felt f =>
    change word g = .felt (f + 0) at h
    simpa only [add_zero] using h.symm

private theorem distance {v : Value} (h : ValueSum v (ptr 4 0) (ptr 4 n)) : v = word n := by
  cases v with
  | relocatable => exact False.elim h
  | felt f =>
    obtain ⟨a,off,eq⟩ := h
    have ha : (⟨4,n⟩ : Address) = a := Value.relocatable.inj eq
    subst a
    have length : (0 + f).val = n := congrArg Address.offset off.2.2
    rw [zero_add] at length
    rw [← length]
    apply congrArg Value.felt
    exact Fin.ext (Nat.mod_eq_of_lt f.isLt).symm

/-- After five instructions the allocated gas and calldata length are
forced by the public inputs. Both possible continuations are now known. -/
private theorem dispatch (ctx : Inputs m g n) (run : Walk m last count (reg 0 7 7)) :
    ∃ k, Read m 8 (word g) ∧
      Walk m last k (reg (if n = 0 then 13 else 15) 10 7) ∧ count = k+5 := by
  have p := ctx.program
  obtain ⟨_,tail,len⟩ := paidBranch ctx run
  obtain ⟨dst,l,_,rd,rl,sum,tail',len'⟩ := addCell p tail 1 8 ⟨0,8⟩ win rfl
    (immediate p 8 0 (by decide) rfl) rfl 9 rfl
  rw [stack rd ctx.gas] at sum
  rw [unchanged sum] at rl
  obtain ⟨_,_,_,_,tail'',len''⟩ := indirect p tail' 8 0 win rfl rl rfl rfl
  obtain ⟨v,x,_,rv,rx,dist,next,h⟩ := addCell p tail'' 4 9 ⟨1,3⟩ win rfl
    ctx.start rfl 11 rfl
  rw [stack rv ctx.stop] at dist
  rw [distance dist] at rx
  obtain ⟨flag,k,rf,rest,h'⟩ := jumpIf p next 9 6 4 false win rfl
    (immediate p 12 4 (by decide) rfl) rfl rfl rfl
  have cond : flag = word 0 ↔ n = 0 := by
    rw [stack rf rx]
    exact ⟨val (ctx.span.trans (by decide)) (by decide),by intro eq; rw [eq]⟩
  simp only [if_congr cond rfl rfl] at rest
  exact ⟨k,rl,rest,by omega⟩

private theorem empty (ctx : Inputs m g n) (gas : Read m 8 (word g))
    (run : Walk m last count (reg 13 10 7)) :
    last = 17 ∧ count = 9 ∧ Read m 11 (ptr 2 1) ∧ Read m 12 (word (8630+g)) ∧
    Read m 14 (word 0) ∧ ∃ v, Read m 15 v ∧ Read m 16 v := by
  have p := ctx.program
  obtain ⟨_,r26,t13⟩ := jumpRel p run 6 6 13 win rfl
    (immediate p 14 13 (by decide) rfl) rfl rfl
  obtain ⟨_,r28,t26⟩ := reserve p r26 6 6 win rfl (immediate p 27 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,_,_,rc,base,addRc,r30,t28⟩ := addCell p r28 11 0 ⟨0,29⟩ win rfl
    (immediate p 29 1 (by decide) rfl) rfl 30 rfl
  rw [stack base ctx.rc] at addRc
  rw [plusOne addRc] at rc
  obtain ⟨_,_,_,paid,old,addGas,r32,t30⟩ := addCell p r30 12 8 ⟨0,31⟩ win rfl
    (immediate p 31 8630 (by decide) rfl) rfl 32 rfl
  rw [stack old gas] at addGas
  have fits : g + 8630 < feltModulus := by
    have := ctx.bound
    have : 2^64+8630 < feltModulus := by decide
    omega
  rw [appendWord fits addGas,Nat.add_comm g] at paid
  obtain ⟨_,_,r33,t32⟩ := copyCell p r32 13 6 ⟨1,2⟩ win rfl ctx.system rfl 33 rfl
  obtain ⟨_,tag,r35,t33⟩ := copyCell p r33 14 6 ⟨0,34⟩ win rfl
    (immediate p 34 0 (by decide) rfl) rfl 35 rfl
  obtain ⟨dst,_,v,_,lo,_,alloc,move,r36,t35⟩ :=
    assign p r35 15 6 (.cell ⟨1,10⟩) false win rfl rfl 36 rfl
  change v = dst at move
  subst dst
  obtain ⟨_,hi,r37,t36⟩ := copyCell p r36 16 6 ⟨1,10⟩ win rfl alloc rfl 37 rfl
  obtain ⟨_,done,t37⟩ := ret p r37 5 6 win rfl 0 ⟨5,0⟩ ctx.frame ctx.returnPc rfl
  obtain ⟨stop,steps⟩ := finishWalk done
  exact ⟨stop.symm,by omega,rc,paid,tag,v,lo,hi⟩

/-- The error string must be stored at the address chosen by the private
allocator. The callee returns this address and exactly its successor. -/
private theorem panicSpan (ctx : Inputs m g n) (run : Walk m last count (reg 15 10 7)) :
    ∃ a k, Read m 16 (.relocatable a) ∧ Read m 17 (ptr a.segment (a.offset+1)) ∧
      m.read a = some (word Minimal.tooLong) ∧ Walk m last k (reg 17 18 7) ∧ count = k+9 := by
  have p := ctx.program
  obtain ⟨_,fp1,pc1,r49,t15⟩ := callRel p run 34 win rfl
    (immediate p 16 34 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,err,r51,t49⟩ := copyCell p r49 12 11 ⟨0,50⟩ win rfl
    (immediate p 50 Minimal.tooLong (by decide) rfl) rfl 51 rfl
  obtain ⟨_,fp2,pc2,r59,t51⟩ := callRel p r51 8 win rfl
    (immediate p 52 8 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,r61,t59⟩ := reserve p r59 14 14 win rfl (immediate p 60 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨a,_,ptrCell,cell,r62,t61⟩ := indirect p r61 12 15 win rfl err rfl rfl
  obtain ⟨_,lo,r63,t62⟩ := copyCell p r62 16 14 ⟨1,15⟩ win rfl ptrCell rfl 63 rfl
  obtain ⟨_,_,_,hi,base,add,r65,t63⟩ := addCell p r63 17 15 ⟨0,64⟩ win rfl
    (immediate p 64 1 (by decide) rfl) rfl 65 rfl
  rw [stack base ptrCell] at add
  rw [plusOne add] at hi
  obtain ⟨_,r53,t65⟩ := ret p r65 13 14 win rfl 12 ⟨0,53⟩ fp2 pc2 rfl
  obtain ⟨k,r17,t53⟩ := ret p r53 10 11 win rfl 7 ⟨0,17⟩ fp1 pc1 rfl
  exact ⟨a,k,lo,hi,cell,r17,by omega⟩

private theorem nonempty (ctx : Inputs m g n) (gas : Read m 8 (word g))
    (run : Walk m last count (reg 15 10 7)) :
    last = 24 ∧ count = 16 ∧ Read m 18 (ptr 2 1) ∧ Read m 19 (word g) ∧
    Read m 21 (word 1) ∧ ∃ a, Read m 22 (.relocatable a) ∧
      Read m 23 (ptr a.segment (a.offset+1)) ∧ m.read a = some (word Minimal.tooLong) := by
  have p := ctx.program
  obtain ⟨a,_,start,stop,err,r17,t15⟩ := panicSpan ctx run
  obtain ⟨_,_,_,rc,base,addRc,r19,t17⟩ := addCell p r17 18 0 ⟨0,18⟩ win rfl
    (immediate p 18 1 (by decide) rfl) rfl 19 rfl
  rw [stack base ctx.rc] at addRc
  rw [plusOne addRc] at rc
  obtain ⟨_,paid,r20,t19⟩ := copyCell p r19 19 6 ⟨1,8⟩ win rfl gas rfl 20 rfl
  obtain ⟨_,_,r21,t20⟩ := copyCell p r20 20 6 ⟨1,2⟩ win rfl ctx.system rfl 21 rfl
  obtain ⟨_,tag,r23,t21⟩ := copyCell p r21 21 6 ⟨0,22⟩ win rfl
    (immediate p 22 1 (by decide) rfl) rfl 23 rfl
  obtain ⟨_,lo,r24,t23⟩ := copyCell p r23 22 6 ⟨1,16⟩ win rfl start rfl 24 rfl
  obtain ⟨_,hi,r25,t24⟩ := copyCell p r24 23 6 ⟨1,17⟩ win rfl stop rfl 25 rfl
  obtain ⟨_,done,t25⟩ := ret p r25 5 6 win rfl 0 ⟨5,0⟩ ctx.frame ctx.returnPc rfl
  obtain ⟨endAp,steps⟩ := finishWalk done
  exact ⟨endAp.symm,by omega,rc,paid,tag,a,lo,hi,err⟩

variable {q : Request} {r : Receipt} {w : Witness}

private theorem bind (cert : Certified q Minimal.entry r w m) (cls : q.cls = Minimal.contract)
    (budget : q.budget < 2^64) (span : q.args.size < 2^64) :
    Inputs m q.gas q.args.size ∧
    Walk m w.fixture.final.ap r.steps (reg 0 7 7) ∧
    ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u) := by
  have cpu := cert.execution
  have blockIn : ∀ b ∈ block 1 0 #[ptr 2 0,word q.gas,ptr 3 0,ptr 4 0,ptr 4 q.args.size,
      ptr 1 0,ptr 5 0], m.read b.address = some b.value := by
    intro b member
    exact cpu.inputs b (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl
      (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl member))))))))
  have arity : r.used.length = 1 := cert.arity
  obtain ⟨u,used⟩ := List.length_eq_one_iff.mp arity
  let alloc : Builtin.Allocation := ⟨2,u,u,some ⟨1,w.fixture.final.ap-5-1⟩⟩
  have port : (Builtin.RangeCheck.binding .standard alloc).Valid m.read := by
    apply cpu.builtins
    change _ ∈ (bindings Minimal.entry r w.fixture.final.ap).map Prod.snd
    unfold bindings
    rw [used]
    exact .head _
  refine ⟨⟨?_,block_read blockIn ⟨0,by simp⟩,cert.entry,block_read blockIn ⟨2,by simp⟩,
      block_read blockIn ⟨3,by simp⟩,block_read blockIn ⟨4,by simp⟩,
      block_read blockIn ⟨5,by simp⟩,block_read blockIn ⟨6,by simp⟩,
      (Nat.sub_le ..).trans_lt budget,span,?_⟩,
    ⟨_,_,rfl,rfl,cpu.steps,by simpa using cert.count.1.symm⟩,u,used,?_⟩
  · rw [← cls]
    intro i
    have h := cpu.code i
    change m.read ⟨0,0+i.val⟩ = _ at h
    rw [Nat.zero_add] at h
    exact h
  · intro v cell
    have pos : 0 < u := port.2.1.1 cell rfl
    have atZero : Builtin.RangeCheck.Accepts .standard (m.read ⟨2,0⟩) :=
      port.2.2.2.1 ⟨0,by rw [Builtin.RangeCheck.count]; exact pos⟩
    rw [cell] at atZero
    exact atZero

  · have stop := port.2.2.1
    simpa [Builtin.Binding.StopMatches,Builtin.RangeCheck.stop,alloc,Builtin.Allocation.addr,
      Read,ptr] using stop

private theorem receiptEq {panic : Bool} {data : List Nat} {remaining steps : Nat} {s : World}
    (hp : r.outcome.panic = panic) (hd : r.outcome.words = data) (hg : r.remaining = remaining)
    (ho : r.ops = []) (hs : r.after = s) (ht : r.steps = steps) (hu : r.used = [1]) :
    r = ⟨⟨panic,data⟩,remaining,[],s,steps,[1]⟩ := by
  rcases r with ⟨⟨_,_⟩,_,_,_,_,_⟩
  simp_all

private theorem tag {b : Bool} {i : Nat}
    (h : Read m i (word b.toNat)) (h' : Read m i (word r.outcome.panic.toNat)) :
    r.outcome.panic = b := by
  have eq := stack h' h
  generalize r.outcome.panic = status at eq ⊢
  revert eq; cases status <;> cases b <;> decide

private theorem errorData (cert : Certified q Minimal.entry r w m)
    (a : Address) (lo : w.lo = a) (hi : w.hi = ⟨a.segment,a.offset+1⟩)
    (cell : m.read a = some (word Minimal.tooLong)) :
    r.outcome.words = [Minimal.tooLong] := by
  have len := cert.span.2
  rw [lo,hi] at len
  have count' : r.outcome.words.length = 1 := Nat.add_left_cancel len
  obtain ⟨v,values⟩ := List.length_eq_one_iff.mp count'
  have eq := cert.payload ⟨0,by omega⟩
  have read : scalar m a = some Minimal.tooLong := by
    unfold scalar
    rw [cell]
    rfl
  simp only [lo,Nat.add_zero,values,read,Option.some.injEq] at eq
  change Minimal.tooLong = v at eq
  rw [values,eq]

/-- Uniqueness of the *entire* receipt. This does not constrain unused
cells or require that two legal private allocations have the same address. -/
theorem unique (cls : q.cls = Minimal.contract) (budget : q.budget < 2^64)
    (span : q.args.size < 2^64) (ok : frame q Minimal.entry r w) :
    r = MeteredABI.expected q := by
  obtain ⟨m,cert⟩ := frame_sound ok
  obtain ⟨input,trace,u,used,stop⟩ := bind cert cls budget span
  obtain ⟨noOps,same,_⟩ := cert.noEffects (by rw [cls]; rfl)
  obtain ⟨k,gas,run,len⟩ := dispatch input trace
  have left : r.remaining < feltModulus := cert.gasBound.trans_lt (budget.trans (by decide))
  have charged : q.gas < 2^64 := input.bound
  have paid := cert.gas
  have status := cert.tag
  have start := cert.start
  have finish := cert.finish
  split at run
  · rename_i zero
    obtain ⟨ap,steps,rc,refund,c,v,lo,hi⟩ := empty input gas run
    rw [ap] at stop paid status start finish
    have equal : w.lo = w.hi :=
      Value.relocatable.inj ((fixed start lo).trans (fixed hi finish))
    have len' := cert.span.2
    rw [equal] at len'
    have emptyData := List.length_eq_zero_iff.mp (show r.outcome.words.length = 0 by omega)
    have amount := val left (show 8630 + q.gas < feltModulus by
      have : 8630+2^64 < feltModulus := by decide
      omega) (fixed paid refund)
    have one : u = 1 := congrArg Address.offset (Value.relocatable.inj (stack stop rc))
    simp only [MeteredABI.expected,zero,ne_eq,not_true_eq_false,decide_false]
    exact receiptEq (steps := 14) (tag (r := r) (b := false) c status) emptyData amount noOps same
      (by omega) (by rw [used,one])
  · rename_i nonzero
    obtain ⟨ap,steps,rc,spent,c,a,lo,hi,cell⟩ := nonempty input gas run
    rw [ap] at stop paid status start finish
    have data := errorData cert a (Value.relocatable.inj (fixed start lo))
      (Value.relocatable.inj (fixed finish hi)) cell
    have amount := val left (charged.trans (by decide)) (fixed paid spent)
    have one : u = 1 := congrArg Address.offset (Value.relocatable.inj (stack stop rc))
    simp only [MeteredABI.expected,decide_eq_true nonzero]
    exact receiptEq (steps := 21) (tag (r := r) (b := true) c status) data amount noOps same
      (by omega) (by rw [used,one])

/-- For the matched class and typed dispatch, a given receipt has *some*
witness at the selected step limit exactly under the three public conditions
below. In particular a shorter private execution cannot evade the limit.
This formula does not require a preexisting successful trace. -/
theorem receipt_iff {e : Entry} {table : List (Entry × MeteredABI.Signature)}
    (target : MeteredABI.minimalTarget q e)
    (typed : MeteredABI.validate table) (rows : q.cls.entries = table.map Prod.fst)
    (valid : q.valid e) (span : q.args.size < 2^64) (limit : Nat) :
    (∃ w, MeteredABI.accepts table {q with stepLimit := limit} e r w) ↔
      10000 ≤ q.budget ∧ (MeteredABI.expected q).steps ≤ limit ∧ r = MeteredABI.expected q := by
  obtain ⟨bound,rfl⟩ := MeteredABI.minimal_eq target
  have budget : q.budget < 2^64 := by
    rw [bound] at valid
    exact ((Minimal.valid_iff ..).mp valid).2.2.1
  have cls : q.cls = Minimal.contract := congrArg Request.cls bound
  constructor
  · rintro ⟨w,accepted⟩
    have verified := (Bool.and_eq_true_iff.mp accepted).2
    obtain ⟨_,c⟩ := frame_sound verified
    have eq : r = MeteredABI.expected q :=
      unique (q := {q with stepLimit := limit}) cls budget span verified
    have charged : q.gas + 10000 = q.budget := by
      have h := c.charged
      cases profile : q.profile
      change q.gas + q.profile.charge = q.budget at h
      rw [profile] at h
      exact h
    exact ⟨by omega,by rw [← eq]; exact c.count.2,eq⟩
  · rintro ⟨paid,fits,rfl⟩
    have ok := (MeteredABI.minimal_progress target typed rows valid paid budget span).1
    obtain ⟨hdr,checked⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨MeteredABI.constructed q,Bool.and_eq_true_iff.mpr ⟨hdr,(frame_limit checked limit).mpr fits⟩⟩

/-- A public specification independent of the trace, the allocator and
the resulting private memory. The precharge and limit are checked before
issuing a positive result. -/
def spec (q : Request) : Receipt :=
  if q.args.size = 0 then
    ⟨⟨false,[]⟩,q.budget-1370,[],q.before,14,[1]⟩
  else
    ⟨⟨true,[Minimal.tooLong]⟩,q.budget-10000,[],q.before,21,[1]⟩

def possible (q : Request) (limit : Nat) (r : Receipt) : Bool :=
  decide (10000 ≤ q.budget ∧ (spec q).steps ≤ limit ∧ r = spec q)

private theorem spec_eq (funded : 10000 ≤ q.budget) : MeteredABI.expected q = spec q := by
  have cost : q.profile.charge = 10000 := by cases q.profile; rfl
  by_cases h : q.args.size = 0
  · simp [MeteredABI.expected,Minimal.receipt,spec,h,Request.gas,cost]
    omega
  · simp [MeteredABI.expected,Minimal.receipt,spec,h,Request.gas,cost]

theorem possible_iff {e : Entry} {table : List (Entry × MeteredABI.Signature)}
    (target : MeteredABI.minimalTarget q e)
    (typed : MeteredABI.validate table) (rows : q.cls.entries = table.map Prod.fst)
    (valid : q.valid e) (span : q.args.size < 2^64) (limit : Nat) :
    possible q limit r ↔ ∃ w, MeteredABI.accepts table {q with stepLimit := limit} e r w := by
  rw [receipt_iff target typed rows valid span limit,possible,decide_eq_true_eq]
  by_cases h : 10000 ≤ q.budget
  · rw [spec_eq h]
  · simp [h]

#print axioms unique
#print axioms receipt_iff
#print axioms possible_iff
end MeteredResult
