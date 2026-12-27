import MeteredOZSpendPublication

/-! The shared transfer body. The two copies of a map access have distinct
builtin rows. Derive the same key independently at each read and write. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPayment

namespace MeteredOZ.Spend

structure Arguments (m : Store) (z pos a b : Nat) (n : Amount) : Prop where
  range : Range m z
  hash : Hash m (z+2)
  system : slot m (z+3) = ptr 3 pos
  left : slot m (z+4) = word a
  right : slot m (z+5) = word b
  amount : n.At m (z+6) (z+7)

variable {m : Store} {ctx : Context} {p u h i who rc d a b sender spender : Nat} {n : Amount}

theorem balance_key (inp : Inputs m) (ptrH : Hash m h) (ptrR : Range m rc)
    (principal : slot m who = word a) (offset : p = 0 ∨ p = 3)
    (facts : All m (rawBalance i h p who)) (choice : (normalize (i+1) rc).Holds m) :
    slot m (i+8) = word (balance a) := by
  simp only [rawBalance,head,Fact.Holds] at facts
  obtain ⟨label,x,y,out,_⟩ := facts
  rw [label] at x
  rw [principal] at y
  exact normalized (ptrH.read inp.rows x y out offset) ptrR inp.narrow choice

theorem grant_key (inp : Inputs m) (ptrH : Hash m h) (ptrR : Range m rc)
    (left : slot m who = word a) (right : slot m u = word b)
    (facts : All m (rawGrant i h who u)) (choice : (normalize (i+2) rc).Holds m) :
    slot m (i+9) = word (grant a b) := by
  simp only [rawGrant,head,Fact.Holds] at facts
  obtain ⟨label,x,y,out,z,t,result,_⟩ := facts
  rw [label] at x
  rw [left] at y
  rw [right] at t
  rw [ptrH.read inp.rows x y out (.inl rfl)] at z
  exact normalized (ptrH.read inp.rows z t result (.inr rfl)) ptrR inp.narrow choice

def permitOps (gas : Nat → Nat) (p a b : Nat) (n : Amount) :=
  writesAt gas p (grant a b) n ++ [publish (gas (p+14)) approved a b n]

/-- The approval body runs both for approve and after a finite grant has
been charged. The latter must publish the new grant, not the debit amount. -/
theorem permit (inp : Inputs m) (args : Arguments m (d+40) p a b n)
    (fits : a < feltModulus) (limit : b < feltModulus) (rows : (permitRows d).Holds m) :
    a ≠ 0 ∧ b ≠ 0 ∧ Range m (d+96) ∧ Hash m (d+98) ∧ slot m (d+99) = ptr 3 (p+22) ∧
    Traffic m ctx p (permitOps (gasAt m) p a b n) (p+22) := by
  simp only [permitRows,Need.Holds,head,Fact.Holds] at rows
  obtain ⟨nz,ne,key,norm,writes,⟨next,r,h,finish,_⟩,emitted⟩ := rows
  have storage := grant_key inp args.hash args.range args.left args.right key norm
  have issued := write_pair (ctx := ctx) writes args.system storage (grant_lt a b) args.amount
  rw [show slot m (d+43) = ptr 3 p from args.system] at next
  obtain ⟨last,pub⟩ := event (ctx := ctx) emitted (advance next (by decide)) args.left args.right
    args.amount (by decide) fits limit
  exact ⟨fun h => nz (args.left.trans (congrArg word h)),fun h => ne (args.right.trans (congrArg word h)),
    args.range.add r (by decide),args.hash.add h,finish.trans last,issued.append pub⟩

def takeOps (gas : Nat → Nat) (p a : Nat) (old new : Amount) :=
  readsAt gas p (balance a) old ++ writesAt gas (p+14) (balance a) new

def giveOps (gas : Nat → Nat) (p a b : Nat) (n old new : Amount) :=
  readsAt gas p (balance b) old ++ writesAt gas (p+14) (balance b) new ++
    [publish (gas (p+28)) sent a b n]

/-- The recipient is read *after* both sender writes. -/
structure Next (m : Store) (d p : Nat) : Prop where
  range : Range m (d+141)
  hash : Hash m (d+143)
  system : slot m (d+144) = ptr 3 (p+28)

theorem take (inp : Inputs m) (args : Arguments m (d+41) p a b n)
    (rows : (takeRows d).Holds m) :
    Next m d p ∧ ∃ x y : Amount, x.value = y.value + n.value ∧
      Traffic m ctx p (takeOps (gasAt m) p a x y) (p+28) := by
  simp only [takeRows,Need.Holds,head,Fact.Holds] at rows
  obtain ⟨readKey,readNorm,⟨rc,sys,key,_⟩,reads,math,writeKey,writeNorm,writes,rf,hf,sf,_⟩ := rows
  have location := balance_key inp args.hash args.range args.left (.inl rfl) readKey readNorm
  obtain ⟨r,s,x,old,rd⟩ := read_pair (ctx := ctx) reads (sys.trans args.system)
    (key.trans location) (balance_lt a) (args.range.add rc (by decide)) inp.narrow
  obtain ⟨rc',y,new,sub⟩ := debit_checked r inp.narrow old args.amount math
  have toWrite := balance_key inp args.hash rc' args.left (.inr rfl) writeKey writeNorm
  have wr := write_pair (ctx := ctx) writes s toWrite (balance_lt a) new
  rw [s] at sf
  exact ⟨⟨rc'.add rf (by decide),args.hash.add hf,advance sf (by decide)⟩,x,y,sub,rd.append wr⟩

theorem give (inp : Inputs m) (args : Arguments m (d+41) p a b n)
    (fits : a < feltModulus) (limit : b < feltModulus)
    (next : Next m d p) (rows : (giveRows d).Holds m) :
    slot m (d+264) = ptr 3 (p+64) ∧ All m (resultRows (d+268) (d+264)) ∧
    ∃ x y : Amount, y.value = x.value + n.value ∧
      Traffic m ctx (p+28) (giveOps (gasAt m) (p+28) a b n x y) (p+64) := by
  simp only [giveRows,Need.Holds,head,Fact.Holds] at rows
  obtain ⟨readKey,readNorm,⟨rc,sys,key,_⟩,reads,math,writeKey,writeNorm,writes,
    ⟨sf,base,finish,_⟩,pub,ret⟩ := rows
  have location := balance_key inp next.hash next.range args.right (.inl rfl) readKey readNorm
  obtain ⟨r,s,x,old,rd⟩ := read_pair (ctx := ctx) reads (sys.trans next.system)
    (key.trans location) (balance_lt b) (next.range.add rc (by decide)) inp.narrow
  obtain ⟨rc',y,new,add⟩ := credit_checked r inp.narrow old args.amount math
  have toWrite := balance_key inp next.hash rc' args.right (.inr rfl) writeKey writeNorm
  have wr := write_pair (ctx := ctx) writes s toWrite (balance_lt b) new
  rw [s] at sf
  obtain ⟨out,publication⟩ := event (ctx := ctx) pub (base.trans (advance sf (by decide)))
    args.left args.right args.amount (by decide) fits limit
  exact ⟨finish.trans out,ret,x,y,add,(rd.append wr).append publication⟩

variable {q : Request} {e : Entry} {r : Receipt} {w : Witness} {pc : Nat}

/-- Evidence of a paid call is fully determined by the two balances as
they were read and the two values written. No gas or trace constraints
are needed beyond those of the original frame check. -/
structure Settlement (m : Store) (ctx : Context) (p a b : Nat) (n : Amount) where
  oldA : Amount
  newA : Amount
  oldB : Amount
  newB : Amount
  debit : oldA.value = newA.value + n.value
  credit : newB.value = oldB.value + n.value
  traffic : Traffic m ctx p (takeOps (gasAt m) p a oldA newA ++
    giveOps (gasAt m) (p+28) a b n oldB newB) (p+64)

theorem paid (ok : transfers q.cls pc d) (cert : Certified q e r w m)
    (tag : slot m (w.fixture.final.ap-3) = word 0)
    (live : (body pc d).Live m w.fixture.final.ap)
    (inp : Inputs m) (args : Arguments m (d+41) p a b n)
    (left : slot m (d+45) ≠ word 0) (right : slot m (d+46) ≠ word 0)
    (fits : a < feltModulus) (limit : b < feltModulus) :
    r.stop = p+64 ∧ r.outcome.words = [1] ∧ Nonempty (Settlement m q.ctx p a b n) := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  have prog := MeteredPrice.program ⟨q,rfl,cert⟩
  obtain ⟨there,facts⟩ := covers_sound first prog tag (by simpa [Nonzero] using left) live
  obtain ⟨height,next⟩ := covers_sound last prog tag (by simpa [Nonzero] using right) there
  obtain ⟨legs,x,y,sub,rd⟩ := take (ctx := q.ctx) inp args facts
  obtain ⟨finish,result,t,u,add,wr⟩ := give (ctx := q.ctx) inp args fits limit legs next
  obtain ⟨stop,one⟩ := output cert height result finish
  exact ⟨stop,one,⟨⟨x,y,t,u,sub,add,rd.append wr⟩⟩⟩

#print axioms balance_key
#print axioms grant_key
#print axioms permit
#print axioms paid
end MeteredOZ.Spend
