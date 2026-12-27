import MeteredOZRotationPackets
import MeteredOZSupply

/-! Authorization, ownership rotation and revocation from the original
ERC20Upgradeable image, including arbitrary accepted private witnesses.
The journal is a consequence of the CPU equations, not an input. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredTrace MeteredPayment
open private move from MeteredPaymentArithmetic

namespace MeteredOZ.Rotation
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {q : Request} {m : Store} {r : Receipt} {w : Witness} {a : Felt}

structure Interface (m : Store) (a : Felt) : Prop where
  sys : slot m 21 = ptr 3 0
  reset : slot m 44 = ptr 3 12
  publish : slot m 70 = ptr 3 33
  arg : slot m 45 = word a.val
  zero : slot m 50 = word 0

private theorem ports (c : Certified q entry r w m) (args : q.args = #[a])
    (top : w.fixture.final.ap = 110) (facts : All m interfaceFacts) :
    Interface m a ∧ r.stop = 41 ∧ r.outcome.words = [] := by
  have sys := slot_eq (inputFor c rfl 2 _ rfl)
  have calldata := slot_eq (inputFor c rfl 3 _ rfl)
  have first : m.read ⟨4,0⟩ = some (.felt a) := by
    apply c.execution.inputs ⟨⟨4,0⟩,.felt a⟩
    refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
      (.inl (Array.mem_append.mpr (.inr ?_)))))))
    rw [args]
    exact Array.mem_mapIdx.mpr ⟨0,by simp,rfl⟩
  simp only [interfaceFacts,head,Fact.Holds] at facts
  obtain ⟨input,body,arg,base,reset,publish,stop,out,ret,lo,hi,zero,_⟩ := facts
  rw [calldata] at input
  have actual : slot m 45 = word a.val := by
    rw [arg,body,fixed input first]
    simp [word,Felt.ofNat,Nat.mod_eq_of_lt a.isLt]
  rw [sys] at base
  rw [base] at reset
  have write := move (z := 12) reset (by decide)
  rw [write] at publish
  have event := move (z := 33) publish (by decide)
  rw [event] at stop
  have response := slot_eq c.system
  have start := slot_eq c.start
  have finish := slot_eq c.finish
  rw [top] at response start finish
  have same : w.lo = w.hi := Value.relocatable.inj
    (start.symm.trans (lo.trans (hi.symm.trans finish)))
  have count := c.span.2
  rw [same] at count
  refine ⟨⟨base,write,event,actual,zero⟩,?_,List.length_eq_zero_iff.mp (by omega)⟩
  exact congrArg Address.offset (Value.relocatable.inj
    (response.symm.trans (ret.trans (out.trans (move stop (by decide))))))

structure Gas where
  read : Nat
  info : Nat
  clear : Nat
  again : Nat
  assign : Nat
  publish : Nat

def operations (ctx : Context) (a : Nat) (g : Gas) : List Op :=
  [.read g.read ownerKey ctx.caller,.info g.info ctx.caller ctx.address ctx.selector,
   .write g.clear pendingKey 0,.read g.again ownerKey ctx.caller,
   .write g.assign ownerKey a,.emit g.publish [topic,ctx.caller,a] []]

def rotate (s : World) (a : Nat) : World :=
  ⟨(ownerKey,a)::(pendingKey,0)::s.cells,s.events ++ [([topic,s.get ownerKey,a],[])]⟩

private theorem committed (c : Certified q entry r w m) (args : q.args = #[a])
    (ok : recognizes q.cls) (success : r.outcome.panic = false) :
    q.before.get ownerKey = q.ctx.caller ∧ r.outcome.words = [] ∧
    r.after = rotate q.before a.val ∧ ∃ g, r.ops = operations q.ctx a.val g := by
  obtain ⟨top,common,_⟩ := enforced ok c success
  change w.fixture.final.ap = 110 at top
  simp only [successGoal,append] at common
  obtain ⟨body,permissionFacts,events,first,clear,second,changeOwner⟩ := common
  obtain ⟨p,stop,empty⟩ := ports c args top body
  have journal := c.journal
  rw [stop] at journal
  obtain ⟨x,xs,_,one,h,t⟩ := pop journal (by decide)
  obtain ⟨gr,v,rfl,live,small⟩ := readPacket p.sys first (by decide) h
  obtain ⟨x,xs,_,two,h,t⟩ := pop (i := 7) t (by decide)
  obtain ⟨gi,rfl,who⟩ := permission p.sys permissionFacts h
  have valid := c.valid
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have caller : q.ctx.caller < feltModulus := Nat.lt_trans valid.1.1.1.1.1.1.1.1 (by decide)
  have auth : v = q.ctx.caller := val small caller (live.symm.trans who)
  rw [auth] at one
  obtain ⟨x,xs,_,three,h,t⟩ := pop (i := 12) t (by decide)
  obtain ⟨gc,rfl⟩ := writePacket p.reset clear (by decide) (by decide) p.zero h
  obtain ⟨x,xs,_,four,h,t⟩ := pop (i := 19) t (by decide)
  obtain ⟨ga,v,rfl,old,fits⟩ := readPacket p.reset second (by decide) h
  obtain ⟨x,xs,_,five,h,t⟩ := pop (i := 26) t (by decide)
  obtain ⟨gw,rfl⟩ := writePacket p.reset changeOwner (by decide) a.isLt p.arg h
  obtain ⟨x,xs,_,six,h,t⟩ := pop (i := 33) t (by decide)
  obtain ⟨ge,rfl⟩ := publication p.publish old p.arg fits a.isLt events h
  rw [two,three,four,five,six,done (i := 41) t] at one
  have state := (c.onSuccess success).1
  rw [one] at state
  simp only [replay] at state
  split at state <;> try contradiction
  rename_i owner
  split at state <;> try contradiction
  rename_i oldValue
  have same : ({q.before with cells := (pendingKey,0)::q.before.cells} : World).get ownerKey =
      q.before.get ownerKey := by
    simp [World.get,List.lookup,show (ownerKey == pendingKey) = false by decide]
  rw [same,owner] at oldValue
  subst v
  refine ⟨owner,empty,?_,⟨gr,gi,gc,ga,gw,ge⟩,one⟩
  rw [← Option.some.inj state,rotate,owner]

variable {table : List (Entry × MeteredABI.Signature)}

/-- Any success is authorized by the live owner and has exactly two writes
and one event. Any panic preserves the full old world, including events. -/
theorem rotation_all (ok : recognizes q.cls) (args : q.args = #[a])
    (accepted : MeteredABI.accepts table q entry r w) :
    (r.outcome.panic = true ∧ r.after = q.before) ∨
    (r.outcome = ⟨false,[]⟩ ∧ q.before.get ownerKey = q.ctx.caller ∧
     r.after = rotate q.before a.val ∧ ∃ g, r.ops = operations q.ctx a.val g) := by
  obtain ⟨m,c⟩ := frame_sound (Bool.and_eq_true_iff.mp accepted).2
  cases status : r.outcome.panic with
  | true => exact .inl ⟨rfl,(c.onPanic status).1⟩
  | false =>
    obtain ⟨owner,empty,world,ops⟩ := committed c args ok status
    refine .inr ⟨?_,owner,world,ops⟩
    exact (show r.outcome = ⟨r.outcome.panic,r.outcome.words⟩ from rfl).trans
      (by rw [status,empty])

theorem isolation (s : World) (n : Nat) :
    (rotate s n).get ownerKey = n ∧ (rotate s n).get pendingKey = 0 ∧
    ∀ k, k ≠ ownerKey → k ≠ pendingKey → (rotate s n).get k = s.get k := by
  have diff : (pendingKey == ownerKey) = false := by decide
  simp [rotate,World.get,List.lookup,diff]
  intro k x y
  simp [show (k == ownerKey) = false by simpa using x,show (k == pendingKey) = false by simpa using y]

/-- Conservation covers both u256 limbs even for a refused transfer. -/
theorem preserves_supply (ok : recognizes q.cls) (args : q.args = #[a])
    (accepted : MeteredABI.accepts table q entry r w) :
    r.after.get supplyKey = q.before.get supplyKey ∧
    r.after.get (supplyKey+1) = q.before.get (supplyKey+1) := by
  rcases rotation_all ok args accepted with h | h
  · rw [h.2]; exact ⟨rfl,rfl⟩
  rw [h.2.2.1]
  have keep := (isolation q.before a.val).2.2
  exact ⟨keep _ (by decide) (by decide),keep _ (by decide) (by decide)⟩

/-- A distinct replacement prevents the former caller from making another
successful transfer, even with a completely different private witness. -/
theorem revoked {q' : Request} {a' : Felt} {r' : Receipt} {w' : Witness}
    (ok : recognizes q.cls) (args : q.args = #[a]) (accepted : MeteredABI.accepts table q entry r w)
    (success : r.outcome.panic = false) (distinct : a.val ≠ q.ctx.caller)
    (same : q'.cls = q.cls)
    (caller : q'.ctx.caller = q.ctx.caller) (state : q'.before = r.after)
    (next : q'.args = #[a']) (retry : MeteredABI.accepts table q' entry r' w') :
    r'.outcome.panic = true ∧ r'.after = r.after := by
  rcases rotation_all ok args accepted with h | h
  · simp [success] at h
  have checked : recognizes q'.cls := same.symm ▸ ok
  rcases rotation_all checked next retry with failed | other
  · exact ⟨failed.1,failed.2.trans state⟩
  have live := other.2.1
  rw [state,h.2.2.1,(isolation _ _).1,caller] at live
  exact False.elim (distinct live)

#print axioms rotation_all
#print axioms isolation
#print axioms preserves_supply
#print axioms revoked
end MeteredOZ.Rotation
