import MeteredOZSpendTraffic

/-! Bind the entire Transfer or Approval packet to the CPU, including both
event spans. The allocator is untrusted. A successful receipt must contain
one return word, with value one, and the exact System stop. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPayment
open private scalarOf from MeteredPaymentPackets

namespace MeteredOZ.Spend

variable {m : Store} {ctx : Context} {i t a b k offset lo hi sys z u : Nat} {x y : Value}
  {n : Amount}

private theorem topics (base : m.read ⟨3,i⟩ = some x)
    (endAt : m.read ⟨3,i+1⟩ = some y) (step : ValueSum x (word 3) y)
    (cell : Fetch m x 0 (word t)) (ha : Fetch m x 1 (word a)) (hb : Fetch m x 2 (word b))
    (topic : t < feltModulus) (left : a < feltModulus) (right : b < feltModulus) :
    span m 3 i = some [t,a,b] := by
  cases x with
  | felt => contradiction
  | relocatable p =>
    rw [advance step (by decide)] at endAt
    simp only [Fetch,Nat.add_zero] at cell ha hb
    have key := scalarOf cell topic
    have av := scalarOf ha left
    have bv := scalarOf hb right
    simp [span,pointer,base,endAt,ptr,words,key,av,bv,show p.offset+3 ≤ 4096+p.offset by omega]

private theorem payload (base : m.read ⟨3,i⟩ = some x)
    (endAt : m.read ⟨3,i+1⟩ = some y) (step : ValueSum x (word 2) y)
    (ha : Fetch m x 0 (word n.lo.val)) (hb : Fetch m x 1 (word n.hi.val)) :
    span m 3 i = some [n.lo.val,n.hi.val] := by
  cases x with
  | felt => contradiction
  | relocatable p =>
    rw [advance step (by decide)] at endAt
    simp only [Fetch,Nat.add_zero] at ha hb
    have av := scalarOf ha (small n.lo)
    have bv := scalarOf hb (small n.hi)
    simp [span,pointer,base,endAt,ptr,words,av,bv,show p.offset+2 ≤ 4096+p.offset by omega]

def publish (g t a b : Nat) (n : Amount) := Op.emit g [t,a,b] [n.lo.val,n.hi.val]

theorem event (facts : All m (eventRows i sys t z u lo hi))
    (system : slot m sys = ptr 3 offset)
    (first : slot m z = word a) (second : slot m u = word b) (amount : n.At m lo hi)
    (topic : t < feltModulus) (left : a < feltModulus) (right : b < feltModulus) :
    slot m (i+20) = ptr 3 (offset+8) ∧
    Traffic m ctx offset [publish (gasAt m offset) t a b n] (offset+8) := by
  simp only [eventRows,head,Fact.Holds] at facts
  obtain ⟨av,bv,l,h,v,headCell,keyA,keyB,dataA,dataB,kl,kh,dl,dh,
    cmd,kind,ks,ke,ds,de,zero,tag,tail,_⟩ := facts
  rw [v] at headCell
  rw [av,first] at keyA
  rw [bv,second] at keyB
  rw [l,amount.1] at dataA
  rw [h,amount.2] at dataB
  rw [system,cmd] at kind
  rw [system,kl] at ks
  rw [system,dl] at ds
  rw [system] at ke de tail
  rw [system,zero] at tag
  have command : scalar m ⟨3,offset⟩ = some (ascii "EmitEvent") := scalarOf kind (by decide)
  have keys := topics (i := offset+2) ks ke kh headCell keyA keyB topic left right
  have data := payload (i := offset+4) ds de dh dataA dataB
  have flag : scalar m ⟨3,offset+7⟩ = some 0 := scalarOf tag (by decide)
  refine ⟨advance tail (by decide),.step ?_ .endAt⟩
  intro op row
  simp [record,command,keys,data,flag,ascii,Option.bind_eq_some_iff] at row
  obtain ⟨g,hg,_,reply⟩ := row
  split at reply
  · simp [eventError,flag,Option.bind_eq_some_iff] at reply
  · simp [Option.bind_eq_some_iff] at reply
    simpa only [publish,gasAt,hg,Option.getD_some] using reply.2.2.symm

variable {q : Request} {e : Entry} {r : Receipt} {w : Witness}

theorem output (c : Certified q e r w m) (top : w.fixture.final.ap = i+9)
    (facts : All m (resultRows i sys)) (stop : slot m sys = ptr 3 k) :
    r.stop = k ∧ r.outcome.words = [1] := by
  simp only [resultRows,head,Fact.Holds] at facts
  obtain ⟨one,v,low,plus,last,_⟩ := facts
  have left := slot_eq c.start
  have right := slot_eq c.finish
  have ending := slot_eq c.system
  rw [top] at left right ending
  have base : slot m i = .relocatable w.lo := low.symm.trans left
  rw [base,one] at v
  rw [base,show slot m (i+8) = .relocatable w.hi from right] at plus
  have eq := Value.relocatable.inj (plusOne plus)
  have len := c.span.2
  rw [eq] at len
  have size : r.outcome.words.length = 1 := Nat.add_left_cancel len
  refine ⟨congrArg Address.offset (Value.relocatable.inj (ending.symm.trans (last.trans stop))),?_⟩
  apply List.ext_getElem size
  intro j hj _
  have zero : j = 0 := by omega
  subst j
  exact Option.some.inj ((c.payload ⟨0,hj⟩).symm.trans (scalarOf v (by decide : 1 < feltModulus)))

#print axioms event
#print axioms output
end MeteredOZ.Spend
