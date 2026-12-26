import MeteredCounterLedger

/-! Recover the counter's input stack, executable walk and terminal
receipt from either a successful or a panicking class call. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

/-- The two slots in the original single-owner counter class. -/
def ownerKey : Nat := 376313616497945473624065492941162130666019289552693032300931764466904068779

/-- The static slots in a counter call. -/
structure StartData (m : Store) (gas : Nat) : Prop where
  program : Program m (image contract)
  rc : Read m 0 (ptr 2 0)
  fuel : Read m 1 (word gas)
  system : Read m 2 (ptr 3 0)
  lo : Read m 3 (ptr 4 0)
  frame : Read m 5 (ptr 1 0)
  returnPc : Read m 6 (ptr 5 0)
  bound : gas < 2^64
  checked : Ranges m

/-- The common entry layout, with every calldata word bound. -/
structure Entered (m : Store) (args : Array Felt) (gas : Nat) : Prop extends StartData m gas where
  hi : Read m 4 (ptr 4 args.size)
  data : ∀ i : Fin args.size, m.read ⟨4,i⟩ = some (.felt args[i])

/-- The common result layout with no assumption on the panic allocator. -/
structure Returned (m : Store) (ap used left stop : Nat) (out : Metered.Outcome) : Prop where
  rc : Read m (ap-6) (ptr 2 used)
  gas : Read m (ap-5) (word left)
  system : Read m (ap-4) (ptr 3 stop)
  tag : Read m (ap-3) (word out.panic.toNat)
  payload : ∃ a b, Read m (ap-2) (.relocatable a) ∧ Read m (ap-1) (.relocatable b) ∧
    Buffer m a b out.words

variable {m : Store} {q : Request} {e : Entry} {r : Receipt} {w : Witness}

/-- Unlike the proof of a particular selector, this lemma needs no
specific calldata arity or gas threshold beyond the original admission. -/
theorem openFrame (c : Certified q e r w m) (target : q.cls = contract)
    (port : e.ports = [.rc]) :
    Entered m q.args q.gas ∧ Walk m w.fixture.final.ap r.steps (reg e.offset 7 7) ∧
      ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u) := by
  have cpu := c.execution
  have head : ∀ b ∈ block 1 0 #[ptr 2 0,word q.gas,ptr 3 0,ptr 4 0,ptr 4 q.args.size,
      ptr 1 0,ptr 5 0], m.read b.address = some b.value := by
    intro b member
    apply cpu.inputs
    change b ∈ inputs q e
    rw [inputs,port]
    exact Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl
      (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl member)))))))
  have calldata : ∀ b ∈ block 4 0 (q.args.map Value.felt), m.read b.address = some b.value := by
    intro b member
    exact cpu.inputs b (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl
      (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inr member))))))))
  have len := c.arity
  rw [port] at len
  obtain ⟨u,used⟩ := List.length_eq_one_iff.mp len
  let alloc : Builtin.Allocation := ⟨2,u,u,some ⟨1,w.fixture.final.ap-5-1⟩⟩
  have rc : (Builtin.RangeCheck.binding .standard alloc).Valid m.read := by
    apply cpu.builtins
    change _ ∈ (bindings e r w.fixture.final.ap).map Prod.snd
    rw [bindings,used,port]
    exact .head _
  have valid := c.valid
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have small : q.gas < 2^64 := (Nat.sub_le ..).trans_lt valid.1.1.2
  refine ⟨⟨⟨?_,block_read head ⟨0,by simp⟩,block_read head ⟨1,by simp⟩,block_read head ⟨2,by simp⟩,
      block_read head ⟨3,by simp⟩,block_read head ⟨5,by simp⟩,
      block_read head ⟨6,by simp⟩,small,?_⟩,block_read head ⟨4,by simp⟩,?_⟩,
    ⟨statement q e r w,w.fixture.successors.toList,rfl,rfl,?_,by simpa using c.count.1.symm⟩,u,used,?_⟩
  · rw [← target]
    intro i
    have h := cpu.code i
    change m.read ⟨0,0+i.val⟩ = _ at h
    rw [Nat.zero_add] at h
    exact h
  · intro i v cell
    have pos : i < u := rc.2.1.1 cell rfl
    have atSlot : Builtin.RangeCheck.Accepts .standard (m.read ⟨2,i⟩) :=
      ((Builtin.RangeCheck.validate_iff .standard alloc m).mp
        ((Builtin.Binding.validate_iff _ _).mpr rc)).2.2.2 i pos
    rw [cell] at atSlot
    obtain ⟨f,eq,bound⟩ := atSlot
    exact ⟨f,Option.some.inj eq,bound⟩
  · intro i
    simpa using block_read calldata ⟨i,by simp⟩
  · have eq : (statement q e r w).initial = reg e.offset 7 7 := by
      change initial e = _
      rw [initial,port]; rfl
    rw [← eq]
    exact cpu.steps
  · have stop := rc.2.2.1
    simpa [Builtin.Binding.StopMatches,Builtin.RangeCheck.stop,alloc,Builtin.Allocation.addr,
      Read,ptr] using stop

/-- Derive *all* public fields by reading the return stack and reconciling
it with exactly the system prefix that led here. -/
theorem closeFrame {ops : List Op} {steps used left : Nat} {o : Metered.Outcome} {after : World}
    (c : Certified q e r w m)
    (slot : ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u))
    (cells : Returned m w.fixture.final.ap used left (ops.map Op.size).sum o)
    (checked : Journal m q.ctx r (ops.map Op.size).sum ops)
    (budget : left < feltModulus) (length : r.steps = steps)
    (settled : close q.before ops o = some after) : r = ⟨o,left,ops,after,steps,[used]⟩ := by
  have valid := c.valid
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have upper : r.remaining < feltModulus := c.gasBound.trans_lt
    (valid.1.1.2.trans (show 2^64 < feltModulus by decide))
  obtain ⟨u,usage,rc⟩ := slot
  rw [Nat.sub_sub] at rc
  have same : u = used := congrArg Address.offset (Value.relocatable.inj (stack rc cells.rc))
  subst u
  have gas := val upper budget (fixed c.gas cells.gas)
  have panic : r.outcome.panic = o.panic := by
    have h := fixed c.tag cells.tag
    generalize r.outcome.panic = b at h ⊢
    generalize o.panic = p at h ⊢
    revert h; cases b <;> cases p <;> decide
  have stop : r.stop = (ops.map Op.size).sum :=
    congrArg Address.offset (Value.relocatable.inj (fixed c.system cells.system))
  have operations := checked.doneAt stop
  obtain ⟨a,b,lo,hi,words⟩ := cells.payload
  rw [← Value.relocatable.inj (fixed c.start lo),← Value.relocatable.inj (fixed c.finish hi)] at words
  have data := Buffer.payload c words
  have out : r.outcome = o := by
    cases h : r.outcome; cases o; rw [h] at panic data
    rw [Metered.Outcome.mk.injEq]; exact ⟨panic,data⟩
  have final := c.applied
  rw [operations,out,settled] at final
  cases r
  rw [Receipt.mk.injEq]
  exact ⟨out,gas,operations,(Option.some.inj final).symm,length,usage⟩

#print axioms openFrame
#print axioms closeFrame
end MeteredCounter
