import MeteredCounterRead

/-! Recover the exact public receipt from an arbitrary accepted getter
execution, independent of the allocation, hint outputs and private trace. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

variable {m : Store} {g v last n : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

/-- Actual success layout in the CPU's execution segment. -/
structure SuccessCells (m : Store) (v gas : Nat) : Prop where
  rc : Read m 18 (ptr 2 2)
  remaining : Read m 19 (word gas)
  system : Read m 20 (ptr 3 7)
  tag : Read m 21 (word 0)
  payload : ∃ a, Read m 22 (.relocatable a) ∧ Read m 23 (ptr a.segment (a.offset+1)) ∧
    m.read a = some (word v)

/-- The getter copies its storage value into a span of exactly one
word. The final RET fixes the trace length as well as the output AP. -/
theorem leaveRead (ctx : Start m (g+4480)) (run : Walk m last n (reg 62 16 7))
    (read : Read m 14 (word v)) (left : m.read ⟨3,4⟩ = some (word (g-5000))) :
    last = 24 ∧ n = 11 ∧ SuccessCells m v (g-5000+1640) := by
  have p := ctx.program
  obtain ⟨_,_,_,_,r63,t62⟩ := indexed p run 14 0 2 1 false ctx.rc win rfl rfl rfl rfl
  obtain ⟨_,_,paid,cell,r64,t63⟩ := indexed p r63 16 2 3 4 true ctx.system win rfl rfl rfl rfl
  rw [fixed cell left] at paid
  obtain ⟨_,r66,t64⟩ := reserve p r64 6 6 win rfl (immediate p 65 1 (by decide) rfl) rfl rfl rfl
  obtain ⟨a,_,alloc,value,r67,t66⟩ := indirect p r66 14 17 win rfl read rfl rfl
  obtain ⟨_,_,_,rc,base,inc,r69,t67⟩ := addCell p r67 18 0 ⟨0,68⟩ win rfl
    (immediate p 68 2 (by decide) rfl) rfl 69 rfl
  rw [stack base ctx.rc] at inc
  rw [offsetFromZero (by decide) inc] at rc
  obtain ⟨_,_,_,refund,x,add,r71,t69⟩ := addCell p r69 19 16 ⟨0,70⟩ win rfl
    (immediate p 70 1640 (by decide) rfl) rfl 71 rfl
  rw [stack x paid] at add
  have small : g-5000+1640 < feltModulus := by
    have := ctx.bound
    have : 2^64 < feltModulus := by decide
    omega
  rw [appendWord small add] at refund
  obtain ⟨_,_,_,sys,b,s,r73,t71⟩ := addCell p r71 20 2 ⟨0,72⟩ win rfl
    (immediate p 72 7 (by decide) rfl) rfl 73 rfl
  rw [stack b ctx.system] at s
  rw [offsetFromZero (by decide) s] at sys
  obtain ⟨_,tag,r75,t73⟩ := copyCell p r73 21 6 ⟨0,74⟩ win rfl
    (immediate p 74 0 (by decide) rfl) rfl 75 rfl
  obtain ⟨_,start,r76,t75⟩ := copyCell p r75 22 6 ⟨1,17⟩ win rfl alloc rfl 76 rfl
  obtain ⟨_,_,_,finish,ptrCell,step,r78,t76⟩ := addCell p r76 23 17 ⟨0,77⟩ win rfl
    (immediate p 77 1 (by decide) rfl) rfl 78 rfl
  rw [stack ptrCell alloc] at step
  rw [plusOne step] at finish
  obtain ⟨_,done,t78⟩ := ret p r78 5 6 win rfl 0 ⟨5,0⟩ ctx.frame ctx.returnPc rfl
  obtain ⟨stop,len⟩ := finishWalk done
  exact ⟨stop.symm,by omega,rc,refund,sys,tag,a,start,finish,value⟩

variable {caller owner budget limit : Nat} {s : World} {r : Receipt} {w : Witness}


/-- The checked system stop permits no suffix after a single record. -/
theorem singleOp {op : Op} (head : ∃ rest, r.ops = op :: rest)
    (stop : r.stop = op.size) : r.ops = [op] := by
  obtain ⟨rest,eq⟩ := head
  rw [eq]
  cases rest with
  | nil => rfl
  | cons a xs =>
    have pos : 0 < a.size := by cases a <;> simp [Op.size]; split <;> decide
    simp only [Receipt.stop,eq,List.map_cons,List.sum_cons] at stop
    omega

/-- A one-word output is the value read in the same accepted store. -/
theorem oneWord {req : Request} {e : Entry} (c : Certified req e r w m)
    {a : Address} (lo : w.lo = a) (hi : w.hi = ⟨a.segment,a.offset+1⟩)
    (cell : m.read a = some (word v)) (bound : v < feltModulus) : r.outcome.words = [v] := by
  have len := c.span.2
  rw [lo,hi] at len
  have count : r.outcome.words.length = 1 := Nat.add_left_cancel len
  obtain ⟨x,values⟩ := List.length_eq_one_iff.mp count
  have eq := c.payload ⟨0,by omega⟩
  simp only [lo,Nat.add_zero,values,scalarWord cell bound,Option.some.injEq] at eq
  change v = x at eq
  rw [values,eq]

private theorem successful (c : Certified {(request caller owner s budget) with stepLimit := limit} entry r w m)
    (ap : w.fixture.final.ap = 24) (steps : r.steps = 28)
    (read : ∃ rest, r.ops = .read (budget-14480) key (s.get key) :: rest)
    (slot : ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u))
    (cells : SuccessCells m (s.get key) (budget-17840))
    (amount : s.get key < 2^128) (budgetFits : budget < 2^64) :
    r = success s budget := by
  obtain ⟨u,used,ptrEnd⟩ := slot
  have sys := c.system
  have paid := c.gas
  have status := c.tag
  have start := c.start
  have finish := c.finish
  rw [ap] at ptrEnd sys paid status start finish
  have stop : r.stop = 7 := congrArg Address.offset (Value.relocatable.inj (fixed sys cells.system))
  have ops := singleOp read stop
  have two : u = 2 := congrArg Address.offset (Value.relocatable.inj (fixed ptrEnd cells.rc))
  rw [two] at used
  have fuel := val (c.gasBound.trans_lt (budgetFits.trans (by decide)))
    ((Nat.sub_le ..).trans_lt (budgetFits.trans (by decide))) (fixed paid cells.remaining)
  have tag : r.outcome.panic = false := by
    have h := fixed status cells.tag
    generalize r.outcome.panic = b at h ⊢
    revert h; cases b <;> decide
  obtain ⟨a,lo,hi,cell⟩ := cells.payload
  have data := oneWord c (Value.relocatable.inj (fixed start lo))
    (Value.relocatable.inj (fixed finish hi)) cell (amount.trans (by decide))
  have applied : close s r.ops r.outcome = some r.after := c.applied
  rw [ops] at applied
  have same : s = r.after := by simpa [close,replay,settle,tag] using applied
  rcases r with ⟨⟨_,_⟩,_,_,_,_,_⟩
  simp only [success,Receipt.mk.injEq,Outcome.mk.injEq]
  exact ⟨⟨tag,data⟩,fuel,ops,same.symm,steps,used⟩

/-- Every accepted execution of the funded getter at this exact target
and a u128 counter value has the same complete receipt. -/
theorem unique (paid : 19480 ≤ budget) (fits : s.get key < 2^128)
    (ok : frame {(request caller owner s budget) with stepLimit := limit} entry r w) : r = success s budget := by
  obtain ⟨m,c⟩ := frame_sound ok
  have bound : budget < 2^64 := ((valid_iff (caller := caller) (owner := owner)
    (s := s) (budget := budget)).mp c.valid).2.2.1
  obtain ⟨ctx,run,slot⟩ := initialState c bound
  have fuel : budget-10000 = budget-14480+4480 := by omega
  rw [fuel] at ctx
  obtain ⟨cpu,_,r36,t0⟩ := enterRead ctx run
  have gas : budget-14480 < 2^64 := (Nat.sub_le ..).trans_lt bound
  obtain ⟨ops,left,tag,payload⟩ := readResult ok c cpu (by omega) gas
  obtain ⟨_,value,r62,t36⟩ := branch ctx r36 tag payload fits
  obtain ⟨ap,len,cells⟩ := leaveRead ctx r62 value left
  rw [show budget-14480-5000+1640 = budget-17840 from by omega] at cells
  exact successful c ap (by omega) ops slot cells fits bound

#print axioms leaveRead
#print axioms singleOp
#print axioms oneWord
#print axioms unique
end MeteredCounter
