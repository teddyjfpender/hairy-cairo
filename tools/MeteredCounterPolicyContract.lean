import MeteredCounterDecreaseProgress

/-! The separately compiled Scarb policy at the requested decrease
selector. The two no-argument boolean bodies differ only at PC 29.
No calibration of this stock Cairo 2.22.0 entry applies to live gas. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Policy
set_option maxRecDepth 8192

def words (allow : Bool) : Array Felt :=
  #[Felt.ofNat 722405534170316800, Felt.ofNat 7, Felt.ofNat 5198983563776262144,
    Felt.ofNat 340282366920938463463374607431768211456, Felt.ofNat 4612389708016222207, Felt.ofNat 74168662805676031,
    Felt.ofNat 37, Felt.ofNat 5198702088799944698, Felt.ofNat 0,
    Felt.ofNat 4612389708016222207, Felt.ofNat 5199827967231950845, Felt.ofNat 145944781866893311,
    Felt.ofNat 4, Felt.ofNat 74168662805676031, Felt.ofNat 13,
    Felt.ofNat 1226245742482522112, Felt.ofNat 38, Felt.ofNat 5198983563776196608,
    Felt.ofNat 1, Felt.ofNat 5193354012702769152, Felt.ofNat 5191102238658887680,
    Felt.ofNat 5189976364521848832, Felt.ofNat 1, Felt.ofNat 5193354034177605632,
    Felt.ofNat 5193354034177605632, Felt.ofNat 2345108766317314046, Felt.ofNat 290341444919459839,
    Felt.ofNat 1, Felt.ofNat 5189976364521848832, Felt.ofNat allow.toNat,
    Felt.ofNat 4611826758063128575, Felt.ofNat 5198983563776196608, Felt.ofNat 1,
    Felt.ofNat 5198420613822906368, Felt.ofNat 8430, Felt.ofNat 5191102238658887680,
    Felt.ofNat 5189976364521848832, Felt.ofNat 0, Felt.ofNat 5193354034177605632,
    Felt.ofNat 5198420613822775296, Felt.ofNat 1, Felt.ofNat 2345108766317314046,
    Felt.ofNat 1226245742482522112, Felt.ofNat 16, Felt.ofNat 5198983563776196608,
    Felt.ofNat 1, Felt.ofNat 5191102234363920384, Felt.ofNat 5191102238658887680,
    Felt.ofNat 5189976364521848832, Felt.ofNat 1, Felt.ofNat 5193354034177605632,
    Felt.ofNat 5193354034177605632, Felt.ofNat 2345108766317314046, Felt.ofNat 5189976364521848832,
    Felt.ofNat 7733229381460288120802334208475838166080759535023995805565484692595, Felt.ofNat 1226245742482522112, Felt.ofNat 8,
    Felt.ofNat 2345108766317314046, Felt.ofNat 5189976364521848832, Felt.ofNat 375233589013918064796019,
    Felt.ofNat 1226245742482522112, Felt.ofNat 3, Felt.ofNat 2345108766317314046,
    Felt.ofNat 290341444919459839, Felt.ofNat 1, Felt.ofNat 4612108233039904765,
    Felt.ofNat 5193354055652442112, Felt.ofNat 5198420613823102976, Felt.ofNat 1,
    Felt.ofNat 2345108766317314046]

def method : Entry := ⟨.external,delegatedSelector,0,[.rc]⟩
def policy (allow : Bool) : Class := ⟨words allow,[method],[]⟩

def query (allow : Bool) (caller addr : Nat) (s : World) (budget : Nat) : Request :=
  ⟨.cairoTesting222,policy allow,.external,⟨caller,addr,delegatedSelector,false⟩,#[],budget,s,4096⟩

def response (allow : Bool) (s : World) (budget : Nat) : Receipt :=
  ⟨⟨false,[allow.toNat]⟩,budget-1570,[],s,16,[1]⟩

variable {caller addr budget limit : Nat} {s : World} {m : Store} {r : Receipt} {w : Witness}
variable {allow : Bool}
local notation "q" => query allow caller addr s budget

/-- Admission of this specific target has no precondition on an execution. -/
theorem valid_iff : (q).valid method ↔
    caller < 2^251 ∧ addr < 2^251 ∧ budget < 2^64 ∧
      ∀ kv ∈ s.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus := by
  have sel : delegatedSelector < 2^250 := by decide
  have inside : method.offset < (policy allow).code.size := by cases allow <;> decide
  have ports : method.ports.Nodup := by decide
  have rc : method.ports.contains .rc := by decide
  have validSites : (policy allow).sites.all (fun t => t.pc < (policy allow).code.size) := by rfl
  simp only [Request.valid,query,Bool.and_eq_true,decide_eq_true_eq,sel,inside,ports,rc,
    validSites,List.all_eq_true]
  simp [and_assoc]

/-- Instruction-facing observations, before checking the return frame. -/
structure Start (allow : Bool) (m : Store) (gas : Nat) : Prop where
  program : Program m (image (policy allow))
  rc : Read m 0 (ptr 2 0)
  fuel : Read m 1 (word gas)
  system : Read m 2 (ptr 3 0)
  lo : Read m 3 (ptr 4 0)
  hi : Read m 4 (ptr 4 0)
  frame : Read m 5 (ptr 1 0)
  returnPc : Read m 6 (ptr 5 0)
  bound : gas < 2^64
  checked : Ranges m

/-- Obtain every port obligation, including assigned offsets beyond the
first comparison, from the actual accepted builtin (policy allow). -/
theorem initialState (c : Certified {(q) with stepLimit := limit} method r w m)
    (budgetFits : budget < 2^64) :
    Start allow m (budget-10000) ∧ Walk m w.fixture.final.ap r.steps (reg 0 7 7) ∧
      ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u) := by
  have cpu := c.execution
  have head : ∀ b ∈ block 1 0 #[ptr 2 0,word (budget-10000),ptr 3 0,ptr 4 0,ptr 4 0,
      ptr 1 0,ptr 5 0], m.read b.address = some b.value := by
    intro b member
    exact cpu.inputs b (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl
      (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl member))))))))
  have arity : r.used.length = 1 := c.arity
  obtain ⟨u,used⟩ := List.length_eq_one_iff.mp arity
  let alloc : Builtin.Allocation := ⟨2,u,u,some ⟨1,w.fixture.final.ap-5-1⟩⟩
  have port : (Builtin.RangeCheck.binding .standard alloc).Valid m.read := by
    apply cpu.builtins
    change _ ∈ (bindings method r w.fixture.final.ap).map Prod.snd
    unfold bindings
    rw [used]
    exact .head _
  refine ⟨⟨?_,block_read head ⟨0,by simp⟩,c.entry,block_read head ⟨2,by simp⟩,
      block_read head ⟨3,by simp⟩,block_read head ⟨4,by simp⟩,
      block_read head ⟨5,by simp⟩,block_read head ⟨6,by simp⟩,
      (Nat.sub_le ..).trans_lt budgetFits,?_⟩,
    ⟨_,_,rfl,rfl,cpu.steps,by simpa using c.count.1.symm⟩,u,used,?_⟩
  · intro i
    have h := cpu.code i
    change m.read ⟨0,0+i.val⟩ = _ at h
    rw [Nat.zero_add] at h
    exact h
  · intro i v cell
    have pos : i < u := port.2.1.1 cell rfl
    have atSlot : Builtin.RangeCheck.Accepts .standard (m.read ⟨2,i⟩) :=
      ((Builtin.RangeCheck.validate_iff .standard alloc m).mp
        ((Builtin.Binding.validate_iff _ _).mpr port)).2.2.2 i pos
    rw [cell] at atSlot
    obtain ⟨f,eq,bound⟩ := atSlot
    exact ⟨f,Option.some.inj eq,bound⟩
  · have stop := port.2.2.1
    simpa [Builtin.Binding.StopMatches,Builtin.RangeCheck.stop,alloc,Builtin.Allocation.addr,
      Read,ptr] using stop


variable {g last n : Nat}
local macro "win" b:ident : term =>
  `(by cases ($b) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)
local macro "atOp" b:ident : term => `(by cases ($b) <;> rfl)
local macro "literal" b:ident : term => `(by cases ($b) <;> decide)

private theorem charged (ctx : Start allow m g) (run : Walk m last n (reg 0 7 7)) :
    ∃ k, Walk m last k (reg 7 8 7) ∧ n = k+1 := by
  have p := ctx.program
  obtain ⟨_,k,_,tail,len⟩ := jumpIf p run 7 6 7 true (win allow) (atOp allow)
    (immediate p 1 7 (literal allow) (atOp allow)) (atOp allow) (atOp allow) (atOp allow)
  split at tail
  · obtain ⟨dst,_,_,rd,left,sum,r4,_⟩ := addCell p tail 8 1 ⟨0,3⟩ (win allow) (atOp allow)
      (immediate p 3 (2^128) (literal allow) (atOp allow)) (atOp allow) 4 (atOp allow)
    rw [stack left ctx.fuel] at sum
    have small : g+(2^128) < feltModulus := by
      have := ctx.bound
      have : 2^64+2^128 < feltModulus := by decide
      omega
    rw [appendWord small sum] at rd
    obtain ⟨a,_,dst',cell,_,_⟩ := indexed p r4 8 0 2 0 false ctx.rc (win allow) (atOp allow) (atOp allow) (atOp allow) (atOp allow)
    obtain ⟨f,eq,range⟩ := ctx.checked 0 a cell
    have same := Value.felt.inj (eq.symm.trans (stack dst' rd))
    subst f
    change (g+(2^128)) % feltModulus < 2^128 at range
    rw [Nat.mod_eq_of_lt small] at range
    omega
  · exact ⟨k,tail,len⟩

private theorem dispatch (ctx : Start allow m g) (run : Walk m last n (reg 0 7 7)) :
    ∃ k, Read m 8 (word g) ∧ Walk m last k (reg 26 10 7) ∧ n = k+6 := by
  have p := ctx.program
  obtain ⟨_,r7,t0⟩ := charged ctx run
  obtain ⟨_,_,_,a,b,sum,r9,t7⟩ := addCell p r7 1 8 ⟨0,8⟩ (win allow) (atOp allow)
    (immediate p 8 0 (literal allow) (atOp allow)) (atOp allow) 9 (atOp allow)
  rw [stack a ctx.fuel] at sum
  rw [debit (b := 0) ctx.bound sum] at b
  obtain ⟨_,_,_,_,r10,t9⟩ := indexed p r9 8 0 2 0 false ctx.rc (win allow) (atOp allow) (atOp allow) (atOp allow) (atOp allow)
  obtain ⟨_,_,_,hi,x,dist,r11,t10⟩ := addCell p r10 4 9 ⟨1,3⟩ (win allow) (atOp allow) ctx.lo (atOp allow) 11 (atOp allow)
  rw [stack hi ctx.hi] at dist
  rw [distance (a := 0) (b := 0) (by decide) dist] at x
  obtain ⟨_,_,test,tail,t11⟩ := jumpIf p r11 9 6 4 false (win allow) (atOp allow)
    (immediate p 12 4 (literal allow) (atOp allow)) (atOp allow) (atOp allow) (atOp allow)
  rw [stack test x,if_pos rfl] at tail
  obtain ⟨k,next,t13⟩ := jumpRel p tail 6 6 13 (win allow) (atOp allow) (immediate p 14 13 (literal allow) (atOp allow)) (atOp allow) (atOp allow)
  exact ⟨k,b,next,by omega⟩


/-- A child cannot forge its one-word return or hide any effects,
regardless of the comparison hint and private buffer address. -/
theorem unique (ok : frame {(q) with stepLimit := limit} method r w) :
    r = response allow s budget := by
  obtain ⟨m,c⟩ := frame_sound ok
  have valid := valid_iff.mp c.valid
  obtain ⟨ctx,run,slot⟩ := initialState c valid.2.2.1
  obtain ⟨_,value,r26,t0⟩ := dispatch ctx run
  have p := ctx.program
  obtain ⟨_,r28,t26⟩ := reserve p r26 6 6 (win allow) (atOp allow) (immediate p 27 1 (literal allow) (atOp allow)) (atOp allow) (atOp allow) (atOp allow)
  obtain ⟨_,bit,r30,t28⟩ := copyCell p r28 11 6 ⟨0,29⟩ (win allow) (atOp allow)
    (immediate p 29 allow.toNat (literal allow) (atOp allow)) (atOp allow) 30 (atOp allow)
  obtain ⟨a,_,ptr0,cell,r31,t30⟩ := indirect p r30 11 10 (win allow) (atOp allow) bit (atOp allow) (atOp allow)
  obtain ⟨_,_,_,rc,base,add,r33,t31⟩ := addCell p r31 12 0 ⟨0,32⟩ (win allow) (atOp allow)
    (immediate p 32 1 (literal allow) (atOp allow)) (atOp allow) 33 (atOp allow)
  rw [stack base ctx.rc] at add
  rw [plusOne add] at rc
  obtain ⟨_,_,_,gas,old,inc,r35,t33⟩ := addCell p r33 13 8 ⟨0,34⟩ (win allow) (atOp allow)
    (immediate p 34 8430 (literal allow) (atOp allow)) (atOp allow) 35 (atOp allow)
  rw [stack old value] at inc
  have paid : budget-10000+10000 = budget := c.charged
  have small : budget-10000+8430 < feltModulus := by
    have : budget < feltModulus := valid.2.2.1.trans (show 2^64 < feltModulus by decide)
    omega
  rw [appendWord small inc,show budget-10000+8430 = budget-1570 by omega] at gas
  obtain ⟨_,sys,r36,t35⟩ := copyCell p r35 14 6 ⟨1,2⟩ (win allow) (atOp allow) ctx.system (atOp allow) 36 (atOp allow)
  obtain ⟨_,tag,r38,t36⟩ := copyCell p r36 15 6 ⟨0,37⟩ (win allow) (atOp allow)
    (immediate p 37 0 (literal allow) (atOp allow)) (atOp allow) 38 (atOp allow)
  obtain ⟨_,lo,r39,t38⟩ := copyCell p r38 16 6 ⟨1,10⟩ (win allow) (atOp allow) ptr0 (atOp allow) 39 (atOp allow)
  obtain ⟨_,_,_,hi,orig,sum,r41,t39⟩ := addCell p r39 17 10 ⟨0,40⟩ (win allow) (atOp allow)
    (immediate p 40 1 (literal allow) (atOp allow)) (atOp allow) 41 (atOp allow)
  rw [stack orig ptr0] at sum
  rw [plusOne sum] at hi
  obtain ⟨_,done,t41⟩ := ret p r41 5 6 (win allow) (atOp allow) 0 ⟨5,0⟩ ctx.frame ctx.returnPc (atOp allow)
  obtain ⟨last,len⟩ := finishWalk done
  have result : Returned m w.fixture.final.ap 1 (budget-1570) 0 ⟨false,[allow.toNat]⟩ := by
    rw [← last]
    exact ⟨rc,gas,sys,tag,a,_,lo,hi,Buffer.singleton cell (literal allow)⟩
  exact closeFrame (ops := []) (steps := 16) c slot result (Journal.start ok c)
    ((Nat.sub_le ..).trans_lt (valid.2.2.1.trans (by decide))) (by omega) rfl

#print axioms unique
end MeteredCounter.Policy
