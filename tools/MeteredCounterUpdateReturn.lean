import MeteredCounterUpdate

/-! Both internal counter routines return their panic through the same
six-cell convention. The AP adjustment and outer return are themselves
forced by the original stock instructions. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter

/-- The ordinary reserve instruction with a larger static immediate. -/
theorem reserveSlots {m : Store} {last n pc ap fp : Nat} {code : Array Felt}
    (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x count : Nat) (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell ⟨0,pc+1⟩))
    (value : m.read ⟨0,pc+1⟩ = some (word count))
    (how : Uses (opcode code pc) .op1 .nop .regular .add .regular)
    (size : (opcode code pc).size = 2)
    (jump : (Fin.ofNat feltModulus ap + Felt.ofNat count).val = ap + count) :
    ∃ k, Walk m last k (reg (pc+2) (ap+count) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,_,_,atRight,ry,hr,_,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  have rightEq : right = word count := fixed (reads whereFrom atRight ry) value
  subst right
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,_,fpu,apu,pcu⟩ := how
  simp only [ResultRule,FpRule,ApRule,PcRule,fpu,apu,pcu,result] at hr hf hb hpc
  obtain ⟨v,t,eq,off,apEq⟩ := hb
  have same := Option.some.inj (eq.symm.trans hr)
  subst v
  have hp : p = ⟨0,pc+2⟩ := by rw [← size]; exact hpc.2.2.symm
  have newAp : b = ap+count := by rw [apEq,← jump]; exact congrArg Address.offset off.2.2.symm
  rw [hp,newAp,hf] at tail
  exact ⟨k,tail,len⟩

#print axioms reserveSlots

namespace Update
set_option maxRecDepth 8192
variable {u : Update} {m : Store} {args : Array Felt}
variable {last n g amount fuel count left stop : Nat} {vs : List Nat}

local macro "op" k:ident : term => `(by cases ($k) <;> rfl)
local macro "small" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)
local notation "base" => u.halt
local notation "pc0" => u.resume

/-- The internal panic's public cells. Their pointers may alias. -/
structure Panic (u : Update) (m : Store) (count left stop : Nat) (vs : List Nat) : Prop where
  range : Read m u.halt (ptr 2 count)
  gas : Read m (u.halt+1) (word left)
  system : Read m (u.halt+2) (ptr 3 stop)
  tag : Read m (u.halt+3) (word 1)
  payload : ∃ a b, Read m (u.halt+4) (.relocatable a) ∧
    Read m (u.halt+5) (.relocatable b) ∧ Buffer m a b vs

theorem panicked (ctx : Entered m args fuel)
    (run : Walk m last n (reg pc0 (base+6) 7))
    (cells : Panic u m count left stop vs) :
    n = 8 ∧ Returned m last count left stop ⟨true,vs⟩ := by
  have p := ctx.program
  obtain ⟨_,_,flag,tail,t0⟩ := jumpIf p run (base+3) 6 12 false (win u) (op u)
    (immediate p (pc0+1) 12 (small u) (op u)) (op u) (op u) (op u)
  rw [stack flag cells.tag,if_neg (by decide)] at tail
  obtain ⟨_,rc,r13,t12⟩ := copyCell p tail (base+6) 6 ⟨1,base⟩ (win u) (op u)
    cells.range (op u) (pc0+13) (op u)
  obtain ⟨_,gas,r14,t13⟩ := copyCell p r13 (base+7) 6 ⟨1,base+1⟩ (win u) (op u)
    cells.gas (op u) (pc0+14) (op u)
  obtain ⟨_,sys,r15,t14⟩ := copyCell p r14 (base+8) 6 ⟨1,base+2⟩ (win u) (op u)
    cells.system (op u) (pc0+15) (op u)
  obtain ⟨_,panic,r17,t15⟩ := copyCell p r15 (base+9) 6 ⟨0,pc0+16⟩ (win u) (op u)
    (immediate p (pc0+16) 1 (small u) (op u)) (op u) (pc0+17) (op u)
  obtain ⟨a,b,lo,hi,data⟩ := cells.payload
  obtain ⟨_,start,r18,t17⟩ := copyCell p r17 (base+10) 6 ⟨1,base+4⟩ (win u) (op u)
    lo (op u) (pc0+18) (op u)
  obtain ⟨_,finish,r19,t18⟩ := copyCell p r18 (base+11) 6 ⟨1,base+5⟩ (win u) (op u)
    hi (op u) (pc0+19) (op u)
  obtain ⟨_,done,t19⟩ := ret p r19 5 6 (win u) (op u)
    0 ⟨5,0⟩ ctx.frame ctx.returnPc (op u)
  obtain ⟨eq,len⟩ := finishWalk done
  subst last
  exact ⟨by omega,rc,gas,sys,panic,a,b,start,finish,data⟩

-- The shared constructor for both original failure routes requires the
-- kernel to reduce two AP reservations. The 200,000 default timed out
-- in whnf on the pinned Lean toolchain.
set_option maxHeartbeats 500000 in
/-- The early storage failure at each of the two selectors. -/
theorem badRead (ctx : Entered m args fuel) (env : Locals u m g amount)
    (run : Walk m last n (reg (u.child+10) 24 21))
    (gas : m.read ⟨3,4⟩ = some (word g)) (tag : m.read ⟨3,5⟩ = some (word 1))
    {a b : Address} (lo : m.read ⟨3,6⟩ = some (.relocatable a))
    (hi : m.read ⟨3,7⟩ = some (.relocatable b))
    (payload : Buffer m a b [ascii "Syscall out of gas"]) :
    n = 18 ∧ Returned m last 2 g 8 ⟨true,[ascii "Syscall out of gas"]⟩ := by
  have p := ctx.program
  obtain ⟨_,_,flag,flagSys,r11,t10⟩ := indexed p run 24 17 3 5 true env.sys
    (win u) (op u) (op u) (op u) (op u)
  obtain ⟨_,_,rd,tail,t11⟩ := jumpIf p r11 24 20 (u.refused-(u.child+11)) false (win u) (op u)
    (immediate p (u.child+12) (u.refused-(u.child+11)) (small u) (op u)) (op u) (op u) (op u)
  have go : u.child+11+(u.refused-(u.child+11)) = u.refused := op u
  rw [stack rd flag,fixed flagSys tag,if_neg (by decide),go] at tail
  obtain ⟨_,r2,t0⟩ := reserveSlots p tail 20 20 (base-25) (win u) (op u)
    (immediate p (u.refused+1) (base-25) (small u) (op u)) (op u) (op u) (op u)
  have atTop : 24+true.toNat+false.toNat+(base-25) = base := op u
  rw [atTop] at r2
  obtain ⟨_,rc,r3,t2⟩ := copyCell p r2 base 20 ⟨1,15⟩ (win u) (op u)
    env.rc (op u) (u.refused+3) (op u)
  obtain ⟨_,_,left,a4,r4,t3⟩ := indexed p r3 (base+1) 17 3 4 true env.sys
    (win u) (op u) (op u) (op u) (op u)
  rw [fixed a4 gas] at left
  obtain ⟨_,_,_,sys,x,inc,r6,t4⟩ := addCell p r4 (base+2) 17 ⟨0,u.refused+5⟩ (win u) (op u)
    (immediate p (u.refused+5) 8 (small u) (op u)) (op u) (u.refused+6) (op u)
  rw [stack x env.sys] at inc
  rw [offsetFromZero (by decide) inc] at sys
  obtain ⟨_,panic,r8,t6⟩ := copyCell p r6 (base+3) 20 ⟨0,u.refused+7⟩ (win u) (op u)
    (immediate p (u.refused+7) 1 (small u) (op u)) (op u) (u.refused+8) (op u)
  obtain ⟨_,_,start,a6,r9,t8⟩ := indexed p r8 (base+4) 17 3 6 true env.sys
    (win u) (op u) (op u) (op u) (op u)
  obtain ⟨_,_,finish,a7,r10,t9⟩ := indexed p r9 (base+5) 17 3 7 true env.sys
    (win u) (op u) (op u) (op u) (op u)
  rw [fixed a6 lo] at start
  rw [fixed a7 hi] at finish
  obtain ⟨_,outer,t10'⟩ := ret p r10 19 20 (win u) (op u)
    7 ⟨0,pc0⟩ env.frame env.back (op u)
  obtain ⟨len,cells⟩ := panicked (u := u) (count := 2) (left := g) (stop := 8)
    (vs := [ascii "Syscall out of gas"]) ctx outer ⟨rc,left,sys,panic,a,b,start,finish,payload⟩
  exact ⟨by omega,cells⟩

#print axioms panicked
#print axioms badRead
end Update
end MeteredCounter
