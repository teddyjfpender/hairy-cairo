import MeteredCounterArg
import MeteredCounterUpdateRead

/-! Both stateful external methods parse a single u128, begin an internal
call with a two-cell range-check prefix and issue one StorageRead. The
selector fixes the internal target, storage slot and gas charge. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter

inductive Update where
  | increase
  | decrease
  deriving DecidableEq

namespace Update
set_option maxRecDepth 8192

def meth : Update → Method | .increase => .increase | .decrease => .decrease
def child : Update → Nat | .increase => 561 | .decrease => 783
def slot : Update → Nat | .increase => key | .decrease => ownerKey
def halt : Update → Nat | .increase => 50 | .decrease => 74
def refused : Update → Nat | .increase => 767 | .decrease => 1129
def pc (u : Update) := u.meth.row.offset
def resume (u : Update) := u.pc+65
def calldata (amount : Nat) : Array Felt := #[Felt.ofNat amount]

structure Locals (u : Update) (m : Store) (g amount : Nat) : Prop where
  rc : Read m 15 (ptr 2 2)
  gas : Read m 16 (word g)
  sys : Read m 17 (ptr 3 0)
  arg : Read m 18 (word amount)
  frame : Read m 19 (ptr 1 7)
  back : Read m 20 (ptr 0 u.resume)

variable {u : Update} {m : Store} {last n g amount v : Nat}
local macro "op" k:ident : term => `(by cases ($k) <;> rfl)
local macro "small" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

private theorem enter (ctx : Entered m (calldata amount) (g+u.meth.fee))
    (run : Walk m last n (reg u.pc 7 7)) (fits : amount < 2^128) :
    Locals u m g amount ∧ ∃ k, Walk m last k (reg u.child 21 21) ∧ n = k+18 := by
  have p := ctx.program
  obtain ⟨arg,_,r43,t0⟩ := Method.argument (meth := u.meth) (g := g)
    ctx run (.inl rfl) rfl fits
  obtain ⟨_,_,test,tail,t43⟩ := jumpIf p r43 14 6 4 false (win u) (op u)
    (immediate p (u.pc+44) 4 (small u) (op u)) (op u) (op u) (op u)
  have zero : Read m 14 (word 0) := arg.remaining
  rw [stack test zero,if_pos rfl] at tail
  obtain ⟨_,r58,t45⟩ := jumpRel p tail 6 6 13 (win u) (op u)
    (immediate p (u.pc+46) 13 (small u) (op u)) (op u) (op u)
  obtain ⟨_,_,_,rc,b,inc,r60,t58⟩ := addCell p r58 15 0 ⟨0,u.pc+59⟩ (win u) (op u)
    (immediate p (u.pc+59) 2 (small u) (op u)) (op u) (u.pc+60) (op u)
  rw [stack b ctx.rc] at inc
  rw [offsetFromZero (by decide) inc] at rc
  obtain ⟨_,gas,r61,t60⟩ := copyCell p r60 16 6 ⟨1,8⟩ (win u) (op u)
    arg.gas (op u) (u.pc+61) (op u)
  obtain ⟨_,sys,r62,t61⟩ := copyCell p r61 17 6 ⟨1,2⟩ (win u) (op u)
    ctx.system (op u) (u.pc+62) (op u)
  obtain ⟨_,value,r63,t62⟩ := copyCell p r62 18 6 ⟨1,10⟩ (win u) (op u)
    arg.value (op u) (u.pc+63) (op u)
  obtain ⟨k,fr,back,next,t63⟩ := callRel p r63 (u.child-(u.pc+63)) (win u) (op u)
    (immediate p (u.pc+64) (u.child-(u.pc+63)) (small u) (op u)) (op u) (op u) (op u)
  have jump : u.pc+63+(u.child-(u.pc+63)) = u.child := op u
  rw [jump] at next
  exact ⟨⟨rc,gas,sys,value,fr,back⟩,k,next,by omega⟩

theorem first (ctx : Entered m (calldata amount) (g+u.meth.fee))
    (run : Walk m last n (reg u.pc 7 7)) (fits : amount < 2^128) :
    Locals u m g amount ∧ ReadAt m g u.slot ∧
      ∃ k, Walk m last k (reg (u.child+10) 24 21) ∧ n = k+25 := by
  have p := ctx.program
  obtain ⟨env,_,r0,len⟩ := enter ctx run fits
  obtain ⟨_,dom,r2,t0⟩ := copyCell p r0 21 20 ⟨0,u.child+1⟩ (win u) (op u)
    (immediate p (u.child+1) 0 (small u) (op u)) (op u) (u.child+2) (op u)
  obtain ⟨_,addr,r4,t2⟩ := copyCell p r2 22 20 ⟨0,u.child+3⟩ (win u) (op u)
    (immediate p (u.child+3) u.slot (small u) (op u)) (op u) (u.child+4) (op u)
  obtain ⟨_,kind,r6,t4⟩ := copyCell p r4 23 20 ⟨0,u.child+5⟩ (win u) (op u)
    (immediate p (u.child+5) (ascii "StorageRead") (small u) (op u)) (op u) (u.child+6) (op u)
  obtain ⟨_,_,k,v0,r7,t6⟩ := indexed p r6 23 17 3 0 false env.sys (win u) (op u) (op u) (op u) (op u)
  obtain ⟨_,_,g1,v1,r8,t7⟩ := indexed p r7 16 17 3 1 false env.sys (win u) (op u) (op u) (op u) (op u)
  obtain ⟨_,_,d,v2,r9,t8⟩ := indexed p r8 21 17 3 2 false env.sys (win u) (op u) (op u) (op u) (op u)
  obtain ⟨_,z,a,v3,r10,t9⟩ := indexed p r9 22 17 3 3 false env.sys (win u) (op u) (op u) (op u) (op u)
  rw [stack k kind] at v0
  rw [stack g1 env.gas] at v1
  rw [stack d dom] at v2
  rw [stack a addr] at v3
  exact ⟨env,⟨v0,v1,v2,v3,(Nat.le_add_right ..).trans_lt ctx.bound,small u⟩,z,r10,by omega⟩

theorem readOk (p : Program m (image contract)) (env : Locals u m g amount)
    (run : Walk m last n (reg (u.child+10) 24 21))
    (tag : m.read ⟨3,5⟩ = some (word 0)) (value : m.read ⟨3,6⟩ = some (word v)) :
    Read m 25 (word v) ∧ ∃ k, Walk m last k (reg (u.child+14) 26 21) ∧ n = k+3 := by
  obtain ⟨_,_,flag,flagSys,r11,t10⟩ := indexed p run 24 17 3 5 true env.sys
    (win u) (op u) (op u) (op u) (op u)
  obtain ⟨_,_,rd,tail,t11⟩ := jumpIf p r11 24 20 (u.refused-(u.child+11)) false (win u) (op u)
    (immediate p (u.child+12) (u.refused-(u.child+11)) (small u) (op u)) (op u) (op u) (op u)
  rw [stack rd flag,fixed flagSys tag,if_pos rfl] at tail
  obtain ⟨_,z,result,sys,r14,t13⟩ := indexed p tail 25 17 3 6 true env.sys
    (win u) (op u) (op u) (op u) (op u)
  rw [fixed sys value] at result
  exact ⟨result,z,r14,by omega⟩

#print axioms first
#print axioms readOk
end Update
end MeteredCounter
