import MeteredCounterUpdateReturn

/-! The otherwise identical storage-write and event failure returns
consume system responses at different offsets, with different stack
padding. Both preserve the attempted response span at the public exit. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192

inductive Attempt where
  | write
  | event

def Attempt.pc : Attempt → Nat | .write => 619 | .event => 698
def Attempt.ap : Attempt → Nat | .write => 33 | .event => 48
def Attempt.cursor : Attempt → Nat | .write => 12 | .event => 20
def Attempt.denied : Attempt → Nat | .write => 727 | .event => 715
def Attempt.delta : Attempt → Nat | .write => 107 | .event => 16
def Attempt.padding : Attempt → Nat | .write => 16 | .event => 1

variable {u : Attempt} {m : Store} {args : Array Felt}
variable {last n g amount fuel left : Nat}
local macro "op" k:ident : term => `(by cases ($k) <;> rfl)
local macro "small" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

-- As for Update.badRead, reducing both denial paths and their differing
-- AP reservations in one theorem needs more than 200,000 heartbeats.
set_option maxHeartbeats 500000 in
theorem aborted (ctx : Entered m args fuel) (env : Update.Locals .increase m g amount)
    (run : Walk m last n (reg u.pc u.ap 21))
    (gas : m.read ⟨3,u.cursor⟩ = some (word left))
    (tag : m.read ⟨3,u.cursor+1⟩ = some (word 1))
    {a b : Address} (lo : m.read ⟨3,u.cursor+2⟩ = some (.relocatable a))
    (hi : m.read ⟨3,u.cursor+3⟩ = some (.relocatable b))
    (data : Buffer m a b [ascii "Syscall out of gas"]) :
    n = 18 ∧ Returned m last 4 left (u.cursor+4) ⟨true,[ascii "Syscall out of gas"]⟩ := by
  have p := ctx.program
  obtain ⟨_,_,flag,tagSys,r1,t0⟩ := indexed p run u.ap 17 3 (u.cursor+1) true env.sys
    (win u) (op u) (op u) (op u) (op u)
  obtain ⟨_,_,test,tail,t1⟩ := jumpIf p r1 u.ap 20 u.delta false (win u) (op u)
    (immediate p (u.pc+2) u.delta (small u) (op u)) (op u) (op u) (op u)
  have go : u.pc+1+u.delta = u.denied := op u
  rw [stack test flag,fixed tagSys tag,if_neg (by decide),go] at tail
  obtain ⟨_,r2,t2⟩ := reserveSlots p tail 20 20 u.padding (win u) (op u)
    (immediate p (u.denied+1) u.padding (small u) (op u)) (op u) (op u) (op u)
  rw [show u.ap+true.toNat+false.toNat+u.padding = 50 from op u] at r2
  obtain ⟨_,_,_,rc,y,inc,r4,t4⟩ := addCell p r2 50 15 ⟨0,u.denied+3⟩ (win u) (op u)
    (immediate p (u.denied+3) 2 (small u) (op u)) (op u) (u.denied+4) (op u)
  rw [stack y env.rc] at inc
  obtain ⟨_,off,rfl⟩ := inc
  rw [← off.2.2] at rc
  obtain ⟨_,_,amount',c0,r5,t5⟩ := indexed p r4 51 17 3 u.cursor true env.sys
    (win u) (op u) (op u) (op u) (op u)
  rw [fixed c0 gas] at amount'
  obtain ⟨_,_,_,sys,x,plus,r7,t7⟩ := addCell p r5 52 17 ⟨0,u.denied+6⟩ (win u) (op u)
    (immediate p (u.denied+6) (u.cursor+4) (small u) (op u)) (op u) (u.denied+7) (op u)
  rw [stack x env.sys] at plus
  rw [offsetFromZero (small u) plus] at sys
  obtain ⟨_,panic,r9,t9⟩ := copyCell p r7 53 20 ⟨0,u.denied+8⟩ (win u) (op u)
    (immediate p (u.denied+8) 1 (small u) (op u)) (op u) (u.denied+9) (op u)
  obtain ⟨_,_,start,c2,r10,t10⟩ := indexed p r9 54 17 3 (u.cursor+2) true env.sys
    (win u) (op u) (op u) (op u) (op u)
  obtain ⟨_,_,finish,c3,r11,t11⟩ := indexed p r10 55 17 3 (u.cursor+3) true env.sys
    (win u) (op u) (op u) (op u) (op u)
  rw [fixed c2 lo] at start
  rw [fixed c3 hi] at finish
  obtain ⟨_,outer,t12⟩ := ret p r11 19 20 (win u) (op u) 7 ⟨0,177⟩ env.frame env.back (op u)
  obtain ⟨k,cells⟩ := Update.panicked (u := .increase) (count := 4)
    (left := left) (stop := u.cursor+4) (vs := [ascii "Syscall out of gas"])
    ctx outer ⟨rc,amount',sys,panic,a,b,start,finish,data⟩
  exact ⟨by omega,cells⟩

#print axioms aborted
end MeteredCounter.Increase
