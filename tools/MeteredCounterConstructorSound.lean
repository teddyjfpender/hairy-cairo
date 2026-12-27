import MeteredCounterConstructorResult
import MeteredCounterDenied

/-! Characterize the original constructor for arbitrary starting storage.
In particular, failure of the *second* write cancels the counter write
but preserves both attempted journal records. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter

/-- Common panic before any stateful method can read its calldata. -/
def noWithdrawal (s : World) (gas : Nat) : Receipt :=
  ⟨⟨true,[ascii "Out of gas"]⟩,gas,[],s,20,[1]⟩

namespace Constructor
set_option maxRecDepth 8192

def after (s : World) (counter account : Nat) : World :=
  ⟨(ownerKey,account)::(key,counter)::s.cells,s.events⟩

def deniedFirst (s : World) (counter g : Nat) : Receipt :=
  ⟨⟨true,[ascii "Syscall out of gas"]⟩,g,[.storageFailure g key (some counter)],s,42,[5]⟩

def deniedSecond (s : World) (counter account g : Nat) : Receipt :=
  ⟨⟨true,[ascii "Syscall out of gas"]⟩,g-5000,
    [.write g key counter,.storageFailure (g-5000) ownerKey (some account)],s,53,[5]⟩

def accepted (s : World) (counter account g : Nat) : Receipt :=
  ⟨⟨false,[]⟩,g-5000-5000,[.write g key counter,.write (g-5000) ownerKey account],
    after s counter account,55,[5]⟩

/-- The supplied budget includes the testing profile's admission charge.
Below 10,000 the wrapper cannot execute, so there is no accepted receipt. -/
def result (s : World) (counter account budget : Nat) : Receipt :=
  if budget < 25750 then noWithdrawal s (budget-10000)
  else if budget < 30750 then deniedFirst s counter (budget-25750)
  else if budget < 35750 then deniedSecond s counter account (budget-25750)
  else accepted s counter account (budget-25750)

variable {m : Store} {q : Request} {r : Receipt} {w : Witness}
variable {counter account budget : Nat}

private theorem receipt (c : Certified q constructorEntry r w m)
    (journal : Journal m q.ctx r 0 [])
    (ctx : Entered m (calldata counter account) (budget-25750+15750))
    (run : Walk m w.fixture.final.ap r.steps (reg 344 7 7))
    (slot : ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u))
    (amount : counter < 2^128) (valid : account < 2^251)
    (paid : 25750 ≤ budget) : r = result q.before counter account budget := by
  have small : budget-25750 < feltModulus :=
    ((Nat.le_add_right ..).trans_lt ctx.bound).trans (by decide)
  obtain ⟨input,owner,_,r444,t0⟩ := first ctx run amount valid
  unfold result
  rw [if_neg (Nat.not_lt.mpr paid)]
  split
  · obtain ⟨attempt,left,tag,_,_,a,b,data⟩ := input.failure journal (by omega)
    obtain ⟨count,terminal⟩ := failed (stage := .counter) ctx r444 left tag a b data
    exact closeFrame (steps := 42) (ops := [.storageFailure (budget-25750) key (some counter)])
      c slot terminal attempt small (by omega) rfl
  obtain ⟨previous,left,tag⟩ := input.success journal (by omega)
  obtain ⟨next,_,r459,t444⟩ := second ctx r444 owner valid left tag
  split
  · obtain ⟨attempt,gas,flag,_,_,a,b,data⟩ := next.failure previous (by omega)
    obtain ⟨count,terminal⟩ := failed (stage := .owner) ctx r459 gas flag a b data
    exact closeFrame (steps := 53) (ops := [.write (budget-25750) key counter,
      .storageFailure (budget-25750-5000) ownerKey (some account)]) c slot terminal attempt
      ((Nat.sub_le ..).trans_lt small) (by omega) rfl
  · obtain ⟨attempt,gas,flag⟩ := next.success previous (by omega)
    obtain ⟨count,terminal⟩ := committed ctx r459 gas flag c.start
    exact closeFrame (steps := 55) (ops := [.write (budget-25750) key counter,
      .write (budget-25750-5000) ownerKey account]) c slot terminal attempt
      ((Nat.sub_le ..).trans_lt ((Nat.sub_le ..).trans_lt small)) (by omega) rfl

/-- Soundness needs no witness generation premise, contract registry or
initial storage invariant. Admission and the selector follow from the frame. -/
theorem unique (target : q.cls = contract) (args : q.args = calldata counter account)
    (amount : counter < 2^128) (valid : account < 2^251) (ok : frame q constructorEntry r w) :
    r = result q.before counter account q.budget := by
  obtain ⟨m,c⟩ := frame_sound ok
  obtain ⟨ctx,run,slot⟩ := openFrame c target rfl
  have cost : q.profile.charge = 10000 := by cases q.profile; rfl
  rw [args,Request.gas,cost] at ctx
  have journal := Journal.start ok c
  by_cases low : q.budget < 25750
  · have poor : q.budget-10000 < 15750 := by omega
    obtain ⟨count,cells⟩ := Method.outOfGas (meth := .initialize) ctx poor run
    rw [result,if_pos low]
    exact closeFrame (steps := 20) (ops := []) c slot cells journal
      (poor.trans (by decide)) count rfl
  · rw [show q.budget-10000 = q.budget-25750+15750 by omega] at ctx
    exact receipt c journal ctx run slot amount valid (by omega)

/-- A successful constructor establishes both typed invariants needed
by subsequent external calls, and leaves prior events intact. -/
theorem after_cells (s : World) (counter account : Nat) :
    (after s counter account).get key = counter ∧
    (after s counter account).get ownerKey = account ∧
    (after s counter account).events = s.events := by
  have ne : (key == ownerKey) = false := by decide
  simp [after,World.get,List.lookup,ne]

#print axioms unique
#print axioms after_cells
end Constructor
end MeteredCounter
