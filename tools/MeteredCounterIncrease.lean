import MeteredCounterIncreaseResult
import MeteredCounterIncreaseSum
import MeteredCounterIncreaseOverflow
import MeteredCounterIncreaseAbort
import MeteredCounterIncreaseEvent
import MeteredCounterIncreaseSuccess

/-! Soundness for all checked increase_counter frames, all testing gas
budgets and every typed addition. Even a forged hint that changes the
priority of two panics is ruled out by their distinct checked journals. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192

variable {amount budget g : Nat} {m : Store} {q : Request} {r : Receipt} {w : Witness}
local notation "old" => q.before.get key
local notation "sum" => old + amount

private theorem paidRead (c : Certified q external112 r w m) (journal : Journal m q.ctx r 0 [])
    (ctx : Entered m (Update.calldata amount) (g+28990))
    (run : Walk m w.fixture.final.ap r.steps (reg 112 7 7))
    (slot : ∃ n, r.used = [n] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 n))
    (fits : amount < 2^128) (valid : (old) < 2^128)
    (paid : 43990 ≤ budget) (gas : g = budget-38990) :
    r = result q.before amount budget := by
  obtain ⟨env,request,_,walk,t0⟩ := Update.first (u := .increase) (g := g) ctx run fits
  obtain ⟨next,first,ok,data⟩ := request.success c journal (by omega)
  obtain ⟨stored,_,r575,t571⟩ := Update.readOk ctx.program env walk ok data
  obtain ⟨total,_,branch⟩ := add (stored := old) ctx env r575 stored fits valid
  have bound := request.bound
  have small : g-5000 < feltModulus := (Nat.sub_le ..).trans_lt (bound.trans (by decide))
  rw [result,if_neg (by omega),if_neg (by omega),← gas]
  rcases branch with ⟨normal,r607,t575⟩ | ⟨large,r739,t575⟩
  · rw [if_neg (Nat.not_le.mpr normal)]
    obtain ⟨writeAt,_,r619,t607⟩ := write ctx env r607 total normal first bound
    split
    · obtain ⟨attempt,left,tag,_,_,lo,hi,vs⟩ := writeAt.failure next (by omega)
      obtain ⟨len,cells⟩ := aborted (u := .write) ctx env r619 left tag lo hi vs
      exact closeFrame (steps := 60)
        (ops := [.read g key old,.storageFailure (g-5000) key (some (sum))]) c slot cells attempt
        small (by omega) (by simp [close,replay,settle])
    obtain ⟨saved,left,tag⟩ := writeAt.success next (by omega)
    obtain ⟨sent,_,r698,t619⟩ := emit ctx env r619 fits left tag ((Nat.sub_le ..).trans_lt writeAt.gasBound)
    split
    · obtain ⟨attempt,rest,flag,_,_,lo,hi,vs⟩ := sent.failure saved (by omega)
      obtain ⟨len,cells⟩ := aborted (u := .event) ctx env r698 rest flag lo hi vs
      exact closeFrame (steps := 87)
        (ops := [.read g key old,.write (g-5000) key (sum),
          .eventFailure (g-5000-5000) [increasedKey] [amount]]) c slot cells attempt
        ((Nat.sub_le ..).trans_lt small) (by omega) (by simp [close,replay,settle])
    · obtain ⟨attempt,rest,flag⟩ := sent.success saved (by omega)
      have cap : g-5000-5000-1000+10 < feltModulus := by
        have : 2^64+10 < feltModulus := by decide
        omega
      obtain ⟨len,cells⟩ := committed ctx env r698 rest flag cap c.start
      exact closeFrame (steps := 88)
        (ops := [.read g key old,.write (g-5000) key (sum),
          .emit (g-5000-5000) [increasedKey] [amount]]) c slot cells attempt
        cap (by omega) (by simp [close,replay,settle,after])
  · rw [if_pos large]
    obtain ⟨len,cells⟩ := overflow ctx env r739 first
    exact closeFrame (steps := 60) (ops := [.read g key old]) c slot cells next
      small (by omega) (by simp [close,replay,settle])

theorem unique (target : q.cls = contract) (args : q.args = Update.calldata amount)
    (fits : amount < 2^128) (valid : (old) < 2^128)
    (ok : frame q external112 r w) : r = result q.before amount q.budget := by
  obtain ⟨m,c⟩ := frame_sound ok
  obtain ⟨ctx,run,slot⟩ := openFrame c target rfl
  have cost : q.profile.charge = 10000 := by cases q.profile; rfl
  rw [args,Request.gas,cost] at ctx
  have journal := Journal.start ok c
  by_cases out : q.budget < 38990
  · rw [result,if_pos out]
    exact Update.early (u := .increase) c journal ctx run slot
      (by change q.budget-10000 < 28990; omega)
  rw [show q.budget-10000 = q.budget-38990+28990 by omega] at ctx
  by_cases low : q.budget < 43990
  · rw [result,if_neg out,if_pos low]
    exact Update.low (u := .increase) (g := q.budget-38990) c journal ctx run slot fits (by omega)
  · exact paidRead (g := q.budget-38990) c journal ctx run slot fits valid (by omega) rfl

#print axioms unique
end MeteredCounter.Increase
