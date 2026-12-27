import MeteredCounterPolicyResult
import MeteredCounterPolicySubtract
import MeteredCounterPolicyEvent
import MeteredCounterPolicyExit
import MeteredCounterPolicyAbort

/-! The original caller must process the actual reply on its one
outgoing edge. The paired theorem discharges this edge with a separate
CPU run. Arbitrary field words are outside the one-bit interface. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

variable {m : Store} {q : Request} {r : Receipt} {w : Witness}
variable {g amount budget left n : Nat} {allow : Bool}
local notation "starting" => q.before.get key
local notation "dest" => q.before.get ownerKey
local notation "first" => Op.read g ownerKey dest
local notation "live" => route q.before g left true
local notation "readGas" => left+100
local notation "balance" => Op.read readGas key starting
local notation "spent" => Op.write (readGas-5000) key (starting-amount)
local notation "slotUsed" => ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u)

private theorem spend (c : Certified q external228 r w m)
    (ctx : Entered m (Update.calldata amount) (g+53400))
    (env : Update.Locals .decrease m g amount) (slot : slotUsed)
    (journal : Journal m q.ctx r 17 [first,live])
    (run : Walk m w.fixture.final.ap n (reg 843 40 21))
    (count : r.steps = n+52) (gas : m.read ⟨3,13⟩ = some (word left))
    (reply : Read m 39 (word 1)) (fee : g = budget-63400)
    (bound : readGas < 2^64) (paid : 4900 ≤ left)
    (fits : amount < 2^128) (valid : (starting) < 2^128) :
    r = result q.before amount budget left true := by
  obtain ⟨paidRead,_,r871,t843⟩ := allowed ctx env run reply gas (bound.trans (by decide))
  obtain ⟨request,_,r881,t871⟩ := readRequest ctx env r871 paidRead bound
  obtain ⟨next,remaining,tag,value⟩ := request.success c journal (by omega)
  obtain ⟨_,branch⟩ := subtract ctx env r881 tag value valid fits
  have small : readGas-5000 < feltModulus :=
    (Nat.sub_le ..).trans_lt (bound.trans (by decide))
  simp only [result,Bool.not_true,Bool.false_eq_true,↓reduceIte,← fee]
  rcases branch with ⟨le,diff,r917,t881⟩ | ⟨short,r1049,t881⟩
  · rw [if_neg (Nat.not_lt.mpr le)]
    obtain ⟨writeAt,_,r929,t917⟩ := write (old := starting) ctx env r917 diff
      ((Nat.sub_le ..).trans_lt valid) remaining bound
    split
    · obtain ⟨attempt,fuel,flag,_,_,lo,hi,vs⟩ := writeAt.failure next (by omega)
      obtain ⟨len,cells⟩ := aborted (u := .write) ctx env r929 fuel flag lo hi vs
      exact closeFrame (steps := 101)
        (ops := [first,live,balance,.storageFailure (readGas-5000) key (some (starting-amount))])
        c slot cells attempt small (by omega) (by simp [close,replay,settle,route,outgoing])
    obtain ⟨saved,fuel,flag⟩ := writeAt.success next (by omega)
    obtain ⟨sent,_,r1008,t929⟩ := emit ctx env r929 fits fuel flag ((Nat.sub_le ..).trans_lt writeAt.gasBound)
    split
    · obtain ⟨attempt,rest,fail,_,_,lo,hi,vs⟩ := sent.failure saved (by omega)
      obtain ⟨len,cells⟩ := aborted (u := .event) ctx env r1008 rest fail lo hi vs
      exact closeFrame (steps := 128)
        (ops := [first,live,balance,spent,.eventFailure (readGas-5000-5000) [decreasedKey] [amount]])
        c slot cells attempt ((Nat.sub_le ..).trans_lt small) (by omega)
        (by simp [close,replay,settle,route,outgoing])
    · obtain ⟨attempt,rest,success⟩ := sent.success saved (by omega)
      have cap : readGas-5000-5000-1000+10 < feltModulus := by omega
      obtain ⟨len,cells⟩ := committed ctx env r1008 rest success cap c.start
      exact closeFrame (steps := 129)
        (ops := [first,live,balance,spent,.emit (readGas-5000-5000) [decreasedKey] [amount]])
        c slot cells attempt cap (by omega) (by simp [close,replay,settle,route,outgoing,committedWorld])
  · rw [if_pos short]
    obtain ⟨len,cells⟩ := underflow ctx env r1049 remaining
    exact closeFrame (steps := 101) (ops := [first,live,balance]) c slot cells next
      small (by omega) (by simp [close,replay,settle,route,outgoing])

private theorem dispatch (c : Certified q external228 r w m)
    (ctx : Entered m (Update.calldata amount) (g+53400))
    (run : Walk m w.fixture.final.ap r.steps (reg 228 7 7)) (slot : slotUsed)
    (j : Journal m q.ctx r 0 []) (ordinary : q.ctx.emptyDeployments = false)
    (edge : r.ops.filter Op.edge = [route q.before g left allow])
    (fee : g = budget-63400) (paid : 66000 ≤ g)
    (available : allow → 4900 ≤ left)
    (valid : (starting) < 2^128) (fits : amount < 2^128) (address : (dest) < 2^251) :
    r = result q.before amount budget left allow := by
  obtain ⟨env,request,_,walk,t0⟩ := Update.first (u := .decrease) (g := g) ctx run fits
  obtain ⟨next,fuel,ok,data⟩ := request.success c j (by omega)
  obtain ⟨stored,_,r797,t793⟩ := Update.readOk ctx.program env walk ok data
  obtain ⟨sent,_,r832,t797⟩ := Decrease.call ctx env r797 stored address fuel request.bound
  obtain ⟨rows,upper,gas,tag,_,_,lo,hi,payload⟩ :=
    responseAt (left := left) (tag := 0) (vs := [allow.toNat]) sent ordinary next edge
  obtain ⟨reply,_,r843,t832⟩ := deserialize ctx env r832 tag lo hi payload
  have small := request.bound
  cases allow
  · obtain ⟨value,_,r861,t843⟩ := refused ctx env r843 reply gas
    have bound : left+35060 < feltModulus := by
      have : 2^64 < feltModulus := by decide
      omega
    obtain ⟨len,cells⟩ := denied ctx env r861 value bound c.start
    change r = deny _ _ _
    rw [← fee]
    exact closeFrame (steps := 78) (ops := [first,route q.before g left false]) c slot cells rows
      bound (by omega) (by simp [close,replay,settle,route,outgoing])
  · exact spend c ctx env slot rows r843 (by omega) gas reply fee (by omega) (available rfl) fits valid

/-- Frame-level implication. The edge hypothesis is intentional here.
Use the paired theorem to obtain it from an actual checked child. -/
theorem fromEdge (target : q.cls = contract) (args : q.args = Update.calldata amount)
    (ordinary : q.ctx.emptyDeployments = false)
    (admitted : 129400 ≤ q.budget) (available : allow → 4900 ≤ left)
    (valid : (starting) < 2^128) (fits : amount < 2^128) (address : (dest) < 2^251)
    (ok : frame q external228 r w)
    (edge : r.ops.filter Op.edge = [route q.before (q.budget-63400) left allow]) :
    r = result q.before amount q.budget left allow := by
  obtain ⟨m,c⟩ := frame_sound ok
  obtain ⟨ctx,run,slot⟩ := openFrame c target rfl
  have cost : q.profile.charge = 10000 := by cases q.profile; rfl
  rw [args,Request.gas,cost,show q.budget-10000 = q.budget-63400+53400 by omega] at ctx
  exact dispatch c ctx run slot (Journal.start ok c) ordinary edge rfl (by omega)
    available valid fits address

#print axioms fromEdge
end MeteredCounter.Callback
