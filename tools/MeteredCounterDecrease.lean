import MeteredCounterDecreaseInput
import MeteredCounterUpdateFailure

/-! Every decrease attempt on the typed counter under the explicit empty
registry. The input amount is deserialized but the reached callee has no
deployment. No other registry, paired call or missing contract is inferred. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Decrease
set_option maxRecDepth 8192

def invoke (caller owner : Nat) (s : World) (amount budget : Nat) : Request :=
  let q := request caller owner s budget
  {q with ctx := {q.ctx with selector := external228.selector, emptyDeployments := true}
          args := Update.calldata amount}

def missed (s : World) (g : Nat) : Receipt :=
  let target := s.get ownerKey
  ⟨⟨true,missingWords (g-5000)⟩,missingLeft (g-5000),
    [.read g ownerKey target,.contractMiss (g-5000) target delegatedSelector []],s,63,[5]⟩

/-- The attempted call runs out of gas below a total budget of 129400.
With that much gas or more the call reports the absent deployment. -/
def result (s : World) (_amount budget : Nat) : Receipt :=
  if budget < 63400 then noWithdrawal s (budget-10000)
  else if budget < 68400 then Update.decrease.readPanic s (budget-63400)
  else missed s (budget-63400)

variable {caller owner amount budget g : Nat} {s : World}
variable {m : Store} {q : Request} {r : Receipt} {w : Witness}
local notation "query" => invoke caller owner s amount budget

theorem valid_iff : (query).valid external228 ↔
    caller < 2^251 ∧ owner < 2^251 ∧ budget < 2^64 ∧
      ∀ kv ∈ s.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus := by
  have sel : external228.selector < 2^250 := by decide
  have inside : external228.offset < contract.code.size := by decide
  have ports : external228.ports.Nodup := by decide
  have rc : external228.ports.contains .rc := by decide
  have validSites : contract.sites.all (fun t => t.pc < contract.code.size) := by decide
  simp only [Request.valid,invoke,request,Bool.and_eq_true,decide_eq_true_eq,sel,inside,ports,rc,
    validSites,List.all_eq_true]
  simp [and_assoc]

private theorem attempted (c : Certified q external228 r w m)
    (empty : q.ctx.emptyDeployments = true) (journal : Journal m q.ctx r 0 [])
    (ctx : Entered m (Update.calldata amount) (g+53400))
    (run : Walk m w.fixture.final.ap r.steps (reg 228 7 7))
    (slot : ∃ n, r.used = [n] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 n))
    (fits : amount < 2^128) (valid : q.before.get ownerKey < 2^251)
    (paid : 5000 ≤ g) : r = missed q.before g := by
  obtain ⟨env,request,_,walk,t0⟩ := Update.first (u := .decrease) (g := g) ctx run fits
  obtain ⟨next,gas,tag,data⟩ := request.success c journal paid
  obtain ⟨stored,_,r797,t793⟩ := Update.readOk ctx.program env walk tag data
  obtain ⟨sent,_,r832,t797⟩ := call ctx env r797 stored valid gas request.bound
  obtain ⟨miss,returned,failure,_,_,lo,hi,error⟩ := sent.failure empty next
  obtain ⟨len,cells⟩ := reply ctx env r832 returned failure lo hi error
  exact closeFrame (steps := 63) (ops := [.read g ownerKey (q.before.get ownerKey),
    .contractMiss (g-5000) (q.before.get ownerKey) delegatedSelector []])
    c slot cells miss ((CallAt.remaining _).trans_lt (sent.bound.trans (by decide)))
    (by omega) (by simp [close,replay,settle])

/-- Soundness over arbitrary accepted frame witnesses. In particular the
outgoing call cannot substitute a successful response from a live peer. -/
theorem unique (target : q.cls = contract) (args : q.args = Update.calldata amount)
    (empty : q.ctx.emptyDeployments = true)
    (fits : amount < 2^128) (valid : q.before.get ownerKey < 2^251)
    (ok : frame q external228 r w) : r = result q.before amount q.budget := by
  obtain ⟨m,c⟩ := frame_sound ok
  obtain ⟨ctx,run,slot⟩ := openFrame c target rfl
  have cost : q.profile.charge = 10000 := by cases q.profile; rfl
  rw [args,Request.gas,cost] at ctx
  have journal := Journal.start ok c
  unfold result
  split
  · exact Update.early (u := .decrease) c journal ctx run slot
      (by change q.budget-10000 < 53400; omega)
  rw [show q.budget-10000 = q.budget-63400+53400 by omega] at ctx
  split
  · exact Update.low (u := .decrease) (g := q.budget-63400) c journal ctx run slot fits (by omega)
  · exact attempted (g := q.budget-63400) c empty journal ctx run slot fits valid (by omega)

theorem rollback (s : World) (amount budget : Nat) :
    (result s amount budget).after = s ∧ (result s amount budget).outcome.panic = true := by
  unfold result
  split
  · exact ⟨rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl⟩

#print axioms valid_iff
#print axioms unique
#print axioms rollback
end MeteredCounter.Decrease
