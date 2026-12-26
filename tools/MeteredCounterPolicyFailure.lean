import MeteredCounterPolicyPair

/-! The stock deployed-callback failure path. If an actual checked
child panics, the caller propagates the payload with its testing-ABI
marker, rolls back and does not enter the one-bit interface. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

variable {m : Store} {args : Array Felt} {last n g amount fuel pay : Nat} {error : List Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

private theorem failure (ctx : Entered m args fuel) (env : Update.Locals .decrease m g amount)
    (run : Walk m last n (reg 832 35 21))
    (gas : m.read ⟨3,13⟩ = some (word (pay)))
    (tag : m.read ⟨3,14⟩ = some (word 1))
    {a b : Address} (lo : m.read ⟨3,15⟩ = some (.relocatable a))
    (hi : m.read ⟨3,16⟩ = some (.relocatable b))
    (data : Buffer m a b (error)) :
    n = 18 ∧ Returned m last 5 (pay) 17 ⟨true,error⟩ := by
  have p := ctx.program
  obtain ⟨_,_,flag,c14,r833,t832⟩ := indexed p run 35 17 3 14 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,test,tail,t833⟩ := jumpIf p r833 35 20 270 false win rfl
    (immediate p 834 270 (by decide) rfl) rfl rfl rfl
  rw [stack test flag,fixed c14 tag,if_neg (by decide)] at tail
  obtain ⟨_,r1105,t1103⟩ := reserveSlots p tail 20 20 38 win rfl
    (immediate p 1104 38 (by decide) rfl) rfl rfl rfl
  obtain ⟨_,_,_,rc,x,add,r1107,t1105⟩ := addCell p r1105 74 15 ⟨0,1106⟩ win rfl
    (immediate p 1106 3 (by decide) rfl) rfl 1107 rfl
  rw [stack x env.rc] at add
  obtain ⟨_,off,rfl⟩ := add
  rw [← off.2.2] at rc
  obtain ⟨_,_,left,c13,r1108,t1107⟩ := indexed p r1107 75 17 3 13 true env.sys win rfl rfl rfl rfl
  rw [fixed c13 gas] at left
  obtain ⟨_,_,_,sys,u,inc,r1110,t1108⟩ := addCell p r1108 76 17 ⟨0,1109⟩ win rfl
    (immediate p 1109 17 (by decide) rfl) rfl 1110 rfl
  rw [stack u env.sys] at inc
  rw [offsetFromZero (by decide) inc] at sys
  obtain ⟨_,panic,r1112,t1110⟩ := copyCell p r1110 77 20 ⟨0,1111⟩ win rfl
    (immediate p 1111 1 (by decide) rfl) rfl 1112 rfl
  obtain ⟨_,_,start,c15,r1113,t1112⟩ := indexed p r1112 78 17 3 15 true env.sys win rfl rfl rfl rfl
  obtain ⟨_,_,finish,c16,r1114,t1113⟩ := indexed p r1113 79 17 3 16 true env.sys win rfl rfl rfl rfl
  rw [fixed c15 lo] at start
  rw [fixed c16 hi] at finish
  obtain ⟨_,outer,t1114⟩ := ret p r1114 19 20 win rfl 7 ⟨0,293⟩ env.frame env.back rfl
  obtain ⟨len,cells⟩ := Update.panicked (u := .decrease) (count := 5)
    (left := pay) (stop := 17) (vs := error)
    ctx outer ⟨rc,left,sys,panic,a,b,start,finish,data⟩
  exact ⟨by omega,cells⟩


/-- The marker belongs to the parent payload alone. -/
def failed (s : World) (budget left : Nat) (words : List Nat) : Receipt :=
  let reason := words ++ [ascii "ENTRYPOINT_FAILED"]
  let target := s.get ownerKey
  ⟨⟨true,reason⟩,left,[.read (budget-63400) ownerKey target,
    outgoing (budget-63400-5000) target left 1 reason],s,63,[5]⟩

/-- A child panic cannot become a successful denial or a write, even
if the child's class does not match either constant boolean policy. -/
theorem failure_pair {j : Job} {run : Execution} {cls : Class} {e : Entry}
    (inputs : j.supported) (ok : pair (j.parent run) (j.callee cls e run) run.policyAfter)
    (panic : run.callback.outcome.panic = true) :
    run.receipt = failed j.before j.budget run.callback.remaining run.callback.outcome.words ∧
    run.policyAfter = j.policyBefore ∧ ∀ b, verifyWith j cls e b run = false := by
  obtain ⟨paid,_,fits,address⟩ := of_decide_eq_true inputs
  obtain ⟨⟨m,c⟩,_,_,_,_,_,_,edge,_,rolled,_⟩ := pair_sound ok
  have main := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have linked : run.receipt.ops.filter Op.edge =
      [outgoing (j.budget-63400-5000) (j.before.get ownerKey) run.callback.remaining 1
        (run.callback.outcome.words ++ [ascii "ENTRYPOINT_FAILED"])] := by
    have charge : childBudget j.budget+51000 = j.budget-63400-5000 := by
      unfold childBudget
      omega
    simpa [invocation,Job.parent,Job.callee,panic,outgoing,charge] using edge
  refine ⟨?_,rolled (.inr panic),?_⟩
  · obtain ⟨ctx,walk,slot⟩ := openFrame c rfl rfl
    change Entered m (Update.calldata j.amount) (j.budget-10000) at ctx
    rw [show j.budget-10000 = j.budget-63400+53400 by omega] at ctx
    obtain ⟨env,request,_,start,t0⟩ :=
      Update.first (u := .decrease) (g := j.budget-63400) ctx walk fits
    obtain ⟨next,gas,tag,data⟩ := request.success c (Journal.start main c) (by omega)
    obtain ⟨stored,_,r797,t793⟩ := Update.readOk ctx.program env start tag data
    obtain ⟨sent,_,r832,t797⟩ := Decrease.call ctx env r797 stored address gas request.bound
    obtain ⟨tail,bound,left,flag,_,_,lo,hi,words⟩ := responseAt sent rfl next linked
    obtain ⟨len,cells⟩ := failure ctx env r832 left flag lo hi words
    exact closeFrame (steps := 63)
      (ops := [.read (j.budget-63400) ownerKey (j.before.get ownerKey),
        outgoing (j.budget-63400-5000) (j.before.get ownerKey) run.callback.remaining 1
          (run.callback.outcome.words ++ [ascii "ENTRYPOINT_FAILED"])]) c slot cells tail
      (bound.trans_lt ((Nat.sub_le ..).trans_lt (sent.bound.trans (by decide))))
      (by have len0 : run.receipt.steps = _ := t0; omega)
      (by simp [close,replay,settle,outgoing,Job.parent,invoke,MeteredCounter.request])
  · intro b
    have bad : run.callback.outcome ≠ ⟨false,[b.toNat]⟩ := by
      intro h
      rw [h] at panic
      contradiction
    simp [verifyWith]
    exact fun _ h => False.elim (bad h)

/-- No singleton other than the selected bit can pass this policy. -/
theorem nonbit_rejected {j : Job} {run : Execution} {cls : Class} {e : Entry} {x : Nat}
    (answer : run.callback.outcome.words = [x]) (bad : 1 < x) (allow : Bool) :
    verifyWith j cls e allow run = false := by
  have wrong : run.callback.outcome ≠ ⟨false,[allow.toNat]⟩ := by
    intro equal
    rw [equal] at answer
    have too : allow.toNat = x := (List.cons.inj answer).1
    cases allow <;> simp at too <;> omega
  simp [verifyWith]
  exact fun _ h => False.elim (wrong h)

#print axioms failure_pair
#print axioms nonbit_rejected
end MeteredCounter.Callback
