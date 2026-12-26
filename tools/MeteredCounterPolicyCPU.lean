import MeteredCounterPolicyLinkedWalk
import MeteredCounterPolicyDeniedWalk
import MeteredCounterPolicyShortWalk
import MeteredCounterPolicyEndWalk

/-! Construct all five counter CPU executions from the same public
inputs. Each proof uses one immutable store across every slice. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

variable {q : Request} {g amount left : Nat} {s : World} {st : Stage}

theorem walked (args : q.args = Update.calldata amount) (fits : amount < 2^128)
    (valid : s.get key < 2^128) (address : s.get ownerKey < 2^251)
    (bound : g < 2^64) (small : left < 2^64) (how : st.covers amount (s.get key) left) :
    (st.plan s amount g left).Walked q external228 (st.receipt s amount g left) := by
  let old := s.get key
  let target := s.get ownerKey
  let tail := st.tail amount old left
  let raw := st.bit.toNat
  let rest := (Plan.invokeChild target (g-5000) left raw).before
    {tail with keys := #[decreasedKey,raw]}
  let fee := left+100-5000
  have max : 2^64+35060 < feltModulus := by decide
  have room : left+100 < feltModulus := by omega
  apply Route.Slice.close
  refine (Update.firstWalk .decrease args bound ((Update.decrease.paid target (g-5000)).before rest)).trans
    ((Update.paidWalk .decrease amount g target (g-5000) rest).trans
      ((Plan.linkedWalk address raw tail).trans ?_))
  cases st with
  | denied => exact Plan.deniedWalk (by omega)
  | underflow =>
    exact (Plan.allowedWalk room (Plan.underflow amount old fee)).trans
      (Plan.underflowWalk (s := s) fits)
  | write =>
    let endPlan := Plan.failedWrite fee
    exact (Plan.allowedWalk room ((Plan.write (old-amount) fee).before endPlan)).trans
      ((Plan.writeWalk valid how.1 endPlan).trans Plan.writePanic)
  | event =>
    let endPlan := Plan.failedEvent (fee-5000)
    let event := Plan.emitting amount fee endPlan
    exact (Plan.allowedWalk room ((Plan.write (old-amount) fee).before event)).trans
      ((Plan.writeWalk valid how.1 event).trans ((Plan.eventWalk endPlan).trans Plan.eventPanic))
  | success =>
    let endPlan := Plan.finish (fee-5000)
    let event := Plan.emitting amount fee endPlan
    exact (Plan.allowedWalk room ((Plan.write (old-amount) fee).before event)).trans
      ((Plan.writeWalk valid how.1 event).trans ((Plan.eventWalk endPlan).trans
        (Plan.finishWalk (by omega))))

#print axioms walked
end MeteredCounter.Callback
