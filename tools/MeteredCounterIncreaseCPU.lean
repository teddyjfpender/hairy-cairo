import MeteredCounterIncreaseWalk
import MeteredCounterIncreaseEventWalk
import MeteredCounterIncreaseExit

/-! Compose the verified fragments into the complete original CPU walk
for each possible branch after a funded counter read. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192
variable {q : Request} {s : World} {g amount : Nat} {stage : Stage}

theorem field (old amount : Nat) (valid : old < 2^128) (fits : amount < 2^128) :
    old+amount < feltModulus := by
  have : 2^128+2^128 < feltModulus := by decide
  omega

theorem walked (args : q.args = Update.calldata amount) (fits : amount < 2^128)
    (valid : s.get key < 2^128) (bound : g < 2^64) (route : stage.covers amount (s.get key) g) :
    (stage.plan s amount g).Walked q external112 (stage.receipt s amount g) := by
  let old := s.get key
  let price := g-5000-5000
  let t := stage.tail amount old g
  have small := field old amount valid fits
  apply Route.Slice.close
  refine (Update.firstWalk .increase args bound ((Update.increase.paid old (g-5000)).before t)).trans
    ((Update.paidWalk .increase amount g old (g-5000) t).trans ?_)
  cases stage with
  | overflow => exact overWalk (s := s) small route.2
  | write =>
    exact (writeWalk small (error .write (g-5000))).trans (refusedWrite amount old g)
  | event =>
    let last := error .event price
    exact (writeWalk small (emitPlan amount price last)).trans
      ((eventWalk amount old g price last).trans (refusedEvent amount old g price))
  | success =>
    let last := finish (price-1000)
    have cap : price-1000+10 < feltModulus := by
      have : 2^64+10 < feltModulus := by decide
      unfold price
      omega
    exact (writeWalk small (emitPlan amount price last)).trans
      ((eventWalk amount old g price last).trans (acceptedWalk amount old g cap))

#print axioms field
#print axioms walked
end MeteredCounter.Increase
