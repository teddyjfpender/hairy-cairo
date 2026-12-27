import MeteredPaymentClassImage

/-! Data for the proof generator. The generated tree must still prove
its equality to Original.contract.code in the kernel. -/
open Lean (toJson)
open MeteredPayment MeteredPayment.Progress MeteredPayment.Original

def main : IO Unit := do
  let routes : List Path := [.init,.success,.wrong,.funds,.overflow,.allowance,.balances]
  IO.println (toJson (contract.code.map (·.val), routes.map Path.steps)).compress
