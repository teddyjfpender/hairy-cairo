import MeteredPaymentKernelExit
import MeteredPaymentEntryFacts

/-! Untrusted source of candidate cut points. Emit only numeric data.
Each cut will be checked by traverse and composed using resolve. -/
open Lean (Json toJson)
open MeteredPayment MeteredPaymentKernel

private def encode : Fact → List Nat
  | .lit a b => [0,a,b]
  | .copy a b => [1,a,b]
  | .load a b c => [2,a,b,c]
  | .sum a b c => [3,a,b,c]
  | .plus a b c => [4,a,b,c]
  | .scale a b c => [5,a,b,c]

private def expand (t : Flow.Goal) : Nat → State → Except String Json
  | 0, _ => throw "control-flow search exceeded the original bound"
  | n+1, s => do
    let some kids := step t s | throw s!"transition rejected at {s.pc}"
    let data := Json.arr #[toJson s.pc,toJson s.ap,toJson s.f,toJson s.ks,toJson (s.fs.map encode)]
    let branches ← kids.mapM (expand t n)
    return Json.arr #[data,toJson branches]

def main : IO Unit := do
  for (pc,t) in [(116,Entries.getGoal),(183,Entries.createGoal),(0,goal)] do
    match expand t 256 ⟨pc,7,7,[],[]⟩ with
    | .error why => throw (IO.userError why)
    | .ok tree =>
      let rows := [t.common,t.left,t.right].map (List.map encode)
      IO.println (Json.arr #[toJson t.top,toJson rows,tree]).compress
