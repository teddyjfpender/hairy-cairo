import MeteredOZWideHistory
import MeteredOZWidePilot

/-! Original class and actor binding shared by the static proof exercise
and the separate comparison against the stock runner. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered Lean
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors)
open MeteredOZ.Wide

namespace ClassRun
open private program from contract_vm

namespace Pilot256

def addresses (j : Json) : Check Actors := do
  let read (key : String) : Check Account := do
    let n ← j.getObjValAs? Nat key
    if h : n < 2^251 then return ⟨n,h⟩
    throw "expected u251 payment address"
  let a := Actors.make (← read "token") (← read "payer") (← read "recipient") (← read "spender")
  unless a.separate do throw "zero actor or overlapping payer, recipient or grant coordinates"
  return a

def collect (p : Program) (a : Actors) (bs : List Branch) : Check MeteredOZ.Wide.Index := do
  let memory ← initialStore p
  let mut bank := []
  for b in bs do
    let pilot ← propose p memory a b
    bank := (b,pilot.toSketch) :: bank
  return bank

def check (p : Program) (a : Actors) : Check Json := do
  let bank ← collect p a branches
  unless certified p.table p.cls a bank do
    unless target p.table p.cls do throw "unsupported spending image or typed dispatch"
    for b in branches do
      let z := pick a bank b
      unless z.ordered && z.checked p.cls do throw s!"unsupported symbolic payment path {repr b}"
    throw "unsupported payment certificate"
  let q := pick a bank ⟨.finite false .borrow,.borrow,.carry⟩
  if ({q with rows := q.rows.drop 1}).cpu p.cls then throw "accepted skipped CPU instruction"
  let damaged := (q.cols 2).set! 0 (MeteredOZ.Wide.k (2^128))
  if ({q with cols := fun i => if i == 2 then damaged else q.cols i}).rangeCheck p.cls then
    throw "accepted an out-of-range word"
  if ({q with b := {q.b with credit := .ok}}).cpu p.cls &&
      ({q with b := {q.b with credit := .ok}}).rangeCheck p.cls then
    throw "accepted a transfer carry as an uncarried sum"
  if ({q with packets := q.packets.drop 1}).sys p.cls then throw "accepted a missing first syscall"
  return Json.mkObj [("certified",toJson true),("branch_count",toJson branches.length),
    ("token",toJson (toString a.token.val)),("payer",toJson (toString a.payer.val)),
    ("recipient",toJson (toString a.recipient.val)),("spender",toJson (toString a.spender.val)),
    ("slots",toJson ([a.source,a.sink,a.authority].map toString)),
    ("budget",toJson 1000000),("minimum_steps",toJson 1024),("amount_bits",toJson 256),
    ("balance_bits",toJson 256),("allowance_bits",toJson 256),
    ("first_failure",toJson ["insufficient_allowance","insufficient_balance","recipient_overflow"]),
    ("controls",toJson ["missing_instruction","out_of_range","wrong_carry","missing_syscall"])]

def run (f : Program → Json → Actors → Check Json) : IO Unit := do
  let some plan ← IO.getEnv "HC_OZ_WIDE_PLAN" | throw <| IO.userError "expected a plan"
  let text ← IO.FS.readFile plan
  let j ← IO.ofExcept (Json.parse text)
  let p ← IO.ofExcept (program j)
  let a ← IO.ofExcept (addresses j)
  let result ← IO.ofExcept (f p j a)
  IO.println result.compress

end Pilot256
end ClassRun
