import MeteredOZPayDomain

/-! A plan proposes ordinary metered segments. Registers and symbolic
markers may come from any producer. Replace the program, calldata and
price table with the public inputs, regardless of those proposals. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Trace
open MeteredPayment.Progress MeteredTrace MeteredOZ.Spend

namespace MeteredOZ.Pay

def k (n : Nat) := Cell.fixed (word n)
def addr (s : Int) (i : Nat) := Cell.fixed (ptr s i)
def sym := Cell.sym

def pieces : List Int := [0,1,2,3,4,6,8,32,33,34,35,36,37]

structure Plan where
  a : Actors
  b : Branch
  rows : List Registers
  cols : Int → Array Cell

namespace Plan

def args (p : Plan) (x : Data) : Array Felt :=
  if p.b.route.direct then #[Felt.ofNat p.a.recipient.val,Felt.ofNat x.amount,Felt.ofNat 0]
  else #[Felt.ofNat p.a.payer.val,Felt.ofNat p.a.recipient.val,Felt.ofNat x.amount,Felt.ofNat 0]

def request (p : Plan) (cls : Class) (s : World) (x : Data) (limit : Nat) : Request :=
  ⟨.cairoTesting222,cls,.external,p.b.route.context p.a,p.args x,1000000,s,limit⟩

def segment (p : Plan) (cls : Class) (s : Int) : Array Cell :=
  if s = 0 then ((image cls).map (fun u => Cell.fixed (.felt u))).push (addr 6 0)
  else if s = 4 then
    if p.b.route.direct then #[k p.a.recipient.val,sym .amount,k 0]
    else #[k p.a.payer.val,k p.a.recipient.val,sym .amount,k 0]
  else if s = 6 then Profile.cairoTesting222.costs.map k
  else if s ∈ pieces then p.cols s
  else #[]

def tape (p : Plan) (cls : Class) : Tape := fun loc =>
  if base loc.segment ≤ loc.offset then
    (p.segment cls loc.segment)[loc.offset - base loc.segment]?
  else none

def top (p : Plan) := ((p.rows.getLast?).getD (initial p.b.route.entry)).ap
def count (p : Plan) := p.rows.length
def rc (p : Plan) := (p.cols 2).size
def hashes (p : Plan) := (p.cols 8).size

end Plan

/-! Propose symbolic markers using one concrete set of pilot values.
These are never an assumption of the proof. In particular, a coincidental
equality with an unrelated cell can make the plan fail validation. -/
namespace Pilot

def amount := 1000000013472
def owner (r : Route) := if r.panic && r != .quota then 50000007 else 3000000001273
def dest (b : Branch) := if b.carry then 2^128-2000000001 else 2000000027777
def allowed (b : Branch) :=
  if b.maxLow then 2^128-1 else if b.route = .quota then 50000003 else 6000000000001

def values (b : Branch) : Data :=
  ⟨0,0,0,owner b.route,dest b,allowed b,amount,1000000⟩

def terms : List Term :=
  [.payer,.recipient,.amount,.grant,.debit,.remainder,.credit,.lowDebit,.lowGrant,.lowCredit]

def markers (b : Branch) : List (Value × Cell) :=
  (terms.filter fun t => t != .lowCredit || b.carry).map fun t =>
    ((Cell.sym t).eval (values b),Cell.sym t)

def annotate (cs : List (Value × Cell)) (v : Value) : Cell :=
  match cs.find? (fun c => c.1 == v) with
  | some (_,tag) => tag
  | none => Cell.fixed v

def column (bch : Branch) (bs : Array Binding) (cs : List (Value × Cell)) (s : Int) : Array Cell := Id.run do
  let mut xs := #[]
  for b in bs do
    if b.address.segment != s then continue
    let i := b.address.offset - base s
    if i ≥ 65536 then return #[]
    if i ≥ xs.size then xs := xs ++ Array.replicate (i+1-xs.size) (k 0)
    let c := if s == 1 && i == 110 && bch.route.finite then sym .gap else annotate cs b.value
    xs := xs.set! i c
  return xs

def propose (a : Actors) (b : Branch) (f : Fixture) : Plan :=
  let bs := f.memory.filter (·.address.segment != 0)
  let cols := Approval.Plan.store (column b bs (markers b)) pieces
  ⟨a,b,f.successors.toList,cols.get⟩

end Pilot
end MeteredOZ.Pay
