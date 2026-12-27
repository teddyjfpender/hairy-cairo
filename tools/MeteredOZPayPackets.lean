import MeteredOZPayWords
import MeteredOZPayTape

/-! Reconstruct the exact packets on each spending path. Amount cells
are symbolic. Addresses, policies and gas charges are fixed. The
independent spending law identifies all the resulting committed values. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment MeteredPayment.Progress MeteredOZ.Spend

namespace MeteredOZ.Pay

inductive Part where
  | zero | one | last | payer | recipient | grant | amount
  | debit | remainder | credit | carried

def Part.cell : Part → Cell
  | .zero => k 0
  | .one => k 1
  | .last => k (B-1)
  | .payer => sym .payer
  | .recipient => sym .recipient
  | .grant => sym .grant
  | .amount => sym .amount
  | .debit => sym .debit
  | .remainder => sym .remainder
  | .credit => sym .credit
  | .carried => sym .lowCredit

def Part.value (x : Data) : Part → Nat
  | .zero => 0
  | .one => 1
  | .last => B-1
  | .payer => x.payer
  | .recipient => x.recipient
  | .grant => x.grant
  | .amount => x.amount
  | .debit => (diff x.payer x.amount).val
  | .remainder => (diff x.grant x.amount).val
  | .credit => x.recipient + x.amount
  | .carried => x.recipient + x.amount - B

theorem Part.small {b : Branch} {x : Data} (fit : Fits b x) (d : Part) :
    d.value x < feltModulus := by
  have p := fit.ready.payer
  have g := fit.ready.grant
  have r := fit.ready.recipient
  have a := fit.ready.amount
  have cap : 2*B < feltModulus := by decide
  cases d <;> simp only [value]
  case debit => exact (diff x.payer x.amount).isLt
  case remainder => exact (diff x.grant x.amount).isLt
  all_goals omega

theorem Part.word_eq (x : Data) (d : Part) : d.cell.eval x = word (d.value x) := by
  cases d <;> first | rfl | simp [cell,value,sym,Cell.eval,Term.eval,word,Felt.ofNat,
    Nat.mod_eq_of_lt]

inductive Packet where
  | info (gas : Nat)
  | access (write : Bool) (gas key : Nat) (part : Part)
  | log (seg : Int) (gas topic sender target : Nat) (lo hi : Part)

def Packet.size : Packet → Nat
  | .info .. => 5
  | .access .. => 7
  | .log .. => 8

def Packet.eval (ctx : Context) (x : Data) : Packet → Op
  | .info gas => .info gas ctx.caller ctx.address ctx.selector
  | .access w gas key part =>
    if w then .write gas key (part.value x) else .read gas key (part.value x)
  | .log _ gas topic sender target lo hi =>
    .emit gas [topic,sender,target] [lo.value x,hi.value x]

theorem Packet.size_eq (ctx : Context) (x : Data) (z : Packet) : (z.eval ctx x).size = z.size := by
  cases z with
  | access w _ _ _ => cases w <;> rfl
  | _ => rfl

def readTwo (gas key : Nat) (lo hi : Part) : List Packet :=
  [.access false gas key lo,.access false (gas-5000) (key+1) hi]

def writeTwo (gas key : Nat) (lo hi : Part) : List Packet :=
  [.access true gas key lo,.access true (gas-5000) (key+1) hi]

/-- The finite debit is tentative until the transfer returns. The
unlimited path reads the same two words without publishing Approval. -/
def authorization (a : Actors) (b : Branch) : List Packet :=
  let r := b.route
  let fee := if b.maxLow then 90 else 0
  if r.direct then [.info 841230]
  else if !r.finite then .info 750120 :: readTwo 749120 a.authority .last .last
  else .info 750120 :: readTwo 749120 a.authority .grant .zero ++
    if r = .quota then [] else writeTwo (741380-fee) a.authority .remainder .zero ++
      [.log 33 (731380-fee) approved a.payer.val a.spender.val .remainder .zero]

def Branch.fundsGas (b : Branch) : Nat :=
  let r := b.route
  if r.direct then 840230 else if r.finite then (if b.maxLow then 730300 else 730390) else 790800

def Branch.creditGas (b : Branch) :=
  b.fundsGas - (if b.carry then 25750 else 25570)

/-- The amount is low-limb only. A carry writes one into the high
balance limb, while the public event still contains the amount. -/
def settlement (a : Actors) (b : Branch) : List Packet :=
  if b.route = .quota then [] else
  let g := b.fundsGas
  readTwo g a.source .payer .zero ++
    if b.route.panic then [] else
    writeTwo (g-7830) a.source .debit .zero ++ readTwo (g-17830) a.sink .recipient .zero ++
      writeTwo b.creditGas a.sink (if b.carry then .carried else .credit)
        (if b.carry then .one else .zero) ++
      [.log (if b.route.finite then 35 else 33) (b.creditGas-10000)
        sent a.payer.val a.recipient.val .amount .zero]

def Branch.remaining (b : Branch) :=
  if b.route = .quota then 788620
  else if b.route.panic then b.fundsGas + 96090
  else b.creditGas - 10990

def Plan.packets (p : Plan) := authorization p.a p.b ++ settlement p.a p.b

def Plan.ops (p : Plan) (x : Data) := p.packets.map (Packet.eval (p.b.route.context p.a) x)

def Plan.stop (p : Plan) := (p.packets.map Packet.size).sum

#print axioms Part.small
#print axioms Part.word_eq
#print axioms Packet.size_eq
end MeteredOZ.Pay
