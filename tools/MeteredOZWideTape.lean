import MeteredOZWideFacts

/-! Typed affine tape, including fully variable two-limb calldata.
Pointers, code and the cost table can only be fixed cells. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Trace
open MeteredTrace
open MeteredPayment.Progress (base)
open MeteredOZ.Pay (Actors pieces)

namespace MeteredOZ.Wide

inductive Cell where
  | fixed (v : Value)
  | sym (f : Expr)
  deriving DecidableEq

def Cell.eval (x : Data) : Cell → Value
  | .fixed v => v
  | .sym e => .felt (e.eval x.env)

def k (n : Nat) : Cell := .fixed (word n)
def addr (s : Int) (n : Nat) : Cell := .fixed (ptr s n)
def encode (f : Expr) : Cell :=
  if f = Form.const f.offset then .fixed (.felt f.offset) else .sym f

theorem encode_ok (f : Expr) (x : Data) : (encode f).eval x = .felt (f.eval x.env) := by
  unfold encode
  split
  · rename_i h
    exact congrArg Value.felt ((congrArg (Form.eval x.env) h).trans (Form.run_const ..)).symm
  · rfl

abbrev Tape := Address → Option Cell

def read (t : Tape) (x : Data) : MemoryView := fun a => (t a).map (Cell.eval x)

structure Part where
  expression : Expr

def Part.value (x : Data) (d : Part) := (d.expression.eval x.env).val
def Part.cell (d : Part) := encode d.expression

theorem Part.word_eq (x : Data) (d : Part) : d.cell.eval x = word (d.value x) := by
  rw [cell,encode_ok]
  simp [word,value,Felt.ofNat,Nat.mod_eq_of_lt (d.expression.eval x.env).isLt]

theorem Part.small {b : Branch} {x : Data} (_ : Fits b x) (d : Part) :
    d.value x < feltModulus := (d.expression.eval x.env).isLt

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

structure Sketch where
  rows : List Registers
  cols : Int → Array Cell
  packets : List Packet
  remaining : Nat

structure Plan extends Sketch where
  a : Actors
  b : Branch

namespace Plan

def args (p : Plan) (x : Data) : Array Felt :=
  let lo := Felt.ofNat x.amount.lo
  let hi := Felt.ofNat x.amount.hi
  if p.b.gate.directCall then #[Felt.ofNat p.a.recipient.val,lo,hi]
  else #[Felt.ofNat p.a.payer.val,Felt.ofNat p.a.recipient.val,lo,hi]

def request (p : Plan) (cls : Class) (s : World) (x : Data) (limit : Nat) : Request :=
  ⟨.cairoTesting222,cls,.external,p.b.context p.a,p.args x,1000000,s,limit⟩

def segment (p : Plan) (cls : Class) (s : Int) : Array Cell :=
  if s = 0 then ((image cls).map (fun u => Cell.fixed (.felt u))).push (addr 6 0)
  else if s = 4 then
    if p.b.gate.directCall then #[k p.a.recipient.val,.sym av,.sym ah]
    else #[k p.a.payer.val,k p.a.recipient.val,.sym av,.sym ah]
  else if s = 6 then Profile.cairoTesting222.costs.map k
  else if s ∈ pieces then p.cols s
  else #[]

def tape (p : Plan) (cls : Class) : Tape := fun loc =>
  if base loc.segment ≤ loc.offset then
    (p.segment cls loc.segment)[loc.offset - base loc.segment]?
  else none

def top (p : Plan) := ((p.rows.getLast?).getD (initial p.b.entry)).ap
def count (p : Plan) := p.rows.length
def rc (p : Plan) := (p.cols 2).size
def hashes (p : Plan) := (p.cols 8).size
def ops (p : Plan) (x : Data) := p.packets.map (Packet.eval (p.b.context p.a) x)
def stop (p : Plan) := (p.packets.map Packet.size).sum

end Plan
#print axioms encode_ok
#print axioms Part.small
#print axioms Part.word_eq
#print axioms Packet.size_eq
end MeteredOZ.Wide
