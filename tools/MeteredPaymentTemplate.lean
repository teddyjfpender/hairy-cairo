import MeteredPaymentRoutes

/-! Candidate memory for each control path. AP reservations need no particular
values, so assign zero there. The execution-info block must leave its first
two cells absent. No other segment starts at a nonzero offset. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


private def k (n : Nat) := Cell.fixed (word n)
private def a (s : Int) (i : Nat) := Cell.fixed (ptr s i)
private def g (n : Nat) := Cell.sym (.spent n)
private def v := Cell.sym

private def info := k (ascii "GetExecutionInfo")
private def get := k (ascii "StorageRead")
private def put := k (ascii "StorageWrite")
private def emit := k (ascii "EmitEvent")

private def createStack : List Cell :=
  [a 2 0,g 10000,a 3 0,a 4 0,a 4 3,a 1 0,a 5 0,k 1,
   g 37620,k 3,v .spender,v .high,v .low,v .scaled,v .biased,k 1,
   a 4 1,a 4 3,k 2,v .payer,k 1,a 4 2,a 4 3,k 1,v .grant,k 1,a 4 3,a 4 3,
   k 0,k 0,k layout.spender,put,k 0,g 42620,k 0,k layout.payer,put,k 0,
   g 47620,k 0,k layout.grant,put,k 0,g 52620,a 32 0,
   a 2 6,g 52620,a 3 21,k 0,a 32 0,a 32 0]

private def getterStack : List Cell :=
  [a 2 0,g 10000,a 3 0,a 4 0,a 4 0,a 1 0,a 5 0,k 1,
   g 38920,k 0,a 2 1,g 38920,a 3 0,a 1 7,a 0 148,
   k 0,k layout.payer,get,k 0,v .payer,k 1,g 43920,
   k 0,k layout.recipient,get,k 0,v .recipient,k 1,g 48920,
   k 0,k layout.grant,get,k 0,v .grant,k 1] ++ List.replicate 12 (k 0) ++
  [g 53920,a 2 4,g 52300,a 3 21,k 0,v .payer,v .recipient,v .grant,a 36 0,
   a 2 4,g 52300,a 3 21,k 0,a 36 0,a 36 3]

private def payStack : List Cell :=
  [a 2 0,g 10000,a 3 0,a 4 0,a 4 1,a 1 0,a 5 0,k 1,
   g 108500,k 1,v .amount,k 1,a 4 1,a 4 1,k 0,a 2 2,g 108500,a 3 0,v .amount,
   a 1 7,a 0 65,info,k 0,g 109500,k 0,k layout.spender,get,k 0,
   v .spender,v .high,v .low,v .scaled,v .biased,k 1,a 32 0,v .caller,v .gap,
   g 114500,k 0,k layout.grant,get,k 0,v .grant,k 1,
   g 119500,k 0,k layout.payer,get,k 0,v .payer,k 1,k 1,v .debit,
   g 124500,k 0,k layout.payer,put,k 0,g 129500,k 0,k layout.recipient,get,k 0,
   v .recipient,k 1,k 1,v .credit,g 134500,k 0,k layout.recipient,put,k 0,
   k 0,v .amount,a 33 0,a 34 0,k layout.topic,g 139500,a 33 0,a 33 1,a 34 0,a 34 1,
   emit,k 0,k 1,v .remainder,k 1,v .remainder,k 0,g 140500,
   a 2 12,g 140500,v .amount,k 1,v .remainder] ++ List.replicate 7 (k 0) ++
  [k 0,k layout.grant,put,k 0,g 145500,a 2 13,g 145490,a 3 62,k 0,k 0,k 0,
   a 35 0,a 2 13,g 145490,a 3 62,k 0,a 35 0,a 35 0]

private def panicStack (p : Path) (inner outer : Nat) : List Cell :=
  let out := [a 2 p.used,g p.cost,a 3 p.stop,k 1,a p.start 0,a p.start 1]
  [a 1 21,a 0 inner,k (p.error.headD 0),a 1 101,a 0 outer,a p.start 0,a p.start 0,a p.start 1]
    ++ out ++ out

def Path.stack : Path → List Cell
  | .init => createStack
  | .balances => getterStack
  | .success => payStack
  | .wrong => payStack.take 37 ++ List.replicate 62 (k 0) ++ panicStack .wrong 964 1276
  | .funds => payStack.take 51 ++ [k 0,v .debit,v .lowDebit] ++ List.replicate 41 (k 0) ++
    [g 124500,a 2 8,g 67470,a 3 26] ++ panicStack .funds 900 1271
  | .overflow => payStack.take 65 ++ [k 0,v .credit,v .lowCredit] ++ List.replicate 31 (k 0) ++
    panicStack .overflow 841 1261
  | .allowance => payStack.take 84 ++ [k 0,v .remainder,v .lowGrant] ++ List.replicate 12 (k 0) ++
    panicStack .allowance 803 1256

def Path.rangeTerms : Path → List Term
  | .balances => [.spent 38920,.payer,.recipient,.grant]
  | .init => [.spent 37620,.high,.low,.biased,.payer,.grant]
  | .wrong => [.spent 108500,.amount,.high,.low,.biased]
  | .funds => [.spent 108500,.amount,.high,.low,.biased,.grant,.payer,.lowDebit]
  | .overflow => [.spent 108500,.amount,.high,.low,.biased,.grant,.payer,.debit,.recipient,.lowCredit]
  | .allowance => [.spent 108500,.amount,.high,.low,.biased,.grant,.payer,.debit,.recipient,
    .credit,.lowGrant]
  | .success => [.spent 108500,.amount,.high,.low,.biased,.grant,.payer,.debit,.recipient,
    .credit,.remainder,.remainder,.remainder]

def Path.range (p : Path) : List Cell := p.rangeTerms.map Cell.sym

private def write (key : Nat) (n : Nat) (t : Term) :=
  [put,g n,k 0,k key,v t,g (n+5000),k 0]

private def load (key : Nat) (n : Nat) (t : Term) :=
  [get,g n,k 0,k key,g (n+5000),k 0,v t]

def Path.system : Path → List Cell
  | .balances => load layout.payer 38920 .payer ++ load layout.recipient 43920 .recipient ++
    load layout.grant 48920 .grant
  | .init => write layout.spender 37620 .spender ++ write layout.payer 42620 .payer ++
    write layout.grant 47620 .grant
  | p => ([info,g 108500,g 109500,k 0,a 32 0] ++
    load layout.spender 109500 .spender ++ load layout.grant 114500 .grant ++
    load layout.payer 119500 .payer ++ write layout.payer 124500 .debit ++
    load layout.recipient 129500 .recipient ++ write layout.recipient 134500 .credit ++
    [emit,g 139500,a 33 0,a 33 1,a 34 0,a 34 1,g 140500,k 0] ++
    write layout.grant 140500 .remainder).take p.stop

def Path.payload (p : Path) (s : Int) : List Cell :=
  if s = 1 then p.stack
  else if s = 2 then p.range
  else if s = 3 then p.system
  else if s = 4 ∧ p = .balances then []
  else if s = 4 then if p = .init then [v .spender,v .payer,v .grant] else [v .amount]
  else if s = 6 then Profile.cairoTesting222.costs.toList.map k
  else if s = 36 ∧ p = .balances then [v .payer,v .recipient,v .grant]
  else if s = 32 ∧ p ≠ .init ∧ p ≠ .balances then [v .caller,v .owner,k transfer.selector]
  else if s = 33 ∧ (p = .success ∨ p = .allowance) then [k layout.topic]
  else if s = 34 ∧ (p = .success ∨ p = .allowance) then [v .amount]
  else if s = p.start then p.error.map k
  else []

def Path.segment (p : Path) (cls : Class) (s : Int) : Array Cell :=
  if s = 0 then ((image cls).map (fun u => Cell.fixed (.felt u))).push (a 6 0)
  else (p.payload s).toArray

def base (s : Int) : Nat := if s = 32 then 2 else 0

def tape (p : Path) (cls : Class) : Tape := fun addr =>
  if base addr.segment ≤ addr.offset then
    (p.segment cls addr.segment)[addr.offset - base addr.segment]?
  else none

def cpu (p : Path) (cls : Class) :=
  (validate p (tape p cls) (image cls).size (exitReg p.height) (initial p.entry) p.rows).isSome

theorem cpu_sound {p : Path} {cls : Class} (h : cpu p cls) :
    Chain p (tape p cls) (image cls).size (exitReg p.height) (initial p.entry) p.rows :=
  sound h

#print axioms cpu_sound
end MeteredPayment.Progress
