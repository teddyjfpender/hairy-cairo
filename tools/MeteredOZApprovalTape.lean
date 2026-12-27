import MeteredOZSpend
import MeteredPaymentCPU
import MeteredPaymentMemory

/-! Construct the approval trajectory for fixed actors. The template
carries two independent symbolic u128 limbs, the contract address and
the public budget. Even a panic retains both provisional writes and
the full attempted event. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Trace
open MeteredPayment.Progress MeteredTrace MeteredOZ.Spend

namespace MeteredOZ.Approval

structure Actors where
  payer : Account
  spender : Account
  lowHash : Felt
  raw : Felt
  first : lowHash = Builtin.Pedersen.hash (Felt.ofNat grantBase) (Felt.ofNat payer.val)
  second : raw = Builtin.Pedersen.hash lowHash (Felt.ofNat spender.val)

/-- Share the two computed words across all row and segment checks.
The equalities enforce both builtin relations even for custom callers. -/
def Actors.make (payer spender : Account) : Actors :=
  let low := Builtin.Pedersen.hash (Felt.ofNat grantBase) (Felt.ofNat payer.val)
  ⟨payer,spender,low,Builtin.Pedersen.hash low (Felt.ofNat spender.val),rfl,rfl⟩

structure Plan extends Actors where
  late : Bool

namespace Plan

def key (p : Plan) := p.raw.val % MeteredOZ.Spend.bound

theorem key_eq (p : Plan) : p.key = grant p.payer.val p.spender.val := by
  rw [key,p.second,p.first]
  rfl
/-- The checked CPU routine chooses one of two key normalizations. Both
templates are proposed. No assumption is made that the hint is correct. -/
def short (p : Plan) := decide (p.raw.val < MeteredOZ.Spend.bound)
def factor (p : Plan) := if p.short then 2^123 else 17*2^64
def high (p : Plan) := min (p.key / p.factor) (2^128 - if p.short then 2 else 1)
def product (p : Plan) := p.high * p.factor
def low (p : Plan) := p.key - p.product
def shifted (p : Plan) := p.low + if p.short then 2^128-2*2^123+256 else 2^128-17*2^64-257

def floor (p : Plan) := if p.late then 75440 else 76440
def cost (p : Plan) := if p.late then 75440 else 76430

/-- The existing symbolic gas checker uses an internal 145500 floor.
Translate every debit, including the entry charge, by the same amount. -/
def shift (p : Plan) := 145500 - p.floor
def top (p : Plan) := if p.late then 110 else 112
def stop (p : Plan) := if p.late then 29 else 27
def answer (p : Plan) := if p.late then ascii "Syscall out of gas" else 1
def steps (p : Plan) := (if p.late then 154 else 157) + p.short.toNat

private def front : List (Nat × Nat × Nat) :=
  [(8604,10,10), (1859,10,8), (1861,11,8), (1862,12,8), (1863,13,8), (1865,14,8),
   (1867,15,8), (1875,16,8), (1876,17,8), (1877,17,8), (1878,18,8), (1882,18,8),
   (1883,19,8), (1897,20,8), (1899,21,8), (1900,22,8), (1901,23,8), (1902,24,8),
   (1904,24,8), (1905,24,8), (1907,25,8), (1908,26,8), (1909,27,8), (1913,27,8),
   (1914,28,8), (1936,29,8), (1937,29,8), (1939,30,8), (1940,31,8), (1941,32,8),
   (1945,32,8), (1946,33,8), (1968,34,8), (1969,34,8), (1971,35,8), (1972,36,8),
   (1973,37,8), (1975,37,8), (1989,37,8), (1991,38,8), (1992,38,8), (1993,38,8),
   (1994,39,8), (1996,39,8), (1997,40,8), (1999,41,8), (2000,42,8), (2001,43,8),
   (2003,44,8), (2004,45,8), (2005,46,8), (2006,47,8), (2007,48,8), (5629,50,50),
   (5644,50,50), (5659,50,50), (5661,51,50), (5662,51,50), (5663,51,50), (5664,52,50),
   (5665,52,50), (5666,52,50), (5667,53,50)]

private def below : List (Nat × Nat × Nat) :=
  [(5681,54,50), (5682,55,50), (5684,56,50), (5685,57,50), (5686,58,50), (5688,59,50),
   (5689,60,50), (5690,60,50), (5692,60,50)]

private def above : List (Nat × Nat × Nat) :=
  [(5669,54,50), (5671,55,50), (5673,56,50), (5674,57,50), (5675,58,50), (5676,59,50),
   (5678,60,50), (5679,60,50)]

private def middle : List (Nat × Nat × Nat) :=
  [(5696,60,50), (5698,61,50), (5700,62,50), (5701,62,50), (5702,62,50), (5703,62,50),
   (5704,62,50), (5705,62,50), (5706,63,50), (5708,63,50), (5709,64,50), (5711,65,50),
   (5713,66,50), (5715,67,50), (5716,67,50), (5717,67,50), (5718,67,50), (5719,67,50),
   (5720,67,50), (5721,68,50), (5723,68,50), (5724,69,50), (5726,70,50), (5728,71,50),
   (5730,72,50), (5731,73,50), (5732,74,50), (5733,75,50), (5734,76,50), (6519,78,78),
   (6521,79,78), (6523,80,78), (6525,81,78), (6531,82,78), (6533,82,78), (6569,82,78),
   (6587,82,78), (6589,83,78), (6590,83,78), (6591,83,78), (6592,83,78), (6593,83,78),
   (6594,83,78), (6595,84,78), (6596,85,78), (6598,86,78), (6599,87,78), (6601,88,78),
   (6615,88,78), (6617,89,78), (6618,89,78), (6619,89,78), (6620,89,78), (6621,89,78),
   (6622,89,78), (6623,89,78), (6624,90,78)]

private def granted : List (Nat × Nat × Nat) :=
  [(6626,90,78), (6627,91,78), (6629,92,78), (6631,93,78), (6633,94,78), (6635,95,78),
   (6637,96,78), (5736,96,50), (5738,96,50), (5740,97,50), (5741,98,50), (5743,99,50),
   (5744,100,50), (5746,101,50), (5748,102,50), (5750,103,50), (2009,103,8), (2011,103,8),
   (2013,104,8), (2015,105,8), (2016,105,8), (2017,106,8), (2018,107,8), (2019,108,8),
   (2020,109,8), (2022,110,8), (2023,111,8), (2025,112,8)]

private def denied : List (Nat × Nat × Nat) :=
  [(6638,90,78), (6640,91,78), (6641,92,78), (6643,93,78), (6645,94,78), (6646,95,78),
   (6647,96,78), (5736,96,50), (5751,96,50), (5753,97,50), (5754,98,50), (5756,99,50),
   (5757,100,50), (5759,101,50), (5760,102,50), (5761,103,50), (2009,103,8), (2026,103,8),
   (2027,104,8), (2028,105,8), (2029,106,8), (2030,107,8), (2032,108,8), (2033,109,8),
   (2034,110,8)]

def rows (p : Plan) : List Registers :=
  let pcs := front ++ (if p.short then below else above) ++ middle ++
    (if p.late then denied else granted)
  pcs.map (fun (pc,ap,fp) => reg pc ap fp) ++ [exitReg p.top]

theorem row_count (p : Plan) : p.rows.length = p.steps := by
  simp only [rows,List.length_append,List.length_map,steps]
  cases p.late <;> cases p.short <;> rfl

private def k (n : Nat) := Cell.fixed (word n)
private def a (s : Int) (i : Nat) := Cell.fixed (ptr s i)
private def g (p : Plan) (n : Nat) := Cell.sym (.spent (p.shift+n))
private def lo := Cell.sym .payer
private def hi := Cell.sym .recipient
private def put := k (ascii "StorageWrite")
private def info := k (ascii "GetExecutionInfo")
private def emit := k (ascii "EmitEvent")

private def response (p : Plan) : List Cell :=
  if p.late then
    [k 1,k 0,g p 75440,a 3 29,k 1,a 35 0,a 35 1,a 2 9,g p 75440,a 8 6,a 3 29,k 1,
     a 35 0,a 35 1,a 8 6,a 2 9,g p 75440,a 3 29,k 1,a 35 0,a 35 1]
  else
    [k 0,g p 76440,g p 76430,a 3 27,k 0,k 0,k 0,a 2 9,g p 76430,a 8 6,a 3 27,k 0,
     k 0,k 0,a 35 0,k 1,a 8 6,a 2 9,g p 76430,a 3 27,k 0,a 35 0,a 35 1]

/-- Cells 57 on the upper normalization route and 90 on the failed
event route are unused stack slots. The candidate assigns them zero. -/
def stack (p : Plan) : List Cell :=
  let b := p.spender.val
  let u := k p.payer.val
  let test := if p.short then Cell.fixed (.felt (Felt.sub (Felt.ofNat p.high)
    (Felt.ofNat (2^128-1)))) else k 0
  [a 8 0,a 2 0,g p 10000,a 3 0,a 4 0,a 4 3,a 1 0,a 5 0,
   a 1 8,a 0 1859,a 0 8605,a 6 0,k 4050,k 8100,k 54440,k 1,g p 64440,k 3,
   k b,k (b / 2^123),k (b % 2^123),k (b / 2^123 * 2^123),k (b % 2^123 + (2^128-2^123)),k 1,
   a 4 1,a 4 3,k 2,lo,k 1,a 4 2,a 4 3,k 1,hi,k 1,a 4 3,a 4 3,k 0,info,k 0,a 32 0,
   a 2 6,g p 65440,a 8 0,a 3 5,u,k b,lo,hi,a 1 8,a 0 2009,
   k grantBase,.fixed (.felt p.lowHash),.fixed (.felt p.raw),k p.high,k p.low,k p.product,
   k p.shifted,test,k p.short.toNat,k p.key,k 0,put,k 0,g p 70440,k 0,k (p.key+1),put,k 0,
   g p 75440,a 3 19,k 3,k 1,u,k b,lo,hi,a 1 50,a 0 5736,a 33 0,a 34 0,k 0,k 1,k approved,
   g p 75440,a 33 0,a 33 3,a 34 0,a 34 2,emit] ++ p.response

def range (p : Plan) : List Cell :=
  let b := p.spender.val
  [g p 64440,k (b / 2^123),k (b % 2^123),k (b % 2^123 + (2^128-2^123)),lo,hi,
   k (if p.short then p.low else p.high),k (if p.short then p.shifted else p.low),
   k (if p.short then p.high else p.shifted)]

def system (p : Plan) : List Cell :=
  [info,g p 64440,g p 65440,k 0,a 32 0,
   put,g p 65440,k 0,k p.key,lo,g p 70440,k 0,
   put,g p 70440,k 0,k (p.key+1),hi,g p 75440,k 0,
   emit,g p 75440,a 33 0,a 33 3,a 34 0,a 34 2] ++
    if p.late then [g p 75440,k 1,a 35 0,a 35 1] else [g p 76440,k 0]

def payload (p : Plan) (s : Int) : List Cell :=
  if s = 1 then p.stack
  else if s = 2 then p.range
  else if s = 3 then p.system
  else if s = 4 then [k p.spender.val,lo,hi]
  else if s = 6 then Profile.cairoTesting222.costs.toList.map k
  else if s = 8 then [k grantBase,k p.payer.val,.fixed (.felt p.lowHash),.fixed (.felt p.lowHash),
    k p.spender.val,.fixed (.felt p.raw)]
  else if s = 32 then [k p.payer.val,.sym .owner,k approveEntry.selector]
  else if s = 33 then [k approved,k p.payer.val,k p.spender.val]
  else if s = 34 then [lo,hi]
  else if s = 35 then [k p.answer]
  else []

def segment (p : Plan) (cls : Class) (s : Int) : Array Cell :=
  if s = 0 then ((image cls).map (fun u => Cell.fixed (.felt u))).push (a 6 0)
  else (p.payload s).toArray

def tape (p : Plan) (cls : Class) : Tape := fun addr =>
  if base addr.segment ≤ addr.offset then
    (p.segment cls addr.segment)[addr.offset - base addr.segment]?
  else none

#print axioms key_eq
#print axioms row_count
end Plan
end MeteredOZ.Approval
