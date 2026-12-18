import HairyCairoChecker.Opt.Fold.Merge
import HairyCairoChecker.Opt.Fold.Plan
import HairyCairoChecker.Opt.Rewrite

/-! # Guarded CASM entry templates

All straight-line temporaries are relative to the fresh frame pointer.
A failed check consumes a range check cell too, then enters the old main,
including its original overflow and panic paths. Old code is copied as a
single unit, so every relative displacement in it stays unchanged. -/

namespace HairyCairoChecker.Opt.Fold.Code

open Lean (Json toJson)
open Rewrite (words)

private def ap (d : Int) : CellR := ⟨.ap,d⟩
private def fp (d : Int) : CellR := ⟨.fp,d⟩
private def arg (p : Plan) (i : Nat) : CellR := fp ((i : Int) - p.params - 2)
private def eq (a : CellR) (v : ResO) : Ins := ⟨.assert a v,false,[]⟩
private def push (v : ResO) : Ins := ⟨.assert (ap 0) v,true,[]⟩
private def ret : Ins := ⟨.ret,false,[]⟩
private def skip (x : CellR) (block : List Ins) : List Ins :=
  ⟨.jnz (.imm (2 + Int.ofNat (words block))) x,false,[]⟩ :: block

private def cell (x : CellR) : Json :=
  Json.mkObj [("register", if x.reg == .fp then "FP" else "AP"), ("offset", toJson x.off)]

private def rhs (n : Nat) : Json :=
  Json.mkObj [("Immediate", Json.str ("0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower))]

private def readCell (x : CellR) : Json := Json.mkObj [("Deref",cell x)]

private def lessHint (x : CellR) (k : Nat) : Json :=
  Json.mkObj [("TestLessThan",Json.mkObj [("lhs",readCell x), ("rhs",rhs k), ("dst",cell (ap 0))])]

private structure Build where
  code : Array Ins := #[]
  used : Nat := 0
  rc : Int := 0

private abbrev Gen := StateM Build

private def emit (is : List Ins) : Gen Unit := modify fun s => {s with code := s.code ++ is.toArray}

private def fresh (i : Ins) : Gen CellR := do
  let s ← get
  set {s with code := s.code.push i, used := s.used+1}
  return fp s.used

private def put (x : ResO) : Gen CellR := fresh (push x)
private def times (x : CellR) (k : Int) : Gen CellR := put (.bin true x (.imm k))
private def plus (x y : CellR) : Gen CellR := put (.bin false x (.cell y))
private def mul (x y : CellR) : Gen CellR := put (.bin true x (.cell y))
private def add (x : CellR) (k : Int) : Gen CellR := put (.bin false x (.imm k))

private def operand (p : Plan) : Input → ResO
  | .constant k => .imm k
  | .param i => .cell (arg p i)

private def advance (p : Plan) (k : Int) : Ins :=
  push (if k == 0 then .cell (arg p 0) else .bin false (arg p 0) (.imm k))

private def result (ptr : Ins) (hi lo : ResO) : List Ins :=
  [ptr, push (.imm 0), push hi, push lo, ret]

-- Calls with a zero operand are patched to the original entry once the
-- exact size of the entire prefix is known.
private def fallback (p : Plan) (rc : Int) : List Ins :=
  [advance p rc] ++ ((List.range (p.params-1)).map fun i => push (.cell (arg p (i+1)))) ++
    [⟨.call (.imm 0) true,false,[]⟩, ret]

private def rangeCell (p : Plan) (x : CellR) : Gen Unit := do
  let s ← get
  emit [eq x (.dd (arg p 0) s.rc)]
  modify fun st => {st with rc := st.rc + 1}

-- The bit is constrained. The two arms write respectively v-k and
-- v+2^128-k into the range check segment, proving the branch taken.
private def guardLt (p : Plan) (x : CellR) (k : Nat) : Gen Unit := do
  let bit ← fresh ⟨.assert (ap 0) (.bin true (ap 0) (.cell (ap 0))),true,[lessHint x k]⟩
  let rc := (← get).rc
  emit (skip bit ([push (.bin false x (.imm (-(k : Int)))), eq (ap (-1)) (.dd (arg p 0) rc)]
    ++ fallback p (rc+1)))
  rangeCell p (← add x (2^128 - (k : Int)))

private def linear (p : Plan) (n : CellR) (step base : Input) (limit : Nat) :
    Gen (CellR × CellR × CellR) := do
  let a ← put (operand p step)
  let b ← put (operand p base)
  guardLt p n limit
  let top ← plus (← mul a (← add n (-1))) b
  guardLt p top (2^32)
  return (a,b,top)

-- This mirrors HairyCairoSpec.Opt.Fold.numerator, using division by a
-- nonzero constant via a solved multiplication assertion.
private def square (p : Plan) (n : CellR) (step base : Input) (bias scale : Nat) : Gen Unit := do
  let (s,t,_) ← linear p n step base ((2^64-1)/scale + 1)
  let a6 ← times (← add (← mul t t) bias) (6 * Int.ofNat scale)
  let b3 ← times (← mul s t) (6 * Int.ofNat scale)
  let c ← times (← mul s s) scale
  let h ← plus (← times (← mul c n) 2) b3
  let k ← plus h (← times c (-3))
  let z ← plus (← plus (← mul k n) a6) (← times b3 (-1))
  let num ← mul (← plus z c) n
  let answer ← fresh ⟨.assert num (.bin true (ap 0) (.imm 6)),true,[]⟩
  emit (result (advance p (← get).rc) (.imm 0) (.cell answer))

-- Sum each column separately. The last shifted range check bounds
-- the quotient, so q*2^128 + r has a unique representative in the field.
private def wide (p : Plan) (n : CellR) (low high factor : Nat) : Gen Unit := do
  let lo := arg p low
  let hi := arg p high
  let b := arg p factor
  guardLt p n (2^16)
  guardLt p lo (2^128-2^16+1)
  guardLt p hi (2^7)
  guardLt p b (2^104)
  let line ← plus (← times lo 2) (← add n (-1))
  let twice ← mul (← mul n line) b
  let x ← fresh ⟨.assert twice (.bin true (ap 0) (.imm 2)),true,[]⟩
  let hint := Json.mkObj [("DivMod",Json.mkObj [
    ("lhs",readCell x), ("rhs",rhs (2^128)),
    ("quotient",cell (ap 0)), ("remainder",cell (ap 1))])]
  let q ← fresh ⟨.assert (ap 2) (.bin true (ap 0) (.imm (2^128))),true,[hint]⟩
  let r ← fresh ⟨.assert x (.bin false (ap 1) (.cell (ap 0))),true,[]⟩
  let rc := (← get).rc
  let _ ← fresh ⟨.assert q (.dd (arg p 0) rc),true,[]⟩
  modify fun s => {s with rc := rc+1}
  rangeCell p r
  rangeCell p (← add q (2^128-2^120))
  let upper ← plus q (← mul n (← mul hi b))
  emit (result (advance p (← get).rc) (.cell r) (.cell upper))

-- Immediate-divisor specialization. The extra comparison cell uses
-- the constant gap from the divisor to 2^128.
private def fixedDiv (p : Plan) (x : Int) (m : Nat) (k : Int) : List Ins :=
  let ptr := arg p 0
  let hint := Json.mkObj [("DivMod", Json.mkObj [
    ("lhs",readCell (ap x)), ("rhs",rhs m),
    ("quotient",cell (ap 0)), ("remainder",cell (ap 1))])]
  [⟨.assert (ap 2) (.bin true (ap 0) (.imm m)),true,[hint]⟩,
   ⟨.assert (ap (x-1)) (.bin false (ap 1) (.cell (ap 0))),true,[]⟩,
   ⟨.assert (ap (-2)) (.dd ptr k),true,[]⟩,
   eq (ap (-2)) (.dd ptr (k+1)),
   push (.bin false (ap (-2)) (.imm (2^128 - (m : Int)))),
   eq (ap (-1)) (.dd ptr (k+2))]

-- There are four new cells per constrained division. The quotient q and
-- remainder r are allocated by the hint. The product and shifted remainder
-- then occupy the next two cells. All inputs below are AP-relative offsets.
private def divide (x m gap rc k : Int) : List Ins :=
  let hint := Json.mkObj [("DivMod", Json.mkObj [
    ("lhs", readCell (ap x)), ("rhs",readCell (ap m)),
    ("quotient", cell (ap 0)), ("remainder", cell (ap 1))])]
  [⟨.assert (ap 2) (.bin true (ap 0) (.cell (ap m))),true,[hint]⟩,
   ⟨.assert (ap (x-1)) (.bin false (ap 1) (.cell (ap 0))),true,[]⟩,
   ⟨.assert (ap (-2)) (.dd (ap (rc-2)) k),true,[]⟩,
   eq (ap (-2)) (.dd (ap (rc-3)) (k+1)),
   push (.bin false (ap (-2)) (.cell (ap (gap-3)))),
   eq (ap (-1)) (.dd (ap (rc-4)) (k+2))]

-- At the head, slots 0..5 hold (m,a,b,n,acc,rc). At the back edge
-- slots 29..34 hold (a%m,m,y%m,y/m,acc+tri(n)*(a/m)+n*(b/m),rc+9).
private def euclid : List Ins :=
  let rel := fun (next slot : Int) => ap (slot-next)
  let bin := fun (atPC x y : Int) (op : Bool) =>
    push (.bin op (rel atPC x) (.cell (rel atPC y)))
  let copy := fun (atPC x : Int) => push (.cell (rel atPC x))
  let body :=
    [push (.bin true (rel 6 0) (.imm (-1))), push (.bin false (rel 7 6) (.imm (2^128)))] ++
    divide (1-8) (0-8) (7-8) (5-8) 0 ++
    divide (2-12) (0-12) (7-12) (5-12) 3 ++
    [push (.bin false (rel 16 3) (.imm (-1))),
     bin 17 16 3 true, ⟨.assert (rel 18 17) (.bin true (ap 0) (.imm 2)),true,[]⟩,
     bin 19 18 8 true, bin 20 3 12 true, bin 21 4 19 false, bin 22 21 20 false,
     bin 23 9 3 true, bin 24 23 13 false] ++
    divide (24-25) (0-25) (7-25) (5-25) 6 ++
    [copy 29 9,copy 30 0,copy 31 26,copy 32 25,copy 33 22,
     push (.bin false (rel 34 5) (.imm 9))]
  body ++ [⟨.jnz (.imm (-(words body : Int))) (rel 35 32),false,[]⟩]

private def division (p : Plan) (n : CellR) (step base : Input) (m : Nat) : Gen Unit := do
  -- A singleton needs no sum or multiply guard. Its only argument is b.
  let prior ← add n (-1)
  emit (skip prior ([push (operand p base)] ++ fixedDiv p (-1) m 0 ++
    result (advance p 3) (.cell (ap (-6))) (.cell (ap (-6)))))
  let (a,b,top) ← linear p n step base (min m ((2^32-1)/m) + 1)
  let twice ← mul (← plus top b) n
  let total ← fresh ⟨.assert twice (.bin true (ap 0) (.imm 2)),true,[]⟩
  emit [push (.imm m), push (.cell a), push (.cell b), push (.cell n),
        push (.imm 0), advance p (← get).rc]
  emit euclid
  -- On exit, q is at AP-2. Deduce sum r = total - q*m.
  emit [push (.bin true (ap (-2)) (.imm m)),
        ⟨.assert total (.bin false (ap 0) (.cell (ap (-1)))),true,[]⟩]
  emit (result (push (.cell (ap (-3)))) (.cell (ap (-6))) (.cell (ap (-4))))

-- A bit consumes the stack pair (x,n), leaving (x',q) on both exits.
-- A nonzero hinted remainder must equal one. The quotient is determined
-- retrospectively by the terminal zero and the chain of at most 32 bits.
private def bitCode (a b : Nat) : List Ins :=
  let hint := Json.mkObj [("DivMod",Json.mkObj [
    ("lhs",readCell (ap (-1))), ("rhs",rhs 2),
    ("quotient",cell (ap 0)), ("remainder",cell (ap 1))])]
  [⟨.assert (ap 2) (.bin true (ap 0) (.imm 2)),true,[hint]⟩,
   ⟨.assert (ap (-2)) (.bin false (ap 1) (.cell (ap 0))),true,[]⟩,
   ⟨.jnz (.imm 6) (ap (-1)),true,[]⟩,
   push (.cell (ap (-5))), push (.cell (ap (-4))),
   ⟨.jump (.imm 9) true,false,[]⟩,
   eq (ap (-2)) (.imm 1),
   push (.bin true (ap (-5)) (.imm a)), push (.bin false (ap (-1)) (.imm b)),
   push (.cell (ap (-5)))]

private def recurrence (p : Plan) (n : CellR) (seed : Input) (a b m : Nat) : Gen Unit := do
  let x ← put (operand p seed)
  guardLt p x m
  emit [push (.cell x),push (.cell n)]
  let mut u := a%m
  let mut v := b%m
  let mut rc := (← get).rc
  for j in [:32] do
    emit (bitCode u v)
    v := (u*v+v)%m
    u := (u*u)%m
    if j%3 == 2 || j == 31 then
      emit (fixedDiv p (-2) m rc)
      rc := rc + 3
      let done := result (advance p rc) (.imm 0) (.cell (ap (-6)))
      if j == 31 then
        emit (eq (ap (-5)) (.imm 0) :: done)
      else
        emit (skip (ap (-5)) done)
        emit [push (.cell (ap (-3))),push (.cell (ap (-6)))]

-- A failing comparison still needs a range checked witness. In that
-- arm the difference is negative and adding the radix brings it in range.
private def funded (p : Plan) (available need : CellR) : Gen Unit := do
  let gap ← fresh ⟨.assert available (.bin false (ap 0) (.cell need)),true,[]⟩
  let hint := Json.mkObj [("TestLessThanOrEqual",Json.mkObj [
    ("lhs",readCell need), ("rhs",readCell available), ("dst",cell (ap 0))])]
  let bit ← fresh ⟨.assert (ap 0) (.bin true (ap 0) (.cell (ap 0))),true,[hint]⟩
  let rc := (← get).rc
  emit (skip bit ([push (.bin false gap (.imm (2^128))),eq (ap (-1)) (.dd (arg p 0) rc)] ++
    fallback p (rc+1)))
  rangeCell p gap

private def ledger (p : Plan) (n t s : CellR) (rate fee : Nat) : Gen Unit := do
  guardLt p n (2^16)
  guardLt p t (2^16)
  guardLt p s (2^96)
  let paid ← mul n t
  funded p s paid
  let cost ← plus n (← times t rate)
  funded p s (← add cost fee)
  let total ← mul n s
  let base ← plus t (← times s 3)
  let diff ← fresh ⟨.assert base (.bin false (ap 0) (.cell paid)),true,[]⟩
  let six ← mul diff (← mul n (← add n 1))
  let checksum ← fresh ⟨.assert six (.bin true (ap 0) (.imm 6)),true,[]⟩
  let repeats ← plus n (← times paid 4)
  let gas ← plus (arg p 2) (← times repeats 4050)
  emit [advance p (← get).rc, push (.cell (arg p 1)), push (.cell gas), push (.imm 0),
    push (.cell total), push (.cell checksum), push (.cell paid), ret]

private def program (p : Plan) : Gen Unit := do
  let n := arg p p.count
  let zero := match p.rule with | .recurrence seed .. => operand p seed | _ => ResO.imm 0
  match p.rule with
  | .ledger .. => pure ()
  | _ => emit (skip n (result (advance p 0) (.imm 0) zero))
  match p.rule with
  | .ledger t s a b => ledger p n (arg p t) (arg p s) a b
  | .merge .. | .secondOrder .. => pure ()  -- recursive entry is built separately
  | .wide lo hi b => wide p n lo hi b
  | .square s t bias scale => square p n s t bias scale
  | .division s t m => division p n s t m
  | .recurrence x a b m => recurrence p n x a b m

-- The two most recent results are at AP-1 and AP-1-stride.
-- The counter is always at AP-2. Each iteration appends exactly
-- stride cells, so advancing the window takes no copy. Initialization
-- fills the earlier intermediate cells with the input to avoid holes.
private def rolling (p : Plan) (d : SecondOrder.Coefficients) : List Ins :=
  let n := arg p 0
  let scaleA := d.a.val != 1
  let scaleB := d.b.val != 1
  let bias := d.c.val != 0
  let extra := [scaleA,scaleB,bias].count true
  let prior : Int := -3 - (extra : Int)
  let a := if scaleA then [push (.bin true (ap (-1)) (.imm d.a.val))] else []
  let b := if scaleB then [push (.bin true (ap (prior - a.length)) (.imm d.b.val))] else []
  let x : Int := if scaleA then 0 else -1
  let y : Int := if scaleB then a.length else prior
  let plus := fun (offset : Int) =>
    push (.bin false (ap (x-offset)) (.cell (ap (y-offset))))
  let dec := push (.bin false (ap (-2 - (extra : Int))) (.imm (-1)))
  let body := a ++ b ++ if bias then
    [plus ((extra : Int)-1), dec, push (.bin false (ap (-2)) (.imm d.c.val))]
    else [dec, plus ((extra : Int)+1)]
  skip n [push (.imm d.first.val),ret] ++ [push (.imm d.first.val)] ++
    List.replicate extra (push (.cell n)) ++
    [push (.bin false n (.imm (-1))),push (.imm d.second.val)] ++ skip (ap (-2)) [ret] ++
    body ++ [⟨.jnz (.imm (-(words body : Int))) (ap (-2)),false,[]⟩,ret]

/-- Expected prefix, including all branch destinations and fallback calls. -/
def entryCode (p : Plan) (oldEntry : Nat) : Except String (List Ins) := do
  if let .merge .. := p.rule then return ← Merge.entryCode oldEntry
  if let .secondOrder d := p.rule then return rolling p d
  let body := ((program p).run {}).2.code.toList
  let target := words body + oldEntry
  let mut pc := 0
  let mut out := #[]
  for i in body do
    if let .call (.imm 0) true := i.body then
      out := out.push {i with body := .call (.imm (Int.ofNat (target-pc))) true}
    else out := out.push i
    pc := pc + i.size
  return out.toList

end HairyCairoChecker.Opt.Fold.Code
