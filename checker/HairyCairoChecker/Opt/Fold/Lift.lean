import HairyCairoChecker.Opt.Fold.Eval

/-! # Extract a recursive transition and check its control flow

The loop must start at zero, advance by one on every successful pop, and
return its accumulator(s) unchanged on the empty arm. We accept one peeled
iteration if both the empty and nonempty paths agree with the same fold.
The order of the returned fields, not the argument names, identifies the
accumulator slots. All other scalar parameters must be invariant. -/

namespace HairyCairoChecker.Opt.Fold

open Lean (Json)
open V1

/-- Values of a loop at its entry, back edge and exits. -/
structure Loop where
  /-- Entry name in Sierra. -/
  name : String
  /-- Entry statement of main. -/
  entry : Nat
  /-- Widths of user inputs, in order. -/
  inputs : List Nat
  /-- ABI slot holding the number of iterations. -/
  count : Nat
  /-- Initial values seen at the recursive call. -/
  initial : List E
  /-- Index of each state variable, in result order. -/
  slots : List Nat
  /-- State update in terms of state and main arguments. -/
  next : List E
  /-- Additional checks before the call. -/
  pre : List Bound
  /-- Checks inside one iteration. -/
  checks : List Bound
  /-- If the first iteration was peeled, the zero-iteration result. -/
  empty : Option (List E)
  deriving Repr

private def scalar : Val → Except String E
  | .num a => pure a
  | _ => throw "expected a scalar"

private def result (vs : List Val) : Except String (List E) := do
  match vs with
  | [.rc,.tag 0 (.tuple [.num a])] => return [a]
  | [.rc,.tag 0 (.tuple [.tuple [.num a,.num b]])] => return [a,b]
  | _ => throw "expected successful panic result with one or two fields"

private def mainFn (p : Sierra) (s : Json) (maxBits : Nat := 64) : Except String (String × SFunc × List Nat × Nat) := do
  let mut entries := []
  for j in ← s.getObjValAs? (Array Json) "funcs" do
    let id ← j.getObjVal? "id"
    let name ← id.getObjValAs? String "debug_name"
    if name == "main" || name.endsWith "::main" then entries := (name, ← idOf id) :: entries
  let [(name,id)] := entries | throw "expected one main"
  let some f := p.funcs.find? (·.id == id) | throw "unknown function"
  let (_,rc) :: ps := f.params | throw "missing builtin"
  let some r := p.types.lookup rc | throw "missing builtin type"
  unless r.generic == "RangeCheck" && r.args.isEmpty && p.typeSize rc == some 1 do
    throw "missing range check pointer"
  let [out,ty] := f.rets | throw "return types"
  let some [k,2] := p.enumVariants ty | throw "expected two result variants"
  unless out == rc && (k == 1 || k == 2) && p.typeSize ty == some 3 do
    throw "unexpected result layout"
  let some ws := ps.mapM (fun a => width p a.2) | throw "non-integer parameters"
  unless 0 < ws.length && ws.length ≤ 12 && ws.all (· ≤ maxBits) do throw "unsupported input widths"
  return (name,f,ws,k)

private def rangeParam (p : Sierra) (f : SFunc) : Option Nat := do
  let _ :: (_,t) :: _ := f.params | none
  let some d := p.types.lookup t | none
  guard (d.generic == "IntRange")
  let [v] := d.args | none
  typeArg v >>= width p

private def bindSlots (slots : List E) : Nat → E → Except String E
  | 0, _ => throw "deep arithmetic term"
  | h+1, e => do
    let go := bindSlots slots h
    match e with
    | .slot k =>
      let some x := slots[k]? | throw "invalid slot"
      pure x
    | .mul a b => return .mul (← go a) (← go b)
    | .add a b => return .add (← go a) (← go b)
    | .quo a d => return .quo (← go a) d
    | .rem a d => return .rem (← go a) d
    | _ => return e

private def select (es : List E) (slots : List Nat) : Except String (List E) :=
  slots.mapM fun k => do
    let some v := es[k]? | throw "unknown state variable"
    pure v

private def liftAt (p : Sierra) (name : String) (f : SFunc) (ws : List Nat) (arity : Nat)
    (loop : SFunc) (w : Nat) : Except String Loop := do
  let args := Val.rc :: (List.range ws.length).map fun i => Val.num (.arg (i+1))
  let first ← run p loop.id true f args
  let .rc :: .range start n :: xs := first.values | throw "no initial loop call"
  unless xs.length + 2 == loop.params.length && !first.stack.isEmpty && 0 < n &&
      ws[n-1]? == some w do throw "initial range or signature differs"
  let initial ← xs.mapM scalar
  let empty ← match first.pop with
    | none => do
      unless start == .lit 0 do throw "nonzero initial index"
      pure none
    | some pop => do
      unless pop == (.lit 0,n) && start == .add (.lit 0) (.lit 1) do
        throw "unsupported peeled range"
      let zero ← run p loop.id false f args
      unless zero.pop == first.pop && zero.bounds.isEmpty && zero.stack.isEmpty do
        throw "invalid peeled base case"
      pure (some (← result zero.values))
  let indices := List.range xs.length
  let formal := Val.rc :: .range .idx n :: indices.map (fun i => Val.num (.slot i))
  let body ← run p loop.id true loop formal
  let [c] := body.stack | throw "missing direct recursion"
  let some (.ret ys) := p.stmts[c.pc]? | throw "not a tail call"
  unless c.bind == ys && body.pop == some (.idx,n) do throw "back edge differs"
  let .rc :: .range next j :: vs := body.values | throw "recursive arguments"
  unless next == .add .idx (.lit 1) && j == n && vs.length == xs.length do throw "range update differs"
  let update ← vs.mapM scalar
  let last ← run p loop.id false loop formal first.stack
  unless last.stack.isEmpty && last.pop == body.pop && last.bounds.isEmpty do throw "invalid loop exit"
  let slots ← (← result last.values).mapM fun e => do
    let .slot i := e | throw "exit is not a state projection"
    pure i
  unless slots.eraseDups == slots && slots.length == arity do throw "output layout differs"
  let subst ← indices.mapM fun i => do
    if slots.contains i then return E.slot i
    unless update[i]? == some (.slot i) do throw "modified parameter outside result"
    let some v := initial[i]? | throw "missing invariant"
    return v
  let resolve := bindSlots subst 12
  let checks ← body.bounds.mapM fun (k,e) => do pure (k, ← resolve e)
  return { name, entry := f.entry, inputs := ws, count := n, initial := ← select initial slots,
           slots, next := ← (← select update slots).mapM resolve, pre := first.bounds, checks, empty }

/-- Find the tail-recursive function without assuming a particular source
name, function id, helper layout or statement count. -/
def lift (s : Json) : Except String Loop := do
  unless (← s.getObjValAs? Nat "version") == 1 && !(s.getObjVal? "sierra_program").isOk do
    throw "expected Sierra v1"
  let p ← Sierra.parse s
  if p.types.any (fun (_,d) => d.generic == "GasBuiltin") then throw "metered Sierra"
  let (name,f,ws,k) ← mainFn p s
  let mut why := "no range loop"
  for fn in p.funcs do
    if let some w := rangeParam p fn then
      match liftAt p name f ws k fn w with
      | .ok a => return a
      | .error e => why := e
  throw why

/-- Two-limb sums have one varying pair in the recursive state. The
other pair is a multiplier whose high limb is zero. -/
structure WideInputs where
  /-- Main name. -/
  name : String
  /-- Entry statement of main. -/
  entry : Nat
  /-- Number of ABI cells including the range check pointer. -/
  params : Nat
  /-- Iteration limit. -/
  count : Nat
  /-- First low limb. -/
  low : Nat
  /-- Invariant high limb. -/
  high : Nat
  /-- Invariant multiplier. -/
  factor : Nat

private def wideAt (p : Sierra) (name : String) (f : SFunc) (ws : List Nat) (loop : SFunc) :
    Except String WideInputs := do
  let args := Val.rc :: (List.range ws.length).map fun i => Val.num (.arg (i+1))
  let first ← run p loop.id true f args
  let [.rc, .range (.lit 0) n, .num (.arg lo), .num (.arg hi),
       .tuple [.num (.lit 0), .num (.lit 0)], .tuple [.num (.arg b), .num (.lit 0)]] :=
    first.values | throw "expected invariant limbs and a zero accumulator"
  unless !first.stack.isEmpty && first.pop.isNone && first.bounds.isEmpty &&
      [n,lo,hi,b].all (fun i => i > 0 && ws[i-1]? == some 128) do
    throw "invalid initial state for wide products"
  let formal : List Val :=
    [.rc, .range .idx n, .num (.arg lo), .num (.arg hi),
     .tuple [.num (.slot 0), .num (.slot 1)], .tuple [.num (.arg b), .num (.lit 0)]]
  let last ← run p loop.id false loop formal first.stack
  unless last.stack.isEmpty && last.pop == some (.idx,n) && last.bounds.isEmpty &&
      (← result last.values) == [.slot 0, .slot 1] do throw "wide exit is not the accumulator"
  let x := E.add (.arg lo) .idx
  let a := E.mul x (.arg b)
  let h := E.mul (.arg hi) (.arg b)
  let cross := E.add (.quo a (2^128)) (.lit 0)
  let prod := E.add cross h
  let top := E.add (.slot 1) prod
  let bottom := E.rem (.add (.slot 0) (.rem a (2^128))) (2^128)
  -- The high-limb test in the multiplication and the carry in the
  -- addition are independent. Check the full transition for all four.
  for nonzero in [false,true] do
    for carry in [false,true] do
      let mode : Split := ⟨.arg hi, a, nonzero, carry⟩
      let body ← run p loop.id true loop formal [] (some mode)
      let [c] := body.stack | throw "wide update is not direct recursion"
      let some (.ret ys) := p.stmts[c.pc]? | throw "wide call not in tail position"
      unless c.bind == ys && body.pop == some (.idx,n) do throw "wide back edge differs"
      let [.rc, .range next j, .num u, .num v, .tuple [.num r,.num q],
           .tuple [.num factor,.num (.lit 0)]] := body.values | throw "wide state layout differs"
      unless next == .add .idx (.lit 1) && j == n && u == .arg lo && v == .arg hi &&
          factor == .arg b do throw "modified invariant or index"
      let high := if carry then E.add top (.lit 1) else top
      unless r == bottom && q == high do throw "different wide accumulator update"
      let checks : List Bound := [(128,top), (128,prod), (128,cross), (128,h), (128,x)]
      unless body.bounds == (if carry then (128,high) :: checks else checks) do
        throw "unmatched wide arithmetic obligation"
  return ⟨name, f.entry, ws.length+1, n, lo, hi, b⟩

/-- Recover the two-limb sum independently of callee names and PCs. -/
def liftWide (s : Json) : Except String WideInputs := do
  unless (← s.getObjValAs? Nat "version") == 1 && !(s.getObjVal? "sierra_program").isOk do
    throw "expected Sierra v1"
  let p ← Sierra.parse s
  if p.types.any (fun (_,d) => d.generic == "GasBuiltin") then throw "metered Sierra"
  let (name,f,ws,k) ← mainFn p s 128
  unless k == 2 do throw "expected two result limbs"
  let mut why := "no wide range"
  for fn in p.funcs do
    if rangeParam p fn == some 128 then
      match wideAt p name f ws fn with
      | .ok a => return a
      | .error e => why := e
  throw why

end HairyCairoChecker.Opt.Fold
