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

private def mainFn (p : Sierra) (s : Json) : Except String (String × SFunc × List Nat × Nat) := do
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
  unless 0 < ws.length && ws.length ≤ 12 && ws.all (· ≤ 64) do throw "unsupported input widths"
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

end HairyCairoChecker.Opt.Fold
