import HairyCairoChecker.Opt.Canon
import HairyCairoChecker.Opt.Fold.Eval
import HairyCairoSpec.Opt.SecondOrder

/-! # Recognize a pure second-order recurrence over felt252

Walk the complete zero, one and remaining paths. On the last path the only
permitted calls are the two preceding indices of the very same function.
Use distinct variables for the two returned values, then validate an affine
transition by polynomial identity. All other effects and observations are
refused. The caller establishes the validity of the Sierra lowering. -/

namespace HairyCairoChecker.Opt.Fold.SecondOrder

open Lean (Json)
open V1 HairyCairoSpec HairyCairoSpec.Opt

/-- All values needed by the canonical rolling program. -/
structure Coefficients where
  /-- First result. -/
  first : Felt
  /-- Second result. -/
  second : Felt
  /-- Weight of the more recent result. -/
  a : Felt
  /-- Weight of the older result. -/
  b : Felt
  /-- Additive constant. -/
  c : Felt
  deriving Repr

private def recent := Poly.atom (.var (-1))
private def older := Poly.atom (.var (-2))
private def index := Poly.atom (.arg (-3))

/-- Expression tested by the recognizer. -/
def formula (a b c : Felt) : Poly :=
  Poly.add (Poly.add (Poly.scale a recent) (Poly.scale b older)) (Poly.const c)

/-- Evaluation mapping the two calls to their respective results. -/
def values (x y : Felt) : HairyCairoSpec.Opt.Val
  | .var (-1) => x
  | .var (-2) => y
  | _ => 0

/-- The checked transition is interchangeable with the original symbolic
expression for every assignment, at every canonical input count. -/
theorem transition_sound (e : Poly) (d : Coefficients)
    (valid : eqP e (formula d.a d.b d.c) = true) (n : Felt) :
    SecondOrder.linear (fun x y => d.a*x + d.b*y + d.c) d.first d.second n =
    SecondOrder.tree (fun x y => Poly.eval (values x y) e) d.first d.second n.val := by
  apply SecondOrder.linear_sound
  intro x y
  rw [eqP_sound (values x y) _ _ valid]
  simp only [formula, recent, older, Poly.eval_add, Poly.eval_scale, Poly.eval_const,
    Poly.eval_atom]
  rfl

private inductive Mode where
  | wrapper | zero | one | later
  deriving BEq

private inductive Value where
  | scalar (e : Poly)
  | nonzero (e : Poly)
  | localSlot
  | forward (callee : Nat)

private def bounded (e : Poly) : Except String Value := do
  unless e.length ≤ 48 && e.all (fun t => t.2.length ≤ 8) do
    throw "polynomial exceeds the recurrence budget"
  return .scalar (canon e)

private def isFelt (p : Sierra) (ty : Nat) : Bool :=
  match p.types.lookup ty with
  | some d => d.generic == "felt252" && d.args.isEmpty && p.typeSize ty == some 1
  | none => false

private def constant (e : Poly) : Except String Felt := do
  let c := Poly.eval (values 0 0) e
  unless eqP e (Poly.const c) do throw "not constant"
  return c

private def pureStep (p : Sierra) (d : Decl) (args : List Value) : Except String (List Value) := do
  match d.generic, args with
  | "disable_ap_tracking", [] | "enable_ap_tracking", [] | "revoke_ap_tracking", []
  | "branch_align", [] | "jump", [] | "finalize_locals", [] | "drop", [_] => return []
  | "alloc_local", [] => return [.localSlot]
  | "store_local", [.localSlot, v] | "store_temp", [v] | "rename", [v] => return [v]
  | "dup", [v] => return [v, v]
  | "unwrap_non_zero", [.nonzero e] => return [.scalar e]
  | "const_as_immediate", [] =>
    let [a] := d.args | throw "constant arity"
    let some (ty,n) := (typeArg a).bind (p.constValue 2) | throw "invalid constant"
    unless isFelt p ty do throw "expected felt252 constant"
    return [.scalar (Poly.const (Felt.ofInt n))]
  | "felt252_add", [.scalar x, .scalar y] => return [← bounded (Poly.add x y)]
  | "felt252_sub", [.scalar x, .scalar y] => return [← bounded (Poly.sub x y)]
  | "felt252_mul", [.scalar x, .scalar y] => return [← bounded (Poly.mul x y)]
  | other, _ => throw s!"unsupported recurrence instruction {other}"

-- For n ≥ 2 neither n nor n-1 can vanish, in either orientation.
-- Unknown predicates and narrower subdomains cannot discard a path.
private def branch (mode : Mode) (e : Poly) : Except String Nat := do
  if mode == .wrapper then throw "branching wrapper"
  if mode == .later && (eqPM e index || eqPM e (Poly.sub index (Poly.const 1))) then return 1
  return if (← constant e) == 0 then 0 else 1

private def walk (p : Sierra) (mode : Mode) (self : Nat) :
    Nat → Nat → List (Nat × Value) → List Nat → Except String Value
  | 0, _, _, _ => throw "recurrence path exceeds fuel"
  | fuel+1, pc, env, calls => do
    let some stmt := p.stmts[pc]? | throw "invalid statement"
    let read := fun (k : Nat) => match env.lookup k with
      | some v => Except.ok v
      | none => Except.error "unknown variable"
    match stmt with
    | .ret [v] =>
      if mode == .later then
        unless calls == [1,2] || calls == [2,1] do throw "missing one of the two recursive calls"
      if mode == .wrapper && calls != [0] then throw "expected a forwarding call"
      read v
    | .ret _ => throw "expected scalar return"
    | .invoke id xs bs =>
      let some d := p.libfuncs.lookup id | throw "missing declaration"
      let args ← xs.mapM read
      let mut seen := calls
      let mut which := 0
      let out ← if d.generic == "felt252_is_zero" then do
          let [.scalar e] := args | throw "expected felt252 operand"
          unless bs.length == 2 && d.args.isEmpty do throw "invalid zero test"
          which := ← branch mode e
          pure (if which == 0 then [] else [Value.nonzero e])
        else do
          unless bs.length == 1 do throw "unexpected branch"
          if let some callee := callId d then
            let [.scalar key] := args | throw "invalid call arguments"
            if mode == .wrapper then
              unless callee != self && eqP key index do throw "not a forwarder"
              seen := 0 :: seen
              pure [.forward callee]
            else
              unless mode == .later && callee == self do throw "unexpected call"
              let lag ← if eqP key (Poly.sub index (Poly.const 1)) then pure 1
                else if eqP key (Poly.sub index (Poly.const 2)) then pure 2
                else throw "unknown recursive argument"
              seen := lag :: seen
              pure [.scalar (if lag == 1 then recent else older)]
          else pureStep p d args
      let some b := bs[which]? | throw "missing branch"
      unless b.results.length == out.length do throw "incorrect branch arity"
      walk p mode self fuel (b.target.getD (pc+1)) (b.results.zip out ++ env) seen

private def path (p : Sierra) (f : SFunc) (mode : Mode) : Except String Value := do
  let [(v,t)] := f.params | throw "expected one parameter"
  unless isFelt p t && f.rets == [t] do throw "expected felt252 to felt252"
  let arg := match mode with
    | .zero => Poly.const 0
    | .one => Poly.const 1
    | _ => index
  walk p mode f.id 192 f.entry [(v, .scalar arg)] []

private def analyze (p : Sierra) (f : SFunc) : Except String Coefficients := do
  let .scalar base := ← path p f .zero | throw "zero result"
  let .scalar next := ← path p f .one | throw "one result"
  let .scalar e := ← path p f .later | throw "recursive result"
  let c := Poly.eval (values 0 0) e
  let a := Poly.eval (values 1 0) e - c
  let b := Poly.eval (values 0 1) e - c
  -- The evaluations choose candidates only. The identity must hold for
  -- all field values, including any use of the original n in e.
  unless eqP e (formula a b c) do throw "non-affine recursive transition"
  return ⟨← constant base, ← constant next, a,b,c⟩

/-- Select only the ordinary pure entry, directly or through an exact
forwarder. The recursive function's name and variable IDs are arbitrary. -/
def recognize (s : Json) : Except String (String × Nat × Coefficients) := do
  let p ← Sierra.parse s
  if p.types.any (fun (_,d) => d.generic == "GasBuiltin") then throw "metered Sierra"
  let mut entries := []
  for j in ← s.getObjValAs? (Array Json) "funcs" do
    let id ← j.getObjVal? "id"
    let name ← id.getObjValAs? String "debug_name"
    if name == "main" || name.endsWith "::main" then entries := (name, ← idOf id) :: entries
  let [(name,id)] := entries | throw "expected one main"
  let some entry := p.funcs.find? (·.id == id) | throw "missing entry"
  let f ← match path p entry .wrapper with
    | .ok (.forward target) => do
      let some callee := p.funcs.find? (·.id == target) | throw "unknown recursive function"
      pure callee
    | _ => pure entry
  return (name, entry.entry, ← analyze p f)

end HairyCairoChecker.Opt.Fold.SecondOrder
