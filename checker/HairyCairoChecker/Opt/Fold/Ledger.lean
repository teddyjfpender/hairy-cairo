import HairyCairoChecker.Opt.Fold.Eval
import HairyCairoSpec.Opt.Ledger

/-! # Check dataflow for a private transfer batch

Match the entry and every reachable success branch against abstract effects.
Each event names its actual operands and outputs. The interpreter can follow
arbitrary copy, spill, alignment and jump sequences between events. It does
not use source names, statement numbers, bytecode hashes or runtime inputs.
Numeric literals and callee identities come from the Sierra declarations.
The arithmetic guard must cover every omitted failure branch. -/

namespace HairyCairoChecker.Opt.Fold.Ledger

open Lean (Json)
open V1

/-- An admissible batch at a top-level, unmetered entry point. -/
structure Summary where
  /-- ABI name of the entry. -/
  name : String
  /-- Sierra entry position. -/
  entry : Nat
  /-- Slot of the number of keys. -/
  keys : Nat
  /-- Slot of the number of rounds. -/
  rounds : Nat
  /-- Slot of the opening balance. -/
  funds : Nat
  /-- Per-round increment of the amount. -/
  rate : Nat
  /-- Constant part of the amount. -/
  fee : Nat
  deriving Repr

-- These strings denote symbolic SSA values introduced by the checker.
-- No program-supplied debug name enters the environment. The only strings
-- derived from the source are numeric constants prefixed with '#'.
private abbrev Env := List (Nat × String)

private structure Event where
  op : String
  src : List String
  dst : List String
  arm : Nat := 0

private structure Facts where
  calls : List (String × Nat) := []
  constants : List (String × Nat) := []

private def op (name : String) (src dst : List String) (arm : Nat := 0) : Event :=
  ⟨name,src,dst,arm⟩

private def call (role : String) (src dst : List String) : Event :=
  op ("@" ++ role) src dst

private def assign (vars : List Nat) (values : List String) : Except String Env := do
  unless vars.length == values.length && vars.Nodup do throw "wrong binding arity"
  return vars.zip values

private def matchArgs (facts : Facts) (want args : List String) : Except String Facts := do
  unless args.length == want.length do throw "wrong event arity"
  let mut out := facts
  for (expected,actual) in want.zip args do
    if expected.startsWith "?" then
      unless actual.startsWith "#" do throw "expected constant"
      let some n := (actual.drop 1).toString.toNat? | throw "constant format"
      unless n < 2^32 do throw "large coefficient"
      if let some prior := out.constants.lookup expected then
        unless n == prior do throw "inconsistent constant"
      else out := {out with constants := (expected,n) :: out.constants}
    else unless expected == actual do throw s!"expected {expected}, found {actual}"
  return out

private def consume (p : Sierra) (facts : Facts) (event : Event) (d : Decl)
    (args : List String) : Except String Facts := do
  if event.op.startsWith "@" then
    let some id := callId d | throw s!"expected {event.op}, found {d.generic}"
    let facts ← matchArgs facts event.src args
    if let some callee := facts.calls.lookup event.op then
      unless callee == id do throw "different target for recursive call"
      return facts
    unless !(facts.calls.any (fun x => x.2 == id)) do throw "shared transfer role"
    return {facts with calls := (event.op,id) :: facts.calls}
  if event.op == "enum_match" then
    let some (_, 2) := binaryMatch p d | throw "expected an unboxed panic result"
  else unless event.op == d.generic do throw s!"expected {event.op}, found {d.generic}"
  if d.generic == "enum_init" then
    let [_,idx] := d.args | throw "enum arguments"
    unless valueArg idx == some 0 do throw "unexpected panic return"
  if d.generic.startsWith "felt252_dict" then
    unless d.args.map (fun a => typeArg a >>= width p) == [some 128] do throw "dictionary payload"
  if d.generic == "bounded_int_trim_min" || d.generic == "bounded_int_trim_max" then
    let w := if args == ["partial"] then 128 else 32
    unless d.args.map (fun a => typeArg a >>= width p) == [some w] do throw "incorrect trim width"
  if d.generic == "int_range_try_new" || d.generic == "int_range_pop_front" then
    let w := if event.dst.contains "rounds" || args == ["rounds"] then 128 else 32
    unless d.args.map (fun a => typeArg a >>= width p) == [some w] do throw "incorrect iterator width"
  match matchArgs facts event.src args with
  | .ok matched => pure matched
  | .error reason =>
    unless ["u128_guarantee_mul","u128_overflowing_add","felt252_mul","felt252_add",
        "bounded_int_add"].contains d.generic do throw reason
    matchArgs facts event.src args.reverse

-- The layout of a successful path is independent of its register allocation.
private def auxiliary (p : Sierra) (d : Decl) (args : List String) : Option (List String) := do
  match d.generic, args with
  | "disable_ap_tracking", [] | "enable_ap_tracking", [] | "branch_align", [] | "jump", []
  | "finalize_locals", [] | "drop", [_] => return []
  | "alloc_local", [] => return ["vacant"]
  | "store_local", ["vacant",x] | "rename", [x] | "store_temp", [x] => return [x]
  | "dup", [x] => return [x,x]
  | "const_as_immediate", [] =>
    let [a] := d.args | none
    let some [n] := typeArg a >>= p.constCells 3 | none
    return ["#" ++ toString n]
  | "struct_construct", [] => return ["unit"]
  | _, _ => none

private def follow (p : Sierra) (want : List String) :
    Nat → Nat → Env → List Event → Facts → Except String Facts
  | 0, _, _, _, _ => throw "transfer path exceeds fuel"
  | fuel+1, pc, env, events, facts => do
    let some stmt := p.stmts[pc]? | throw "invalid statement"
    let read := fun (xs : List Nat) => xs.mapM fun x => do
      let some v := env.lookup x | throw s!"unbound variable {x}"
      pure v
    match stmt with
    | .ret xs =>
      unless events.isEmpty && (← read xs) == want do throw s!"wrong return at {pc}"
      return facts
    | .invoke id xs bs =>
      let some d := p.libfuncs.lookup id | throw "undeclared operation"
      let args ← read xs
      let (arm,values,rest,next) ← if let some values := auxiliary p d args then
        pure (0,values,events,facts)
      else do
        let e :: more := events | throw s!"extra operation {d.generic}"
        let next ← consume p facts e d args
        pure (e.arm,e.dst,more,next)
      let some b := bs[arm]? | throw "missing branch"
      let fresh ← assign b.results values
      let keep := env.filter fun e => !(xs.contains e.1)
      unless fresh.all (fun a => (keep.lookup a.1).isNone) do throw "overwritten live variable"
      follow p want fuel (b.target.getD (pc+1)) (fresh ++ keep) rest next

private def path (p : Sierra) (f : Facts) (role : String) (args : List String)
    (events : List Event) (result : List String) : Except String Facts := do
  let some id := f.calls.lookup ("@" ++ role) | throw s!"missing {role} call"
  let [body] := p.funcs.filter (·.id == id) | throw "missing or duplicate callee"
  let env ← assign (body.params.map Prod.fst) args
  match follow p result 512 body.entry env events f with
  | .ok g => pure g
  | .error e => throw s!"{role}: {e}"

private def ok (fields : List String) : List Event :=
  [op "struct_construct" fields ["tuple"],op "enum_init" ["tuple"] ["ok"]]

private def unwrap (fields : List String) : List Event :=
  [op "enum_match" ["result"] ["tuple"],op "struct_deconstruct" ["tuple"] fields]

private def access (dict key val dst : String) : List Event :=
  [op "felt252_dict_entry_get" [dict,key] ["entry",val],
   op "felt252_dict_entry_finalize" ["entry",val] [dst]]

private def write (dict key val dst : String) : List Event :=
  [op "felt252_dict_entry_get" [dict,key] ["entry","discarded"],
   op "felt252_dict_entry_finalize" ["entry",val] [dst]]

private def inc (src dst : String) : List Event :=
  [op "bounded_int_trim_max" [src] ["below"] 1,
   op "bounded_int_add" ["below","#1"] ["plus"],
   op "upcast" ["plus"] [dst]]

private def top (threaded : Bool) : List Event :=
  let extras := if threaded then ["rc1","opened","gas"] else []
  let updated := if threaded then ["seedRc","seedArena","seedGas"] else []
  let (nextRC,arena,gas) := if threaded then ("seedRc","seedArena","seedGas") else ("rc1","opened","gas")
  [op "felt252_dict_new" ["arena"] ["opened","empty"],
   op "int_range_try_new" ["rc","#0","n"] ["rc1","keys"],
   call "seed" (extras ++ ["keys","empty","s"]) (updated ++ ["used","initial"]),
   op "int_range_try_new" [nextRC,"#0","t"] ["rc2","rounds"],
   call "rounds" ["rc2",arena,gas,"rounds","n","initial","#0"]
     ["rc3","arena3","gas3","result"]] ++
  unwrap ["spent","settled","paid","unit"] ++
  [op "int_range_try_new" ["rc3","#0","n"] ["rc4","keys"],
   call "observe" ["rc4","arena3","gas3","keys","settled"]
     ["rc5","arena5","gas5","result"]] ++
  unwrap ["spent","final","total","weight","unit"] ++
  [call "close" ["rc5","arena5","gas5","final"] ["rc6","arena6","gas6","closed"],
   op "struct_construct" ["total","weight","paid"] ["outputs"]] ++ ok ["outputs"]

private def rounds : List Event :=
  [op "int_range_pop_front" ["rounds"] ["rest","r"] 1,
   op "int_range_try_new" ["rc","#0","n"] ["rc1","keys"],
   call "pay" ["rc1","arena","gas","keys","n","r","dict","accepted"]
     ["rc2","arena2","gas2","result"]] ++
  unwrap ["spent","updated","paid","unit"] ++
  [call "rounds" ["rc2","arena2","gas2","rest","n","updated","paid"]
     ["rc3","arena3","gas3","ok"]]

-- A fee of one may use an exact bounded successor. Zero can be
-- optimized away. The ordinary checked addition carries a literal.
private inductive Fee where
  | one | zero | literal
  deriving BEq

private def payment (fee : Fee) : List Event :=
  let after := if fee == .literal then "rcFee" else "rc3"
  let x := if fee == .zero then "amount" else "partial"
  let extra := match fee with
    | .one => inc "partial" "amount"
    | .zero => []
    | .literal => [op "u128_overflowing_add" ["rc3","partial","?fee"] ["rcFee","amount"]]
  [op "int_range_pop_front" ["keys"] ["rest","k"] 1,
   op "u32_to_felt252" ["k"] ["sender"],
   op "bounded_int_trim_min" ["n"] ["positive"] 1,
   op "bounded_int_sub" ["positive","#1"] ["lastRaw"],
   op "upcast" ["lastRaw"] ["last"],
   op "u32_overflowing_sub" ["rc","last","k"] ["rc1","opposite"],
   op "u32_to_felt252" ["opposite"] ["recipient"],
   op "u128_guarantee_mul" ["?rate","r"] ["high","low","proof"],
   op "u128_mul_guarantee_verify" ["rc1","proof"] ["rc2"],
   op "u128_to_felt252" ["high"] ["overflow"],
   op "felt252_is_zero" ["overflow"] [],
   op "upcast" ["k"] ["index"],
   op "u128_overflowing_add" ["rc2","low","index"] ["rc3",x]] ++
  extra ++ access "dict" "sender" "balance" "d1" ++
  [op "u128_overflowing_sub" [after,"balance","amount"] ["rc4","test"],
   op "u128_overflowing_sub" ["rc4","balance","amount"] ["rc5","debit"]] ++
  write "d1" "sender" "debit" "d2" ++ access "d2" "recipient" "other" "d3" ++
  [op "u128_overflowing_add" ["rc5","other","amount"] ["rc6","credit"]] ++
  write "d3" "recipient" "credit" "d4" ++ inc "accepted" "paid" ++
  [call "pay" ["rc6","arena","gas","rest","n","r","d4","paid"]
     ["rc7","arena7","gas7","ok"]]

private def observations (first : Bool) : List Event :=
  [op "int_range_pop_front" ["keys"] ["rest","k"] 1,
   op "u32_to_felt252" ["k"] ["key"]] ++
  access "dict" "key" "value" "read" ++
  (if first then [] else [op "u128_overflowing_add" ["rc","sum","value"] ["rc1","total"]]) ++
  inc "k" "position" ++
  [op "u32_to_felt252" ["position"] ["index"],
   op "u128_to_felt252" ["value"] ["felt"],
   op "felt252_mul" ["index","felt"] ["term"]] ++
  (if first then [] else [op "felt252_add" ["check","term"] ["weight"]]) ++
  [call "sum" [if first then "rc" else "rc1","arena","gas","rest","read",
      if first then "value" else "total",if first then "term" else "weight"]
     ["rc2","arena2","gas2","ok"]]

private def validate (p : Sierra) (id : Nat) (params : List String) : Except String (Nat × Nat) := do
  let builtin := ["rc","arena","gas"]
  let empty := fun range => [op "int_range_pop_front" [range] []]
  let f := {calls := [("@entry",id)] : Facts}
  let checkTop := fun threaded => path p f "entry" (builtin ++ params) (top threaded) ["rc6","arena6","gas6","ok"]
  let (f,extras,updated) ← match checkTop false with
    | .ok f => pure (f,[],[])
    | .error _ => do pure (← checkTop true,builtin,["rc1","arena1","gas1"])
  let seed := extras ++ ["keys","dict","s"]
  let f ← path p f "seed" seed (empty "keys") (extras ++ ["keys","dict"])
  let f ← path p f "seed" seed ([op "int_range_pop_front" ["keys"] ["rest","k"] 1,
      op "u32_to_felt252" ["k"] ["key"]] ++ write "dict" "key" "s" "next" ++
      [call "seed" (extras ++ ["rest","next","s"]) (updated ++ ["end","full"])]) (updated ++ ["end","full"])
  let outer := builtin ++ ["rounds","n","dict","accepted"]
  let f ← path p f "rounds" outer
    (empty "rounds" ++ ok ["rounds","dict","accepted","unit"]) (builtin ++ ["ok"])
  let f ← path p f "rounds" outer rounds ["rc3","arena3","gas3","ok"]
  let inner := builtin ++ ["keys","n","r","dict","accepted"]
  let f ← path p f "pay" inner
    (empty "keys" ++ ok ["keys","dict","accepted","unit"]) (builtin ++ ["ok"])
  let check := fun kind => path p f "pay" inner (payment kind) ["rc7","arena7","gas7","ok"]
  let (f,fee) ← match check .one with
    | .ok g => pure (g,1)
    | .error _ =>
      match check .zero with
      | .ok g => pure (g,0)
      | .error _ => do
        let g ← check .literal
        let some fee := g.constants.lookup "?fee" | throw "missing fee"
        pure (g,fee)
  let f ← path p f "observe" (builtin ++ ["keys","dict"])
    (observations true) ["rc2","arena2","gas2","ok"]
  for first in [true,false] do
    let role := if first then "observe" else "sum"
    let acc := if first then ["#0","#0"] else ["sum","check"]
    let args := builtin ++ ["keys","dict"] ++ if first then [] else acc
    let _ ← path p f role args (empty "keys" ++ ok (["keys","dict"] ++ acc ++ ["unit"]))
      (builtin ++ ["ok"])
  let f ← path p f "sum" (builtin ++ ["keys","dict","sum","check"])
    (observations false) ["rc2","arena2","gas2","ok"]
  let f ← path p f "close" (builtin ++ ["dict"])
    [op "felt252_dict_squash" ["rc","gas","arena","dict"] ["rc1","gas1","arena1","closed"]]
    ["rc1","arena1","gas1","closed"]
  let some rate := f.constants.lookup "?rate" | throw "no transfer rate"
  return (rate,fee)

/-- The entry must own its only dictionary. Callers must independently
check the old CASM gas flag. The Sierra may still thread a GasBuiltin. -/
def recognize (s : Json) : Except String Summary := do
  unless (← s.getObjValAs? Nat "version") == 1 && !(s.getObjVal? "sierra_program").isOk do
    throw "expected Sierra v1"
  let p ← Sierra.parse s
  unless p.libfuncs.any (fun (_,d) => d.generic == "felt252_dict_squash") do throw "no dictionary"
  if p.libfuncs.any (fun (_,d) => ["withdraw_gas","withdraw_gas_all","get_builtin_costs",
      "redeposit_gas","get_unspent_gas"].contains d.generic) then throw "metered program"
  let mut why := "no transfer entry"
  for f in p.funcs do
    let [(_,rc),(_,arena),(_,gas),(_,x),(_,y),(_,z)] := f.params | continue
    let [u,v,w,ty] := f.rets | continue
    unless [rc,arena,gas] == [u,v,w] && p.enumVariants ty == some [3,2] &&
        p.typeSize ty == some 4 do continue
    let kinds := [rc,arena,gas].map fun t => (p.types.lookup t).map (·.generic)
    unless kinds == [some "RangeCheck",some "SegmentArena",some "GasBuiltin"] do continue
    if p.libfuncs.any (fun (_,d) => callId d == some f.id) then continue
    let ws := [x,y,z].map (width p)
    unless ws.count (some 32) == 1 && ws.count (some 128) == 2 do continue
    for roles in [["n","t","s"],["n","s","t"],["t","n","s"],["s","n","t"],
                  ["s","t","n"],["t","s","n"]] do
      unless ws[roles.idxOf "n"]? == some (some 32) do continue
      match validate p f.id roles with
      | .error e => if why == "no transfer entry" then why := e
      | .ok (rate,fee) =>
        for jf in ← s.getObjValAs? (Array Json) "funcs" do
          if (← jf.getObjValAs? Nat "entry_point") == f.entry then
            let name ← (← jf.getObjVal? "id").getObjValAs? String "debug_name"
            return ⟨name,f.entry,3 + roles.idxOf "n",3 + roles.idxOf "t",3 + roles.idxOf "s",rate,fee⟩
  throw why

end HairyCairoChecker.Opt.Fold.Ledger
