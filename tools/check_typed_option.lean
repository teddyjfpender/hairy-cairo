import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoChecker.Gas.Solve

/-! Replay with `cd checker && lake env lean --run ../tools/check_typed_option.lean`. -/

open HairyCairoChecker HairyCairoChecker.V1
open HairyCairoSpec (Felt PRIME)
open HairyCairoSpec.Sierra (Value)
open HairyCairoSpec.Refine.TypedFlow

private abbrev Check := Except String

private def require (ok : Bool) (what : String) : Check Unit :=
  if ok then pure () else throw what

private def lookup (p : V1.Sierra) (n : Nat) (name : String) (k : Option Int := none) :
    Check Decl := do
  let some (_, d) := p.libfuncs.find? fun (_, d) =>
    d.generic == name && (d.args.head? >>= typeArg) == some n && (d.args[1]? >>= valueArg) == k
    | throw s!"missing {name} for enum {n}"
  return d

private def rule (p : V1.Sierra) (d : Decl) (op : Impl) (ins : List Ty) (outs : List (List Ty)) :
    Check (Rule op.sem) := do
  require (p.implFor d { align := 0, outs := [], code := fun _ => [] } == some op) "registry implementation"
  let some r := Automatic.ruleFor p d op | throw s!"missing {d.generic} rule"
  require (r.inputs == ins && r.outputs == outs) "nominal signature"
  return r

private def probe (p : V1.Sierra) (n : Nat) (decl : Decl) : Check Ty := do
  let [user, a, u] := decl.args | throw "expected two variants"
  let some i := typeArg a | throw "payload type"
  let some j := typeArg u | throw "unit type"
  let some t := Automatic.domain p i | throw "unknown payload"
  let unit : Ty := Ty.mk (some j) []
  let e : Ty := Ty.mk (some n) (.bit :: t.cells)
  let m := t.cells.length
  require (Automatic.domain p n == some e && Automatic.domain p j == some unit) "enum layout"
  let zero ← lookup p n "enum_init" (some 0)
  let one ← lookup p n "enum_init" (some 1)
  let old ← lookup p n "enum_match"
  let new := { old with generic := "enum_match_v2" }
  let put ← rule p zero (.enumInit 0 0) [t] [[e]]
  let empty ← rule p one (.enumInit 1 m) [unit] [[e]]
  let take ← rule p old (.enumMatch m m 0) [e] [[t], [unit]]
  let takeV2 ← rule p new (.enumV2 false [m, 0] #[]) [e] [[t], [unit]]
  let padding := List.replicate m (0 : Felt)
  require (empty.eval [[]] == (0, [1 :: padding])) "empty encoding"
  require (take.eval [1 :: padding] == (1, [[]]) && takeV2.eval [1 :: padding] == (1, [[]])) "empty branch"
  let values : List Value ← match t.cells with
    | [] => pure [[]]
    | [.signed b] => pure [[0], [Felt.ofInt (-signedBound b)], [Felt.ofInt (signedBound b - 1)]]
    | [.word b] => pure [[0], [Felt.ofNat' (2^b - 1)]]
    | _ => throw "unexpected corpus domain"
  for v in values do
    require (decide (Good t.cells v) && put.eval [v] == (0, [0 :: v])) "payload encoding"
    require (take.eval [0 :: v] == (0, [v]) && takeV2.eval [0 :: v] == (0, [v])) "payload branch"
  require (!decide (Good e.cells (2 :: padding)) && !decide (Good e.cells (1 :: 0 :: padding)))
    "accepted an invalid tag or excess padding"
  for args in [[a, a, u], [user, a], [user, a, u, u]] do
    let other := { p with types := p.types.map fun (k,d) =>
      (k, if k == n then {decl with args := args} else d) }
    require ((Automatic.domain other n).isNone &&
      (Automatic.ruleFor other old (.enumMatch m m 0)).isNone) "accepted a malformed enum"
  require ((Automatic.ruleFor p {new with args := new.args ++ new.args}
    (.enumV2 false [m, 0] #[])).isNone) "accepted extra type arguments"
  require ((Automatic.ruleFor p zero (.enumInit 1 m)).isNone &&
    (Automatic.ruleFor p one (.enumInit 1 (m+1))).isNone &&
    (Automatic.ruleFor p old (.enumMatch (m+1) m 0)).isNone &&
    (Automatic.ruleFor p old (.enumMatch m (m+1) 0)).isNone &&
    (Automatic.ruleFor p new (.enumV2 false [m, 1] #[])).isNone &&
    (Automatic.ruleFor p new (.enumV2 true [m, 0] #[])).isNone) "accepted a different implementation"
  if i != j then
    let limit ← match t.cells with
      | [.signed b] => pure (Felt.ofInt (signedBound b))
      | [.word b] => pure (Felt.ofNat' (2^b))
      | _ => throw "expected an integer payload"
    require (!decide (Good e.cells [0, limit]) && !decide (Good e.cells [1]) &&
      (Automatic.ruleFor p one (.enumInit 1 0)).isNone) "invalid payload or missing padding"
    for name in ["RangeCheck", "GasBuiltin"] do
      let other := { p with types := p.types.map fun (k,d) => (k, if k == i then ⟨name, []⟩ else d) }
      require ((Automatic.domain other n).isNone &&
        (Automatic.ruleFor other old (.enumMatch m m 0)).isNone) s!"accepted {name} payload"
  return t

private def additional : Check Unit := do
  for bad in [Cell.rc, .gas, .nonzero, .divisor 8 (by decide)] do
    require ((optional? 4 1 (Ty.mk (some 2) [.field, bad, .word 8])).isNone) "unsafe nested cell"
  let t : Ty := Ty.mk (some 2) [.signed 128, .word 128, .address .contract, .bit]
  let some o := optional? 4 1 t | throw "aggregate payload"
  let some put := o.initRule 0 0 | throw "aggregate constructor"
  let some empty := o.initRule 1 4 | throw "aggregate empty"
  let some take := o.matchRule 4 4 0 | throw "aggregate match"
  let v := [Felt.ofInt (-(2^127)), Felt.ofNat' (2^128-1), 0, 1]
  require (decide (Good t.cells v) && put.inputs == [t] && take.outputs == [[t], [Ty.mk (some 1) []]] &&
    put.inputs != [Ty.mk (some 3) t.cells] && take.inputs == [Ty.mk (some 4) (.bit :: t.cells)] &&
    take.eval (put.eval [v]).2 == (0, [v]) && empty.eval [[]] == (0, [[1,0,0,0,0]]))
    "aggregate identity or representation"
  require ((o.initRule 0 1).isNone && (o.initRule 1 3).isNone && (o.initRule 2 0).isNone &&
    (o.initRule (-1) 0).isNone && (o.initRule (Int.ofNat PRIME) 0).isNone) "invalid constructor"

-- The two enums now have identical cells but distinct nominal ids.
-- Redirect only the u8 constructor and require rejection at its consumer.
private def wrongIdentity (p : V1.Sierra) (md : Meta) (f : SFunc) : Check Unit := do
  let some (SStmt.invoke first _ _) := p.stmts[3]? | throw "first constructor"
  let some (SStmt.invoke second _ _) := p.stmts[15]? | throw "second constructor"
  let some a := p.libfuncs.lookup first | throw "first declaration"
  let some b := p.libfuncs.lookup second | throw "second declaration"
  let some i := a.args.head? >>= typeArg | throw "first enum"
  let some j := b.args.head? >>= typeArg | throw "second enum"
  let some t := p.types.lookup i | throw "first definition"
  let other := { p with
    types := p.types.map fun (k,d) =>
      (k, if k == j then {d with args := d.args.take 1 ++ t.args.drop 1} else d)
    libfuncs := p.libfuncs.map fun (k,d) => (k, if k == first then b else d) }
  let .error e := Automatic.evaluate other md f [[0], [0]] | throw "accepted wrong nominal id"
  require (e == "OBL-AUTO-TYPE: statement 5: incorrect inputs for store_temp") e

-- Check the actual branch, join and return behavior against integer bounds.
private def narrow (p : V1.Sierra) (tuple : Bool) : Check Unit := do
  let md : Meta := {gas := ← Gas.amountRows p (fun _ => pure 0)}
  let some f := p.funcs.find? (·.entry == if tuple then 0 else 18) | throw "narrow"
  if tuple then wrongIdentity p md f
  for v2 in [false, true] do
    let q := if v2 then {p with libfuncs := p.libfuncs.map fun (id, d) =>
      (id, if d.generic == "enum_match" then {d with generic := "enum_match_v2"} else d)} else p
    if tuple then
      let some main := q.funcs.find? (·.entry == 41) | throw "conversions.main"
      let result ← Automatic.evaluate q md main [[0]]
      require (result.flatten.map (·.val) == [3,12827635657]) "conversions return"
      if v2 then continue  -- narrow constructs the tuple, only main matches it.
    for x in [0,1,255,256,65535,65536,2^32-1,2^32,2^64-1,2^64,2^128-1] do
      let vs ← Automatic.evaluate q md f [[0],[Felt.ofNat' x]]
      let cast := fun n => if x < 2^n then [0,x] else [1,0]
      let expected := if tuple then [3] ++ cast 8 ++ cast 32 ++ cast 64 ++ [x]
        else [(List.map (fun n => if x < 2^n then 2 else 3) [8,16,32,64]).sum,
          (List.map (fun (n,a) => if x < 2^n then x else a) [(8,1),(16,10),(32,100),(64,1000)]).sum]
      require (vs.flatten.map (·.val) == expected) s!"narrow result or range-check advance at {x}"

def main : IO Unit := do
  IO.ofExcept additional
  for (name, expected) in [
      ("sint_ops", [8,16,32,64].map Cell.signed),
      ("uint_narrow", [8,16,32,64].map Cell.word),
      ("conversions", [8,32,64].map Cell.word)] do
    let raw ← IO.FS.readFile s!"../conformance/corpus/{name}/program.sierra.json"
    let p ← IO.ofExcept (Lean.Json.parse raw >>= V1.Sierra.parse)
    -- Cairo 2.22.0 writes `enum_match_v2`. Start from the older name, so the
    -- controls below use both.
    let p := {p with libfuncs := p.libfuncs.map fun (id, d) =>
      (id, if d.generic == "enum_match_v2" then {d with generic := "enum_match"} else d)}
    let enums := p.types.filter (fun (_,d) => d.generic == "Enum")
    let domains ← IO.ofExcept (enums.mapM fun (n,d) => probe p n d)
    unless domains.length == expected.length + (if name == "sint_ops" then 1 else 0) &&
        expected.all (fun c => domains.contains (scalar c)) do
      throw (IO.userError s!"incomplete enum coverage for {name}")
    if name != "sint_ops" then IO.ofExcept (narrow p (name == "conversions"))
    IO.println s!"{name}: {domains.length} enums, both constructors and both unboxed match encodings"
  IO.println "Typed option probes passed, including 35 complete Sierra evaluations."
