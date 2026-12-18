import HairyCairoChecker.Opt.Fold.Eval

/-! # Recognize an unsigned adjacent sweep and its sorting driver

The input array is arbitrary. The only caller property used is its type.
A symbolic run checks the three inner paths and both outer paths for a
nonempty input. The empty-input path stays in the old code. Values in
this interpreter name dataflow roles, never concrete Sierra variables. -/

namespace HairyCairoChecker.Opt.Fold.Sort

open Lean (Json)
open V1

private inductive V where
  | rc | input | tail | boxed | next | carry | dest | flag | clear | set | unit
  | len | nonempty | one | shorter | count | rest | postSlice | fresh | postCmp
  | pushed | outRc | outIter | outBuf | outFlag | outCarry | finalBuf | pair
  | success | done | difference | returned
  deriving BEq, Repr

private structure Mode where
  outer : Nat
  inner : Nat
  elem : Nat
  scalar : String
  driver : Bool
  hasNext : Bool
  branch : Bool

private structure Step where
  out : List V
  arm : Nat := 0
  event : Option String := none

private def applyCall (m : Mode) (target : Nat) (args : List V) : Except String Step := do
  if m.driver && target == m.outer && args == [.outRc,.finalBuf] then
    return {out := [.outRc,.done], event := some "repeat"}
  unless target == m.inner do throw "unexpected call"
  let expected := if m.driver then [.postSlice,.rest,.next,.fresh,.clear]
    else if m.branch then [.postCmp,.tail,.carry,.pushed,.set]
    else [.postCmp,.tail,.next,.pushed,.flag]
  unless args == expected do throw s!"wrong sweep arguments {repr args}"
  return {out := [.outRc,.outIter,.outBuf,.outFlag,.outCarry], event := some "sweep"}

private def step (p : Sierra) (m : Mode) (d : Decl) (args : List V) : Except String Step := do
  if let some target := callId d then return ← applyCall m target args
  if d.generic.startsWith "array_" then
    unless d.args.map typeArg == [some m.elem] do throw "array element mismatch"
  if d.generic == m.scalar ++ "_overflowing_sub" && args == [.rc,.next,.carry] && !m.driver then
    return {out := [.postCmp,.difference], arm := m.branch.toNat, event := some "compare"}
  match d.generic, args with
  | "disable_ap_tracking", [] | "enable_ap_tracking", [] | "branch_align", [] | "jump", []
  | "drop", [_] => return {out := []}
  | "struct_deconstruct", [.returned] => return {out := [.finalBuf,.outFlag]}
  | "store_temp", [x] | "rename", [x] | "struct_construct", [x]
  | "struct_deconstruct", [x] => return {out := [x]}
  | "dup", [x] | "snapshot_take", [x] => return {out := [x,x]}
  | "struct_construct", [] => return {out := [.unit]}
  | "struct_construct", [.finalBuf,.outFlag] => return {out := [.returned]}
  | "struct_construct", [.finalBuf,.unit] => return {out := [.pair]}
  | "enum_init", [v] =>
    let [_,k] := d.args | throw "enum arguments"
    match v, valueArg k with
    | .unit, some 0 => return {out := [.clear]}
    | .unit, some 1 => return {out := [.set]}
    | .pair, some 0 => return {out := [.success]}
    | _, _ => throw "wrong enum variant"
  | "enum_match", [.outFlag] | "enum_match_v2", [.outFlag] =>
    unless binaryMatch p d == some (0, 0) do throw "expected boolean match"
    return {out := [.unit], arm := m.branch.toNat, event := some "test"}
  | "array_snapshot_pop_front", [.input] =>
    if m.hasNext then return {out := [.tail,.boxed], event := some "pop"}
    return {out := [.tail], arm := 1, event := some "end"}
  | "unbox", [.boxed] => return {out := [.next]}
  | "array_len", [.input] => return {out := [.len]}
  | "bounded_int_trim_min", [.len] =>
    unless d.args.map (fun t => typeArg t >>= width p) == [some 32] do throw "wrong length trim"
    return {out := [.nonempty], arm := 1, event := some "nonempty"}
  | "const_as_immediate", [] =>
    let [t] := d.args | throw "constant arguments"
    unless (typeArg t >>= p.constCells 3) == some [1] do throw "expected one"
    return {out := [.one]}
  | "bounded_int_sub", [.nonempty,.one] =>
    unless d.args.map (fun a => typeArg a >>= p.rangeOf) == [some (1,2^32),some (1,2)] do
      throw "wrong slice subtraction"
    return {out := [.shorter]}
  | "upcast", [.shorter] =>
    unless d.args.map (fun a => typeArg a >>= p.rangeOf) == [some (0,2^32-1),some (0,2^32)] do
      throw "wrong slice length cast"
    return {out := [.count]}
  | "array_slice", [.rc,.input,.one,.count] =>
    return {out := [.postSlice,.rest], event := some "slice"}
  | "array_new", [] => return {out := [.fresh], event := some "new"}
  | "array_append", [.dest,x] =>
    unless x == (if m.branch then V.next else V.carry) do throw "wrong smaller value"
    return {out := [.pushed], event := some "push"}
  | "array_append", [.outBuf,.outCarry] => return {out := [.finalBuf], event := some "finish"}
  | _, _ => throw s!"unsupported sorting step {d.generic} {repr args}"

private def bind (xs : List Nat) (vs : List V) : Except String (List (Nat × V)) := do
  unless xs.length == vs.length && xs.Nodup do throw "sort binding arity"
  return xs.zip vs

private def follow (p : Sierra) (m : Mode) (want : List V) :
    Nat → Nat → List (Nat × V) → List String → Except String Unit
  | 0, _, _, _ => throw "sort path exceeds fuel"
  | fuel+1, pc, env, events => do
    let some op := p.stmts[pc]? | throw "sort path escaped"
    let read := fun (xs : List Nat) => xs.mapM fun x => do
      let some v := env.lookup x | throw s!"unbound sort variable {x}"
      pure v
    match op with
    | .ret xs =>
      unless events.isEmpty && (← read xs) == want do throw "wrong sort return or events"
    | .invoke id xs bs =>
      let some d := p.libfuncs.lookup id | throw "unknown sort operation"
      let v ← step p m d (← read xs)
      let some b := bs[v.arm]? | throw "missing sort branch"
      let remaining ← match v.event with
        | none => pure events
        | some event => do
          unless events.head? == some event do throw s!"unexpected sort effect {event}"
          pure events.tail
      let fresh ← bind b.results v.out
      let keep := env.filter fun e => !(xs.contains e.1)
      unless fresh.all (fun a => (keep.lookup a.1).isNone) do throw "live variable rebound"
      follow p m want fuel (b.target.getD (pc+1)) (fresh ++ keep) remaining

private def checkPath (p : Sierra) (m : Mode) (f : SFunc) (args want : List V)
    (events : List String) : Except String Unit := do
  follow p m want 256 f.entry (← bind (f.params.map Prod.fst) args) events

private def shape (p : Sierra) (outer inner : SFunc) : Option (Nat × String) := do
  let [(_,rc),(_,arr)] := outer.params | none
  let [out,ty] := outer.rets | none
  let some r := p.types.lookup rc | none
  guard (r.generic == "RangeCheck" && r.args.isEmpty && out == rc)
  guard (p.enumVariants ty == some [2,2] && p.typeSize ty == some 3)
  let some a := p.types.lookup arr | none
  guard (a.generic == "Array" && p.typeSize arr == some 2)
  let [arg] := a.args | none
  let e ← typeArg arg
  let _ ← width p e
  let t ← p.types.lookup e
  let [(_,k),(_,it),(_,carry),(_,buf),(_,flag)] := inner.params | none
  guard (k == rc && carry == e && buf == arr && p.typeSize it == some 2)
  guard (p.enumVariants flag == some [0,0] && inner.rets == [rc,it,arr,flag,e])
  guard (inner.id != outer.id)
  return (e,t.generic)

private def verify (p : Sierra) (outer inner : SFunc) (elem : Nat) (scalar : String) : Except String Unit := do
  let mode : Mode := ⟨outer.id,inner.id,elem,scalar,false,false,false⟩
  let loopArgs := [V.rc,.input,.carry,.dest,.flag]
  checkPath p mode inner loopArgs [.rc,.tail,.dest,.flag,.carry] ["end"]
  for flag in [false,true] do
    checkPath p {mode with hasNext := true, branch := flag} inner loopArgs
      [.outRc,.outIter,.outBuf,.outFlag,.outCarry] ["pop","compare","push","sweep"]
    let outerPath := checkPath p {mode with driver := true, hasNext := true, branch := flag}
      outer [.rc,.input] [.outRc, if flag then .done else .success]
    let finish := ["sweep","finish","test"] ++ if flag then ["repeat"] else []
    -- The front ends place the fresh allocation on opposite sides of
    -- the first pop. Both feed it unchanged to the first sweep.
    match outerPath (["pop","nonempty","slice","new"] ++ finish) with
    | .ok _ => pure ()
    | .error _ => outerPath (["new","pop","nonempty","slice"] ++ finish)

/-- Find a nonempty sweep driver by type, branch behaviour, effects and
return order. Debug names are used only to identify a matched body. -/
def recognize (s : Json) : Except String (String × Nat × Nat × String) := do
  unless (← s.getObjValAs? Nat "version") == 1 && !(s.getObjVal? "sierra_program").isOk do
    throw "expected Sierra v1"
  let p ← Sierra.parse s
  if p.types.any (fun (_,d) => d.generic == "GasBuiltin") then throw "metered Sierra"
  let mut why := "no sort"
  unless p.libfuncs.any (fun (_,d) => d.generic == "array_slice") do throw why
  let candidates := p.funcs.filter fun f => f.params.length == 5 && f.rets.length == 5
  for outer in p.funcs do
    unless outer.params.length == 2 && outer.rets.length == 2 do continue
    for inner in candidates do
      if let some (elem,scalar) := shape p outer inner then
        match verify p outer inner elem scalar with
        | .error e => why := e
        | .ok _ =>
          for fn in ← s.getObjValAs? (Array Json) "funcs" do
            if (← fn.getObjValAs? Nat "entry_point") == outer.entry then
              return (← (← fn.getObjVal? "id").getObjValAs? String "debug_name",
                      outer.entry,inner.entry,scalar)
  throw why

end HairyCairoChecker.Opt.Fold.Sort
