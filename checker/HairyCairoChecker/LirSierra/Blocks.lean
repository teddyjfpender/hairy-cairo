import HairyCairoChecker.LirSierra.Format

/-! # Saved lowered blocks

Read source identities before looking at any proposed numbering.
Use first appearance to derive the slot assignment. A frame allocation
reserves the stored variable and its slot before ordinary temporaries.
Every block end addresses source block IDs, never Sierra PCs. -/

namespace HairyCairoChecker.LirSierra

open Lean (Json toJson)
open HairyCairoChecker.V1
open HairyCairoSpec.Core

/-- A lowered operation with its explicit operands and results. -/
structure Statement where
  /-- Long ID, independent of the Sierra libfunc ID. -/
  op : Op
  /-- Consumed variables. -/
  inputs : List Nat
  /-- Single fallthrough result tuple. -/
  outputs : List Nat

/-- A match target binds only the results on its incoming edge. -/
structure Edge where
  /-- Block label. -/
  dest : Nat
  /-- New bindings. -/
  outputs : List Nat

/-- Terminator after explicit placement. No silent parallel assignments remain. -/
inductive End where
  /-- The return ABI includes panic results and builtin states. -/
  | ret (args : List Nat)
  /-- Explicit edge to another block. -/
  | goto (dest : Nat)
  /-- Branching operation, including a zero-arm match on an empty type. -/
  | branch (op : Op) (args : List Nat) (arms : List Edge)

/-- A validated source block. -/
structure Block where
  /-- Original label. -/
  id : Nat
  /-- Nonbranching operations in source order. -/
  body : List Statement
  /-- Exactly one end. -/
  last : End

private def spanShape (j : Json) (optional : Bool) : Except String Unit := do
  let sp ← j.getObjVal? "span"
  if optional && sp == .null then return
  let [lo,hi] := (← sp.getArr?).toList | throw "LIR: expected byte interval"
  unless (← lo.getNat?) ≤ (← hi.getNat?) do throw "LIR: reversed byte interval"

private def rawOp (j : Json) : Except String Op := do
  let op ← j.getObjVal? "op"
  certFields op "operation" ["name","args"]
  let value ← operation op
  if ["branch_align","jump"].contains value.name then
    throw "LIR: control instructions are derived from edges"
  return value

private def readBlock (j : Json) : Except String Block := do
  certFields j "LIR block" ["id","statements","end"]
  let body ← (← getList j "statements").mapM fun row => do
    certFields row "LIR statement" ["op","inputs","outputs","span"]
    spanShape row true
    return (⟨← rawOp row, ← numbers row "inputs", ← numbers row "outputs"⟩ : Statement)
  let e ← j.getObjVal? "end"
  let last ← match ← e.getObjValAs? String "kind" with
    | "return" => do
      certFields e "LIR return" ["kind","inputs","span"]
      spanShape e true
      pure (End.ret (← numbers e "inputs"))
    | "goto" => do
      certFields e "LIR goto" ["kind","to"]
      pure (End.goto (← number e "to"))
    | "match" => do
      certFields e "LIR match" ["kind","op","inputs","arms","span"]
      spanShape e true
      let arms ← (← getList e "arms").mapM fun a => do
        certFields a "LIR arm" ["to","outputs"]
        return (⟨← number a "to", ← numbers a "outputs"⟩ : Edge)
      pure (End.branch (← rawOp e) (← numbers e "inputs") arms)
    | k => throw s!"LIR: unknown block end {k}"
  return ⟨← number j "id",body,last⟩

/-- The verified correspondence between lowered names and slots. -/
structure Bindings where
  /-- Source variable to physical slot. -/
  slots : Std.HashMap Nat Nat
  /-- Physical slot to original typed variable. -/
  scope : Lir.Scope
  /-- Canonical ordered pairs for checking the certificate. -/
  pairs : Json

/-- Resolve all operands, rejecting missing names. -/
def Bindings.resolve (b : Bindings) (args : List Nat) : Except String (List Nat) :=
  args.mapM fun x => do
    let some v := b.slots[x]? | throw s!"LIR: unknown variable {x}"
    return v

private def occurrences (block : Block) : List Nat :=
  (block.body.flatMap fun s => s.inputs ++ s.outputs) ++ match block.last with
  | .goto _ => []
  | .ret vs => vs
  | .branch _ vs arms => vs ++ arms.flatMap (·.outputs)

private def reserved (blocks : List Block) : Except String (List Nat) := do
  let mut slots : Std.HashMap Nat Nat := {}
  let mut allocated := #[]
  let mut sealed := false
  for block in blocks do
    for s in block.body do
      match s.op.name, s.inputs, s.outputs with
      | "store_local", [slot,_], [v] =>
        if slots.contains slot then throw "LIR: reused local slot"
        slots := slots.insert slot v
      | "alloc_local", [], [slot] =>
        if sealed || allocated.contains slot then throw "LIR: bad local allocation"
        allocated := allocated.push slot
      | "finalize_locals", [], [] =>
        if sealed || allocated.isEmpty then throw "LIR: invalid local frame"
        sealed := true
      | name, _, _ =>
        if ["store_local","alloc_local","finalize_locals"].contains name then
          throw "LIR: malformed frame operation"
  unless allocated.size == slots.size && (allocated.isEmpty || sealed) do
    throw "LIR: unmatched local slots"
  let mut result := #[]
  for slot in allocated do
    let some v := slots[slot]? | throw "LIR: missing local store"
    result := (result.push v).push slot
  return result.toList

private def bindings (tab : Table) (j : Json) (params : List Nat) (blocks : List Block) :
    Except String Bindings := do
  let mut typed : Std.HashMap Nat Lir.Local := {}
  let mut keys := #[]
  for v in ← getList j "variables" do
    certFields v "LIR variable" ["id","type","span"]
    spanShape v false
    let key ← number v "id"
    if let some last := keys.back? then
      unless last < key do throw "LIR: duplicate or unordered variable"
    let t ← number v "type"
    let layout ← fetch tab.types t
    keys := keys.push key
    typed := typed.insert key ⟨key,t,layout.repr⟩
  let mut slots : Std.HashMap Nat Nat := {}
  let mut scope : Lir.Scope := #[]
  for id in params ++ (← reserved blocks) ++ blocks.flatMap occurrences do
    unless slots.contains id do
      let some v := typed[id]? | throw s!"LIR: undeclared variable {id}"
      slots := slots.insert id scope.size
      scope := scope.push v
  unless typed.size == slots.size do throw "LIR: unused variable declaration"
  let pairs ← keys.mapM fun key => do
    let some n := slots[key]? | throw "LIR: no slot for binding"
    return toJson [key,n]
  return ⟨slots,scope,.arr pairs⟩

/-- The full ordered body of a function, including all map data reconstructed
without consulting the proposed witness. -/
structure Body where
  /-- Explicit ABI, including implicit tokens. -/
  signature : SFunc
  /-- All typed variables in this frame. -/
  vars : Bindings
  /-- Program order and source labels. -/
  blocks : Array Block
  /-- Source label to block position in the traversal. -/
  rank : Std.HashMap Nat Nat
  /-- Source label to first statement number. -/
  starts : Std.HashMap Nat Nat
  /-- Targets of branching operations get a leading alignment. -/
  aligned : Std.HashSet Nat

/-- Read one complete function and derive all widths and placement addresses. -/
def body (tab : Table) (j f : Json) (index start : Nat) : Except String Body := do
  certFields j "LIR function" ["id","name","entry","params","returns","variables","blocks"]
  let name ← j.getObjValAs? String "name"
  unless (← number j "id") == index && !name.isEmpty &&
      name == (← (← f.getObjVal? "id").getObjValAs? String "debug_name") do
    throw s!"LIR: function identity mismatch {index}"
  let params ← numbers j "params"
  let returns ← numbers j "returns"
  for t in returns do
    let _ ← fetch tab.types t
  let blocks ← (← getList j "blocks").mapM readBlock
  let some first := blocks.head? | throw "LIR: empty function"
  unless first.id == (← number j "entry") do throw "LIR: misplaced entry block"
  let vars ← bindings tab j params blocks
  let ids ← vars.resolve params
  unless ids == List.range params.length do throw "LIR: aliased parameters"
  let typed ← ids.mapM fun k => do
    let v ← fetch vars.scope k
    return (k,v.typeId)
  let mut rank : Std.HashMap Nat Nat := {}
  let mut starts : Std.HashMap Nat Nat := {}
  let mut aligned : Std.HashSet Nat := {}
  for b in blocks do
    if rank.contains b.id then throw "LIR: duplicate block"
    rank := rank.insert b.id rank.size
    if let .branch _ _ arms := b.last then
      for a in arms do aligned := aligned.insert a.dest
  let mut pc := start
  for b in blocks, i in [0:blocks.length] do
    starts := starts.insert b.id pc
    let width := match b.last with
      | .goto dst => if rank[dst]? == some (i+1) then 0 else 1
      | _ => 1
    pc := pc + b.body.length + width + (if aligned.contains b.id then 1 else 0)
  return ⟨⟨index,start,typed,returns⟩,vars,blocks.toArray,rank,starts,aligned⟩

end HairyCairoChecker.LirSierra
