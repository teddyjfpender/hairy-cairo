import HairyCairoChecker.LirSierra.Blocks

/-! # AP origins and the native call and return stack

The AP origin at each join is independent of its numerical displacement.
Prove contiguous argument placement by replaying the actual pushes, aliases
and transfers. Forgetting a position can cause a refusal, never an extra
assumption about the reference at that position. -/

namespace HairyCairoChecker.LirSierra

-- Resolve static AP changes in reverse call order. A direct loss of
-- tracking leaves one unpayable dependency. Recursive SCCs and calls
-- reaching them also never become ready. A coupon pays gas, but does
-- not turn a dynamically sized stack frame into a fixed one.
private def fixedCalls (fs : Array Body) : Std.HashSet Nat := Id.run do
  let mut callers : Std.HashMap Nat (List Nat) := {}
  let mut counts : Std.HashMap Nat Nat := {}
  let mut queue := #[]
  for f in fs do
    let fn := f.signature.id
    let mut needed := 0
    for block in f.blocks do
      for s in block.body do
        match s.op.name, s.op.args with
        | "revoke_ap_tracking", _ | "disable_ap_tracking", _
        | "felt252_dict_squash", _ => needed := needed + 1
        | "function_call", [.fn callee] | "coupon_call", [.fn callee] =>
          needed := needed + 1
          callers := callers.insert callee (fn :: callers.getD callee [])
        | _, _ => pure ()
    counts := counts.insert fn needed
    if needed == 0 then queue := queue.push fn
  for k in [0:fs.size] do
    let some next := queue[k]? | break
    for fn in callers.getD next [] do
      let n := counts.getD fn 0 - 1
      counts := counts.insert fn n
      if n == 0 then queue := queue.push fn
  return queue.foldl (fun acc fn => acc.insert fn) ({} : Std.HashSet Nat)

private inductive Origin where
  | entry
  | disabled
  | region (block : Nat)
  deriving BEq

-- Check the tracking *origin* of every edge. Positive AP displacements
-- and alignment amounts remain separate CASM metadata obligations.
private def tracking (fixed : Std.HashSet Nat) (f : Body) : Except String Unit := do
  let entry := (← fetch f.blocks 0).id
  let mut incoming : Std.HashMap Nat Origin := ({} : Std.HashMap Nat Origin).insert entry .entry
  let expected := if fixed.contains f.signature.id then Origin.entry else Origin.disabled
  for b in f.blocks do
    let some before := incoming[b.id]? | throw "LIR: no tracking state at block"
    let mut current := before
    let mut allocating := false
    for s in b.body do
      if allocating && !["alloc_local","finalize_locals"].contains s.op.name then
        throw "LIR: interrupted local allocation"
      match s.op.name,s.op.args with
      | "alloc_local", _ | "finalize_locals", _ =>
        unless b.id == entry && current == .entry do throw "LIR: local frame outside entry"
        allocating := s.op.name == "alloc_local"
      | "enable_ap_tracking", _ =>
        unless current == .disabled do throw "LIR: AP tracking already enabled"
        current := .region b.id
      | "revoke_ap_tracking", _ | "disable_ap_tracking", _
      | "felt252_dict_squash", _ => current := .disabled
      | "function_call", [.fn callee] | "coupon_call", [.fn callee] =>
        unless fixed.contains callee do current := .disabled
      | _, _ => pure ()
    if allocating then throw "LIR: unsealed frame on edge"
    let destinations ← match b.last with
      | .ret _ => do
        unless current == expected do throw "LIR: inconsistent AP origin at return"
        pure []
      | .goto dst => pure [dst]
      | .branch op _ arms => do
        if arms.length == 1 && !["enum_match","enum_match_v2","enum_snapshot_match",
                                "enum_boxed_match"].contains op.name then
          throw "LIR: single fallthrough operation used as a match"
        pure (arms.map (·.dest))
    for dst in destinations do
      if let some previous := incoming[dst]? then
        unless previous == current do throw s!"LIR: inconsistent AP origin at block {dst}"
      incoming := incoming.insert dst current

-- Known contiguous pushes, counted in whole logical values. Zero-sized
-- arguments require no push. Variable identities stay tied to one
-- concrete type throughout the function, so an ordered suffix of the
-- same nonempty identifiers also gives the same ordered suffix of cells.
private structure Stack where
  depth : Nat := 0
  slots : Std.HashMap Nat Nat := {}

private def Stack.push (s : Stack) (xs : List Nat) : Stack :=
  xs.foldl (fun acc x => ⟨acc.depth+1,acc.slots.insert x (acc.depth+1)⟩) s

private def Stack.packed (s : Stack) (xs : List Nat) : Bool := Id.run do
  if s.depth < xs.length then return false
  let mut pos := s.depth
  for x in xs.reverse do
    if s.slots[x]? != some pos then return false
    pos := pos - 1
  return true

-- Retain a position only if *every* predecessor proves the same offset
-- from the top. A gap in this intersection prevents suffix reuse below it.
private def Stack.meet (s other : Stack) : Stack := Id.run do
  let mut common : Std.HashMap Nat Nat := {}
  for (x,i) in s.slots do
    if let some j := other.slots[x]? then
      if s.depth-i == other.depth-j then common := common.insert x i
  return ⟨s.depth,common⟩

private def Stack.advance (s : Stack) (zero : Std.HashSet Nat) (row : Statement) :
    Except String Stack := do
  let xs := row.inputs.filter (fun x => !zero.contains x)
  let ys := row.outputs.filter (fun x => !zero.contains x)
  let keep : Stack := ⟨s.depth, row.inputs.foldl (fun m v => m.erase v) s.slots⟩
  match row.op.name with
  | "store_temp" => return keep.push ys
  | "function_call" | "coupon_call" =>
    unless s.packed xs do throw s!"LIR: call arguments are not packed {xs}"
    return ({} : Stack).push ys
  | "into_box" | "const_as_box" => return ({} : Stack).push ys
  -- Struct construction concatenates the operand cells in order. With
  -- exactly one nonempty operand this is the identical contiguous value,
  -- with no AP advance. The signature and all zero widths are checked
  -- before placement. Never combine positions of distinct stack pushes.
  | "rename" | "dup" | "snapshot_take" | "struct_construct" =>
    let [x] := xs | return keep
    let some i := s.slots[x]? | return keep
    return { keep with slots := ys.foldl (fun m v => m.insert v i) keep.slots }
  | "enable_ap_tracking" | "disable_ap_tracking" | "drop" | "alloc_local" | "store_local"
  | "const_as_immediate" | "enum_init" => return keep
  -- No other AP change or result position is assumed. A later explicit
  -- store can always start a new suffix independent of older cells.
  | _ => return {}

/-- Verify the native call/return placement discipline. A match target
may contain an alignment gap and must start its own known suffix. Only
gotos can pass evidence of pre-positioned values to a continuation. -/
private def placement (t : Table) (f : Body) : Except String Unit := do
  let mut zero : Std.HashSet Nat := {}
  for v in f.vars.scope do
    if (← fetch t.types v.typeId).zero then zero := zero.insert v.source
  for ty in f.signature.params.map (·.2) ++ f.signature.rets do
    unless (← fetch t.types ty).storable do throw "LIR: non-storable function parameter or result"
  let mut incoming : Std.HashMap Nat Stack := {}
  for b in f.blocks do
    let mut stack : Stack := if f.aligned.contains b.id then {} else incoming.getD b.id {}
    incoming := incoming.erase b.id
    for row in b.body do stack ← stack.advance zero row
    match b.last with
    | .ret xs =>
      unless stack.packed (xs.filter (fun x => !zero.contains x)) do
        throw s!"LIR: return values are not packed in function {f.signature.id} block {b.id}"
    | .goto dst =>
      let merged := match incoming[dst]? with
        | none => stack
        | some prior => stack.meet prior
      incoming := incoming.insert dst merged
    | .branch _ _ _ => pure ()

/-- Recompute AP origins and stack obligations independently of certificate
annotations. Concrete offsets, wallet costs and the validity of the
underlying token semantics belong to the subsequent CASM proof. -/
def checkPlacement (t : Table) (bodies : Array Body) : Except String Unit := do
  let fixed := fixedCalls bodies
  for fn in bodies do
    tracking fixed fn
    placement t fn

end HairyCairoChecker.LirSierra
