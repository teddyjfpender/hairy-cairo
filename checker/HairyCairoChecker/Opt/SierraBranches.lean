import HairyCairoChecker.Opt.SierraInline

/-! # Reconstructing a call with multiple exits

A selected callee has one caller and an acyclic, forward-only graph.
Check every edge and variable lifetime, then assign each original
instruction a position in the copy. Every return binds the caller's
results in order and resumes at the original call's successor.
All original functions, signatures and declarations are retained.

The check applies to a repriced Sierra program. It makes no claim
about new gas costs, source typing or the subsequent CASM lowering.
-/

namespace HairyCairoChecker.Opt.SierraBranches

open Lean (Json toJson)
open HairyCairoChecker.Opt.SierraInline

private structure Table where
  jump : Option Json
  enable : Option Json
  disable : Option Json
  stores : Std.HashMap Nat Json

-- New invocations must use the first matching declaration, including its
-- original identifier debug name. No new declaration may be supplied.
private def table (old : Json) : Except String Table := do
  let mut jump : Option Json := none
  let mut enable : Option Json := none
  let mut disable : Option Json := none
  let mut stores : Std.HashMap Nat Json := {}
  for d in ← array old "libfunc_declarations" do
    let id ← d.getObjVal? "id"
    let long ← d.getObjVal? "long_id"
    let name ← (← long.getObjVal? "generic_id").getStr?
    let args ← array long "generic_args"
    if name == "enable_ap_tracking" && args.isEmpty && enable.isNone then enable := some id
    if name == "disable_ap_tracking" && args.isEmpty && disable.isNone then disable := some id
    if name == "jump" && args.isEmpty && jump.isNone then jump := some id
    if name == "store_temp" then
      let #[arg] := args | throw "sierra-branches: malformed store_temp"
      let ty ← identifier (← arg.getObjVal? "Type")
      unless stores.contains ty do stores := stores.insert ty id
  return ⟨jump, enable, disable, stores⟩

-- Forward edges make a single pass sufficient. Every predecessor must
-- agree on the live set, including on branches carrying zero values.
private def localsOf (p : Program) (f : Fn) : Except String IdSet := do
  let mut vars : IdSet := {}
  for v in f.params do vars := vars.insert v
  let mut states : Std.HashMap Nat IdSet := {}
  states := states.insert f.start vars
  let mut exits := 0
  for i in [f.start:f.stop] do
    let row ← SierraInline.get p.rows i
    let some live := states[i]? | throw s!"sierra-branches: unreachable row {i}"
    states := states.erase i
    let mut rest := live
    for v in row.args do
      unless rest.contains v do throw s!"sierra-branches: invalid use at {i}"
      rest := rest.erase v
    match row.op with
    | none =>
      unless rest.isEmpty do throw s!"sierra-branches: live values at return {i}"
      exits := exits + 1
    | some op =>
      if op.name != "branch_align" && forbidden op.name then
        throw s!"sierra-branches: unsupported operation {op.name}"
      if row.edges.isEmpty then throw s!"sierra-branches: non-return exit at {i}"
      for edge in row.edges do
        let dest := edge.target.getD (i+1)
        unless i < dest && dest < f.stop do throw "sierra-branches: expected forward edge"
        let mut after := rest
        for v in edge.results do
          if after.contains v then throw s!"sierra-branches: shadowed live variable at {i}"
          after := after.insert v
          vars := vars.insert v
        if let some known := states[dest]? then
          unless known.size == after.size && after.toList.all (fun v => known.contains v) do
            throw s!"sierra-branches: conflicting live variables at join {dest}"
        else
          states := states.insert dest after
  unless exits ≥ 2 && states.isEmpty do throw "sierra-branches: expected multiple returns"
  return vars

-- Only formal parameters are substituted directly. Even a variable
-- used solely by one return has a globally fresh number. The store at
-- the exit materializes the result under the caller's chosen number.
private def mapping (p : Program) (f : Fn) (args results : Array Nat) (fresh : Nat) :
    Except String (IdMap × Nat) := do
  unless args.size == f.params.size && results.size == f.returns.size do
    throw "sierra-branches: call signature arity mismatch"
  let mut assigned : IdSet := {}
  for v in args ++ results do
    if assigned.contains v then throw "sierra-branches: aliased call interface"
    assigned := assigned.insert v
  let mut names : IdMap := {}
  for v in f.params, w in args do names := names.insert v w
  let vars ← localsOf p f
  let mut next := fresh
  for v in vars.toList.mergeSort (fun x y => decide (x < y)) do
    unless names.contains v do
      unless next < 2 ^ 64 do throw "sierra-branches: variable id overflow"
      names := names.insert v next
      next := next + 1
  return (names, next)

-- A whole return suffix may be reused only if there is no alternate
-- entrance and no result renamed at an earlier store is later read.
private def reusable (p : Program) (f : Fn) (i : Nat) (args : Array Nat) : Bool := Id.run do
  if i < f.start + args.size || p.incoming.contains i then return false
  let mut written : IdSet := {}
  for n in [:args.size] do
    let idx := i - args.size + n
    if p.incoming.contains idx then return false
    let some row := p.rows[idx]? | return false
    let some (ty, arg, out) := tempStore? row | return false
    if f.returns[n]? != some ty || args[n]? != some out || written.contains arg then
      return false
    written := written.insert out
  return true

-- The interval from the first removed store up to the call must contain
-- only the listed identity stores and untouched typed dups. A dup may
-- supply a later argument but cannot use an already elided binding.
private def checkStores (p : Program) (call : Nat) (row : Row) (f : Fn) (cuts : Array Nat) :
    Except String Unit := do
  let some start := cuts[0]? | return ()
  let some caller := p.funcs[row.owner]? | throw "sierra-branches: missing caller"
  unless caller.start < start && start < call do throw "sierra-branches: invalid store span"
  let mut types : IdMap := {}
  for id in row.args, ty in f.types do types := types.insert id ty
  let mut seen : IdSet := {}
  let mut cursor := 0
  for i in [start:call] do
    if p.incoming.contains i then throw "sierra-branches: labelled argument preparation"
    let stmt ← SierraInline.get p.rows i
    if cuts[cursor]? == some i then
      let some (ty, arg) := identityStore? stmt | throw "sierra-branches: invalid store removal"
      unless types[arg]? == some ty && !seen.contains arg do
        throw "sierra-branches: expected a distinct typed call argument"
      seen := seen.insert arg
      cursor := cursor + 1
    else
      let some op := stmt.op | throw "sierra-branches: return in argument preparation"
      let out ← fallthrough stmt
      unless op.dup.isSome && stmt.args.size == 1 && out.size == 2 &&
          (stmt.args ++ out).all (fun v => !seen.contains v) do
        throw "sierra-branches: unsupported gap in argument stores"
  unless cursor == cuts.size do throw "sierra-branches: invalid or unsorted store indices"

private structure Block where
  fn : Fn
  names : IdMap
  results : Array Json
  -- Source indices to local positions in the expanded body.
  positions : IdMap
  -- Terminal stores whose destination binding changes.
  bindings : IdMap
  -- Return statements whose entire suffix supplied the results.
  reused : IdSet
  size : Nat
  track : Bool

private def layoutOf (p : Program) (f : Fn) (call : Nat) (names : IdMap)
    (out : Array Nat) (track : Bool) : Except String Block := do
  let raw ← SierraInline.get p.raw call
  let inv ← raw.getObjVal? "Invocation"
  let edge ← SierraInline.get (← array inv "branches") 0
  let results ← array edge "results"
  let mut positions : IdMap := {}
  let mut bindings : IdMap := {}
  let mut reused : IdSet := {}
  let mut size := 0
  for i in [f.start:f.stop] do
    let row ← SierraInline.get p.rows i
    positions := positions.insert i size
    if row.op.isSome then
      size := size + 1
    else
      if reusable p f i row.args then
        reused := reused.insert i
        for n in [:out.size] do
          bindings := bindings.insert (i - out.size + n) (← SierraInline.get out n)
      else
        size := size + out.size
      if i+1 < f.stop then size := size + 1
  return ⟨f, names, results, positions, bindings, reused, size, track⟩

private structure Plan where
  blocks : Std.HashMap Nat Block
  removed : IdSet

private def plan (p : Program) (cert : Json) : Except String Plan := do
  fields cert ["format", "sites"]
  unless (← cert.getObjVal? "format") == .str "hc-branches/v1" do
    throw "sierra-branches: unsupported certificate format"
  let mut blocks : Std.HashMap Nat Block := {}
  let mut removed : IdSet := {}
  let mut chosen : IdSet := {}
  let mut next := p.fresh
  let mut lower := 0
  for site in ← array cert "sites" do
    fields site ["call", "callee", "removed_stores", "track"]
    let track ← (← site.getObjVal? "track").getBool?
    let call ← nat site "call"
    let id ← nat site "callee"
    let cuts ← (← array site "removed_stores").mapM Json.getNat?
    unless lower ≤ call && !p.incoming.contains call do
      throw "sierra-branches: unordered or labelled call"
    let row ← SierraInline.get p.rows call
    let some op := row.op | throw "sierra-branches: site is a return"
    unless op.call == some id && p.uses[id]? == some 1 do
      throw "sierra-branches: expected the sole direct call"
    if chosen.contains id || chosen.contains row.owner || hasCycle p id then
      throw "sierra-branches: repeated, nested or recursive function"
    let some f := p.funcs[id]? | throw "sierra-branches: missing callee"
    let out ← fallthrough row
    let (names, fresh) ← mapping p f row.args out next
    checkStores p call row f cuts
    blocks := blocks.insert call (← layoutOf p f call names out track)
    for pos in cuts do removed := removed.insert pos
    chosen := (chosen.insert id).insert row.owner
    lower := call+1
    next := fresh
  return ⟨blocks, removed⟩

private def positions (p : Program) (layout : Plan) (size : Nat) : Except String IdMap := do
  let mut image : IdMap := {}
  let mut pos := 0
  for i in [:p.rows.size] do
    unless layout.removed.contains i do
      image := image.insert i pos
      if let some block := layout.blocks[i]? then
        pos := pos + block.size + (if block.track then 2 else 0)
      else
        pos := pos + 1
  unless pos == size do throw "sierra-branches: changed statement count"
  return image

-- A new invocation has one branch. Inserted stores fall through, while
-- inserted jumps bind no values and target the caller's continuation.
private def invocation (id : Json) (args : Array Json) (target : Json) (results : Array Json) : Json :=
  let edge := Json.mkObj [("target", target), ("results", .arr results)]
  let inv := Json.mkObj [("libfunc_id", id), ("args", .arr args), ("branches", .arr #[edge])]
  Json.mkObj [("Invocation", inv)]

private def clone (row : Json) (image names : IdMap) (binding : Option Nat) :
    Except String Json := do
  let moved ← relocate row image
  let inv ← moved.getObjVal? "Invocation"
  let args ← renameVars (← array inv "args") names
  let mut branches : Array Json := #[]
  for edge in ← array inv "branches" do
    let results ← array edge "results"
    let out ← match binding with
      | none => renameVars results names
      | some n => do
        let #[v] := results | throw "sierra-branches: malformed terminal store"
        let rebound ← replace v "id" (toJson n)
        pure (Json.arr #[rebound])
    branches := branches.push (← replace edge "results" out)
  let renamed ← replace inv "args" args
  replace moved "Invocation" (← replace renamed "branches" (.arr branches))

private def expect (dst : Array Json) (pos : Nat) (row : Json) : Except String Unit := do
  unless dst[pos]? == some row do throw s!"sierra-branches: statement {pos} differs"

-- All old return labels have an image. For the final empty return it
-- can be the continuation itself, including when reached by a branch.
private def checkBlock (p : Program) (ops : Table) (block : Block) (base resume : Nat)
    (dst : Array Json) : Except String Unit := do
  -- Track only the cloned region, with every return landing on the
  -- matching disable before control re-enters the old continuation.
  if block.track then
    let some start := ops.enable | throw "sierra-branches: missing enable_ap_tracking"
    let some stop := ops.disable | throw "sierra-branches: missing disable_ap_tracking"
    expect dst base (invocation start #[] (.str "Fallthrough") #[])
    expect dst (resume-1) (invocation stop #[] (.str "Fallthrough") #[])
  let base := if block.track then base+1 else base
  let resume := if block.track then resume-1 else resume
  unless base + block.size == resume do throw "sierra-branches: incorrect continuation"
  let mut image : IdMap := {}
  for (i, offset) in block.positions.toList do image := image.insert i (base + offset)
  let mut pos := base
  for i in [block.fn.start:block.fn.stop] do
    unless image[i]? == some pos do throw "sierra-branches: inconsistent local label"
    let row ← SierraInline.get p.raw i
    if let .ok values := row.getObjVal? "Return" then
      unless block.reused.contains i do
        let args ← (← renameVars (← values.getArr?) block.names).getArr?
        for j in [:block.fn.returns.size] do
          let ty ← SierraInline.get block.fn.returns j
          let some id := ops.stores[ty]? | throw s!"sierra-branches: no store_temp for type {ty}"
          let arg ← SierraInline.get args j
          let result ← SierraInline.get block.results j
          expect dst pos (invocation id #[arg] (.str "Fallthrough") #[result])
          pos := pos + 1
      if i+1 < block.fn.stop then
        let some id := ops.jump | throw "sierra-branches: missing jump declaration"
        let target := Json.mkObj [("Statement", toJson resume)]
        expect dst pos (invocation id #[] target #[])
        pos := pos + 1
    else
      expect dst pos (← clone row image block.names block.bindings[i]?)
      pos := pos + 1
  unless pos == resume do throw "sierra-branches: incorrect end of copied body"

private def checkRows (p : Program) (ops : Table) (layout : Plan) (image : IdMap)
    (dst : Array Json) : Except String Unit := do
  for i in [:p.rows.size] do
    if let some pos := image[i]? then
      if let some block := layout.blocks[i]? then
        let some resume := image[i+1]? | throw "sierra-branches: missing continuation"
        checkBlock p ops block pos resume dst
      else
        expect dst pos (← relocate (← SierraInline.get p.raw i) image)

/-- Reconstruct branching copies from the original Sierra program.
The certificate selects call and store sites only. All inserted labels,
exit bindings, declarations, and fresh variable IDs are derived here. -/
def check (old new cert : Json) : Except String String := do
  header new
  for key in ["type_declarations", "libfunc_declarations"] do
    unless (← old.getObjVal? key) == (← new.getObjVal? key) do
      throw s!"sierra-branches: changed {key}"
  let p ← SierraInline.parse old
  let ops ← table old
  let layout ← plan p cert
  let dst ← array new "statements"
  let image ← positions p layout dst.size
  checkFunctions old new image
  checkRows p ops layout image dst
  return s!"accepted: sierra-branches, {layout.blocks.size} sites, " ++
    s!"{layout.removed.size} argument stores removed, {p.funcs.size} functions retained, " ++
    "structural check only, gas balances and panic thresholds may change"

end HairyCairoChecker.Opt.SierraBranches
