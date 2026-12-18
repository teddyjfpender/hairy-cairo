import HairyCairoChecker.LirSierra.Placement
import HairyCairoChecker.LirSierra.System

/-! # Independent Lowered-to-Sierra replay

Read each source block once in control-flow order. An edge supplies the
precise set of remaining bindings and the newly produced tuple. The
fixed type of each original variable makes equality of live sets also
equality of layouts and numerical intervals. Every certificate row is
recomputed before comparison, including reasons and half-open ranges. -/

namespace HairyCairoChecker.LirSierra

open Lean (Json toJson)
open HairyCairoChecker.V1
open HairyCairoSpec.Core

private abbrev Live := Std.HashSet Nat
private abbrev Pending := Std.HashMap Nat Live

private def takeArgs (live : Live) (xs : List Nat) : Except String Live := do
  let mut rest := live
  for x in xs do
    unless rest.contains x do throw s!"LIR: use of dead or undefined variable {x}"
    rest := rest.erase x
  return rest

private def introduce (live : Live) (xs : List Nat) : Except String Live := do
  let mut next := live
  for x in xs do
    if next.contains x then throw s!"LIR: duplicate live result {x}"
    next := next.insert x
  return next

private def join (f : Body) (rank : Nat) (pending : Pending) (dest : Nat) (edge : Live) :
    Except String Pending := do
  let some j := f.rank[dest]? | throw s!"LIR: no destination block {dest}"
  unless rank < j do throw "LIR: backward control edge in linearized function"
  if let some before := pending[dest]? then
    if f.aligned.contains dest then throw "LIR: shared branch-alignment target"
    unless before.size == edge.size && before.toList.all edge.contains do
      throw s!"LIR: incoming bindings differ at block {dest}"
    return pending
  return pending.insert dest edge

private def reason : String → Option String
  | "store_temp" => some "materialize"
  | "store_local" => some "write-slot"
  | "alloc_local" => some "reserve-slot"
  | "finalize_locals" => some "seal-frame"
  | "rename" => some "rebind"
  | "dup" => some "share"
  | "drop" => some "release"
  | "snapshot_take" => some "snapshot"
  | "revoke_ap_tracking" => some "forget-ap"
  | "disable_ap_tracking" => some "suspend-ap"
  | "enable_ap_tracking" => some "resume-ap"
  | "branch_align" => some "match-target"
  | "jump" => some "nonadjacent-edge"
  | _ => none

private structure Stream where
  rows : Array SStmt := #[]
  positions : Array Lir.Position := #[]
  decisions : Array Json := #[]
  used : Nat := 0

private structure Here where
  tab : Table
  fn : Body
  block : Nat
  start : Nat

private def emit (loc : Here) (s : Stream) (row : SStmt) (name : String) : Stream :=
  let pc := s.rows.size
  let tag : Lir.Position := ⟨loc.fn.signature.id,loc.block,pc - loc.start,name⟩
  let decisions := match reason name with
    | none => s.decisions
    | some why => s.decisions.push (Json.mkObj
        [("at",toJson pc),("op",.str name),("reason",.str why)])
  { s with rows := s.rows.push row, positions := s.positions.push tag, decisions }

private def typesOf (f : Body) (ids : List Nat) : Except String (List Nat) :=
  ids.mapM fun slot => do return (← fetch f.vars.scope slot).typeId

private def invoke (loc : Here) (s : Stream) (op : Op) (args : List Nat)
    (edges : List (Option Nat × List Nat)) : Except String Stream := do
  let some id := loc.tab.libs[op]? | throw s!"LIR: undeclared operation {op.name}"
  unless id ≤ s.used do throw s!"LIR: declaration order for {op.name}"
  let inputs ← loc.fn.vars.resolve args
  let branches ← edges.mapM fun (dst,outputs) => do
    return (⟨dst,← loc.fn.vars.resolve outputs⟩ : SBranch)
  let inputTypes ← typesOf loc.fn inputs
  let outputTypes ← branches.mapM fun b => typesOf loc.fn b.results
  specialize loc.tab op inputTypes outputTypes
  return emit loc {s with used := max s.used (id+1)} (.invoke id inputs branches) op.name

private def finishBlock (loc : Here) (s : Stream) (rank : Nat) (pending : Pending)
    (live : Live) (last : End) : Except String (Stream × Pending) := do
  match last with
  | .ret args =>
    let ids ← loc.fn.vars.resolve args
    unless (← takeArgs live ids).isEmpty do throw "LIR: undropped values at return"
    unless (← typesOf loc.fn ids) == loc.fn.signature.rets do throw "LIR: return type mismatch"
    return (emit loc s (.ret ids) "return",pending)
  | .goto dest =>
    let pending ← join loc.fn rank pending dest live
    if loc.fn.rank[dest]? == some (rank+1) then return (s,pending)
    let some pc := loc.fn.starts[dest]? | throw "LIR: missing goto target"
    let s ← invoke loc s ⟨"jump",[]⟩ [] [(some pc,[])]
    return (s,pending)
  | .branch op args arms =>
    let rest ← takeArgs live (← loc.fn.vars.resolve args)
    let mut pending := pending
    let mut edges := #[]
    for a in arms do
      let some pc := loc.fn.starts[a.dest]? | throw "LIR: missing match target"
      if edges.isEmpty then
        unless loc.fn.rank[a.dest]? == some (rank+1) && pc == s.rows.size+1 do
          throw "LIR: first arm is not a fallthrough"
      let edge ← introduce rest (← loc.fn.vars.resolve a.outputs)
      pending ← join loc.fn rank pending a.dest edge
      edges := edges.push (if edges.isEmpty then none else some pc,a.outputs)
    let s ← invoke loc s op args edges.toList
    return (s,pending)

private def emitFunction (t : Table) (f : Body) (init : Stream) (cert : Json) :
    Except String Stream := do
  let first ← fetch f.blocks 0
  let entry ← introduce {} (f.signature.params.map (·.1))
  let mut pending : Pending := ({} : Pending).insert first.id entry
  let mut stream := init
  let mut ranges := #[]
  for block in f.blocks, i in [0:f.blocks.size] do
    let start := stream.rows.size
    unless f.starts[block.id]? == some start do throw "LIR: uncovered block"
    let loc := Here.mk t f block.id start
    let some incoming := pending[block.id]? | throw s!"LIR: unreachable block {block.id}"
    pending := pending.erase block.id
    let mut live := incoming
    stream := {stream with decisions := #[]}
    if f.aligned.contains block.id then
      stream ← invoke loc stream ⟨"branch_align",[]⟩ [] [(none,[])]
    for row in block.body do
      let args ← f.vars.resolve row.inputs
      let outs ← f.vars.resolve row.outputs
      live ← introduce (← takeArgs live args) outs
      stream ← invoke loc stream row.op row.inputs [(none,row.outputs)]
    let (next,succs) ← finishBlock loc stream i pending live block.last
    pending := succs
    stream := next
    ranges := ranges.push (Json.mkObj [("id",toJson block.id),("start",toJson start),
      ("stop",toJson stream.rows.size),("decisions",.arr stream.decisions)])
  unless pending.isEmpty do throw "LIR: unconsumed control edge"
  let actual := Json.mkObj [("id",toJson f.signature.id),("variables",f.vars.pairs),
      ("blocks",.arr ranges)]
  unless cert == actual do throw s!"LIR: incorrect maps or placement decisions at function {f.signature.id}"
  return stream

/-- A block elaboration, before comparison to any supplied Sierra instruction. -/
structure Elaboration where
  /-- Source positions and typed names. -/
  layout : Lir.Layout
  /-- Reconstructed complete instruction stream. -/
  rows : Array SStmt
  /-- Reconstructed signatures and entries. -/
  functions : List SFunc
  /-- Number of source blocks including zero-width fallthrough blocks. -/
  blockCount : Nat
  /-- Validated compiler version. -/
  upstream : Upstream
  /-- Source-selected metering flag. -/
  metered : Bool

/-- Elaborate the supplied LIR against the concrete declaration vocabulary.
Neither the candidate statement stream nor the certificate's block ranges
or variable maps are used to construct instructions. -/
def replay (p : Sierra) (source target cert : Json) (lirHash sierraHash : String) :
    Except String Elaboration := do
  certFields source "LIR" ["format","upstream","metered","types","functions"]
  certFields cert "LIR certificate" ["format","upstream","metered","lir_sha256","sierra_sha256","functions"]
  unless (← source.getObjValAs? String "format") == "hc-lir/placed/v1" &&
      (← cert.getObjValAs? String "format") == "hc-cert/lir-sierra/v1" do throw "LIR: format mismatch"
  let profile ← Upstream.parse source
  profile.require cert "LIR"
  let gas ← source.getObjValAs? Bool "metered"
  unless (← cert.getObjValAs? Bool "metered") == gas do throw "LIR: gas profile mismatch"
  unless (← cert.getObjValAs? String "lir_sha256") == lirHash &&
      (← cert.getObjValAs? String "sierra_sha256") == sierraHash do throw "LIR: artifact digest mismatch"
  let tab ← declarations p source target profile
  verifyIntervals tab
  verifyRegistry p
  let src ← getList source "functions"
  let dst ← getList target "funcs"
  let proofs ← getList cert "functions"
  unless !src.isEmpty && src.length == dst.length && src.length == proofs.length do
    throw "LIR: unmatched function table"
  let mut stream : Stream := {}
  let mut scopes := #[]
  let mut signatures := #[]
  let mut bodies := #[]
  let mut blocks := 0
  for j in src, f in dst, c in proofs do
    let fn ← body tab j f signatures.size stream.rows.size
    stream ← emitFunction tab fn stream c
    bodies := bodies.push fn
    scopes := scopes.push fn.vars.scope
    signatures := signatures.push fn.signature
    blocks := blocks + fn.blocks.size
  unless stream.used == tab.libs.size do throw "LIR: unreferenced operation"
  checkPlacement tab bodies
  return ⟨⟨stream.positions,scopes⟩,stream.rows,signatures.toList,blocks,profile,gas⟩

end HairyCairoChecker.LirSierra
