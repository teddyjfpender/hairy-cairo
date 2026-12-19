import HairyCairoChecker.Opt.SierraInline

/-! # Reuse of a Pedersen-derived storage base address

On a typed Sierra input, two identical Pedersen argument pairs yield
the same felt and hence the same storage base address. The original
first hash and address conversion are retained. Instead of carrying
a duplicate of the first felt input, carry the converted address.
On every path either drop it or use it in place of the second hash
and conversion. The latter's builtin arguments pass through unchanged.

Check the source pattern, every intervening edge and binding, identity
of the remaining program, and the complete output layout. This is a
structural check for repriced Sierra. It assumes deterministic upstream
builtin semantics and a separately checked source program. It does not
promise identical gas balances, panic thresholds or builtin counters.
-/

namespace HairyCairoChecker.Opt.SierraHash

open Lean (Json toJson)
open HairyCairoChecker.Opt.SierraInline

private structure Long where
  id : Json
  name : String
  args : Array Json

private structure Table where
  types : Std.HashMap Nat Long
  ops : Std.HashMap Nat Long
  order : Array Long
  felt : Nat
  contract : Nat
  address : Nat
  pedersen : Nat
  rc : Nat

private def readLong (decl : Json) : Except String Long := do
  let id ← decl.getObjVal? "id"
  let long ← decl.getObjVal? "long_id"
  let name ← (← long.getObjVal? "generic_id").getStr?
  return ⟨id, name, ← array long "generic_args"⟩

private def table (doc : Json) : Except String Table := do
  let mut types : Std.HashMap Nat Long := {}
  let mut ops : Std.HashMap Nat Long := {}
  let mut order : Array Long := #[]
  let mut primitives : Std.HashMap String Nat := {}
  for js in ← array doc "type_declarations" do
    let d ← readLong js
    let id ← identifier d.id
    types := types.insert id d
    if d.args.isEmpty && !primitives.contains d.name then
      primitives := primitives.insert d.name id
  for js in ← array doc "libfunc_declarations" do
    let d ← readLong js
    ops := ops.insert (← identifier d.id) d
    order := order.push d
  let some felt := primitives["felt252"]? | throw "sierra-hash: missing felt252"
  let some contract := primitives["ContractAddress"]? | throw "sierra-hash: missing ContractAddress"
  let some address := primitives["StorageBaseAddress"]? | throw "sierra-hash: missing StorageBaseAddress"
  let some pedersen := primitives["Pedersen"]? | throw "sierra-hash: missing Pedersen"
  let some rc := primitives["RangeCheck"]? | throw "sierra-hash: missing RangeCheck"
  return ⟨types, ops, order, felt, contract, address, pedersen, rc⟩

private def typeId (j : Json) : Except String Nat := do
  fields j ["Type"]
  identifier (← j.getObjVal? "Type")

private def singleType (d : Long) : Except String Nat := do
  let #[arg] := d.args | throw s!"sierra-hash: expected a single type for {d.name}"
  typeId arg

private def invocation (p : Program) (pc : Nat) : Except String Json := do
  (← SierraInline.get p.raw pc).getObjVal? "Invocation"

private def opAt (p : Program) (t : Table) (pc : Nat) : Except String Long := do
  let inv ← invocation p pc
  let id ← identifier (← inv.getObjVal? "libfunc_id")
  let some op := t.ops[id]? | throw s!"sierra-hash: missing libfunc at {pc}"
  return op

-- Bind newly emitted operations to the first exact concrete declaration.
private def generated (t : Table) (name : String) (ty : Nat) : Except String Json := do
  for d in t.order do
    if d.name == name && (singleType d).toOption == some ty then return d.id
  throw s!"sierra-hash: missing {name} for type {ty}"

private def inputs (p : Program) (pc : Nat) : Except String (Array Nat) := do
  return (← SierraInline.get p.rows pc).args

private def step (p : Program) (t : Table) (pc : Nat) (name : String) (ty : Option Nat)
    (args : Array Nat) : Except String (Array Nat) := do
  let row ← SierraInline.get p.rows pc
  let op ← opAt p t pc
  unless op.name == name && row.args == args do
    throw s!"sierra-hash: wrong {name} or arguments at {pc}"
  match ty with
  | none => unless op.args.isEmpty do throw s!"sierra-hash: unexpected generic at {pc}"
  | some id =>
    unless (← singleType op) == id do throw s!"sierra-hash: wrong type at {pc}"
  fallthrough row

-- Check the typed wrapper and constant tree. No particular address,
-- literal, user type hash, or variable debug name is required.
private def wrapper (p : Program) (t : Table) (m : Nat) : Except String (Nat × Nat) := do
  let c ← singleType (← opAt p t (m-7))
  let ty ← singleType (← opAt p t (m-6))
  let some st := t.types[ty]? | throw "sierra-hash: missing wrapper"
  let #[tag, member] := st.args | throw "sierra-hash: expected one-field struct"
  fields tag ["UserType"]
  unless st.name == "Struct" && (← typeId member) == t.felt do
    throw "sierra-hash: wrapper is not a felt struct"
  let some outer := t.types[c]? | throw "sierra-hash: missing wrapped constant"
  let #[obj, child] := outer.args | throw "sierra-hash: expected a wrapped constant"
  unless outer.name == "Const" && (← typeId obj) == ty do
    throw "sierra-hash: wrong constant type"
  let childId ← typeId child
  let some inner := t.types[childId]? | throw "sierra-hash: missing inner constant"
  let #[base, n] := inner.args | throw "sierra-hash: expected a felt constant"
  fields n ["Value"]
  unless inner.name == "Const" && (← typeId base) == t.felt do
    throw "sierra-hash: wrong inner constant type"
  return (c, ty)

private structure Carrier where
  key : Nat
  base : Nat
  cursor : Nat

private def distinct (ids : Array Nat) : Except String Unit := do
  let mut seen : IdSet := {}
  for id in ids do
    if seen.contains id then throw "sierra-hash: aliased template variables"
    seen := seen.insert id

-- The first operation in either template can be a branch destination.
-- Interior targets would let execution bypass binding checks.
private def template (p : Program) (t : Table) (m n : Nat) : Except String Carrier := do
  unless 9 ≤ m && m + 6 ≤ n && n + 2 < p.rows.size do
    throw "sierra-hash: invalid or overlapping hash templates"
  let first ← SierraInline.get p.rows (m-9)
  let last ← SierraInline.get p.rows (n+2)
  unless first.owner == last.owner do throw "sierra-hash: template crosses a function"
  for i in [m-8:m+3] do
    if p.incoming.contains i then throw "sierra-hash: labelled first template interior"
  for i in [n-2:n+3] do
    if p.incoming.contains i then throw "sierra-hash: labelled second template interior"
  let (constant, ty) ← wrapper p t m
  let #[x] ← inputs p (m-9) | throw "sierra-hash: expected contract argument"
  let #[x1, a] ← step p t (m-9) "dup" (some t.contract) #[x]
    | throw "sierra-hash: bad key duplication"
  let #[v] ← step p t (m-8) "contract_address_to_felt252" none #[a]
    | throw "sierra-hash: bad key conversion"
  let #[k] ← step p t (m-7) "const_as_immediate" (some constant) #[]
    | throw "sierra-hash: bad constant"
  let #[u, w] ← step p t (m-6) "snapshot_take" (some ty) #[k]
    | throw "sierra-hash: bad snapshot"
  let #[] ← step p t (m-5) "drop" (some ty) #[u] | throw "sierra-hash: bad wrapper drop"
  let #[field] ← step p t (m-4) "struct_deconstruct" (some ty) #[w]
    | throw "sierra-hash: bad wrapper deconstruction"
  let #[b] ← step p t (m-3) "rename" (some t.felt) #[field] | throw "sierra-hash: bad rename"
  let #[b1, c] ← step p t (m-2) "dup" (some t.felt) #[b] | throw "sierra-hash: bad felt dup"
  let #[c1] ← step p t (m-1) "store_temp" (some t.felt) #[c] | throw "sierra-hash: bad felt store"
  let #[cursor, _, _] ← inputs p m | throw "sierra-hash: missing Pedersen cursor"
  let #[p1, h] ← step p t m "pedersen" none #[cursor, c, v] | throw "sierra-hash: bad hash"
  let #[h1] ← step p t (m+1) "store_temp" (some t.felt) #[h] | throw "sierra-hash: bad hash store"
  let #[rc, _] ← inputs p (m+2) | throw "sierra-hash: missing range check"
  let #[rc1, s] ← step p t (m+2) "storage_base_address_from_felt252" none #[rc, h]
    | throw "sierra-hash: bad conversion"
  let #[x2, a2] ← step p t (n-3) "dup" (some t.contract) #[x]
    | throw "sierra-hash: bad second key duplication"
  let #[v2] ← step p t (n-2) "contract_address_to_felt252" none #[a2]
    | throw "sierra-hash: bad second key conversion"
  let #[b2] ← step p t (n-1) "store_temp" (some t.felt) #[b]
    | throw "sierra-hash: bad second input store"
  let #[p2, h2] ← step p t n "pedersen" none #[p1, b, v2] | throw "sierra-hash: bad second hash"
  let #[h3] ← step p t (n+1) "store_temp" (some t.felt) #[h2]
    | throw "sierra-hash: bad second hash store"
  let #[rc2, _] ← inputs p (n+2) | throw "sierra-hash: missing second range check"
  let #[rc3, s2] ← step p t (n+2) "storage_base_address_from_felt252" none #[rc2, h2]
    | throw "sierra-hash: bad second conversion"
  unless x1 == x && x2 == x && b1 == b && b2 == b && c1 == c && h1 == h && h3 == h2 do
    throw "sierra-hash: unexpected changing store or dup binder"
  distinct #[x, a, v, k, u, w, field, b, c, cursor, p1, h, rc, rc1, s,
             a2, v2, p2, h2, rc2, rc3, s2]
  return ⟨x, b, p1⟩

private abbrev States := Std.HashMap Nat IdSet

-- Replay complete source liveness, including both sides of joins and
-- any loop outside the protected region. At most one new state per
-- row is enqueued. A different incoming live set is an error.
private def liveness (p : Program) (f : Fn) : Except String States := do
  let mut initial : IdSet := {}
  for id in f.params do initial := initial.insert id
  let mut states : States := {}
  states := states.insert f.start initial
  let mut work := [f.start]
  for _ in [f.start:f.stop] do
    let pc :: tail := work | break
    work := tail
    let some live := states[pc]? | throw "sierra-hash: missing liveness state"
    let row ← SierraInline.get p.rows pc
    let mut rest := live
    for id in row.args do
      unless rest.contains id do throw s!"sierra-hash: invalid variable use at {pc}"
      rest := rest.erase id
    if row.op.isNone && !rest.isEmpty then throw s!"sierra-hash: live variable at return {pc}"
    for edge in row.edges do
      let dest := edge.target.getD (pc+1)
      let mut after := rest
      for id in edge.results do
        if after.contains id then throw s!"sierra-hash: live variable overwritten at {pc}"
        after := after.insert id
      if let some known := states[dest]? then
        unless known.size == after.size && after.toList.all (fun id => known.contains id) do
          throw s!"sierra-hash: incompatible live bindings at join {dest}"
      else
        states := states.insert dest after
        work := dest :: work
  unless work.isEmpty do throw "sierra-hash: incomplete liveness traversal"
  return states

private def dropAt (p : Program) (t : Table) (pc ty id : Nat) : Except String Unit := do
  let #[] ← step p t pc "drop" (some ty) #[id] | throw "sierra-hash: unexpected drop output"
  return ()

private def touches (v : Carrier) (id : Nat) : Bool :=
  id == v.base || id == v.key || id == v.cursor

-- Starting just after the first address conversion, follow both
-- explicit and fallthrough edges. The only terminals are typed drops
-- of b and the start of the second template, with x still live there.
-- The entire active subgraph must be closed under predecessor edges.
private def region (p : Program) (t : Table) (f : Fn) (states : States) (v : Carrier)
    (m n : Nat) (drops : Array Nat) : Except String IdSet := do
  unless states.contains (m-9) do throw "sierra-hash: unreachable first template"
  let mut active : Std.HashMap Nat Bool := {}
  active := active.insert (m+3) true
  let mut interior : IdSet := {}
  let mut checked : IdSet := {}
  let mut exits := #[]
  for i in [m-9:m+3] do checked := checked.insert i
  for i in [n-3:n+3] do checked := checked.insert i
  for pc in [m+3:f.stop] do
    let some alive := active[pc]? | continue
    let some live := states[pc]? | throw "sierra-hash: unreachable active row"
    unless live.contains v.base && live.contains v.cursor && live.contains v.key == alive do
      throw s!"sierra-hash: lost saved operands at {pc}"
    if pc == n-3 then
      unless alive do throw "sierra-hash: key dropped before reuse"
      continue
    if checked.contains pc then throw "sierra-hash: active edge bypasses second template entry"
    checked := checked.insert pc
    let row ← SierraInline.get p.rows pc
    let some op := row.op | throw "sierra-hash: carrier returned without reuse or drop"
    if op.name == "drop" && row.args == #[v.base] then
      dropAt p t pc t.felt v.base
      exits := exits.push pc
      continue
    let mut nextAlive := alive
    if op.name == "drop" && row.args == #[v.key] && alive then
      dropAt p t pc t.contract v.key
      nextAlive := false
    else if row.args.any (touches v) then
      throw s!"sierra-hash: other use of a protected binding at {pc}"
    if row.edges.isEmpty then throw "sierra-hash: active path without a successor"
    interior := interior.insert pc
    for edge in row.edges do
      if edge.results.any (touches v) then
        throw s!"sierra-hash: reassigned protected binding at {pc}"
      let dest := edge.target.getD (pc+1)
      unless pc < dest && dest < f.stop do throw "sierra-hash: non-forward active edge"
      if let some known := active[dest]? then
        unless known == nextAlive do throw s!"sierra-hash: key liveness differs at join {dest}"
      active := active.insert dest nextAlive
  unless active[n-3]? == some true && exits == drops do
    throw "sierra-hash: unreachable reuse or incorrect carrier drop list"
  for pc in [f.start:f.stop] do
    let row ← SierraInline.get p.rows pc
    for edge in row.edges do
      let dest := edge.target.getD (pc+1)
      if active.contains dest && !interior.contains pc && !(pc == m+2 && dest == m+3) then
        throw s!"sierra-hash: outside predecessor {pc} bypasses saved address at {dest}"
  return checked

private abbrev Rewrites := Std.HashMap Nat (Array Json)

private def originalVar (p : Program) (pc : Nat) (output : Bool) (index : Nat) :
    Except String Json := do
  let inv ← invocation p pc
  if output then
    let #[edge] ← array inv "branches" | throw "sierra-hash: expected single branch"
    return ← SierraInline.get (← array edge "results") index
  SierraInline.get (← array inv "args") index

private def emit (id : Json) (arg : Json) (results : Array Json) : Json :=
  let branch := Json.mkObj [("target", .str "Fallthrough"), ("results", .arr results)]
  let inv := Json.mkObj [("libfunc_id", id), ("args", .arr #[arg]), ("branches", .arr #[branch])]
  Json.mkObj [("Invocation", inv)]

private def change (p : Program) (pc : Nat) (key : String) (value : Json) : Except String Json := do
  let inv ← replace (← invocation p pc) key value
  replace (← SierraInline.get p.raw pc) "Invocation" inv

-- An empty image deletes the row. The first instruction of a replacement
-- receives its old label. Preserve all debug-name objects as specified,
-- changing just the numeric ID of the first retained store's input.
private def rewrite (p : Program) (t : Table) (m n : Nat) (drops : Array Nat)
    (prior : Rewrites) : Except String Rewrites := do
  let b ← originalVar p (m-2) false 0
  let c ← originalVar p (m-1) false 0
  let s ← originalVar p (m+2) true 1
  let mut out := prior.insert (m-2) #[]
  let arg ← replace c "id" (← b.getObjVal? "id")
  out := out.insert (m-1) #[← change p (m-1) "args" (.arr #[arg])]
  let duplicate := emit (← generated t "dup" t.address) s #[s, b]
  out := out.insert (m+2) #[← SierraInline.get p.raw (m+2), duplicate]
  if !drops.isEmpty then
    let dropId ← generated t "drop" t.address
    for pc in drops do out := out.insert pc #[← change p pc "libfunc_id" dropId]
  let pedersen := emit (← generated t "store_temp" t.pedersen)
    (← originalVar p n false 0) #[← originalVar p n true 0]
  let rc := emit (← generated t "store_temp" t.rc)
    (← originalVar p (n+2) false 0) #[← originalVar p (n+2) true 0]
  let reuse := emit (← generated t "rename" t.address) b #[← originalVar p (n+2) true 1]
  out := out.insert (n-3) #[pedersen, rc, reuse]
  for i in [n-2:n+3] do out := out.insert i #[]
  return out

private def plan (p : Program) (t : Table) (sites : Array Json) : Except String Rewrites := do
  let mut edits : Rewrites := {}
  let mut used : IdSet := {}
  let mut lower := 0
  let mut cache : Std.HashMap Nat States := {}
  for site in sites do
    fields site ["first", "second", "drops"]
    let m ← nat site "first"
    let n ← nat site "second"
    let drops ← (← array site "drops").mapM Json.getNat?
    unless lower ≤ m do throw "sierra-hash: unordered or repeated first hash"
    let v ← template p t m n
    let owner := (← SierraInline.get p.rows m).owner
    let some f := p.funcs[owner]? | throw "sierra-hash: missing caller"
    let states ← match cache[owner]? with
      | some old => pure old
      | none => liveness p f
    cache := cache.insert owner states
    let protectedRows ← region p t f states v m n drops
    for pc in protectedRows.toList do
      if used.contains pc then throw s!"sierra-hash: overlapping sites at {pc}"
      used := used.insert pc
    edits ← rewrite p t m n drops edits
    lower := m + 1
  return edits

private def positions (p : Program) (edits : Rewrites) (size : Nat) : Except String IdMap := do
  let mut image : IdMap := {}
  let mut pos := 0
  for pc in [:p.raw.size] do
    let count := match edits[pc]? with
      | none => 1
      | some rows => rows.size
    if count > 0 then image := image.insert pc pos
    pos := pos + count
  unless pos == size do throw "sierra-hash: wrong output length"
  return image

private def checkRows (p : Program) (edits : Rewrites) (image : IdMap)
    (output : Array Json) : Except String Unit := do
  for pc in [:p.raw.size] do
    if let some pos := image[pc]? then
      if let some rows := edits[pc]? then
        -- All replacements are single-fallthrough invocations.
        for j in [:rows.size] do
          unless output[pos+j]? == rows[j]? do
            throw s!"sierra-hash: incorrect replacement at source {pc}, offset {j}"
      else
        let moved ← relocate (← SierraInline.get p.raw pc) image
        unless output[pos]? == some moved do
          throw s!"sierra-hash: retained statement {pc} changed"

/-- Independently verify reuse of selected storage-address hashes. The
certificate supplies only the paired source indices and carrier drops.
All variable IDs, declaration references and entry labels come from
the original Sierra program. -/
def check (old new cert : Json) : Except String String := do
  fields cert ["format", "sites"]
  unless (← cert.getObjVal? "format") == .str "hc-hash-cse/v1" do
    throw "sierra-hash: unsupported certificate format"
  let sites ← array cert "sites"
  header new
  for key in ["type_declarations", "libfunc_declarations"] do
    unless (← old.getObjVal? key) == (← new.getObjVal? key) do
      throw s!"sierra-hash: changed {key}"
  let p ← SierraInline.parse old
  let edits ← if sites.isEmpty then
      pure ({} : Rewrites)
    else do
      plan p (← table old) sites
  let output ← array new "statements"
  let image ← positions p edits output.size
  checkFunctions old new image
  checkRows p edits image output
  return s!"accepted: sierra-hash, {sites.size} sites, " ++
    "structural check only, gas balances, panic thresholds and builtin counters may change"

end HairyCairoChecker.Opt.SierraHash
