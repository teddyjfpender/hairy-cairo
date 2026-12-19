import HairyCairoChecker.Opt.Schedule
import HairyCairoChecker.Opt.Constants
import HairyCairoChecker.Opt.Traces
import HairyCairoChecker.Opt.So
import HairyCairoChecker.Opt.Rewrite
import HairyCairoSpec.Opt.Compact
import HairyCairoSpec.Opt.Direct

/-! # Checked superoptimizer

Each function is either unchanged apart from relocation, a validated
loop simulation with identity state map, or an exact packing of adjacent
stack advances. In particular a branch into the second instruction of
a pair prevents fusion. No external program path is read from the claim. -/

namespace HairyCairoChecker.Opt.Superopt

open Lean (Json toJson)
open Rewrite

private def allocation (offset : Int) : Json :=
  Json.mkObj [("AllocSegment",Json.mkObj [("dst",Json.mkObj [
    ("register",Json.str "AP"), ("offset",toJson offset)])])]

private def fuse (a b : Ins) : Option Ins := do
  guard (!a.incAp && !b.incAp)
  let .addAp (.imm n) := b.body | none
  match a.body with
  | .addAp (.imm m) =>
    guard (0 < m && 0 < n && m+n ≤ 32767)
    guard (a.hints.isEmpty || (m == 1 && a.hints == [allocation 0]))
    guard (b.hints.isEmpty || (n == 1 && b.hints == [allocation 0]))
    let hints := a.hints ++ if b.hints.isEmpty then [] else [allocation m]
    return ⟨.addAp (.imm (m+n)), false, hints⟩
  | .assert .. =>
    guard (n == 1 && a.hints.isEmpty && b.hints.isEmpty)
    return {a with incAp := true}
  | _ => none

private abbrev Block := List (Nat × Ins)

private def code (d : Doc) (f : Fn) : Block :=
  let (_, stop) := d.range f
  d.code.toList.filter fun (pc,_) => f.entry ≤ pc && pc < stop

private def targets (xs : Block) : List Nat :=
  xs.filterMap fun (pc,i) => match i.body with
    | .jump (.imm k) true | .jnz (.imm k) _ | .call (.imm k) true => some (pc + k).toNat
    | _ => none

private def packed (incoming : List Nat) : Block → Block
  | [] => []
  | [a] => [a]
  | (pc,a) :: (q,b) :: xs =>
    match if incoming.contains q then none else fuse a b with
    | some merged => (pc,merged) :: packed incoming xs
    | none => (pc,a) :: packed incoming ((q,b)::xs)

private def relocate (a b : Doc) (mapPC : List (Nat × Nat)) (pc newPC : Nat) (i : Ins) :
    Except String Ins := do
  let branch := fun (k : Int) => do
    let some dst := mapPC.lookup (pc+k).toNat | throw "branch outside surviving block"
    pure (DoI.imm ((dst : Int)-newPC))
  match i.body with
  | .jump (.imm k) true => return {i with body := .jump (← branch k) true}
  | .jnz (.imm k) c => return {i with body := .jnz (← branch k) c}
  | .call (.imm k) true =>
    let some fn := a.fnAt? (pc+k).toNat | throw "call to non-entry"
    let some dst := b.fnNamed? fn.name | throw "missing callee"
    return {i with body := .call (.imm ((dst.entry : Int)-newPC)) true}
  | .call .. | .jump .. | .jnz .. => throw "unsupported control transfer"
  | _ => return i

private def checkPack (a b : Doc) (f g : Fn) : Except String Unit := do
  let old := code a f
  let expected := packed (targets old) old
  let got := code b g
  unless expected.length < old.length && expected.length == got.length do throw "not a compact block"
  -- Parsed instruction sizes determine the new PCs. Check every operand,
  -- hint and size against the original, adjusting control transfers only.
  let mapPC := (expected.map Prod.fst).zip (got.map Prod.fst)
  for ((pc,i),(q,j)) in expected.zip got do
    unless same (← relocate a b mapPC pc q i) j do throw s!"different instruction at {q}"

private def backEdge (d : Doc) (f : Fn) (cut : Nat) : Bool :=
  (code d f).any fun (pc,i) =>
    match i.body with
    | .jump (.imm k) true | .jnz (.imm k) _ => k < 0 && (pc+k : Int) == cut
    | _ => false

-- A call to the runner's trailing ret saves pc+2. The paired
-- assertion adds the distance from that return address to the table.
private def costPointer (size pc : Nat) : Ins :=
  ⟨.assert ⟨.ap,0⟩ (.bin false ⟨.ap,-1⟩ (.imm ((size : Int) + 1 - pc))), true, []⟩

private def gasSites (p : V1.Sierra) (starts : Array Nat) : Std.HashSet Nat := Id.run do
  let ids := Std.HashSet.ofList (p.libfuncs.filterMap fun (id,d) =>
    if ["withdraw_gas", "redeposit_gas", "get_unspent_gas", "get_builtin_costs"].contains d.generic
      then some id else none)
  let mut sites : Std.HashSet Nat := {}
  for n in [:p.stmts.size] do
    let some (.invoke id ..) := p.stmts[n]? | continue
    let some pc := starts[n]? | continue
    if ids.contains id then sites := sites.insert pc
  return sites

-- Only a hint-free unconditional jump with no AP effect can be
-- bypassed. Retain its code for other entries, and never chase cycles.
private def thread (a : Doc) (pc : Nat) (k : Int) : Int :=
  let via := ((pc : Int) + k).toNat
  match a.at? via with
  | some ⟨.jump (.imm j) true, false, []⟩ =>
    if via != pc && j != 0 && k+j != 0 then k+j else k
  | _ => k

private def direct (a : Doc) (pc : Nat) (i : Ins) : Ins :=
  match i.body with
  | .jump (.imm k) true => {i with body := .jump (.imm (thread a pc k)) true}
  | .jnz (.imm k) c => {i with body := .jnz (.imm (thread a pc k)) c}
  | _ => i

private def fallthrough (i : Ins) : Bool :=
  match i.body with
  | .jump (.imm k) true => k == 2 && !i.incAp && i.hints.isEmpty
  | _ => false

-- The entire metered layout is deterministic. The proposed witness
-- selects no targets, values, register mappings or slices of the code.
private def checkLayout (tail : Constants.Tail) (scheduled reorder : Bool) (p : V1.Sierra) (starts : Array Nat) (a b : Doc)
    (names : List String) : Except String Unit := do
  let mut entries : Std.HashMap Nat (Nat × String) := {}
  let mut incoming : Std.HashSet Nat := {}
  for (f,g) in a.fns.zip b.fns do
    entries := entries.insert f.entry (g.entry,f.name)
    incoming := incoming.insert f.entry
  let gas := gasSites p starts
  let mut pointers : Std.HashMap Nat Nat := {}
  let mut owners : Std.HashMap Nat Nat := {}
  let mut owner := 0
  for (pc,i) in a.code do
    if entries.contains pc then owner := pc
    owners := owners.insert pc owner
    match i.body with
    | .jump (.imm k) true | .jnz (.imm k) _ =>
      incoming := incoming.insert ((pc : Int)+k).toNat
    | .call (.imm k) true =>
      let target := ((pc : Int)+k).toNat
      if target ≥ a.size then
        unless i.hints.isEmpty do throw "unexpected hint on segment call"
        if tail.locals.contains pc then
          unless target == a.size + tail.size do throw "invalid local box footer"
        else
          let (base, off) ← match tail.boxes[pc]? with
            | some pair => pure pair
            | none => do
              unless gas.contains pc do throw "unexpected segment call"
              pure (tail.size, tail.size)
          unless target == a.size + base do throw "wrong segment return"
          let some addr := a.at? (pc+2) | throw "missing segment pointer"
          unless same addr (costPointer (a.size + off) (pc+2)) do throw "invalid segment pointer"
          pointers := pointers.insert (pc+2) off
      else unless entries.contains target do throw "non-entry call"
    | .call .. | .jump .. | .jnz .. => throw "unsupported metered control flow"
    | _ => pure ()
  for (pc, _) in tail.boxes do
    unless pointers.contains (pc+2) do throw "missing constant access"
  for (addr, _) in pointers do
    if incoming.contains addr then throw "control enters builtin pointer pair"
  let mut changed : Std.HashSet String := {}
  let mut pcs : Std.HashMap Nat Nat := {}
  let mut stream : Array (Nat × Ins) := #[]
  let mut skip := false
  let mut name := ""
  for idx in [:a.code.size] do
    if skip then
      skip := false
      continue
    let some (pc,i) := a.code[idx]? | throw "lost original instruction"
    if let some (_,label) := entries[pc]? then name := label
    match i.body with
    | .jump (.imm k) true | .jnz (.imm k) _ =>
      unless owners[pc]? == owners[((pc : Int)+k).toNat]? do throw "branch across functions"
    | _ => pure ()
    if fallthrough i && !incoming.contains pc then
      changed := changed.insert name
      continue
    let fused : Option Ins := do
      let (next,j) ← a.code[idx+1]?
      guard (!incoming.contains next)
      fuse i j
    let kept := fused.getD (direct a pc i)
    if !same kept i then changed := changed.insert name
    skip := fused.isSome
    stream := stream.push (pc,kept)
  if scheduled then
    let (next,edits) := Schedule.pack incoming stream
    for pc in edits do
      let some start := owners[pc]? | throw "lost scheduled owner"
      let some (_,label) := entries[start]? | throw "missing scheduled function"
      changed := changed.insert label
    stream := next
  if reorder then
    let starts := Std.HashSet.ofList (a.fns.map (·.entry))
    let (next,edits) := Traces.arrange incoming starts stream
    for pc in edits do
      let some start := owners[pc]? | throw "lost reordered owner"
      let some (_,label) := entries[start]? | throw "missing reordered function"
      changed := changed.insert label
    stream := next
  for idx in [:stream.size] do
    let some (pc,_) := stream[idx]? | throw "lost scheduled instruction"
    let some (q,_) := b.code[idx]? | throw "short metered layout"
    if let some (entry,_) := entries[pc]? then
      unless q == entry do throw "different metered entry"
    pcs := pcs.insert pc q
  unless stream.size == b.code.size && (a.fns.filterMap fun f =>
      if changed.contains f.name then some f.name else none) == names do
    throw "different metered layout or changed function list"
  for idx in [:stream.size] do
    let some (pc,i) := stream[idx]? | throw "missing layout instruction"
    let some (q,j) := b.code[idx]? | throw "missing proposed instruction"
    let offset := fun (k : Int) => do
      let some dst := pcs[((pc : Int) + k).toNat]? | throw "missing metered destination"
      pure (DoI.imm ((dst : Int)-q))
    let expected ← if let some off := pointers[pc]? then pure (costPointer (b.size + off) q) else
      match i.body with
      | .jump (.imm k) true => pure {i with body := .jump (← offset k) true}
      | .jnz (.imm k) c => pure {i with body := .jnz (← offset k) c}
      | .call (.imm k) true =>
        if (pc : Int) + k ≥ (a.size : Int) then
          let extra := (pc : Int) + k - a.size
          pure {i with body := .call (.imm ((b.size : Int) + extra - q)) true}
        else pure {i with body := .call (← offset k) true}
      | _ => pure i
    unless same expected j do throw s!"metered instruction differs at {q}"

/-- Replay every function in layout order. Metered witnesses may only
use deterministic layout rules. Loop cuts and all search transformations
require the unmetered format. -/
def check (s old new cert : Json) : Except String String := do
  unless (← s.getObjValAs? Nat "version") == 1 && !(s.getObjVal? "sierra_program").isOk do
    throw "expected Sierra v1"
  let fmt ← cert.getObjValAs? String "format"
  let constants := fmt == "hc-cert/casm-metered-pack/v5"
  let reorder := constants || fmt == "hc-cert/casm-metered-pack/v4"
  let scheduled := reorder || fmt == "hc-cert/casm-metered-pack/v3"
  let layout := scheduled || fmt == "hc-cert/casm-metered-pack/v2"
  let metered := layout || fmt == "hc-cert/casm-metered-pack/v1"
  unless metered || fmt == "hc-cert/casm-superopt/v1" do throw "unknown superoptimizer format"
  let p ← V1.Sierra.parse s
  if !metered && p.types.any (fun (_,d) => d.generic == "GasBuiltin") then throw "metered Sierra"
  let tail : Constants.Tail ← if constants then Constants.verify p old new else pure {}
  if metered && !constants && p.libfuncs.any (fun (_, d) => d.generic == "const_as_box") then
    throw "missing metered data segment"
  let a ← parseDoc old tail.size
  let b ← parseDoc new tail.size
  validateDoc p s old a metered
  validateDoc p s new b metered
  if metered then
    unless b.size < a.size do throw "no metered size reduction"
    let starts ← old.getObjValAs? (Array Nat) "statements"
    unless starts.size == p.stmts.size do throw "missing metered statement offsets"
    for row in (← old.getObjValAs? (Array Json) "functions") do
      let entry ← row.getObjValAs? Nat "entry_statement"
      unless starts[entry]? == some (← row.getObjValAs? Nat "entry") do
        throw "misplaced metered function"
    if (new.getObjVal? "statements").isOk then throw "stale statement map after compaction"
  sameFunctions a b
  let fs ← cert.getObjValAs? (Array Json) "functions"
  if metered && !fs.isEmpty then throw "metered loop rewrites disabled"
  let compact ← cert.getObjValAs? (List String) "compact"
  let loops ← fs.toList.mapM fun w => do
    let name ← w.getObjValAs? String "function"
    let start ← w.getObjValAs? Nat "cut_old"
    let stop ← w.getObjValAs? Nat "cut_new"
    let some f := a.fnNamed? name | throw "unknown loop"
    let some g := b.fnNamed? name | throw "missing loop"
    unless backEdge a f start && backEdge b g stop do throw "invalid loop cut"
    unless w == Json.mkObj [("function",Json.str name), ("cut_old",toJson start),
                            ("cut_new",toJson stop)] do throw "unexpected loop witness"
    return (name,w)
  let all := compact ++ loops.map Prod.fst
  unless !all.isEmpty && all.eraseDups == all && all.all (fun n => (a.fnNamed? n).isSome) do
    throw "empty, duplicate or unknown change"
  unless cert == Json.mkObj [("format",Json.str fmt),
                             ("functions",toJson fs),("compact",toJson compact)] do
    throw "unexpected superoptimizer certificate"
  if layout then
    checkLayout tail scheduled reorder p (← old.getObjValAs? (Array Nat) "statements") a b compact
    return s!"accepted: casm-superopt, {compact.length} metered function(s)"
  for (f,g) in a.fns.zip b.fns do
    if let some witness := loops.lookup f.name then
      if (← normFn a f) == (← normFn b g) then throw "unchanged loop"
      let _ ← checkOneSo a b f.name witness
    else if compact.contains f.name then
      checkPack a b f g
    else
      checkKept a b f g
  return s!"accepted: casm-superopt, {loops.length} loop(s), {compact.length} compact function(s)"

end HairyCairoChecker.Opt.Superopt
