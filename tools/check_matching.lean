import HairyCairoChecker.Matching.ControlsCompiled
import HairyCairoChecker.Sha256
import HairyCairoChecker.Target.Pass

/-! Produce relocation witnesses for native Lowered artifacts, check them, and forge them.

The producer below is untrusted. Every folder holds lir.json, sierra.json and cert.json. For each one
a JSON line reports the verdict of `LirSierra.check`, the verdict of the witness checker and, unless
`--verdicts` is given, the fate of every forged witness and target. A forgery must be refused with
the named obligation. Forged targets are changed after reading, as a `Listing`. If the folder has
casm.json and casm-cert.json, `certify` is run without gas metadata: success is a proof that the
blocks are preserved at every typed call. `--control` compares one folder with the program that
`ControlsCompiled` proves correct in the kernel. `--chain` joins the pass to CASM behind the witness:
for each folder with costs.json and the CASM of both routes it reports which claim from Lowered to CASM
follows (docs/spec/21-target-progress.md section 21.12). -/

open Lean (Json toJson)
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.LirSierra HairyCairoChecker.Matching
open HairyCairoSpec HairyCairoSpec.Simulation

private abbrev Graph := Witness Place

/-- Follow the live variables through the blocks and pair both statement numbers. -/
private def produce (fs : Array Body) (source : Listing) : Except String Graph := do
  -- Node of the first statement of each block, counting an alignment as a node of its own.
  let mut firsts : Array (Std.HashMap Nat Nat) := #[]
  let mut count := 0
  for f in fs do
    let mut m : Std.HashMap Nat Nat := {}
    for b in f.blocks do
      m := m.insert b.id count
      count := count + b.body.length + 1 + (if f.aligned.contains b.id then 1 else 0)
    firsts := firsts.push m
  let mut nodes : Array (Node Place) := #[]
  let mut entries := #[]
  let mut src := 0
  for f in fs, first in firsts do
    entries := entries.push nodes.size
    let pair := fun (x : Nat) => do
      let some slot := f.vars.slots[x]? | throw s!"no slot for {x}"
      return (x, slot)
    let go := fun (b : Nat) => do
      let some k := first[b]? | throw s!"no node for block {b}"
      return k
    let some start := f.blocks[0]? | throw "empty function"
    let params ← f.signature.params.mapM fun (k, _) => do
      return ((← fetch f.vars.scope k).source, k)
    let mut live : Std.HashMap Nat (List (Nat × Nat)) := ({} : Std.HashMap _ _).insert start.id params
    for b in f.blocks do
      let some here := live[b.id]? | throw s!"block {b.id} has no predecessor"
      let mut now := here
      let mut pc := f.starts.getD b.id 0
      if f.aligned.contains b.id then
        nodes := nodes.push ⟨1, 0, [⟨.jump (nodes.size + 1), false, true⟩], ⟨src, pc, now⟩⟩
        pc := pc + 1
      for s in b.body do
        let next := nodes.size + 1
        let edge ← match source.rows[src]? with
          | some (.call entry ..) => do
            let some callee := fs.findIdx? fun g =>
              (offsetsOf fs)[g.signature.id]? == some entry | throw "unknown callee"
            let some k := (firsts[callee]?).bind fun m =>
              ((fs[callee]?).bind (·.blocks[0]?)).bind (m[·.id]?) | throw "unknown callee entry"
            pure ⟨.call k next, true, true⟩
          | _ => pure ⟨.jump next, true, true⟩
        nodes := nodes.push ⟨0, 0, [edge], ⟨src, pc, now⟩⟩
        now := now.filter (fun q => !s.inputs.contains q.1) ++ (← s.outputs.mapM pair)
        src := src + 1
        pc := pc + 1
      match b.last with
      | .ret _ => nodes := nodes.push ⟨0, 0, [⟨.ret, true, true⟩], ⟨src, pc, now⟩⟩
      | .goto d =>
        let adjacent := f.starts[d]? == some pc
        nodes := nodes.push ⟨0, 0, [⟨.jump (← go d), true, !adjacent⟩], ⟨src, pc, now⟩⟩
        live := live.insertIfNew d now
      | .branch _ args arms =>
        nodes := nodes.push ⟨0, 0, ← arms.mapM fun a => do
          return ⟨.jump (← go a.dest), true, true⟩, ⟨src, pc, now⟩⟩
        let rest := now.filter fun q => !args.contains q.1
        for a in arms do live := live.insertIfNew a.dest (rest ++ (← a.outputs.mapM pair))
      src := src + 1
  -- Silent source moves lead forward, so one backward pass gives the longest path.
  for i in [0:nodes.size] do
    let k := nodes.size - 1 - i
    let some n := nodes[k]? | throw "unreachable"
    if let [⟨.jump t, true, false⟩] := n.edges then
      nodes := nodes.setIfInBounds k { n with targetRank := (nodes[t]?.map (·.targetRank)).getD 0 + 1 }
  return ⟨checkerFormat, entries.toList, nodes⟩
where
  /-- The format that the checker accepts. -/
  checkerFormat := Relocate.checker.format
  /-- First source row of each function. -/
  offsetsOf (fs : Array Body) : Array Nat := Id.run do
    let mut result := #[]
    let mut next := 0
    for f in fs do
      result := result.push next
      for b in f.blocks do next := next + b.body.length + 1
    return result

private structure Forgery where
  label : String
  expected : List String
  target : Listing
  witness : Graph

private def Forgery.of (t : Listing) (w : Graph) (label : String) (expected : List String)
    (k : Nat) (change : Node Place → Node Place) : Forgery :=
  ⟨label, expected, t, { w with nodes := w.nodes.modify k change }⟩

/-- First node with the given property. -/
private def pick (w : Graph) (good : Node Place → Bool) : Option (Nat × Node Place) :=
  (w.nodes.findIdx? good).bind fun k => w.nodes[k]?.map (k, ·)

private def retarget (k : Nat) (e : HairyCairoSpec.Simulation.Edge) : HairyCairoSpec.Simulation.Edge :=
  { e with control := match e.control with
    | .jump _ => .jump k
    | .call _ r => .call k r
    | .ret => .ret }

private def swapped : List Nat → List Nat
  | a :: b :: rest => b :: a :: rest
  | xs => xs

/-- One change each, of the witness or of the converted Sierra program. -/
private def forgeries (s t : Listing) (w : Graph) : List Forgery :=
  let at_ := Forgery.of t w
  let missing := w.nodes.size
  let target := "OBL-MOVE-TARGET"
  let live := "OBL-MOVE-LIVE"
  let operand := "OBL-MOVE-OPERAND"
  let row := fun (n : Node Place) => t.rows[n.data.tgt]?
  let onWitness : List (Option Forgery) := [
    some ⟨"format", ["OBL-SIM-FORMAT"], t, { w with format := w.format ++ "0" }⟩,
    some ⟨"no-entries", ["OBL-MOVE-FUNCTIONS"], t, { w with entries := [] }⟩,
    some ⟨"missing-entry", ["OBL-SIM-ENTRY"], t, { w with entries := w.entries.map fun _ => missing }⟩,
    some ⟨"wrong-entry", [target], t, { w with entries := w.entries.map (· + 1) }⟩,
    (pick w fun n => !n.edges.isEmpty && n.edges.all (·.control != .ret)).map fun (k, _) =>
      at_ "dangling" ["OBL-SIM-TARGET"] k fun n => { n with edges := n.edges.map (retarget missing) },
    (pick w fun n => n.edges.any (·.control != .ret)).map fun (k, _) =>
      at_ "self-loop" [target] k fun n => { n with edges := n.edges.map (retarget k) },
    (pick w fun n => n.edges.length > 1).map fun (k, _) =>
      at_ "missing-arm" ["OBL-MOVE-BRANCHES"] k fun n => { n with edges := n.edges.drop 1 },
    (pick w fun n => n.edges.length > 1).map fun (k, _) =>
      at_ "swapped-arms" [target] k fun n => { n with edges := n.edges.reverse },
    (pick w fun n => n.edges matches [⟨.jump _, true, false⟩]).map fun (k, _) =>
      at_ "flat-target-rank" ["OBL-SIM-RANK-TARGET"] k fun n => { n with targetRank := 0 },
    (pick w fun n => n.edges matches [⟨.jump _, false, true⟩]).map fun (k, _) =>
      at_ "flat-source-rank" ["OBL-SIM-RANK-SOURCE"] k fun n => { n with sourceRank := 0 },
    (pick w fun n => row n matches some (.op ..)).map fun (k, _) =>
      at_ "idle-claim" ["OBL-SIM-RANK-TARGET"] k fun n =>
        { n with edges := n.edges.map ({ · with target := false }) },
    (pick w fun n => n.edges matches [⟨.jump _, true, false⟩]).map fun (k, _) =>
      at_ "false-move" ["OBL-MOVE-STATEMENT", target, live] k fun n =>
        { n with edges := n.edges.map ({ · with target := true }) },
    (pick w fun n => n.edges matches [⟨.call _ _, _, _⟩]).map fun (k, _) =>
      at_ "wrong-resume" [target] k fun n => { n with edges := n.edges.map fun e =>
        { e with control := match e.control with
          | .call c r => .call c (r + 1)
          | c => c } },
    (pick w fun n => match row n with | some (.op _ _ (_ :: _) _) => true | _ => false).map
      fun (k, _) => at_ "forgotten-variable" [operand] k fun n =>
        { n with data := { n.data with live := [] } },
    (w.nodes.toList.zipIdx.find? fun (n, k) => !w.entries.contains k && n.data.live.length > 0).map
      fun (_, k) => at_ "invented-variable" [live] k fun n =>
        { n with data := { n.data with live := (10^9, 0) :: n.data.live } },
    (w.nodes.toList.zipIdx.find? fun (n, k) => !w.entries.contains k && n.data.live.length > 1).map
      fun (_, k) => at_ "crossed-variables" [live] k fun n =>
        { n with data := { n.data with live := match n.data.live with
          | (a, x) :: (b, y) :: rest => (a, y) :: (b, x) :: rest
          | l => l } },
    (pick w fun _ => true).map fun (k, _) =>
      at_ "wrong-statement" ["OBL-MOVE-SITE", "OBL-MOVE-STATEMENT", "OBL-MOVE-OPERATION",
        "OBL-MOVE-OPERAND", target] k fun n => { n with data := { n.data with tgt := n.data.tgt + 1 } }]
  let change := fun (label : String) (expected : List String) (f : Row → Option Row) => do
    let i ← t.rows.findIdx? fun r => (f r).isSome
    let r ← t.rows[i]?.bind f
    return (⟨label, expected, { t with rows := t.rows.set! i r }, w⟩ : Forgery)
  let onTarget : List (Option Forgery) := [
    change "target-operation" ["OBL-MOVE-OPERATION"] fun
      | .op l s a b => some (.op (l + 1) s a b) | _ => none,
    change "target-operands" [operand] fun
      | .op l s a b => if a != swapped a then some (.op l s (swapped a) b) else none | _ => none,
    change "target-results" [live] fun
      | .op l s a ((t, x :: xs) :: b) => some (.op l s a ((t, (x + 10^6) :: xs) :: b)) | _ => none,
    change "target-branch" [target] fun
      | .op l s a ((t, xs) :: b) => some (.op l s a ((t + 1, xs) :: b)) | _ => none,
    change "target-jump" [target] fun
      | .skip t => some (.skip (t + 1)) | _ => none,
    change "target-return" [operand] fun
      | .ret (_ :: a) => some (.ret a) | _ => none,
    change "target-callee" [target] fun
      | .call e p a x => some (.call (e + 1) p a x) | _ => none,
    change "target-parameters" [live] fun
      | .call e (p :: ps) a x => some (.call e ((p + 10^6) :: ps) a x) | _ => none,
    some ⟨"target-entry", [target], { t with funcs := t.funcs.map fun (e, p) => (e + 1, p) }, w⟩]
  let _ := s
  (onWitness ++ onTarget).filterMap id

private def readJson (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def names (rs : List Refusal) : List String := (rs.map (·.obligation.id)).eraseDups

/-- The gate and the witness together, as one proof-bearing check. -/
private def certified (dir : System.FilePath) (sierra : Json) (code : Listing) (w : Graph) :
    IO (List (String × Json)) := do
  unless ← (dir / "casm-cert.json").pathExists do return []
  let (casm, _) ← readJson (dir / "casm.json")
  let (cert, _) ← readJson (dir / "casm-cert.json")
  let result := do certify sierra (← V1.Casm.parse casm) (← V1.Cert.parse cert) {} code w
  return [("certified", toJson (match result with | .ok _ => "yes" | .error e => e))]

/-- Statements whose guarantee leaves its frame: the only use of the statements by `sitesOf`. -/
private def exportedSites (p : V1.Sierra) : Nat :=
  ((List.range p.stmts.size).filter (exportsAt p {})).length

private def examine (dir : System.FilePath) (forge : Bool) : IO Json := do
  let (lir, lh) ← readJson (dir / "lir.json")
  let (sierra, sh) ← readJson (dir / "sierra.json")
  let (cert, _) ← readJson (dir / "cert.json")
  let replay := match LirSierra.check lir sierra cert lh sh with
    | .ok _ => "accepted"
    | .error e => e
  let base := [("dir", toJson dir.toString), ("replay", toJson replay)]
  match read lir sierra with
  | .error e => return Json.mkObj (base ++ [("unreadable", toJson e)])
  | .ok (p, fs, b) =>
  let s := b.code
  let t := listing p
  match produce fs s with
  | .error e => return Json.mkObj (base ++ [("unproduced", toJson e)])
  | .ok w =>
  let began ← IO.monoNanosNow
  let bad := Relocate.checker.refusals s t w
  let verdict := names bad
  let took := (← IO.monoNanosNow) - began
  let size := [("rows", toJson t.rows.size), ("nodes", toJson w.nodes.size),
    ("live", toJson (w.nodes.foldl (fun n k => n + k.data.live.length) 0)),
    ("still", toJson (w.nodes.foldl (fun n k => n +
      (if k.edges.any fun e => !e.source || !e.target then 1 else 0)) 0)),
    ("calls", toJson (w.nodes.foldl (fun n k => n +
      (if k.edges.any (· matches ⟨.call _ _, _, _⟩) then 1 else 0)) 0)),
    ("exported", toJson (exportedSites p)),
    ("micros", toJson (took / 1000)), ("refusals", toJson verdict)] ++
    (← if forge then certified dir sierra s w else pure [])
  if !forge || !bad.isEmpty then return Json.mkObj (base ++ size)
  let mut refused := #[]
  let mut wrong := #[]
  for f in forgeries s t w do
    let got := names (Relocate.checker.refusals s f.target f.witness)
    if f.expected.any got.contains then refused := refused.push f.label
    else wrong := wrong.push (toJson [f.label, " ".intercalate got])
  return Json.mkObj (base ++ size ++ [("refused", toJson refused), ("wrong", toJson wrong)])

/-- The compiled program is the one in `ControlsCompiled`, field by field. -/
private def compareControl (dir : System.FilePath) : IO UInt32 := do
  let (lir, _) ← readJson (dir / "lir.json")
  let (sierra, _) ← readJson (dir / "sierra.json")
  let (p, fs, b) ← IO.ofExcept (read lir sierra)
  let w ← IO.ofExcept (produce fs b.code)
  let q := ControlsCompiled.compiled
  let table := fun (ds : List (Nat × Decl)) => ds.map fun (i, d) => (i, d.generic, d.args)
  let same := [("types", table p.types == table q.types),
    ("libfuncs", table p.libfuncs == table q.libfuncs), ("statements", decide (p.stmts = q.stmts)),
    ("functions", decide (p.funcs = q.funcs)),
    ("sizes", p.types.all fun (i, _) => p.typeSize i == q.typeSize i),
    ("properties", p.declared == q.declared),
    ("rows", decide (b.code.rows = ControlsCompiled.blocks.code.rows)),
    ("entries", decide (b.code.funcs = ControlsCompiled.blocks.code.funcs)),
    ("witness", decide (w.format = ControlsCompiled.witness.format ∧
      w.entries = ControlsCompiled.witness.entries ∧
      w.nodes.toList = ControlsCompiled.witness.nodes.toList))]
  for (name, ok) in same do
    unless ok do IO.eprintln s!"control program differs: {name}"
  return if same.all (·.2) then 0 else 1

/-- What the premises of `Target.Pass` give for one route. -/
private def chainRoute (p : V1.Sierra) (code : Listing) (w : Graph) (costs casm cert : Json) :
    Except String (List (String × Json)) := do
  let c ← V1.Casm.parse casm
  let t ← V1.Cert.parse cert
  let table ← Gas.Costs.parse costs t.upstream
  match V1.Target.enroll p c t table with
  | .error e => return [("segment", "none"), ("why", toJson (e.take 200).toString)]
  | .ok ⟨(mode, _), _, covered⟩ =>
    -- The three claims need `Related` for some assignment of inputs. This value is its proof.
    let related ← V1.Target.relate p code w
    let _ : ∃ inv, V1.Target.Related p ⟨declarationsOf p, code⟩ inv := related.down
    return [("segment", match covered.passes, mode with
      | .ok _, .deterministic => "exact"
      | .ok _, .family => "up to panic data"
      | .error _, _ => "sound only")]

private def chain (dir : System.FilePath) : IO Json := do
  let (lir, _) ← readJson (dir / "lir.json")
  let (sierra, _) ← readJson (dir / "sierra.json")
  let (costs, _) ← readJson (dir / "costs.json")
  let (p, fs, b) ← IO.ofExcept (read lir sierra)
  let w ← IO.ofExcept (produce fs b.code)
  let mut row := [("dir", toJson dir.toString),
    ("witness", toJson (Relocate.checker.refusals b.code (listing p) w).isEmpty)]
  for route in ["rust", "haskell"] do
    let (casm, _) ← readJson (dir / s!"{route}.casm.json")
    let (cert, _) ← readJson (dir / s!"{route}.cert.json")
    row := row ++ [(route, Json.mkObj (← IO.ofExcept (chainRoute p b.code w costs casm cert)))]
  return Json.mkObj row

/-- `[--verdicts] DIR...`, `--chain DIR...` or `--control DIR` -/
def main (args : List String) : IO UInt32 := do
  if let ["--control", dir] := args then return ← compareControl dir
  if let "--chain" :: dirs := args then
    for dir in dirs do IO.println (← chain dir).compress
    return 0
  let (forge, dirs) := match args with
    | "--verdicts" :: rest => (false, rest)
    | dirs => (true, dirs)
  for dir in dirs do
    IO.println (← examine dir forge).compress
  return 0
