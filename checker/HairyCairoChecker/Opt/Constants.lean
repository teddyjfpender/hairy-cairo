import Std.Data.HashMap
import Std.Data.HashSet
import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoChecker.Opt.Casm

/-! Reconstruct each constant segment, its leading return, and both displacements
of every metered access directly from the original Sierra declarations. -/

namespace HairyCairoChecker.Opt.Constants

open Lean (Json)

/-- Addresses are offsets from the end of executable instructions.
A constant pair gives the call target and the word before the data. -/
structure Tail where
  /-- Number of words, including segment returns. -/
  size : Nat := 0
  /-- Call PC to segment base and indexed offset. -/
  boxes : Std.HashMap Nat (Nat × Nat) := {}
  /-- A local box needs a saved frame pointer, with no data displacement. -/
  locals : Std.HashSet Nat := {}
  deriving Inhabited

private def offsets (p : V1.Sierra) (segs : Array V1.ConstSegment) :
    Except String (Std.HashMap Nat (Nat × Nat)) := do
  let mut starts := #[]
  let mut size := 0
  for s in segs do
    starts := starts.push size
    size := size + s.words.length
  let mut decls : Std.HashMap Nat (Nat × Nat) := {}
  for (id, d) in p.libfuncs do
    if d.generic != "const_as_box" then continue
    let [a, b] := d.args | throw "bad constant declaration"
    let some ty := V1.typeArg a | throw "missing constant type"
    let some seg := V1.valueArg b | throw "missing segment index"
    let some base := starts[seg.toNat]? | throw "no segment base"
    let some table := segs[seg.toNat]? | throw "unknown constant segment"
    let some skip := table.positions.lookup ty | throw "missing constant"
    decls := decls.insert id (base, base + skip)
  return decls

/-- The v5 layout cannot smuggle in a different constant, omit a return,
or add a new segment. Circuit descriptors remain outside this format. -/
def verify (p : V1.Sierra) (old new : Json) : Except String Tail := do
  let some segs := p.constSegments | throw "invalid Sierra constant table"
  unless !segs.isEmpty && p.libfuncs.all (fun (_,d) => d.generic != "get_circuit_descriptor") do
    throw "expected a nonempty, ordinary constant segment"
  let words := (segs.toList.flatMap V1.ConstSegment.words).toArray.map toString
  for doc in [old, new] do
    unless (← doc.getObjValAs? (Array String) "constant_words") == words do
      throw "constant data differ from Sierra"
  let decls ← offsets p segs
  let localIds := Std.HashSet.ofList (p.libfuncs.filterMap fun (id,d) =>
    if d.generic == "local_into_box" then some id else none)
  let starts ← old.getObjValAs? (Array Nat) "statements"
  let mut result : Tail := { size := words.size }
  for n in [:p.stmts.size] do
    let some (.invoke id ..) := p.stmts[n]? | continue
    let some pc := starts[n]? | throw "missing original statement address"
    if let some pair := decls[id]? then
      result := { result with boxes := result.boxes.insert pc pair }
    if localIds.contains id then
      result := { result with locals := result.locals.insert pc }
  return result

end HairyCairoChecker.Opt.Constants
