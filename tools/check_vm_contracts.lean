import HairyCairoChecker.SierraCasm.OwnershipTrace

/-! Test the two memory contracts on runs of the Cairo VM.

`hc-oracle vm-run` writes a run as the VM held it: relocatable cells, registers
and the segments each hint created. This program relocates the run as the VM
does, proposes the allocations, and applies `Traced.check`, whose soundness
theorem gives `AllocatorContract` and `SegmentProvenance` for that run. The
steps are those of the certified program, from the entry of the function to its
`ret`; the runner's own entry code runs before them.

Then it forges, and every forgery must be refused:

* *executions*: the same run with one heap segment relocated onto another heap
  segment, or onto the stack, where the cells happen to agree. Every step still
  holds, so this is a run that the step relation accepts. It is refused with
  the overlapping allocations, and again with the moved segment declared empty.
* *witnesses* for the honest run: a late allocation, a segment one cell short,
  an allocation listed twice, a floor above an allocation, an execution segment
  that ends below a cell the run addresses, and an empty pointer map.
* *states*: one register changed.

It reads a manifest, `[[name, run, casm], ...]`, and prints one JSON object for
each entry. It never decides what an outcome means: `check_vm_contracts.py`
does. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Traced

/-- A cell of the VM before relocation. -/
private inductive Cell where
  | hole
  | felt (x : Felt)
  | pointer (segment offset : Nat)

private instance : Inhabited Cell := ⟨.hole⟩
private instance : Inhabited Registers := ⟨⟨0, 0, 0⟩⟩
private instance : Inhabited Allocation := ⟨⟨0, ⟨0, 0⟩⟩⟩

/-- A recorded run. -/
private structure Raw where
  header : Nat
  segments : Array (Array Cell)
  /-- Offsets in segment 0 and, twice, segment 1. -/
  trace : Array Registers
  created : Array (Nat × Array Nat)

private def readCell : Lean.Json → Except String Cell
  | .null => pure .hole
  | .str s => do
    let some n := s.toNat? | throw "invalid felt"
    if h : n < PRIME then pure (.felt ⟨n, h⟩) else throw "noncanonical felt"
  | j => do
    match ← Lean.fromJson? (α := Array Nat) j with
    | #[g, o] => pure (.pointer g o)
    | _ => throw "invalid cell"

private def readRaw (j : Lean.Json) : Except String Raw := do
  unless (← j.getObjValAs? String "format") == "hc-test/vm-run/v1" do throw "wrong run format"
  let segments ← (← j.getObjValAs? (Array (Array Lean.Json)) "segments").mapM (·.mapM readCell)
  let trace ← (← j.getObjValAs? (Array (Array Nat)) "trace").mapM fun
    | #[pc, ap, fp] => pure (⟨pc, ap, fp⟩ : Registers)
    | _ => throw "invalid registers"
  let created ← (← j.getObjValAs? (Array Lean.Json) "created").mapM fun c => do
    pure (← c.getObjValAs? Nat "step", ← c.getObjValAs? (Array Nat) "segments")
  return ⟨← j.getObjValAs? Nat "header", segments, trace, created⟩

/-- The VM's relocation: segments one after the other, from address 1. -/
private def vmBases (r : Raw) : Array Nat :=
  (r.segments.foldl (init := (#[], 1)) fun (out, b) g => (out.push b, b + g.size)).1

private def value (bases : Array Nat) : Cell → Option Felt
  | .hole => none
  | .felt x => some x
  | .pointer g o => some (Felt.ofNat' (bases[g]! + o))

/-- The flat memory, or `none` when two segments give one address two values. Holes hold 0. -/
private def relocate (r : Raw) (bases : Array Nat) : Option (Array Felt) := do
  let size := (List.range r.segments.size).foldl (fun n g => max n (bases[g]! + r.segments[g]!.size)) 0
  let mut image : Array Felt := Array.replicate size 0
  let mut set : Array Bool := Array.replicate size false
  for g in [0:r.segments.size] do
    let cells := r.segments[g]!
    for o in [0:cells.size] do
      let some v := value bases cells[o]! | continue
      let a := bases[g]! + o
      if set[a]! && image[a]! != v then failure
      image := image.set! a v
      set := set.set! a true
  return image

/-- One relocated run with everything `Traced.check` needs. -/
private structure Case where
  base : Nat
  code : List Int
  sites : List AllocSite
  makers : List Nat
  image : Array Felt
  rows : Array Registers
  steps : Nat
  reloc : Relocation
  allocs : Array Allocation
  /-- The segment behind each allocation; `none` for a chunk of the bump segment. -/
  source : Array (Option Nat)
  own : Array Nat

private def Case.memory (c : Case) : Memory := Automatic.memoryAt c.image

private def Case.tr (c : Case) : Nat → Registers := rowsAt c.rows

/-- The number of the allocation at each cell. Listing one twice keeps the last. -/
private def holders (size : Nat) (allocs : Array Allocation) : Array Nat := Id.run do
  let mut who := Array.replicate size 0
  for i in [0:allocs.size] do
    let g := allocs[i]!.seg
    for a in [g.base:min g.stop size] do who := who.set! a (i + 1)
  return who

private def Case.witness (c : Case) (allocs : Array Allocation := c.allocs) (reloc : Relocation := c.reloc)
    (own : Array Nat := c.own) : Witness :=
  let who := holders c.image.size allocs
  ⟨reloc, allocs, fun a => who[a]?.getD 0, fun a => own[a]?.getD 0⟩

/-- The verdict of each clause, by name. -/
private def Case.clauses (c : Case) (w : Witness) : List (String × Bool) :=
  let m := c.memory
  let tr := c.tr
  let n := c.steps
  [("image", Automatic.loadTest m c.base c.code), ("trace", traceB m tr n),
    ("relocation", shapeB w c.base c.code (tr 0).fp), ("registers", registersB w c.code m tr n),
    ("bounded", Own.boundedB m tr n), ("complete", completeB w c.base c.sites m tr n),
    ("allocations", eachB w c.base c.sites c.makers m tr n), ("disjoint", disjointB w),
    ("placed", placedB w m tr n), ("provenance", provenanceB w c.base c.sites m tr n)]

private def Case.accepted (c : Case) (w : Witness) : Bool :=
  check w c.base c.code c.sites c.makers c.memory c.tr c.steps

private def Case.contract (c : Case) (w : Witness) : Bool :=
  contractB w c.base c.code c.sites c.makers c.memory c.tr c.steps

private def Case.provenance (c : Case) (w : Witness) : Bool :=
  provenanceB w c.base c.sites c.memory c.tr c.steps

/-- The steps of the certified program: the first one, and how many. -/
private def window (r : Raw) : Except String (Nat × Nat) := do
  let some first := r.trace.findIdx? (·.pc ≥ r.header) | throw "the program never ran"
  let inside := (r.trace.extract first r.trace.size).findIdx? (·.pc < r.header)
  let some n := inside | throw "the program never returned"
  if ((r.trace.extract (first + n) r.trace.size).any (·.pc ≥ r.header)) then throw "the program ran twice"
  return (first, n)

/-- Relocate with these bases, and propose the relocation and the allocations. The
relocation of the segments made before the first step is always the VM's. -/
private def build (r : Raw) (c : V1.Casm) (sites : List AllocSite) (bases : Array Nat) :
    Except String (Option Case) := do
  let (first, n) ← window r
  let some image := relocate r bases | return none
  let honest := vmBases r
  let rows := (r.trace.extract first (first + n + 1)).map fun s =>
    (⟨honest[0]! + s.pc, honest[1]! + s.ap, honest[1]! + s.fp⟩ : Registers)
  let late := r.created.filter (·.1 ≥ first)
  let made := late.foldl (fun out x => out ++ x.2) #[]
  let prior := (List.range r.segments.size).filter fun g => 2 ≤ g && !made.contains g
  unless made.toList == List.range' (r.segments.size - made.size) made.size do
    throw "a segment made during the run comes before an earlier one"
  let size (g : Nat) : Nat := r.segments[g]!.size
  -- The VM does not say which prior segments are builtins, and the layout does not depend on it.
  let reloc : Relocation := ⟨honest[0]! + r.header, size 0 - r.header, size 1, [], prior.map size⟩
  let base := honest[0]! + r.header
  let makers := Alloc.makerSites c
  let m := Automatic.memoryAt image
  let mut allocs := #[]
  let mut source := #[]
  let mut opened : Array Nat := Array.replicate r.segments.size 0
  for k in [0:n] do
    let s := rows[k]!
    let new := (late.filter (·.1 == first + k)).foldl (fun out x => out ++ x.2) #[]
    let mut named := #[]
    for site in sites do
      if s.pc == base + site.pc then
        let some v := (CellRef.read m s site.dst).map (·.val) | throw "an allocation hint wrote nothing"
        match site.size with
        | some z =>
          allocs := allocs.push ⟨k, ⟨v, v + z⟩⟩
          source := source.push none
          -- The first chunk opens the bump segment, which is not an allocation of its own.
          named := named ++ new
        | none =>
          let some g := new.find? fun g => bases[g]! == v && !named.contains g | throw "an AllocSegment hint made no segment"
          allocs := allocs.push ⟨k, ⟨v, v + size g⟩⟩
          source := source.push (some g)
          opened := opened.set! g allocs.size
          named := named.push g
    for g in new do
      unless named.contains g do
        unless makers.any (s.pc == base + ·) do throw "an unlisted hint made a segment"
        allocs := allocs.push ⟨k, ⟨bases[g]!, bases[g]! + size g⟩⟩
        source := source.push (some g)
  -- Which `AllocSegment` allocation each pointer belongs to, read off the VM's own values.
  let mut own : Array Nat := Array.replicate image.size 0
  for g in [0:r.segments.size] do
    for o in [0:size g] do
      if let .pointer h _ := r.segments[g]![o]! then own := own.set! (bases[g]! + o) opened[h]!
  return some ⟨base, c.bytecode.toList, sites, makers, image, rows, n, reloc, allocs, source, own⟩

/-- An accepted execution with heap segment `k` moved onto segment `j`, sharing at least one cell. -/
private def overlap (r : Raw) (c : V1.Casm) (honest : Case) (onStack : Bool) :
    Except String (Option (Case × Nat)) := do
  let bases := vmBases r
  let heap := (List.range r.segments.size).filter fun g =>
    bases[g]! ≥ honest.reloc.floor && honest.source.contains (some g) && r.segments[g]!.size > 0
  let mut tries := 0
  for k in heap do
    let moved := r.segments[k]!
    for j in if onStack then [1] else heap do
      if j == k then continue
      let target := r.segments[j]!
      for d in [0:target.size] do
        if tries ≥ 24 then return none
        let bases' := bases.set! k (bases[j]! + d)
        let pairs := (List.range (min moved.size (target.size - d))).map fun i =>
          (value bases' moved[i]!, value bases' target[d + i]!)
        unless pairs.all (fun (x, y) => x.isNone || y.isNone || x == y) &&
          pairs.any (fun (x, y) => x.isSome && x == y) do continue
        tries := tries + 1
        let some forged ← build r c honest.sites bases' | continue
        if traceB forged.memory forged.tr forged.steps then return some (forged, k)
  return none

/-- The outcome of each forgery that applies: its name, and whether it was refused. -/
private def forge (r : Raw) (c : V1.Casm) (x : Case) : Except String (List (String × Bool)) := do
  let mut out := []
  for (name, onStack) in [("overlapping segments", false), ("segment on the stack", true)] do
    if let some (y, k) ← overlap r c x onStack then
      out := out ++ [(name, !y.accepted y.witness)]
      if let some i := y.source.findIdx? (· == some k) then
        let g := y.allocs[i]!.seg
        let empty := y.witness (y.allocs.set! i ⟨y.allocs[i]!.step, ⟨g.base, g.base⟩⟩)
        -- Only an AllocSegment pointer is confined, so only its segment must keep its cells.
        if y.sites.any fun site => site.size.isNone && (y.tr y.allocs[i]!.step).pc == y.base + site.pc then
          out := out ++ [(name ++ ", moved one declared empty", !y.accepted empty)]
          if y.contract empty then out := out ++ [(name ++ ", refused by provenance alone", !y.provenance empty)]
  let refuses (w : Witness) : Bool := !(x.contract w && x.provenance w)
  if let some i := x.allocs.findIdx? fun a => a.seg.base < a.seg.stop then
    let a := x.allocs[i]!
    out := out ++ [
      ("late allocation", refuses (x.witness (x.allocs.set! i ⟨a.step + 1, a.seg⟩))),
      ("short segment", refuses (x.witness (x.allocs.set! i ⟨a.step, ⟨a.seg.base, a.seg.stop - 1⟩⟩))),
      ("allocation listed twice", refuses (x.witness (x.allocs.push a))),
      ("floor above an allocation",
        refuses (x.witness (reloc := {x.reloc with prior := x.reloc.prior ++ [a.seg.stop - x.reloc.floor]})))]
  if x.own.any (· != 0) then
    out := out ++ [("empty pointer map", refuses (x.witness (own := #[])))]
  let top := (List.range x.steps).foldl (init := 0) fun t k =>
    (Own.directCells x.memory (x.tr k)).foldl max t
  if top ≥ x.reloc.execBase then
    out := out ++ [("short execution segment",
      refuses (x.witness (reloc := {x.reloc with execution := top - x.reloc.execBase})))]
  let k := x.steps / 2
  let s := x.rows[k]!
  let changed := { x with rows := x.rows.set! k ⟨s.pc, s.ap + 1, s.fp⟩ }
  return out ++ [("changed register", !changed.accepted changed.witness)]

/-- Runs on which `Alloc.contractB` and `Prov.provB` are cheap enough to compare. They read only
the original opcodes. -/
private def comparable (x : Case) : Bool :=
  x.steps ≤ 700 && x.steps * x.allocs.size ≤ 20000 &&
    (List.range x.steps).all fun k => (Own.stepB x.memory (x.tr k) (x.tr (k + 1)))

private def compare (x : Case) : Bool :=
  let taints := (List.range x.allocs.size).map fun i =>
    (List.range x.own.size).filter fun a => x.own[a]! == i + 1
  let states := x.rows.toList
  Alloc.contractB x.reloc x.base x.code x.sites x.makers x.memory states x.steps x.allocs.toList &&
    Prov.provB x.base x.sites x.memory (Own.traceOf states) x.steps x.allocs.toList taints

private def bools (xs : List (String × Bool)) : Lean.Json := .mkObj (xs.map fun (k, v) => (k, .bool v))

private def examine (r : Raw) (c : V1.Casm) : Except String Lean.Json := do
  let some sites := Alloc.allocSites c | return .mkObj [("skip", .str "a hint of the program is not classified")]
  let some x ← build r c sites (vmBases r) | throw "the VM's own relocation is inconsistent"
  let w := x.witness
  let clauses := x.clauses w
  let kinds := x.allocs.map fun a =>
    match sites.find? fun site => (x.tr a.step).pc == x.base + site.pc with
    | some site => if site.size.isSome then "constant" else "segment"
    | none => "maker"
  let count (k : String) : Lean.Json := Lean.toJson (kinds.filter (· == k)).size
  let shared := [("steps", Lean.toJson x.steps), ("cells", Lean.toJson x.image.size),
    ("allocations", .mkObj (["segment", "constant", "maker"].map fun k => (k, count k))),
    ("clauses", bools clauses)]
  -- The theorem, instantiated for this run.
  if h : check w x.base x.code sites x.makers x.memory x.tr x.steps = true then
    have _ : AllocatorContract w.reloc x.base x.code sites x.makers x.memory x.tr x.steps w.allocs.toList ∧
      SegmentProvenance x.base sites x.memory x.tr x.steps w.allocs.toList := (check_sound h).2.2
    return .mkObj (shared ++ [("holds", .bool true), ("refused", bools (← forge r c x)),
      ("compared", if comparable x then .bool (compare x) else .null)])
  else
    return .mkObj (shared ++ [("holds", .bool false)])

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected a manifest")
  let load (path : String) : IO Lean.Json := do IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let entries ← IO.ofExcept (Lean.fromJson? (α := Array (Array String)) (← load manifest))
  for entry in entries do
    let #[name, run, casm] := entry | throw (IO.userError "invalid manifest")
    let raw ← load run
    let words ← load casm
    match (do examine (← readRaw raw) (← V1.Casm.parse words)) with
    | .ok result => IO.println (Lean.Json.mkObj [("name", .str name), ("result", result)]).compress
    | .error why => throw (IO.userError s!"{name}: {why}")
    (← IO.getStdout).flush
