import HairyCairoChecker.Starknet.OsNumericRows
import HairyCairoChecker.Starknet.OsLoaderReplay
import Std.Data.HashMap
import HairyCairoChecker.Starknet.OsDispatchCompletion

/-! Replay a PIE's memory.bin and every row of the Rust VM trace in Lean.
The final state uses the runner return segments and execution stop. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoChecker.V1.OsTrace
open HairyCairoChecker.V1.OsDispatch (setup validCalls)

private def ensure (h : Bool) (message : String) : IO Unit :=
  unless h do throw (IO.userError message)

private def nat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected unsigned integer")
  return n

private def u64 (raw : ByteArray) (i : Nat) : Nat :=
  raw[i]!.toNat + raw[i+1]!.toNat * 256 + raw[i+2]!.toNat * 65536 +
  raw[i+3]!.toNat * 16777216 + raw[i+4]!.toNat * 4294967296 +
  raw[i+5]!.toNat * 1099511627776 + raw[i+6]!.toNat * 281474976710656 +
  raw[i+7]!.toNat * 72057594037927936

private def locate (bases : Array Nat) (s o : Nat) (endpoint : Bool) : Option Nat := do
  let base ← bases[s]?
  let stop ← bases[s+1]?
  if base + o < stop ∨ (endpoint ∧ base + o = stop) then return base + o
  else none

private def ptr (bases : Array Nat) (w : Nat) (endpoint : Bool) : IO Nat := do
  let seg := (w / 2^47) % 65536
  let off := w % 2^47
  -- cairo-vm 3.2.0 relocate_address uses base + offset for stored values.
  -- A pointer past the final extra segment cannot alias a later segment.
  -- It does not allocate a single cell. Never apply this to addresses or PCs.
  if endpoint && seg ≥ 15 && seg + 2 == bases.size then
    let value := bases[seg]! + off
    ensure (value < 2^64) "stored pointer relocation overflow"
    return value
  let some x := locate bases seg off endpoint
    | throw (IO.userError s!"pointer beyond segment {w}")
  return x

private def image (bases : Array Nat) (raw : ByteArray) : IO (Array (Option Felt)) := do
  ensure (raw.size % 40 == 0) "bad PIE memory length"
  let mut cells := Array.replicate bases.back! (none : Option Felt)
  let mut past := 0
  for i in [:raw.size / 40] do
    let k := i*40
    let address := u64 raw k
    ensure (address ≥ 2^63) "invalid memory address tag"
    let atCell ← ptr bases address false
    if cells[atCell]!.isSome then throw (IO.userError "duplicate memory address")
    let word := u64 raw (k+8) + u64 raw (k+16)*2^64 + u64 raw (k+24)*2^128 + u64 raw (k+32)*2^192
    let val ← if word ≥ 2^255 then do
        ensure (word - 2^255 < 2^63) "bad relocated pointer"
        ptr bases (word - 2^255) true
      else pure word
    ensure (val < PRIME) "noncanonical value"
    if word ≥ 2^255 && val > bases.back! then past := past + 1
    cells := cells.set! atCell (some (Felt.ofNat' val))
  IO.println s!"Stored pointers past the final extra segment: {past}"
  return cells

private def row (bases : Array Nat) (raw : ByteArray) (steps i : Nat) : Registers :=
  if i ≥ steps then ⟨bases[14]!, bases[2]!, bases[13]!⟩ else
  let k := i*32
  let ap := bases[1]! + u64 raw (k+16)
  let fp := bases[1]! + u64 raw (k+24)
  let pc := (locate bases (u64 raw k) (u64 raw (k+8)) false).getD 0
  if ap ≤ bases[2]! ∧ fp ≤ bases[2]! then ⟨pc,ap,fp⟩ else ⟨0,0,0⟩

private abbrev Table := Std.HashMap (Nat × List Nat) (List Felt)

/-- Read one reference output tuple for each recorded invocation of a numeric
builtin. Keys are taken from the CPU memory. Missing inputs fail. Only holes in
the output lanes may be filled. The original sparse array is immutable. -/
private def tables (path : String) (bases : Array Nat) (original : Array (Option Felt)) :
    IO (Array (Option Felt) × HairyCairoSpec.Trust.AirFns × Nat) := do
  let f ← IO.FS.Handle.mk path .read
  let mut filled := original
  let mut n := 0
  let mut table : Table := {}
  -- TRACKED order in check_os_replay.py. Both range segments have no outputs.
  for (seg, k, w) in [(3,2,3), (9,3,6), (6,2,5), (7,5,7)] do
    let size := bases[seg+1]! - bases[seg]!
    ensure (size % w == 0) "partial reference record"
    for i in [:size / w] do
      let line := (← f.getLine).trimAscii.toString
      let s :: off :: ys := line.splitOn " " | throw (IO.userError "missing reference row")
      ensure ((← nat s) == seg && (← nat off) == i*w && ys.length == w-k)
        "reference position or arity"
      let pos := bases[seg]! + i*w
      let mut xs : Array Nat := #[]
      for j in [:k] do
        let some v := original[pos+j]! | throw (IO.userError "missing reference input")
        xs := xs.push v.val
      let mut out : Array Felt := #[]
      for y in ys do
        let a := pos+k+out.size
        let v ← nat y
        ensure (v < PRIME) "noncanonical reference output"
        let val := Felt.ofNat' v
        match original[a]! with
        | some present => ensure (val == present) "observed output differs from reference"
        | none =>
          n := n+1
          filled := filled.set! a (some val)
        out := out.push val
      let key := (seg, xs.toList)
      if let some prev := table[key]? then
        ensure (prev == out.toList) "inconsistent builtin reference"
      else
        table := table.insert key out.toList
  ensure (← f.getLine).isEmpty "unexpected extra reference row"
  let lookup (s : Nat) (xs : List Felt) := table[(s,xs.map Fin.val)]?.getD []
  return (filled, ⟨lookup 3, lookup 9, lookup 7⟩, n)


/-- Emit the exact window, both register triples and the validation data.
The segmented observer must agree after relocating its own pointers. -/
private def observation (m : Casm.Memory) (v : HairyCairoChecker.V1.OsObserved.Frame) :
    IO String := do
  let a := v.call.start
  let b := v.call.stop
  let mut xs := #[v.first,v.count,a.pc,a.ap,a.fp,b.pc,b.ap,b.fp,v.p,v.q,v.rc]
  for j in [:10] do
    for k in [v.p+j,v.q+j,v.rc+j] do
      let some value := m k | throw (IO.userError "missing validator observation")
      xs := xs.push value.val
  return "OS_FRAME " ++ String.intercalate " " (xs.toList.map toString)

/-- Check all transitions and, for the pinned OS, the recovered call and builtin schedule. -/
def main (args : List String) : IO Unit := do
  let (refs, args) := match args with
    | "--records" :: path :: rest => (some path, rest)
    | _ => (none, args)
  let memory :: stepsFile :: entry :: budget :: rest := args
    | throw (IO.userError "memory.bin trace.bin main steps sizes...")
  let start ← nat entry
  let steps ← nat budget
  let sizes := (← rest.mapM nat).toArray
  ensure (sizes.size ≥ 15 && sizes[13]! == 0 && sizes[14]! == 0) "invalid return segments"
  ensure (start < sizes[0]! && steps > 0) "invalid main or steps"
  let bases := sizes.foldl (fun a s => a.push (a.back! + s)) #[1]
  ensure (bases.back! < 2^64) "relocation overflow"
  let raw ← IO.FS.readBinFile stepsFile
  ensure (raw.size == steps * 32) "truncated or extended trace"
  let original ← image bases (← IO.FS.readBinFile memory)
  let (cells, functions) ← match refs with
    | none => pure (original, none)
    | some path => do
      ensure (start == 16077 || start == 16090) "unknown OS main"
      let (filled, F, count) ← tables path bases original
      IO.println s!"Proposed {count} missing builtin outputs."
      pure (filled, some F)
  let tr := row bases raw steps
  let fp := bases[1]!+13
  ensure (tr 0 == ⟨1+start,fp,fp⟩) "wrong main frame"
  let m := HairyCairoChecker.V1.OsObserved.sparse original
  if start == 16077 || start == 16090 then
    match HairyCairoChecker.V1.OsObserved.recover m tr steps bases with
    | .error e => throw (IO.userError e)
    | .ok t =>
      ensure (HairyCairoChecker.V1.OsWindows.check tr bases[1]! steps 0 t.windows)
        "incomplete OS call partition"
      IO.println s!"Lean checked {t.windows.length} disjoint call windows over {steps} rows."
      if start == 16090 then
        ensure (bases[1]! == 16377) "wrong December OS extent"
        let cuts := HairyCairoChecker.V1.OsDispatch.locate tr steps
        ensure (setup m tr steps cuts t.range) "December initialization or exit differs"
        ensure (validCalls m tr cuts t) "compiled call selection or validation differs"
        ensure (HairyCairoChecker.V1.OsDispatchChain.check m tr steps cuts t)
          "December segment handoffs or reservation order differ"
        IO.println s!"Lean checked December setup, exit and {t.visits.size} compiled dispatches."
      ensure (HairyCairoChecker.V1.OsObserved.valid m t) "OS chain rule failed"
      ensure (HairyCairoChecker.V1.OsObserved.batches m t) "modular segment failed"
      if let some F := functions then
        ensure (HairyCairoChecker.V1.OsOutputCompletion.check t original cells)
          "reference changed an observation or a non-output cell"
        IO.println "Lean checked an output-only extension of the original PIE."
        let proposed := HairyCairoChecker.V1.OsObserved.sparse cells
        ensure (HairyCairoChecker.V1.OsNumericRows.check F m proposed t)
          "missing original input, range cell or proposed record"
        IO.println "Lean checked complete numeric records and original range cells."
        ensure (HairyCairoChecker.V1.OsObserved.valid proposed t) "proposed chain rule failed"
        ensure (HairyCairoChecker.V1.OsObserved.batches proposed t) "proposed modular segment failed"
        ensure (HairyCairoChecker.V1.OsObserved.records F proposed t) "ordinary builtin premise failed"
        IO.println "Lean checked all seven segment kinds on the proposed completion."
        ensure (HairyCairoChecker.V1.OsObserved.totalRules F cells t 0) "total memory check failed"
        if start == 16090 then
          let cuts := HairyCairoChecker.V1.OsDispatch.locate tr steps
          ensure (HairyCairoChecker.V1.OsDispatchCompletion.check F cells 0 tr steps cuts t)
            "December dispatch differs on the completed memory"
          IO.println "Lean rechecked compiled dispatches on the same total memory."
        IO.println "Lean rechecked the chain rules with zero for remaining holes."
      for v in t.visits do
        IO.println (← observation m v)
      IO.println s!"Lean checked the pointer chains for {t.visits.size} calls."
  if start == 665 && sizes[0]! == 1182 then
    match HairyCairoChecker.V1.OsLoaderReplay.check m tr steps with
    | .error e => throw (IO.userError e)
    | .ok msg => IO.println msg
  if let some i := mismatch m tr 0 steps then
    throw (IO.userError s!"VM step {i} failed at {repr (tr i)}, next {repr (tr (i+1))}")
  IO.println s!"Lean checked {steps} transitions in sparse PIE memory."
  -- OsOutputCompletion.replay transports that very check to the proposed
  -- array. No transition is justified by an absent value in the input.
  if refs.isSome then
    IO.println s!"Lean checked {steps} transitions in completed builtin memory."
