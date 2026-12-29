import HairyCairoChecker.Starknet.OsObserved

/-! Replay a PIE's memory.bin and every row of the Rust VM trace in Lean.
The final state uses the runner return segments and execution stop. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoChecker.V1.OsTrace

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
  let some x := locate bases ((w / 2^47) % 65536) (w % 2^47) endpoint
    | throw (IO.userError s!"pointer beyond segment {w}")
  return x

private def image (bases : Array Nat) (raw : ByteArray) : IO (Array (Option Felt)) := do
  ensure (raw.size % 40 == 0) "bad PIE memory length"
  let mut cells := Array.replicate bases.back! (none : Option Felt)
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
    cells := cells.set! atCell (some (Felt.ofNat' val))
  return cells

private def row (bases : Array Nat) (raw : ByteArray) (steps i : Nat) : Registers :=
  if i ≥ steps then ⟨bases[14]!, bases[2]!, bases[13]!⟩ else
  let k := i*32
  let ap := bases[1]! + u64 raw (k+16)
  let fp := bases[1]! + u64 raw (k+24)
  let pc := (locate bases (u64 raw k) (u64 raw (k+8)) false).getD 0
  if ap ≤ bases[2]! ∧ fp ≤ bases[2]! then ⟨pc,ap,fp⟩ else ⟨0,0,0⟩

def main (args : List String) : IO Unit := do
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
  let cells ← image bases (← IO.FS.readBinFile memory)
  let tr := row bases raw steps
  let fp := bases[1]!+13
  ensure (tr 0 == ⟨1+start,fp,fp⟩) "wrong main frame"
  let m := HairyCairoChecker.V1.OsObserved.sparse cells
  if start == 16077 || start == 16090 then
    match HairyCairoChecker.V1.OsObserved.recover m tr steps bases with
    | .error e => throw (IO.userError e)
    | .ok t =>
      ensure (HairyCairoChecker.V1.OsObserved.valid m t) "OS chain rule failed"
      ensure (HairyCairoChecker.V1.OsObserved.batches m t) "modular segment failed"
      IO.println s!"Lean checked the pointer chains for {t.visits.size} calls."
  if let some i := mismatch m tr 0 steps then
    throw (IO.userError s!"VM step {i} failed at {repr (tr i)}, next {repr (tr (i+1))}")
  IO.println s!"Lean checked {steps} transitions in sparse PIE memory."
