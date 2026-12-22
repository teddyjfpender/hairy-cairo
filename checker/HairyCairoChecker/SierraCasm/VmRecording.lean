import HairyCairoSpec.Casm.Access
import Lean.Data.Json

/-! # Runs of the Cairo VM before relocation

`hc-oracle vm-run` writes a run as the VM held it: relocatable cells, registers
and the segments each hint created. This file reads such a recording and
relocates it as the VM does. Nothing here is trusted: the checks applied to the
result (`OwnershipTrace.lean`, `DictionaryRun.lean`) take any image and any trace.
-/

namespace HairyCairoChecker.V1.VmRecording

open HairyCairoSpec HairyCairoSpec.Casm

/-- A cell of the VM before relocation. -/
inductive Cell where
  /-- No value. -/
  | hole
  /-- A field element. -/
  | felt (x : Felt)
  /-- A pointer into a segment. -/
  | pointer (segment offset : Nat)

instance : Inhabited Cell := ⟨.hole⟩
instance : Inhabited Registers := ⟨⟨0, 0, 0⟩⟩

/-- A recorded run. -/
structure Raw where
  /-- Offset of the program in segment 0. -/
  header : Nat
  /-- Every segment. -/
  segments : Array (Array Cell)
  /-- Offsets in segment 0 and, twice, segment 1. -/
  trace : Array Registers
  /-- The step a hint ran before, and the segments it created. -/
  created : Array (Nat × Array Nat)

/-- Read one cell. -/
def readCell : Lean.Json → Except String Cell
  | .null => pure .hole
  | .str s => do
    let some n := s.toNat? | throw "invalid felt"
    if h : n < PRIME then pure (.felt ⟨n, h⟩) else throw "noncanonical felt"
  | j => do
    match ← Lean.fromJson? (α := Array Nat) j with
    | #[g, o] => pure (.pointer g o)
    | _ => throw "invalid cell"

/-- Read a `hc-test/vm-run/v1` file. -/
def readRaw (j : Lean.Json) : Except String Raw := do
  unless (← j.getObjValAs? String "format") == "hc-test/vm-run/v1" do throw "wrong run format"
  let segments ← (← j.getObjValAs? (Array (Array Lean.Json)) "segments").mapM (·.mapM readCell)
  let trace ← (← j.getObjValAs? (Array (Array Nat)) "trace").mapM fun
    | #[pc, ap, fp] => pure (⟨pc, ap, fp⟩ : Registers)
    | _ => throw "invalid registers"
  let created ← (← j.getObjValAs? (Array Lean.Json) "created").mapM fun c => do
    pure (← c.getObjValAs? Nat "step", ← c.getObjValAs? (Array Nat) "segments")
  return ⟨← j.getObjValAs? Nat "header", segments, trace, created⟩

/-- The VM's relocation: segments one after the other, from address 1. -/
def vmBases (r : Raw) : Array Nat :=
  (r.segments.foldl (init := (#[], 1)) fun (out, b) g => (out.push b, b + g.size)).1

/-- The value of a cell under a relocation. -/
def value (bases : Array Nat) : Cell → Option Felt
  | .hole => none
  | .felt x => some x
  | .pointer g o => some (Felt.ofNat' (bases[g]! + o))

/-- The flat memory, or `none` when two segments give one address two values. Holes hold 0. -/
def relocate (r : Raw) (bases : Array Nat) : Option (Array Felt) := do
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

end HairyCairoChecker.V1.VmRecording
