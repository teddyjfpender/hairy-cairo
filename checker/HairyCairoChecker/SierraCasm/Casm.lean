import HairyCairoChecker.SierraCasm.Json

/-! # The CASM program, as the `sierra-casm` checker reads it

`program.casm.json`: `bytecode` as decimal strings, and `instructions` with each instruction's
`pc` and `hints` (upstream's `Debug` rendering of each `Hint`). The checker keeps the hints'
text, not only their positions: inside a certified statement they must be exactly the hints the
registry's builder places (OBL-GLUE-HINT). -/

namespace HairyCairoChecker.V1

open Lean (Json)

/-- A parsed CASM program. -/
structure Casm where
  /-- Independent compiler labels are not upstream versions. -/
  upstream : Option Upstream
  /-- The words. -/
  bytecode : Array Int
  /-- The hints of each hinted instruction, by start address, in increasing order. -/
  hints : List (Nat × List String)

/-- Instruction start addresses that carry hints. -/
def Casm.hintPcs (c : Casm) : List Nat := c.hints.map (·.1)

/-- The hints whose instruction starts in `[a, b)`, one entry per hint. -/
def Casm.hintsIn (c : Casm) (a b : Nat) : List (Nat × String) :=
  (c.hints.filter fun (pc, _) => a ≤ pc && pc < b).flatMap fun (pc, hs) => hs.map (pc, ·)

/-- Parses `program.casm.json`; instruction addresses must increase strictly. -/
def Casm.parse (j : Json) : Except String Casm := do
  let words ← (← getList j "bytecode").mapM getIntish
  let instrs ← getList j "instructions"
  let mut hinted : Array (Nat × List String) := #[]
  let mut last : Option Nat := none
  for i in instrs do
    let pc ← i.getObjValAs? Nat "pc"
    if let some l := last then
      unless l < pc do throw s!"CASM: instruction at pc {pc} does not follow pc {l}"
    last := some pc
    let hs ← (← getList i "hints").mapM (·.getStr?)
    unless hs.isEmpty do hinted := hinted.push (pc, hs)
  let upstream : Option Upstream ← match j.getObjVal? "producer" with
    | .error _ => pure none
    | .ok label => do
      match ← label.getStr? with
      | "cairo-lang 2.19.6" | "cairo-lang-2.19.6" => pure (some .cairo219)
      | "cairo-lang 2.22.0" | "cairo-lang-2.22.0" => pure (some .cairo222)
      | s =>
        if s.startsWith "cairo-lang" then throw s!"unsupported CASM producer {s}"
        else pure none
  pure ⟨upstream, words.toArray, hinted.toList⟩

/-- The words of the program at `[pc, pc + n)`. -/
def Casm.slice (c : Casm) (pc n : Nat) : List Int :=
  (c.bytecode.extract pc (pc + n)).toList

end HairyCairoChecker.V1
