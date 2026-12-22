import HairyCairoChecker.EndToEnd.AdditionControls

/-!
Evaluates the platform `direct` on concrete memories for `check_end_to_end.py`.

    lean --run check_end_to_end.lean CASES.json

CASES holds the paths of one compiled program and a list of memories. For each memory the program
decides the conditions of `Accepts` and prints what `Platform.read` reports. The caller compares
that with a run of Cairo 2.22.0. No expected value is passed in.
-/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.EndToEnd HairyCairoSpec.Source
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source HairyCairoChecker.EndToEnd

private def load (path : System.FilePath) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

private def number (j : Lean.Json) : Except String Nat := do
  match (← j.getStr?).toNat? with
  | some n => return n
  | none => throw s!"expected a number, got {j}"

/-- `Placement.Legal` for three arguments and six stack cells. -/
private def legal (l : Placement) (words : Nat) : Bool :=
  decide (l.base + words < 2 ^ 63 ∧ l.base + words + 3 + 2 ≤ l.fp ∧
    (l.halt < l.base ∨ l.base + words ≤ l.halt) ∧ l.fp + 6 ≤ l.cursor ∧
    (l.halt < 2 ^ 63 ∧ l.saved < 2 ^ 63 ∧ l.cursor < 2 ^ 63))

private theorem legal_iff (l : Placement) (words : Nat) :
    legal l words = true ↔ l.Legal words 3 6 := by
  simp only [legal, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- The run up to the first arrival, with the visited program counters. -/
private def follow (mem : Memory) (halt : Nat) :
    (fuel : Nat) → (s : Registers) → List Nat → Option (Registers × List Nat)
  | 0, s, pcs => if s.pc = halt then some (s, pcs.reverse) else none
  | n + 1, s, pcs =>
    if s.pc = halt then some (s, pcs.reverse)
    else do follow mem halt n (← Automatic.hop mem s).1 (s.pc :: pcs)

/-- `RangeRule` on a finite segment. -/
private def ranged (mem : Memory) (s t : Registers) : Bool :=
  match CellRef.read mem s ⟨.fp, -5⟩, CellRef.read mem t ⟨.ap, -3⟩ with
  | some P, some Q => decide (P.val < 2 ^ 64 ∧ P.val ≤ Q.val ∧ Q.val < 2 ^ 64) &&
      decide (Q.val - P.val < 1000) &&
      (List.range (Q.val - P.val)).all fun k => (mem (P.val + k)).any (·.val < 2 ^ 128)
  | _, _ => false

private def evaluate (bits : Nat) (b : Artifact) (j : Lean.Json) : Except String Lean.Json := do
  let get k := do number (← j.getObjVal? k)
  let l : Placement := ⟨← get "base", ← get "fp", ← get "saved", ← get "halt", ← get "cursor"⟩
  let cells ← (← (← j.getObjVal? "memory").getArr?).mapM number
  let x ← get "x"
  let y ← get "y"
  let mem : Memory := fun a => some (Felt.ofNat' (cells[a]?.getD 0))
  let refused (why : String) := Lean.Json.mkObj [("accepted", false), ("reason", why)]
  if h : x < 2 ^ bits ∧ y < 2 ^ bits then
    let i : HairyCairoSpec.Source.Addition.Input bits := (⟨x, h.1⟩, ⟨y, h.2⟩)
    let e := Addition.entry bits
    let m := direct e
    unless legal l b.words.length do return refused "placement"
    unless (m.cells b i l).all fun c => decide (mem c.1 = some c.2) do return refused "public cells"
    let some (t, pcs) := follow mem l.halt 100 (m.start b i l) [] | return refused "run"
    unless ranged mem (m.start b i l) t do return refused "range rule"
    let (_, o, k) := m.read b i l mem pcs.length t
    let (kind, data) := match o.ending with
      | .returned data => ("success", data)
      | .panicked data => ("panic", data)
      | _ => ("other", [])
    return Lean.Json.mkObj [("accepted", true), ("status", kind),
      ("values", Lean.toJson (data.map fun v => toString v.val)),
      ("prescribed", decide (o = Addition.answer bits i)),
      ("steps", k .steps), ("range_checks", k .rangeChecks),
      ("pcs", Lean.toJson (pcs.map (· - l.base)))]
  else throw "operand outside its type"

/-- The entry point. The receipt is checked again, with the two facts that the theorem needs. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected one file")
  let job ← load path
  let file (k : String) : IO String := IO.ofExcept (do (← job.getObjVal? k).getStr?)
  let source ← IO.FS.readBinFile (← file "source")
  let p ← IO.ofExcept (V1.Sierra.parse (← load (← file "sierra")))
  let c ← IO.ofExcept (V1.Casm.parse (← load (← file "casm")))
  let t ← IO.ofExcept (V1.Cert.parse (← load (← file "cert")))
  let bits ← IO.ofExcept (AddTranslation.width source)
  match AddTranslation.verify .cairo222 bits source p c t with
  | .error why => IO.println (Lean.Json.mkObj [("receipt", false), ("reason", why)]).compress
  | .ok v =>
    let extra := decide (Addition.Extra p v.f v.r)
    let cases ← IO.ofExcept (do (← job.getObjVal? "cases").getArr?)
    let results ← IO.ofExcept (cases.mapM (evaluate bits (artifact c t)))
    IO.println (Lean.Json.mkObj [("receipt", true), ("extra", extra), ("bits", bits),
      ("results", Lean.Json.arr results)]).compress
  return 0
