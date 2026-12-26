import HairyCairoChecker.SierraCasm.ExecutionTrace

/-! # Portable CPU observations for an open VM execution

All addresses and field values use decimal strings. A candidate file is
only an expectation. It never supplies cells or registers for the replay. -/

namespace HairyCairoChecker.V1.Automatic

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Casm

/-- Exact ordered path, sparse CPU memory and the length of the supplied
image. At addresses beyond that length the total image provides zero. -/
structure TraceReceipt where
  /-- Number of relocated words, including address zero. -/
  imageWords : Nat
  /-- Rows in chronological order, followed by the registers after RET. -/
  path : Projection
  /-- Distinct CPU addresses in ascending order, with the value at each. -/
  cells : List (Nat × Felt)
  deriving DecidableEq

/-- The trace receipt for a path over the given image. -/
def Projection.receipt (tr : Projection) (image : Array Felt) : TraceReceipt :=
  ⟨image.size,tr,(tr.table image).toList⟩

namespace TraceReceipt

private def version := "hc-cpu-trace/v1"

private def decimal (n : Nat) : Json := .str (toString n)

private def registers (s : Registers) :=
  [("pc",decimal s.pc),("ap",decimal s.ap),("fp",decimal s.fp)]

/-- The exact output and comparison format. -/
def json (x : TraceReceipt) : Json :=
  let rows := x.path.rows.map fun r => Json.mkObj (registers r.before ++
    [("dst",decimal r.dst),("op0",decimal r.op0),("op1",decimal r.op1)])
  let cells := x.cells.map fun (a,v) =>
    Json.mkObj [("address",decimal a),("value",decimal v.val)]
  Json.mkObj [("format",.str version),("image_words",decimal x.imageWords),("rows",.arr rows.toArray),
    ("terminal",Json.mkObj (registers x.path.terminal)),("cells",.arr cells.toArray)]

private def number (j : Json) (key : String) : Except String Nat := do
  let s ← j.getObjValAs? String key
  unless s.length ≤ 76 do throw s!"{key} is too large"
  let some n := s.toNat? | throw s!"{key} must be a decimal string"
  unless toString n == s do throw s!"{key} is noncanonical"
  return n

private def regs (j : Json) : Except String Registers := do
  return ⟨← number j "pc",← number j "ap",← number j "fp"⟩

private def sequence {α : Type} (j : Json) (key : String) (read : Json → Except String α) :
    Except String (List α) := do
  let mut result := #[]
  let entries ← getList j key
  for row in entries, i in [:entries.length] do
    result := result.push (← (read row).mapError fun e => s!"{key}[{i}]: {e}")
  return result.toList

private def parse (j : Json) : Except String TraceReceipt := do
  certFields j "trace" ["format","image_words","rows","terminal","cells"]
  unless (← j.getObjValAs? String "format") == version do throw "unsupported trace format"
  let size ← number j "image_words"
  let rows ← sequence j "rows" fun row => do
    certFields row "row" ["pc","ap","fp","dst","op0","op1"]
    return TraceRow.mk (← regs row) (← number row "dst") (← number row "op0") (← number row "op1")
  let terminal ← j.getObjVal? "terminal"
  certFields terminal "terminal" ["pc","ap","fp"]
  let last ← (regs terminal).mapError fun e => "terminal: " ++ e
  let cells ← sequence j "cells" fun cell => do
    certFields cell "cell" ["address","value"]
    let n ← number cell "value"
    if h : n < PRIME then return (← number cell "address", (⟨n,h⟩ : Felt))
    throw "value outside the field"
  return ⟨size,⟨rows,last⟩,cells⟩

/-- Parse an independent expectation with canonical numeric spellings.
The caller still has to compare it against the checked projection. -/
def read (j : Json) : Except String TraceReceipt :=
  (parse j).mapError fun e => "OBL-AUTO-TRACE: " ++ e

private def field (where_ : String) (ref got : Nat) : Except String Unit := do
  unless ref == got do throw s!"{where_}: checked {ref}, supplied {got}"

private def compareRegs (key : String) (ref got : Registers) : Except String Unit := do
  field (key ++ ".pc") ref.pc got.pc
  field (key ++ ".ap") ref.ap got.ap
  field (key ++ ".fp") ref.fp got.fp

private def compareFields (x y : TraceReceipt) : Except String Unit := do
  field "image_words" x.imageWords y.imageWords
  for r in x.path.rows, s in y.path.rows, i in [:x.path.rows.length] do
    let k := s!"rows[{i}]"
    compareRegs k r.before s.before
    field (k ++ ".dst") r.dst s.dst
    field (k ++ ".op0") r.op0 s.op0
    field (k ++ ".op1") r.op1 s.op1
  field "rows.length" x.path.rows.length y.path.rows.length
  compareRegs "terminal" x.path.terminal y.path.terminal
  for (a,v) in x.cells, (b,w) in y.cells, i in [:x.cells.length] do
    field s!"cells[{i}].address" a b
    if v != w then
      let row := x.path.rows.findIdx fun r => r.addresses.contains a
      throw s!"cells[{i}].value at {a}, first used by rows[{row}]: checked {v.val}, supplied {w.val}"
  field "cells.length" x.cells.length y.cells.length

/-- Only equality of the complete typed receipts permits a match.
The individual field comparisons give diagnostics after a mismatch. -/
def compare (checked supplied : TraceReceipt) :
    Except String (PLift (supplied = checked)) :=
  if h : supplied = checked then .ok ⟨h⟩
  else
    match compareFields checked supplied with
    | .error detail => .error ("OBL-AUTO-TRACE: " ++ detail)
    | .ok _ => .error "OBL-AUTO-TRACE: different receipts"

/-- Read only the reported CPU cells. A missing address has no default. -/
def memory (x : TraceReceipt) : Memory := fun a => x.cells.lookup a

private theorem listed (m : Std.TreeMap Nat Felt Ord.compare) (a : Nat) : m.toList.lookup a = m[a]? := by
  cases read : m.toList.lookup a with
  | none =>
    cases stored : m[a]? with
    | none => rfl
    | some v =>
      have neq := List.lookup_eq_none_iff.mp read (a,v)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr stored)
      simp at neq
  | some v =>
    obtain ⟨front,back,eq,_⟩ := List.lookup_eq_some_iff.mp read
    exact (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by rw [eq]; simp)).symm

/-- Once an independent receipt matches, its own cells suffice to run the
ordered steps. Each entry in that table occurs in an actual CPU access. -/
theorem compare_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc}
    {image : Array Felt} {steps : Nat} {args vs : List Sierra.Value} {tr : Projection}
    (verified : Projection.Checked p c cert md f args image steps vs tr)
    (peer : TraceReceipt) (ok : ((tr.receipt image).compare peer).isOk) :
    peer.imageWords = image.size ∧ peer.path.rows.length = steps+1 ∧
    (∀ a x, (a,x) ∈ peer.cells ↔ memoryAt image a = some x ∧
      ∃ row ∈ peer.path.rows, Accesses (memoryAt image) row.before a) ∧
    ∃ r e t, Execution p c cert md f args image steps vs r e t ∧
      Follows peer.memory (start c e args) peer.path.rows peer.path.terminal ∧
      peer.path.terminal = exit t := by
  have eq : peer = tr.receipt image := by
    cases result : (tr.receipt image).compare peer with
    | error err => rw [result] at ok; contradiction
    | ok proof => exact proof.down
  subst peer
  have same : (tr.receipt image).memory = tr.sparse image :=
    funext (listed (tr.table image))
  rw [same]
  exact ⟨rfl,verified.length,verified.cell,verified.replay⟩

end TraceReceipt
end HairyCairoChecker.V1.Automatic
