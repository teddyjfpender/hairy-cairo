import HairyCairoSpec.EndToEnd.Cells
import Lean.Data.Json

/-!
# The proposal of `tools/cell_kinds.py`

`read` parses `hc-cells/v1`. It is not trusted: `Cert.ok` checks what it gives.
-/

namespace HairyCairoChecker.EndToEnd.Cells

open Lean (Json)
open HairyCairoSpec.EndToEnd.Cells

/-- A kind by its number. -/
def kind (n : Nat) : Kind :=
  match n with
  | 0 => .number
  | 1 => .code
  | 2 => .frame
  | 3 => .halt
  | r + 4 => .region r

private def optional {α : Type} (f : Json → Except String α) (j : Json) : Except String (Option α) :=
  if j.isNull then pure none else some <$> f j

private def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

private def value (j : Json) : Except String Val := do
  match ← j.getArr? with
  | #[.str "word", n] => match (← n.getStr?).toNat? with
    | some n => pure (.word n)
    | none => throw "a value"
  | #[.str "code", o] => pure (.code (← o.getNat?))
  | _ => throw "a value"

private def key (r x : Json) : Except String Key := do
  let x ← x.getInt?
  pure (if (← r.getNat?) = 1 then .ap x else .fp x)

private def cell (j : Json) : Except String (Key × Fact) := do
  match ← j.getArr? with
  | #[r, x, k, v] =>
    let k ← optional Json.getNat? k
    let v ← optional value v
    pure (← key r x, match k with
      | none => .free
      | some k => .held (kind k) v)
  | _ => throw "a cell"

private def node (j : Json) : Except String Node := do
  pure {
    at_ := ← j.getObjValAs? Nat "at", owner := ← j.getObjValAs? Nat "owner",
    env := ⟨← optional Json.getNat? (← j.getObjVal? "dist"), ← list cell (← j.getObjVal? "cells")⟩,
    next := ← list (optional Json.getNat?) (← j.getObjVal? "next"),
    callee := (j.getObjValAs? Nat "callee").toOption.getD 0 }

private def result (j : Json) : Except String Cell := do
  match ← j.getArr? with
  | #[y, k, v] => pure (← y.getNat?, kind (← k.getNat?), ← optional value v)
  | _ => throw "a result"

private def function (j : Json) : Except String Fn := do
  pure ⟨← j.getObjValAs? Nat "entry", ← optional Json.getNat? (← j.getObjVal? "growth"),
    ← list (list result) (← j.getObjVal? "cases")⟩

/-- A proposal, from its text. -/
def read (j : Json) : Except String Cert := do
  unless (← j.getObjValAs? String "format") == "hc-cells/v1" do throw "not hc-cells/v1"
  let tail ← optional (fun t => do
    match ← t.getArr? with
    | #[o, k] => pure (← o.getNat?, kind (← k.getNat?))
    | _ => throw "the tail") (← j.getObjVal? "tail")
  let given ← list (fun g => do
    match ← g.getArr? with
    | #[o, r, x] => pure (← o.getNat?, ← key r x)
    | _ => throw "a given address") (← j.getObjVal? "given")
  pure {
    nodes := (← list node (← j.getObjVal? "nodes")).toArray, fns := (← list function (← j.getObjVal? "functions")).toArray,
    regions := (← list (fun k => kind <$> k.getNat?) (← j.getObjVal? "regions")).toArray,
    low := ← j.getObjValAs? Nat "low", step := ← j.getObjValAs? Nat "step", tail, given }

end HairyCairoChecker.EndToEnd.Cells
