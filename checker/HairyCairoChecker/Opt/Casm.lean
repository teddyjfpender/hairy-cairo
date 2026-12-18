import Lean.Data.Json
import HairyCairoSpec.Felt

/-! # `o2-casm/v0`: the CASM documents O2 reads and writes

The format `o2-run casm` writes and `hc-o2` rewrites (bench/o2/README.md): functions (`name`,
`entry`, `params`, `returns`) and instructions in upstream `cairo-lang-casm` 2.19.6's serde shape.
Hints stay JSON; the executor reads their cells (`Opt/Exec.lean`).
-/

namespace HairyCairoChecker.Opt

open Lean (Json)
open HairyCairoSpec

/-- A register. -/
inductive Reg where
  /-- `ap`. -/
  | ap
  /-- `fp`. -/
  | fp
  deriving DecidableEq, Repr, Inhabited

/-- `[reg + off]`. -/
structure CellR where
  /-- The base register. -/
  reg : Reg
  /-- The offset. -/
  off : Int
  deriving DecidableEq, Repr, Inhabited

/-- `DerefOrImmediate`. -/
inductive DoI where
  /-- A cell. -/
  | cell (c : CellR)
  /-- An immediate. -/
  | imm (v : Int)
  deriving DecidableEq, Repr, Inhabited

/-- `ResOperand`. -/
inductive ResO where
  /-- `[c]`. -/
  | cell (c : CellR)
  /-- `[[c] + k]`. -/
  | dd (c : CellR) (k : Int)
  /-- An immediate. -/
  | imm (v : Int)
  /-- `[a] + b` (`mul = false`) or `[a] * b`. -/
  | bin (mul : Bool) (a : CellR) (b : DoI)
  deriving DecidableEq, Repr, Inhabited

/-- An instruction body. -/
inductive Body where
  /-- `a = r`. -/
  | assert (a : CellR) (r : ResO)
  /-- `jmp`. -/
  | jump (t : DoI) (rel : Bool)
  /-- `jmp rel t if c != 0`. -/
  | jnz (t : DoI) (c : CellR)
  /-- `call`. -/
  | call (t : DoI) (rel : Bool)
  /-- `ret`. -/
  | ret
  /-- `ap += r`. -/
  | addAp (r : ResO)
  deriving DecidableEq, Repr, Inhabited

/-- An instruction. -/
structure Ins where
  /-- What it does. -/
  body : Body
  /-- `ap++`. -/
  incAp : Bool
  /-- Upstream's hints, as serde JSON. -/
  hints : List Json
  deriving Inhabited

/-- A function of the document. -/
structure Fn where
  /-- Upstream's function name. -/
  name : String
  /-- Entry pc. -/
  entry : Nat
  /-- Parameter cells. -/
  params : Nat
  /-- Return cells. -/
  returns : Nat
  deriving Repr, Inhabited

/-- An `o2-casm/v0` document with pcs. -/
structure Doc where
  /-- Functions in document order. -/
  fns : List Fn
  /-- `(pc, instruction)` in order. -/
  code : Array (Nat × Ins)
  /-- Total size in words. -/
  size : Nat
  deriving Inhabited

/-- Words an instruction occupies. -/
def Ins.size (i : Ins) : Nat :=
  let resImm : ResO → Nat
    | .imm _ => 1
    | .bin _ _ (.imm _) => 1
    | _ => 0
  let doiSize : DoI → Nat
    | .cell _ => 1
    | .imm _ => 2
  match i.body with
  | .assert _ r => 1 + resImm r
  | .jump t _ => doiSize t
  | .jnz t _ => doiSize t
  | .call t _ => doiSize t
  | .ret => 1
  | .addAp r => 1 + resImm r

/-- Parses `0x…` or `-0x…`. -/
def parseHexInt (s : String) : Except String Int := do
  let (neg, rest) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  unless rest.startsWith "0x" do throw s!"hex immediate expected: {s}"
  let digits := (rest.drop 2).toString
  if digits.isEmpty then throw s!"empty hex immediate {s}"
  let mut v : Nat := 0
  for ch in digits.toList do
    let d ← if '0' ≤ ch && ch ≤ '9' then pure (ch.toNat - '0'.toNat)
      else if 'a' ≤ ch && ch ≤ 'f' then pure (ch.toNat - 'a'.toNat + 10)
      else if 'A' ≤ ch && ch ≤ 'F' then pure (ch.toNat - 'A'.toNat + 10)
      else throw s!"bad hex digit in {s}"
    v := v * 16 + d
  pure (if neg then -(v : Int) else (v : Int))

/-- The single key of a serde enum object. -/
def single (j : Json) : Except String (String × Json) := do
  match j with
  | .obj kvs =>
    match kvs.toArray.toList with
    | [⟨k, v⟩] => pure (k, v)
    | _ => throw "single-key object expected"
  | _ => throw "object expected"

/-- `{"register": "AP"|"FP", "offset": n}`. -/
def parseCell (j : Json) : Except String CellR := do
  let r ← j.getObjValAs? String "register"
  let off ← j.getObjValAs? Int "offset"
  unless -32768 ≤ off && off < 32768 do throw "CASM cell offset outside i16"
  match r with
  | "AP" => pure ⟨.ap, off⟩
  | "FP" => pure ⟨.fp, off⟩
  | _ => throw s!"register {r}"

/-- Whether a JSON value is a bare cell object. -/
def isCellObj (j : Json) : Bool :=
  match j with
  | .obj kvs => kvs.size == 2 && (j.getObjVal? "register").isOk && (j.getObjVal? "offset").isOk
  | _ => false

/-- `DerefOrImmediate`. -/
def parseDoI (j : Json) : Except String DoI := do
  match ← single j with
  | ("Deref", c) => pure (.cell (← parseCell c))
  | ("Immediate", x) => pure (.imm (← parseHexInt (← x.getStr?)))
  | (k, _) => throw s!"DerefOrImmediate {k}"

/-- `ResOperand`. -/
def parseRes (j : Json) : Except String ResO := do
  match ← single j with
  | ("Deref", c) => pure (.cell (← parseCell c))
  | ("DoubleDeref", xs) =>
    match ← xs.getArr? with
    | #[c, k] => do
      let off ← k.getInt?
      unless -32768 ≤ off && off < 32768 do throw "CASM indirect offset outside i16"
      pure (.dd (← parseCell c) off)
    | _ => throw "DoubleDeref"
  | ("Immediate", x) => pure (.imm (← parseHexInt (← x.getStr?)))
  | ("BinOp", b) =>
    let op ← b.getObjValAs? String "op"
    let mul ← match op with
      | "Add" => pure false
      | "Mul" => pure true
      | _ => throw s!"op {op}"
    pure (.bin mul (← parseCell (← b.getObjVal? "a")) (← parseDoI (← b.getObjVal? "b")))
  | (k, _) => throw s!"ResOperand {k}"

/-- One instruction. -/
def parseIns (j : Json) : Except String Ins := do
  let body ← match ← single (← j.getObjVal? "body") with
    | ("AssertEq", x) => pure (Body.assert (← parseCell (← x.getObjVal? "a")) (← parseRes (← x.getObjVal? "b")))
    | ("Jump", x) => pure (Body.jump (← parseDoI (← x.getObjVal? "target")) (← x.getObjValAs? Bool "relative"))
    | ("Jnz", x) => pure (Body.jnz (← parseDoI (← x.getObjVal? "jump_offset")) (← parseCell (← x.getObjVal? "condition")))
    | ("Call", x) => pure (Body.call (← parseDoI (← x.getObjVal? "target")) (← x.getObjValAs? Bool "relative"))
    | ("Ret", _) => pure Body.ret
    | ("AddAp", x) => pure (Body.addAp (← parseRes x))
    | (k, _) => throw s!"instruction {k}"
  let incAp ← j.getObjValAs? Bool "inc_ap"
  -- Upstream's assembler has no encoding for `ap++` on a call, a ret or an `ap += x` (it panics:
  -- "A call instruction cannot have an ap++"); the lift (`explore`) would ignore the flag there,
  -- so an IR instruction that cannot be assembled is rejected here (review 4, finding 5).
  if incAp then
    match body with
    | .call .. => throw "a call cannot have ap++ (not encodable)"
    | .ret => throw "a ret cannot have ap++ (not encodable)"
    | .addAp .. => throw "an ap += cannot have ap++ (not encodable)"
    | _ => pure ()
  pure { body, incAp, hints := (← j.getObjValAs? (Array Json) "hints").toList }

/-- An `o2-casm/v0` document. -/
def parseDoc (j : Json) : Except String Doc := do
  let fmt ← j.getObjValAs? String "format"
  unless fmt == "o2-casm/v0" do throw s!"format {fmt}, expected o2-casm/v0"
  let fns ← (← j.getObjValAs? (Array Json) "functions").toList.mapM fun f => do
    pure { name := ← f.getObjValAs? String "name", entry := ← f.getObjValAs? Nat "entry",
           params := ← f.getObjValAs? Nat "params", returns := ← f.getObjValAs? Nat "returns" : Fn }
  let ins ← (← j.getObjValAs? (Array Json) "instructions").toList.mapM parseIns
  let mut pc := 0
  let mut code : Array (Nat × Ins) := #[]
  for i in ins do
    code := code.push (pc, i)
    pc := pc + i.size
  pure { fns, code, size := pc }

/-- The instruction at a pc (binary search over the ordered code). -/
def Doc.at? (d : Doc) (pc : Nat) : Option Ins :=
  let rec go (lo hi : Nat) (fuel : Nat) : Option Ins :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        match d.code[mid]? with
        | some (p, i) =>
          if p == pc then some i else if p < pc then go (mid + 1) hi fuel else go lo mid fuel
        | none => none
      else none
  go 0 d.code.size 64

/-- The function whose entry is `pc`. -/
def Doc.fnAt? (d : Doc) (pc : Nat) : Option Fn := d.fns.find? (·.entry == pc)

/-- The function named `n`. -/
def Doc.fnNamed? (d : Doc) (n : String) : Option Fn := d.fns.find? (·.name == n)

/-- `[entry, end)` of a function: up to the next entry in pc order. -/
def Doc.range (d : Doc) (f : Fn) : Nat × Nat :=
  let later := d.fns.filterMap fun g => if g.entry > f.entry then some g.entry else none
  (f.entry, later.foldl min d.size)

/-- An immediate as a field element. -/
def felt (v : Int) : Felt := Felt.ofInt v

end HairyCairoChecker.Opt
