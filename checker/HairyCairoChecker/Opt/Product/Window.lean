import HairyCairoChecker.Opt.Rewrite
import HairyCairoSpec.Opt.Product

/-! Exact input and replacement templates for a u128 guarantee with a
constant u64 factor. A verifier consumes a linear token and range-check
pointer. Neither the address nor either operand is chosen by the certificate. -/

namespace HairyCairoChecker.Opt.Product

open Lean (Json toJson)
open Rewrite

/-- Stack cell relative to AP. -/
def ap (d : Int) : CellR := ⟨.ap, d⟩
/-- Cell in the current call frame. -/
def fp (d : Int) : CellR := ⟨.fp, d⟩

/-- Serialized hint operand. -/
def cell (x : CellR) : Json :=
  Json.mkObj [("register", if x.reg == .fp then "FP" else "AP"), ("offset", toJson x.off)]

private def readCell (c : CellR) : Json := Json.mkObj [("Deref", cell c)]

private def split (x : CellR) (k : Nat) (q r : Int) : List Json :=
  let hx := "0x" ++ String.ofList (Nat.toDigits 16 k)
  [Json.mkObj [("DivMod", Json.mkObj [("lhs", readCell x),
    ("rhs", Json.mkObj [("Immediate", Json.str hx)]), ("quotient", cell (ap q)),
    ("remainder", cell (ap r))])]]

private def wide (a b : CellR) : List Json :=
  [Json.mkObj [("WideMul128", Json.mkObj [("lhs", readCell a), ("rhs", readCell b),
    ("high", cell (ap 0)), ("low", cell (ap 1))])]]

private def afterPush (c : CellR) (d : Int) : CellR :=
  if c.reg == .ap then ap (c.off - d) else c

private def put (a : CellR) (r : ResO) (inc : Bool := false) (h : List Json := []) : Ins :=
  ⟨.assert a r, inc, h⟩

private def push (r : ResO) : Ins := put (ap 0) r true

/-- Parameters at the original WideMul128 instruction. The caller has
established the old lowering. The verifier consumes exactly nine RC
cells and produces fifteen auxiliary stack cells. -/
structure Site where
  /-- Enclosing function. -/
  fn : Fn
  /-- The statement issuing the guarantee. -/
  statement : Nat
  /-- PC of the multiplication hint. -/
  pc : Nat
  /-- Range-check pointer parameter. -/
  rc : CellR
  /-- Offset of the first cell checked by the old verifier. -/
  first : Int
  /-- Left operand at the hint. -/
  lhs : CellR
  /-- Right operand at the hint. -/
  rhs : CellR

private def limb : Int := 2^64
private def radix : Int := 2^128

/-- Full old hint and verifier, including the literal instruction immediately
before the multiplication. -/
def Site.original (v : Site) (k : Int) : List Ins :=
  let check := fun (x n : Int) (inc : Bool) => put (ap x) (.dd v.rc (v.first+n)) inc
  [push (.imm k),
   ⟨.addAp (.imm 2), false, wide v.lhs v.rhs⟩,
   put (ap 2) (.bin false (ap 0) (.imm (radix-limb))) true (split (afterPush v.lhs 2) (2^64) 1 0),
   check 1 0 true, check (-2) 1 true, check (-2) 2 false,
   push (.bin true (ap (-2)) (.imm limb)),
   put (afterPush v.lhs 6) (.bin false (ap (-1)) (.cell (ap (-4)))),
   push (.bin true (ap (-4)) (.cell (afterPush v.rhs 6))),
   push (.bin true (ap (-4)) (.cell (afterPush v.rhs 7))),
   put (ap 2) (.bin false (ap 1) (.imm (radix-limb))) true (split (ap (-1)) (2^64) 0 1),
   check 1 3 true, check (-1) 4 true, check (-3) 5 false,
   push (.bin true (ap (-3)) (.imm limb)),
   put (ap (-5)) (.bin false (ap (-1)) (.cell (ap (-3)))),
   push (.bin true (ap (-3)) (.imm limb)),
   put (ap 3) (.bin false (ap (-7)) (.cell (ap (-1)))) true,
   put (ap 0) (.bin false (ap (-1)) (.imm (radix-2*limb))) true (split (ap 2) (2^128) (-1) (-13)),
   check (-1) 6 true, check (-3) 7 true, check (-16) 8 false,
   put (ap (-2)) (.bin true (ap (-4)) (.imm radix)),
   put (ap (-1)) (.bin false (ap (-2)) (.cell (ap (-16)))),
   put (ap (-17)) (.bin false (ap (-9)) (.cell (ap (-4))))]

/-- A field product, exact reconstruction and three checks, as in
HairyCairoSpec.Opt.Product.equivalent. The hint itself remains in place. -/
def Site.replacement (v : Site) : List Ins :=
  [push (.bin true (afterPush v.lhs 2) (.cell (afterPush v.rhs 2))),
   push (.bin true (ap (-3)) (.imm radix)),
   put (ap (-2)) (.bin false (ap (-1)) (.cell (ap (-3)))),
   put (ap (-4)) (.dd v.rc v.first),
   put (ap (-3)) (.dd v.rc (v.first+1)),
   push (.bin false (ap (-4)) (.imm (radix-limb))),
   put (ap (-1)) (.dd v.rc (v.first+2))]

/-- First instruction of the verifier. -/
def Site.start (v : Site) : Nat := v.pc + 2
/-- First instruction following the verifier. -/
def Site.stop (v : Site) : Nat := v.start + 30

private def operand (j : Json) (key : String) : Except String CellR := do
  parseCell (← (← j.getObjVal? key).getObjVal? "Deref")

/-- Match one Sierra pair, including identity of the linear guarantee. -/
def site (p : V1.Sierra) (d : Doc) (starts : Array Nat) (i : Nat) : Except String Site := do
  let some (.invoke mul [_,_] [⟨none,[_,_,g]⟩]) := p.stmts[i]? | throw "expected product"
  let some (.invoke verify [_,g'] [⟨none,[_]⟩]) := p.stmts[i+1]? | throw "expected verifier"
  let some m := p.libfuncs.lookup mul | throw "no product declaration"
  let some z := p.libfuncs.lookup verify | throw "no verifier declaration"
  unless m.generic == "u128_guarantee_mul" && m.args.isEmpty && z.generic == "u128_mul_guarantee_verify"
      && z.args.isEmpty && g == g' do throw "different guarantee"
  let some pc := starts[i]? | throw "missing statement position"
  let [f] := d.fns.filter (fun f => f.entry ≤ pc && pc < (d.range f).2) | throw "product owner"
  let [sf] := p.funcs.filter (fun s => starts[s.entry]? == some f.entry) | throw "Sierra owner"
  let some (_,t) := sf.params.head? | throw "no range-check input"
  let some ty := p.types.lookup t | throw "no type declaration"
  unless ty.generic == "RangeCheck" && ty.args.isEmpty && f.params > 0 && f.entry + 2 ≤ pc do
    throw "product needs initial range-check parameter"
  let some ⟨.assert _ (.imm k),_,_⟩ := d.at? (pc-2) | throw "no literal"
  unless 0 ≤ k && k < limb do throw "literal outside u64"
  let some ⟨_,_,[h]⟩ := d.at? pc | throw "missing multiplication hint"
  let w ← h.getObjVal? "WideMul128"
  let a ← operand w "lhs"
  let b ← operand w "rhs"
  unless a == ap (-1) || b == ap (-1) do throw "literal not used"
  let valid := fun (c : CellR) => match c.reg with
    | .ap => c.off < 0
    | .fp => -(f.params : Int)-2 < c.off && c.off < -2
  unless valid a && valid b do throw "unavailable operand"
  let some ⟨.assert _ (.dd rc offset),_,_⟩ := d.at? (pc+4) | throw "range-check offset"
  unless rc == fp (-(f.params : Int)-2) && offset ≥ 0 do throw "not the input range-check buffer"
  let v : Site := ⟨f,i,pc,rc,offset,a,b⟩
  unless starts[i+1]? == some v.start && starts[i+2]? == some v.stop && v.stop < (d.range f).2 do
    throw "unexpected statement boundaries"
  let old := d.code.toList.filter (fun (q,_) => pc-2 ≤ q && q < v.stop)
  unless sameCode (old.map (·.2)) (v.original k) do throw "old product or verifier differs"
  return v

end HairyCairoChecker.Opt.Product
