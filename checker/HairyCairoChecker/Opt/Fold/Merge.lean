import HairyCairoChecker.Opt.Rewrite

/-! # Reconstruct the unsigned merge routine

The code at word zero splits an array into a ceiling half and a floor
half. Quotient, bit and reconstruction constrain the DivMod hint.
At each merge comparison a range check on right-left, or right-left
plus 2^128, forces the order. Equal values come from the left first.
Output buffers are fresh, including for singleton arrays. -/

namespace HairyCairoChecker.Opt.Fold.Merge

open Lean (Json toJson)
open Rewrite (words)

private def ap (k : Int) : CellR := ⟨.ap,k⟩
private def fp (k : Int) : CellR := ⟨.fp,k⟩
private def cell (c : CellR) : Json :=
  Json.mkObj [("register",if c.reg == .ap then "AP" else "FP"),("offset",toJson c.off)]
private def readAt (c : CellR) : Json := Json.mkObj [("Deref",cell c)]
private def allocate (c : CellR) : Json := Json.mkObj [("AllocSegment",Json.mkObj [("dst",cell c)])]
private def half : Json := Json.mkObj [("DivMod",Json.mkObj [
  ("lhs",readAt (fp 0)), ("rhs",Json.mkObj [("Immediate","0x2")]),
  ("quotient",cell (ap 0)), ("remainder",cell (ap 1))])]
private def smaller : Json := Json.mkObj [("TestLessThan",Json.mkObj [
  ("lhs",readAt (ap (-1))), ("rhs",readAt (ap (-2))), ("dst",cell (ap 0))])]

private inductive Line where
  | op (i : Ins)
  | jump (name : String)
  | call (name : String)
  | branch (name : String) (c : CellR) (hints : List Json)

private def Line.size : Line → Nat
  | .op i => i.size
  | _ => 2

private def Line.lower (pc : Nat) (labels : List (String × Nat)) (l : Line) : Except String Ins := do
  let offset := fun name => do
    let some dst := labels.lookup name | throw "missing merge block"
    pure (DoI.imm ((dst : Int)-pc))
  match l with
  | .op i => return i
  | .jump name => return ⟨.jump (← offset name) true,false,[]⟩
  | .call name => return ⟨.call (← offset name) true,false,[]⟩
  | .branch name c hints => return ⟨.jnz (← offset name) c,!hints.isEmpty,hints⟩

private def push (r : ResO) : Line := .op ⟨.assert (ap 0) r,true,[]⟩
private def save (x : CellR) : Line := push (.cell x)
private def inc (x : CellR) : Line := push (.bin false x (.imm 1))
private def load (i : Int) : Line := push (.dd (ap i) 0)
private def store (x dst : Int) : Line := .op ⟨.assert (ap x) (.dd (ap dst) 0),false,[]⟩
private def diff (u v : CellR) : Line := .op ⟨.assert u (.bin false (ap 0) (.cell v)),true,[]⟩
private def ret : Line := .op ⟨.ret,false,[]⟩
private def saveResult (slot fromAP : Int) (h : List Json := []) : Line :=
  .op ⟨.assert (fp slot) (.cell (ap fromAP)),false,h⟩

private def blocks : List (String × List Line) :=
  let rc := fp (-5)
  let lo := fp (-4)
  let hi := fp (-3)
  [("sort", [
    diff hi lo, .branch "nonempty" (fp 0) [],
    save rc,save lo,save hi,.call "original",ret]),
   -- A nondecreasing prefix is copied to a fresh segment. The first
   -- failed comparison enters merge sort on the untouched original input.
   ("nonempty", [
    .op ⟨.addAp (.imm 1),false,[allocate (ap 0)]⟩,
    push (.dd lo 0),store (-1) (-2),save rc,inc lo,inc (fp 1)]),
   ("scan", [
    diff hi (ap (-2)),.branch "inspect" (ap (-1)) [],
    save (ap (-4)),push (.imm 0),save (fp 1),save (ap (-5)),ret]),
   ("inspect", [
    push (.dd (ap (-3)) (-1)),load (-4),.branch "inversion" (ap 0) [smaller],
    diff (ap (-2)) (ap (-3)),store (-1) (-8),store (-3) (-6),
    inc (ap (-8)),inc (ap (-8)),inc (ap (-8)),.jump "scan"]),
   ("inversion", [
    diff (ap (-2)) (ap (-3)),push (.bin false (ap (-1)) (.imm (2^128))),
    store (-1) (-9),inc (ap (-9)),save lo,save hi,.call "recur",ret]),
   -- The children consume nonempty slices. Their singleton results are
   -- read only by the parent, which always creates a new output buffer.
   ("recur", [
    diff hi lo,.op ⟨.assert (fp 0) (.bin false (ap 0) (.imm 1)),true,[]⟩,
    .branch "split" (fp 1) [],save rc,push (.imm 0),save lo,save hi,ret]),
   ("split", [
    .op ⟨.assert (ap 0) (.dd rc 0),true,[half]⟩,
    push (.bin true (ap 0) (.cell (ap 0))),
    push (.bin true (fp 2) (.imm 2)),
    .op ⟨.assert (fp 0) (.bin false (fp 4) (.cell (fp 3))),false,[]⟩,
    diff hi (fp 2),.op ⟨.addAp (.imm 4),false,[]⟩,
    inc rc,save lo,save (fp 5),.call "recur",
    saveResult 6 (-2),saveResult 7 (-1),
    save (ap (-4)),save (fp 5),save hi,.call "recur",
    saveResult 8 (-1) [allocate (fp 9)],
    save (ap (-4)),save (fp 6),save (ap (-4)),save (fp 9)]),
   -- FP+7 and FP+8 are end pointers. FP+9 holds the fresh output base.
   -- The header is (rc,left,right,dst). The copy loop has (rc,end,src,dst).
   ("merge", [
    diff (fp 7) (ap (-3)),.branch "right" (ap (-1)) [],
    save (ap (-5)),save (fp 8),save (ap (-5)),save (ap (-5)),.jump "copy"]),
   ("right", [
    diff (fp 8) (ap (-3)),.branch "compare" (ap (-1)) [],
    save (ap (-6)),save (fp 7),save (ap (-7)),save (ap (-6)),.jump "copy"]),
   ("compare", [
    load (-5),load (-5),.branch "smaller" (ap 0) [smaller],
    diff (ap (-2)) (ap (-3)),store (-1) (-10),store (-4) (-7),
    inc (ap (-10)),inc (ap (-10)),save (ap (-10)),inc (ap (-10)),.jump "merge"]),
   ("smaller", [
    diff (ap (-2)) (ap (-3)),push (.bin false (ap (-1)) (.imm (2^128))),
    store (-1) (-11),store (-4) (-8),
    inc (ap (-11)),save (ap (-11)),inc (ap (-11)),inc (ap (-11)),.jump "merge"]),
   ("copy", [
    diff (ap (-3)) (ap (-2)),.branch "drain" (ap (-1)) [],
    save (ap (-5)),push (.imm 0),save (fp 9),save (ap (-5)),ret]),
   ("drain", [
    load (-3),store (-1) (-3),save (ap (-6)),save (ap (-6)),
    inc (ap (-6)),inc (ap (-6)),.jump "copy"])]

/-- Place the new recursive entry before the original program. -/
def entryCode (oldEntry : Nat) : Except String (List Ins) := do
  let mut starts := []
  let mut size := 0
  for (name,ls) in blocks do
    starts := (name,size) :: starts
    size := size + (ls.map Line.size).sum
  starts := ("original",size+oldEntry) :: starts
  let mut pc := 0
  let mut out := #[]
  for (_,ls) in blocks do
    for l in ls do
      let i ← l.lower pc starts
      out := out.push i
      pc := pc + i.size
  unless pc == size do throw "merge routine size mismatch"
  return out.toList

/-- Direct callers of the old sort must enter the checked replacement.
Every other instruction in the suffix keeps its original displacement. -/
def redirect (entry delta : Nat) (pc : Nat) (i : Ins) : Ins :=
  match i.body with
  | .call (.imm k) true =>
    if (pc : Int)+k == (entry : Int) then
      {i with body := .call (.imm (-Int.ofNat (delta+pc))) true}
    else i
  | _ => i

end HairyCairoChecker.Opt.Fold.Merge
