import HairyCairoChecker.Opt.O2
import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoSpec.Opt.Power

/-! # Translation validation of a binary powering candidate

The input and output are unmetered CASM IR. The checker reads the actual
instructions independently of the producer. An old frame of w values is
mapped to a frame holding the sparse difference D, the comparison flag,
the remaining bit index (negated), the quotient and the same w values.
The transformation represented by the frame is x ↦ x + D·(x,1).

The lift, including the layout of the digit gadget and return-cell ABI, is
trusted as in Opt/Exec. The algebraic obligations are checked by the
normaliser (eqP_sound), the digit check models arbitrary hint values
(Opt.Power.power_sound) and the iteration theorem is refine_countdown.
-/

namespace HairyCairoChecker.Opt.Power

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Opt

private def ap (offset : Int) : CellR := ⟨.ap, offset⟩

private def same (a b : Ins) : Bool :=
  a.body == b.body && a.incAp == b.incAp && a.hints == b.hints

private def sameCode (a b : List Ins) : Bool :=
  a.length == b.length && (a.zip b).all fun p => same p.1 p.2

private def words (xs : List Ins) : Nat := (xs.map Ins.size).sum

private def copy (i : Int) : Ins := ⟨.assert (ap 0) (.cell (ap i)), true, []⟩

private def push (r : ResO) : Ins := ⟨.assert (ap 0) r, true, []⟩

private def store (i n : Int) : Ins := ⟨.assert (ap i) (.imm n), false, []⟩

private def jnz (i n : Int) : Ins := ⟨.jnz (.imm n) (ap i), false, []⟩

private def jump (n : Int) : Ins := ⟨.jump (.imm n) true, false, []⟩

private def hint (q : Int) : Json :=
  let cell := fun (i : Int) => Json.mkObj [("register", "AP"), ("offset", Lean.toJson i)]
  Json.mkObj [("DivMod", Json.mkObj [
    ("lhs", Json.mkObj [("Deref", cell q)]), ("rhs", Json.mkObj [("Immediate", "0x2")]),
    ("quotient", cell 1), ("remainder", cell 0)])]

-- Exact control flow of the only permitted hint. The offsets are in words.
-- At pc 3 the non-top case jumps to pc 11. At pc 16 b=0 falls through,
-- b≠0 jumps to pc 24 which checks b=1. The product is nonzero except
-- at r=55,59 by Power.test_oneAt. bad' is pushed at pc 20, 28 or 31.
private def digitCode (w : Nat) : List Ins :=
  let q := -(w : Int) - 1
  let k := q - 1
  let bad := k - 1
  [ ⟨.assert (ap 2) (.bin true (ap 1) (.imm 2)), true, [hint q]⟩,
    ⟨.assert (ap (q - 1)) (.bin false (ap 1) (.cell (ap (-1)))), true, []⟩,
    ⟨.jnz (.imm 8) (ap (k - 2)), true, []⟩,
    store (bad - 3) 0, store (-2) 0, store (-3) 1,
    push (.bin false (ap (k - 3)) (.imm 59)),
    push (.bin false (ap (k - 4)) (.imm 55)),
    push (.bin true (ap (-2)) (.cell (ap (-1)))),
    jnz (-6) 8, jnz (-1) 10, push (.imm 0), jump 11, store (-6) 1,
    jnz (-1) 5, copy (bad - 6), jump 4, push (.imm 1) ]

private abbrev Stack := List Poly

-- The head is the top occupied cell [ap-1]. Every operand must be present.
private def readStack (s : Stack) (c : CellR) : Except String Poly := do
  unless c.reg == .ap && c.off < 0 do throw "expected earlier stack operand"
  let some v := s[(-c.off - 1).toNat]? | throw s!"read below the power frame at {c.off}"
  pure v

private def evalStraight (initial : Stack) (code : List Ins)
    (home : Option (Int × Poly) := none) : Except String Stack := do
  let mut s := initial
  for i in code do
    let .assert dst r := i.body | throw "non-arithmetic instruction in a power block"
    unless i.incAp && i.hints.isEmpty do throw "expected one pure push"
    let readCell := fun (c : CellR) => match c.reg, home with
      | .fp, some (k, p) => if c.off == k then pure p else throw "other fp operand"
      | _, _ => readStack s c
    let op := fun (b : DoI) => match b with
      | .cell c => readCell c
      | .imm k => pure (Poly.const (felt k))
    let value ← if dst == ap 0 then
      match r with
      | .cell c => readCell c
      | .dd .. => throw "indirect read in a power block"
      | .imm k => pure (Poly.const (felt k))
      | .bin mul a b => do
        let x ← readCell a
        let y ← op b
        if mul && x.length * y.length > 1024 then throw "power product too large"
        pure (if mul then Poly.mul x y else Poly.add x y)
    else do
      let .bin false a b := r | throw "expected inverse addition"
      let t ← if a == ap 0 then op b else do
        unless b == .cell (ap 0) do throw "missing fresh summand"
        readCell a
      pure (Poly.sub (← readCell dst) t)
    let normal := canon value
    if normal.length > 256 || normal.any (fun t => t.2.length > 4) then throw "power expression too large"
    s := normal :: s
  pure s

-- In the shared prologue and epilogue permit one unknown per instruction,
-- either a direct push or subtraction with the unknown one of two summands.
-- Only the prologue may define fp homes. No return inspects data below v.
private def frameCode (params : Nat) (homes : Option (List Bool)) (ready : List Bool)
    (code : List Ins) : Except String (List Bool) := do
  let mut written := ready
  for i in code do
    if let .addAp (.imm gap) := i.body then
      unless homes.isNone && i.hints.isEmpty && 0 < gap && gap ≤ 64 do throw "invalid frame gap"
      written := List.replicate gap.toNat false ++ written
      continue
    let .assert dst rhs := i.body | throw "expected frame assertion"
    unless i.incAp && i.hints.isEmpty do throw "expected a pure frame push"
    let prior := fun (c : CellR) => match c.reg with
      | .ap => c.off < 0 && written[(-c.off - 1).toNat]? == some true
      | .fp => (-(params : Int) - 2 ≤ c.off && c.off ≤ -3) ||
          (0 ≤ c.off && (homes.getD written.reverse)[c.off.toNat]? == some true)
    let valid := match rhs with
      | .dd .. => false
      | .imm _ => dst == ap 0
      | .cell a => dst == ap 0 && prior a
      | .bin mul a (.imm _) => (dst == ap 0 && prior a) || (!mul && prior dst && a == ap 0)
      | .bin mul a (.cell b) =>
        (dst == ap 0 && prior a && prior b) ||
          (!mul && prior dst && ((a == ap 0 && prior b) || (prior a && b == ap 0)))
    unless valid do throw "frame operand outside the old state, arguments or prologue"
    written := true :: written
  pure written

private abbrev Slot := Nat × Nat

private structure Layout where
  w : Nat
  counter : Int
  stride : Int
  slots : List Slot
  live : List Nat
  update : Nat

private def layout (j : Json) : Except String Layout := do
  let w ← j.getObjValAs? Nat "width"
  let d ← j.getObjValAs? Int "counter"
  let k ← j.getObjValAs? Int "stride"
  let n ← j.getObjValAs? Nat "update_instructions"
  unless 0 < w && w ≤ 12 && -(w : Int) ≤ d && d < 0 && (k == 1 || k == -1) && n ≤ 1024 do
    throw "invalid power dimensions, stride or counter"
  let slots ← (← j.getObjValAs? (Array Json) "slots").toList.mapM fun p => do
    let #[x, y] ← p.getArr? | throw "expected matrix coordinates"
    let (u, v) := (← x.getNat?, ← y.getNat?)
    unless u < w && v ≤ w do throw "matrix coordinate out of bounds"
    pure (u, v)
  unless slots.eraseDups == slots do throw "duplicate matrix coordinate"
  let live := (← j.getObjValAs? (Array Nat) "live").toList
  unless live.eraseDups == live && live.all (· < w) && live.contains ((w : Int) + d).toNat do
    throw "invalid live slots"
  pure ⟨w, d, k, slots, live, n⟩

private def Layout.width (l : Layout) : Nat := l.w + 3 + l.slots.length

private def vector (w : Nat) (stack : Stack) : List Poly := (stack.take w).reverse

private def matchesVec (a b : List Poly) : Bool :=
  a.length == b.length && (a.zip b).all fun ⟨x,y⟩ => eqP x y

/-- Equality checked by this pass holds in every assignment to the frame. -/
theorem matchesVec_sound {a b : List Poly} (h : matchesVec a b = true) (ρ : Val) :
    a.map (Poly.eval ρ) = b.map (Poly.eval ρ) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [matchesVec]
  | cons x xs ih =>
    cases b with
    | nil => simp [matchesVec] at h
    | cons y ys =>
      simp [matchesVec] at h
      have tail : matchesVec xs ys = true := by
        simp [matchesVec]
        exact ⟨h.1, h.2.2⟩
      rw [List.map_cons, List.map_cons, eqP_sound ρ _ _ h.2.1, ih tail]

private def applyMatrix (l : Layout) (frame v : List Poly) : List Poly :=
  let cells := ((frame.drop (l.w + 3)).take l.slots.length).reverse
  let sparse := l.slots.zip cells
  let augmented := v ++ [Poly.const 1]
  (List.range l.w).map fun i =>
    sparse.foldl (fun acc ⟨(r,c),k⟩ =>
      if r == i then Poly.add acc (Poly.mul k (augmented[c]?.getD [])) else acc)
      (v[i]?.getD [])

private def project (l : Layout) (s : Stack) : List Poly :=
  (vector l.w s).zipIdx.map fun (v, i) => if l.live.contains i then v else Poly.const 0

private def checkInit (l : Layout) (head old initCode : List Ins) : Except String Unit := do
  let s := (List.range l.w).map fun (i : Nat) => Poly.atom (.var i)
  let diff := fun (fr : Stack) => Poly.sub fr[1]! fr[0]!
  -- An initial i - end is a useful invariant. This is derived from
  -- already checked instructions and independently re-established below.
  let home := match (head.takeWhile (fun i => match i.body with
      | .assert .. | .addAp .. => true | _ => false)).getLast? with
    | some ⟨.assert ⟨.ap,-1⟩ (.bin false ⟨.ap,0⟩ (.cell ⟨.fp,c⟩)),true,[]⟩ =>
      if l.counter == -1 && l.w ≥ 2 && l.live.contains (l.w-2) then some (c, diff s) else none
    | _ => none
  let original ← evalStraight s old home
  if home.isSome && !(eqP (diff original) (diff s)) then throw "difference is not invariant"
  -- A cancellation involving an unwritten cell is still an invalid VM read.
  let ready := ((List.range l.w).map (fun i => l.live.contains i)).reverse
  let _ ← frameCode 0 (some []) ready initCode
  let frame ← evalStraight s initCode
  let init := vector l.w frame
  unless initCode.length == l.width && matchesVec init (project l s) do throw "changed initial vector"
  let d ← readStack s (ap l.counter)
  let expected := if l.stride == -1 then d else Poly.neg d
  unless eqP frame[l.w]! expected && eqP frame[l.w+1]! (Poly.const (felt (-251))) &&
      eqP frame[l.w+2]! (Poly.const 0) do throw "initial count, bit index or flag differs"
  unless (frame.drop (l.w + 3) |>.take l.slots.length).all (fun p => (asConst p).isSome) do
    throw "initial matrix depends on runtime data"
  unless matchesVec (applyMatrix l frame init) (project l original) do
    throw "the matrix is not the original state transition"
  unless eqP (← readStack original (ap l.counter)) (Poly.add d (Poly.const (felt l.stride))) do
    throw "the original counter does not have the stated stride"

private def checkUpdate (l : Layout) (code : List Ins) (b : Bool) : Except String Unit := do
  let before := (List.range l.width).map fun (i : Nat) => Poly.atom (.var i)
  let bit := Poly.const (if b then 1 else 0)
  let q' := Poly.atom (.arg 0)
  let flag := Poly.atom (.arg 1)
  let k := before[l.w+1]!
  let a := Poly.add k (Poly.const (felt 59))
  let c := Poly.add k (Poly.const (felt 55))
  let after ← evalStraight ([flag, Poly.mul a c, c, a, Poly.add q' q', q', bit] ++ before) code
  unless code.length ≥ l.width && eqP after[l.w]! q' && eqP after[l.w+1]! (Poly.add k (Poly.const 1)) &&
      eqP after[l.w+2]! flag do throw "quotient, digit counter or comparison flag differs"
  let v := vector l.w before
  unless matchesVec (vector l.w after) (if b then applyMatrix l before v else v) do
    throw "conditional matrix application failed"
  -- A fresh argument vector distinguishes squaring from equality on the run's state alone.
  let arbitrary := (List.range l.w).map fun (i : Nat) => Poly.atom (.arg (i + 2))
  unless matchesVec (applyMatrix l after arbitrary)
      (applyMatrix l before (applyMatrix l before arbitrary)) do throw "new matrix is not the square"

private def isAssert (i : Ins) : Bool := match i.body with | .assert .. => true | _ => false

private def splitOld (old : List Ins) (f : Fn) (l : Layout) :
    Except String (List Ins × List Ins × List Ins) := do
  let pro := old.takeWhile fun i => match i.body with
    | .assert .. | .addAp .. => true
    | _ => false
  let enter :: rest := old.drop pro.length | throw "no entry test"
  let backExit := rest.takeWhile isAssert
  let ret :: nonzero := rest.drop backExit.length | throw "missing return"
  let exit := backExit ++ [ret]
  let step := nonzero.takeWhile isAssert
  let back :: last := nonzero.drop step.length | throw "missing loop test"
  unless same ret ⟨.ret, false, []⟩ && sameCode last exit do throw "exit blocks differ"
  unless same enter (jnz l.counter (2 + words exit)) && same back (jnz l.counter (-(words step : Int))) do
    throw "unexpected loop condition or target"
  let available ← frameCode f.params none [] pro
  unless l.w ≤ available.length && f.returns ≤ backExit.length do throw "incomplete entry or return frame"
  let ready := ((List.range l.w).map (fun i => l.live.contains i)).reverse
  unless (available.zip ready).all (fun (present, needed) => present || !needed) do
    throw "an initial slot is unassigned"
  -- The unrolled source never reads a slot excluded by the projection.
  let after ← frameCode f.params (some available.reverse) ready step
  unless (after.zip ready).all (fun (present, needed) => present || !needed) do
    throw "a live cell in the next frame is unassigned"
  let _ ← frameCode f.params (some available.reverse) ready backExit
  pure (pro ++ [enter] ++ exit, step, exit)

private def checkBlock (f : Fn) (old new : List Ins) (j : Json) : Except String Unit := do
  let l ← layout j
  let (head, step, exit) ← splitOld old f l
  unless sameCode (new.take head.length) head do throw "changed entry or zero-trip path"
  let initCode := (new.drop head.length).take l.width
  let digit := digitCode l.w
  let remaining := new.drop (head.length + l.width)
  unless sameCode (remaining.take digit.length) digit do throw "unconstrained or changed division digit"
  let update := (remaining.drop digit.length).take l.update
  let branch := jnz (-(l.w : Int) - 1) (-((words digit + words update) : Int))
  unless update.length == l.update &&
      sameCode (remaining.drop (digit.length + l.update)) (branch :: exit) do
    throw "changed termination, back edge or return"
  checkInit l head step initCode
  checkUpdate l update false
  checkUpdate l update true

private def fieldArg (p : V1.Sierra) (ty : Nat) : Bool :=
  match p.types.lookup ty with
  | some d => d.args.isEmpty &&
    ["felt252","u8","u16","u32","u64","u128","i8","i16","i32","i64","i128"].contains d.generic
  | none => false

private def checkParams (p : V1.Sierra) (entry : Nat) (f : Fn) : Except String Unit := do
  let some sf := p.funcs.find? (·.entry == entry) | throw "unknown Sierra entry"
  let mut params := 0
  for (_,ty) in sf.params do
    if fieldArg p ty then params := params + 1
    else
      let some d := p.types.lookup ty | throw "unknown parameter type"
      let [arg] := d.args | throw "non-scalar parameter"
      let some t := V1.typeArg arg | throw "expected range parameter"
      unless d.generic == "IntRange" && fieldArg p t do throw "non-scalar range"
      params := params + 2
  unless params == f.params do throw "Sierra argument layout differs"
  let ret ← sf.rets.mapM fun ty => do
    let some n := p.typeSize ty | throw "unsized return type"
    pure n
  unless ret.sum == f.returns do throw "Sierra return layout differs"

private def block (d : Doc) (f : Fn) : List (Nat × Ins) :=
  let (_, last) := d.range f
  d.code.toList.filter (fun (pc,_) => f.entry ≤ pc && pc < last)

private def checkKept (a b : Doc) (f g : Fn) : Except String Unit := do
  let (_, stop) := a.range f
  let old := block a f
  let new := block b g
  unless old.length == new.length do throw "instruction count changed"
  for ((pc,i),(pc',i')) in old.zip new do
    let expected ← match i.body with
      | .call (.imm k) true => do
        let t := (pc : Int) + k
        if t < 0 then throw "negative call target"
        let some callee := a.fnAt? t.toNat | throw "call enters a function body"
        let some dest := b.fnNamed? callee.name | throw "missing callee"
        pure { i with body := .call (.imm ((dest.entry : Int) - pc')) true }
      | .jnz (.imm k) _ | .jump (.imm k) true => do
        let t := (pc : Int) + k
        unless (f.entry : Int) ≤ t && t < (stop : Int) && (a.at? t.toNat).isSome do
          throw "branch across functions or into an immediate"
        pure i
      | .call .. | .jnz .. | .jump .. => throw "unknown control transfer"
      | _ => pure i
    unless same expected i' do throw s!"undeclared instruction change at {pc}"

private def validateDoc (p : V1.Sierra) (s j : Json) (d : Doc) : Except String Unit := do
  if let .ok gas := j.getObjVal? "gas" then
    unless gas == Lean.toJson false do throw "metered CASM or invalid gas flag"
  let names := d.fns.map (·.name)
  let entries := d.fns.map (·.entry)
  unless names.eraseDups == names && entries.eraseDups == entries && entries.contains 0 do
    throw "duplicate name, duplicate entry or missing initial function"
  unless (← j.getObjValAs? Nat "code_size") == d.size do throw "code size differs"
  for (row,(pc,_)) in (← j.getObjValAs? (Array Json) "instructions").toList.zip d.code.toList do
    unless (← row.getObjValAs? Nat "pc") == pc do throw "bad program counter"
  let funcs ← s.getObjValAs? (Array Json) "funcs"
  unless funcs.size == d.fns.length && p.funcs.length == d.fns.length do throw "function count differs"
  let rows ← j.getObjValAs? (Array Json) "functions"
  for (f,row) in d.fns.zip rows.toList do
    let entry ← row.getObjValAs? Nat "entry_statement"
    let [sf] := funcs.toList.filter fun v => (v.getObjValAs? Nat "entry_point").toOption == some entry
      | throw "missing or ambiguous Sierra entry"
    let name ← (← sf.getObjVal? "id").getObjValAs? String "debug_name"
    unless name == f.name && (d.at? f.entry).isSome do throw "invalid CASM function entry"

/-- Check the binary powering pass against the supplied unmetered Sierra
signature and CASM input. No filename in the certificate is authoritative. -/
def check (s old new cert : Json) : Except String String := do
  unless (← cert.getObjValAs? String "format") == "hc-cert/casm-power/v1" do throw "expected casm-power/v1"
  unless (← s.getObjValAs? Nat "version") == 1 && (s.getObjVal? "sierra_program").isOk == false do
    throw "expected Sierra v1"
  let p ← V1.Sierra.parse s
  if p.types.any (fun (_,d) => d.generic == "GasBuiltin") then throw "metered Sierra"
  let a ← parseDoc old
  let b ← parseDoc new
  validateDoc p s old a
  validateDoc p s new b
  let order := fun (d : Doc) => (d.fns.mergeSort (fun f g => f.entry ≤ g.entry)).map (·.name)
  unless order a == order b do throw "physical function order changed"
  let loops ← (← cert.getObjValAs? (Array Json) "loops").toList.mapM fun j => do
    pure (← j.getObjValAs? String "function", j)
  let changed := loops.map (·.1)
  unless !changed.isEmpty && changed.eraseDups == changed &&
      changed.all (fun name => (a.fnNamed? name).isSome) do throw "empty, duplicate or unknown power target"
  let rows ← old.getObjValAs? (Array Json) "functions"
  for ((f,g),row) in (a.fns.zip b.fns).zip rows.toList do
    unless f.name == g.name && f.params == g.params && f.returns == g.returns do
      throw "signature or function order changed"
    match loops.lookup f.name with
    | some witness =>
      checkParams p (← row.getObjValAs? Nat "entry_statement") f
      (checkBlock f ((block a f).map (·.2)) ((block b g).map (·.2)) witness).mapError
        (fun msg => s!"{f.name}: {msg}")
    | none => checkKept a b f g
  pure s!"accepted: casm-power, {changed.length} loop(s), canonical digits and squared transitions \
    (refine_countdown, matchesVec_sound). Unmetered, CASM lift and return-cell ABI trusted."

end HairyCairoChecker.Opt.Power
