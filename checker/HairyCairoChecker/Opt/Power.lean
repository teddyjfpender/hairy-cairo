import HairyCairoChecker.Opt.Convolution
import HairyCairoChecker.Sha256
import HairyCairoChecker.Opt.Rewrite
import HairyCairoChecker.Opt.ZeroRange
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
open Rewrite
open HairyCairoSpec HairyCairoSpec.Opt

private def ap (offset : Int) : CellR := ⟨.ap, offset⟩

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
    (home : Option (Int × Poly) := none) (args : Nat := 0) (maxTerms : Nat := 256) :
    Except String Stack := do
  let mut s := initial
  for i in code do
    let .assert dst r := i.body | throw "non-arithmetic instruction in a power block"
    unless i.incAp && i.hints.isEmpty do throw "expected one pure push"
    let readCell := fun (c : CellR) => match c.reg, home with
      | .fp, some (k, p) => if c.off == k then pure p else throw "other fp operand"
      | .fp, none => do
        unless c.off ≤ -3 && -c.off ≤ (args : Int) + 2 do throw "outside scalar inputs"
        pure (Poly.atom (.arg (-c.off - 3).toNat))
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
    if normal.length > maxTerms || normal.any (fun t => t.2.length > 4) then throw "power expression too large"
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

-- No internal caller can rely on a particular AP displacement. Each
-- argument has an independent atom; the top return cells stay in ABI order.
private def checkScalar (p : V1.Sierra) (entry : Nat) (f : Fn) (a b : List Ins) :
    Except String Unit := do
  let [sf] := p.funcs | throw "expected a single scalar entry"
  unless sf.entry == entry && f.returns > 0 && f.params ≤ 1024 do throw "scalar signature"
  for ty in sf.params.map Prod.snd ++ sf.rets do
    let some d := p.types.lookup ty | throw "unknown argument"
    unless d.generic == "felt252" && d.args.isEmpty do throw "expected felt252"
  checkParams p entry f
  unless b.length < a.length && words b ≤ words a && a.length ≤ 1025 do
    throw "expected fewer pushes and no growth"
  let replay := fun (code : List Ins) => do
    let ⟨.ret, false, []⟩ :: rev := code.reverse | throw "missing scalar ret"
    unless f.returns ≤ rev.length do throw "short return"
    for i in rev do
      let .assert dst _ := i.body | throw "non-scalar instruction"
      unless dst == ap 0 do throw "expected fresh AP cell"
    let stack ← evalStraight [] rev.reverse none f.params
    pure (vector f.returns stack)
  unless matchesVec (← replay a) (← replay b) do throw "changed scalar result"

-- All original instructions and the new suffix must be pure pushes.
-- In particular no pointer or call can observe the change in AP height.
private def pureBody (code : List Ins) : Except String (List Ins) := do
  let ⟨.ret, false, []⟩ :: rev := code.reverse | throw "missing return"
  for i in rev do
    let .assert dst _ := i.body | throw "effectful instruction"
    unless dst == ap 0 do throw "expected fresh AP cell"
  return rev.reverse

private def checkCyclic (p : V1.Sierra) (entry : Nat) (f : Fn) (a b : List Ins)
    (j : Json) : Except String Unit := do
  let [sf] := p.funcs | throw "ambiguous entry"
  unless sf.entry == entry && f.returns > 0 && f.params ≤ 1024 && a.length ≤ 32769 &&
      b.length < a.length && words b ≤ words a do throw "invalid cyclic costs or frame"
  let felt := fun ty => match p.types.lookup ty with
    | some d => d.generic == "felt252" && d.args.isEmpty
    | none => false
  for (_,ty) in sf.params do
    unless felt ty do throw "expected felt inputs"
  for ty in sf.rets do
    unless felt ty do
      let some d := p.types.lookup ty | throw "unknown return"
      unless d.generic == "Struct" && d.args.length > 1 do throw "expected felt tuple"
      for arg in d.args.drop 1 do
        let some t := V1.typeArg arg | throw "bad tuple"
        unless felt t do throw "nonfelt result"
  checkParams p entry f
  let n ← j.getObjValAs? Nat "n"
  let slots ← j.getObjValAs? (List Int) "inputs"
  let roots ← j.getObjValAs? (List Nat) "roots"
  let count ← j.getObjValAs? Nat "pushes"
  let method ← j.getObjValAs? String "algorithm"
  unless [4,8,16,32,64,128].contains n && slots.length == 2*n && roots.length == n &&
      slots.eraseDups == slots && slots.all (fun i => -(f.params : Int) ≤ i && i < 0) &&
      count ≥ n && count < b.length do throw "invalid cyclic witness"
  let original ← pureBody a
  unless original.length ≥ f.returns do throw "short original"
  -- A result can combine two coefficients and a surrounding linear form.
  -- Keep the original power budget for smaller products and for other passes.
  let budget := max 256 (3*n)
  let old ← evalStraight [] original none f.params budget
  let args := slots.toArray.map fun i => Atom.arg (-i-1).toNat
  let atom := fun (i : Nat) => args[i]?.getD (.arg 0)
  let expected := (List.range n).map
    (HairyCairoSpec.Opt.Convolution.coefficient n atom (fun i => atom (n+i)))
  -- Check every coefficient in the original computational graph. The
  -- producer may suggest positions but cannot assert the operation.
  let values := old.reverse.toArray
  for (index,poly) in roots.zip expected do
    let some v := values[index]? | throw "invalid original root"
    unless eqP v poly do throw "not a cyclic product"
  let kernel := b.take count
  if method == "ntt" then
    Convolution.checkRegion n slots kernel
  else
    unless ["direct","kar2","kar4","kar8"].contains method do throw "unknown cyclic plan"
    let cells ← evalStraight [] kernel none f.params
    unless matchesVec (vector n cells) expected do throw "wrong polynomial plan"
  -- The suffix can access only arguments and the n established coefficients.
  -- Re-evaluate it and compare every live ABI result, including unrelated data.
  let rest ← pureBody (b.drop count)
  let out ← evalStraight expected.reverse rest none f.params budget
  unless out.length ≥ f.returns && matchesVec (vector f.returns old) (vector f.returns out) do
    throw "changed surrounding computation"

/-- Check the binary powering pass against the supplied unmetered Sierra
signature and CASM input. No filename in the certificate is authoritative. -/
def check (s old new cert : Json) : Except String String := do
  let checked ← Rewrite.check "hc-cert/casm-power/v1" (fun p entry f a b j => do
      if (j.getObjValAs? String "kind").toOption == some "cyclic" then
        checkCyclic p entry f a b j
      else if (j.getObjValAs? String "kind").toOption == some "algebra" then
        checkScalar p entry f a b
      else if (j.getObjValAs? String "kind").toOption == some "zero_range" then
        ZeroRange.check p entry f a b j cert
      else
        checkParams p entry f
        checkBlock f a b j) s old new cert
  pure s!"accepted: casm-power, {checked} function(s), canonical digits and squared transitions \
    (refine_countdown, matchesVec_sound). Unmetered, typed inputs, CASM lift and return-cell ABI trusted."

/-- Bind the caller-selected profile and exact input and output bytes before
replaying the ordinary structural witness. A bare v1 proof cannot be used here. -/
def checkBound (target : String) (source old new : ByteArray) (cert : Json) :
    Except String String := do
  unless ["2.19.6", "2.22.0"].contains target do throw "unsupported Cairo target"
  let witness ← cert.getObjVal? "witness"
  let expected := Json.mkObj [
    ("format", .str "hc-cert/algebra/v1"), ("target", .str target),
    ("field", .str "felt252"), ("gas", .bool false),
    ("source", .str (Sha256.hexDigest source)), ("old", .str (Sha256.hexDigest old)),
    ("new", .str (Sha256.hexDigest new)), ("witness", witness)]
  unless cert == expected do throw "algebra certificate binding mismatch"
  let parse := fun (bytes : ByteArray) => do
    let some text := String.fromUTF8? bytes | throw "invalid UTF-8"
    Json.parse text
  check (← parse source) (← parse old) (← parse new) witness

end HairyCairoChecker.Opt.Power
