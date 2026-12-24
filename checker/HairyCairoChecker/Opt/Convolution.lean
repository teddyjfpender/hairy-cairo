import HairyCairoChecker.Opt.Casm
import HairyCairoSpec.Opt.Convolution
import HairyCairoSpec.Casm.Encoding
import HairyCairoChecker.Sha256
import Lean.Data.Json

/-! Standalone replay of the unmetered cyclic NTT benchmark. Only the assembled
words and hint table have execution authority. No reliance on pretty printing. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Opt.Convolution Lean

namespace HairyCairoChecker.Opt.Convolution

private inductive Side where
  | x | y | product
  deriving BEq

-- Linear forms in x, y or the independently checked pointwise products.
private structure Form where
  side : Side
  coeff : Array Felt
  deriving BEq

private def unitForm (side : Side) (n i : Nat) : Form :=
  ⟨side, (Array.replicate n (0 : Felt)).setIfInBounds i 1⟩

private def combine (op : Felt → Felt → Felt) (a b : Form) : Except String Form := do
  unless a.side == b.side do throw "mixed vector spaces"
  return ⟨a.side, a.coeff.zipWith op b.coeff⟩

private def operand (n : Nat) (stack : Array Form) (reg : Register) (off : Offset) :
    Except String Form := do
  match reg with
  | .fp =>
    let j := off.val + (2*n : Nat) + 2
    unless 0 ≤ j && j < (2*n : Nat) do throw "outside argument frame"
    return unitForm (if j.toNat < n then .x else .y) n (j.toNat % n)
  | .ap =>
    let j := off.val + stack.size
    unless 0 ≤ j && j < stack.size do throw "read before push"
    let some v := stack[j.toNat]? | throw "invalid AP"
    return v

private def step (n : Nat) (a : Array (Array Felt)) (stack : Array Form)
    (freq : Nat) (i : Instruction) (imm : Nat) : Except String (Form × Nat) := do
  unless i.opcode == .assertEq && i.opcodeExtension == .stone &&
      i.apUpdate == .add1 && i.pcUpdate == .regular do throw "unsupported instruction"
  let get := operand n stack
  -- Subtraction is encoded as a = b + [ap]. The destination is already known.
  if i.res == .add && i.op1Addr == .ap && i.off2.val == 0 then
    let v ← combine (· - ·) (← get i.dstRegister i.off0) (← get i.op0Register i.off1)
    return (v, freq)
  unless i.dstRegister == .ap && i.off0.val == 0 do throw "write outside fresh AP"
  if i.res == .op1 && i.op1Addr == .ap && i.op0Register == .fp && i.off1.val == -1 then
    return (← get .ap i.off2, freq)
  let l ← get i.op0Register i.off1
  if i.op1Addr == .imm then
    unless i.res == .mul && i.off2.val == 1 && imm < PRIME do throw "invalid scale"
    return (⟨l.side, l.coeff.map (· * Felt.ofNat' imm)⟩, freq)
  let r ← match i.op1Addr with
    | .ap => get .ap i.off2
    | .fp => get .fp i.off2
    | _ => throw "invalid source"
  if i.res == .add then return (← combine (· + ·) l r, freq)
  let some coeff := a[freq]? | throw "extra frequency"
  unless i.res == .mul && l == ⟨.x, coeff⟩ && r == ⟨.y, coeff⟩ do
    throw "forward transform or pointwise product mismatch"
  return (unitForm .product n freq, freq+1)

private def word (code : Array Json) (pc : Nat) : Except String Nat := do
  let some item := code[pc]? | throw "truncated program"
  let s ← item.getStr?
  let some w := s.toNat? | throw "invalid word"
  unless toString w == s && w < PRIME do throw "noncanonical word"
  return w

private def replay (n : Nat) (a b : Array (Array Felt)) (doc : Json) : Except String Unit := do
  let code ← (← doc.getObjVal? "bytecode").getArr?
  let ins ← (← doc.getObjVal? "instructions").getArr?
  unless ins.size > n && ins.size ≤ 4096 && code.size ≤ 5200 do throw "unsupported program size"
  let mut pc := 0
  let mut freq := 0
  let mut stack := #[]
  for j in [:ins.size] do
    let some info := ins[j]? | throw "missing metadata"
    let w ← word code pc
    let some i := decode w | throw "bad instruction encoding"
    unless (← info.getObjVal? "pc") == toJson pc &&
        (← info.getObjVal? "size") == toJson i.size &&
        (← info.getObjVal? "hints") == Json.arr #[] do throw "invalid layout or hint"
    if j+1 == ins.size then
      unless i == retInstruction do throw "missing ret"
    else
      let imm ← if i.size == 2 then word code (pc+1) else pure 0
      let (v, next) ← step n a stack freq i imm
      let output := j+n+1 ≥ ins.size
      unless (i.res == .op1) == decide output do throw "expected contiguous return copies"
      if output then
        let some coeff := b[j+n+1-ins.size]? | throw "invalid output position"
        unless v == ⟨.product, coeff⟩ do throw "inverse transform or output order mismatch"
      stack := stack.push v
      freq := next
    pc := pc + i.size
  unless freq == n && pc == code.size do throw "incomplete program"

private def power (x : Felt) (e : Nat) : Nat → Felt
  | 0 => 1
  | k+1 =>
    let t := power x (e/2) k
    if e%2 == 0 then t*t else t*t*x

private def matrix (n : Nat) (w scale : Felt) : Array (Array Felt) :=
  let is := (List.range n).toArray
  let table := is.map fun i => power w i 8 * scale
  is.map fun i => is.map fun j => table[(i*j)%n]?.getD 0

private def entry (m : Array (Array Felt)) (i j : Nat) : Felt :=
  ((m[i]?.getD #[])[j]?).getD 0

-- Re-index only the declared arguments. All temporary references remain
-- relative to the new kernel. No scratch cell preceding the kernel is visible.
private def lowerPush (slots : List Int) (i : Ins) : Except String (Instruction × Nat) := do
  let .assert dst rhs := i.body | throw "expected arithmetic push"
  unless i.incAp && i.hints.isEmpty do throw "expected fresh unhinted cell"
  let cell := fun (c : CellR) => do
    if c.reg == .ap then
      unless -32768 ≤ c.off && c.off ≤ 0 do throw "bad temporary"
      pure (Register.ap, Offset.ofInt c.off)
    else
      let index := slots.idxOf (c.off+2)
      unless index < slots.length do throw "unknown transform argument"
      pure (Register.fp, Offset.ofInt (index - (slots.length : Int) - 2))
  let (reg, off) ← cell dst
  let (a, b, op) ← match rhs with
    | .cell v => pure (none, DoI.cell v, Res.op1)
    | .bin mul a b => pure (some a, b, if mul then Res.mul else Res.add)
    | _ => throw "unsupported transform operand"
  let (r, u) ← match a with
    | none => pure (Register.fp, Offset.ofInt (-1))
    | some v => cell v
  let (addr, v, imm) ← match b with
    | .imm k => do
      unless 0 ≤ k && k < (PRIME : Int) do throw "noncanonical twiddle"
      pure (Op1Addr.imm, Offset.ofInt 1, k.toNat)
    | .cell c => do
      let (s,t) ← cell c
      pure (if s == .ap then Op1Addr.ap else Op1Addr.fp, t, 0)
  return (⟨off,u,v,reg,r,addr,op,.regular,.add1,.assertEq,.stone⟩, imm)

/-- Validate a transform embedded in a larger straight-line entry. Reuse the
standalone symbolic interpreter and the same all-input matrix certificate. -/
def checkRegion (n : Nat) (slots : List Int) (code : List Ins) : Except String Unit := do
  unless [4,8,16,32,64,128].contains n && slots.length == 2*n &&
      code.length > n && code.length ≤ 4096 do throw "invalid transform dimensions"
  let root := power 3 ((PRIME-1)/n) 252
  let some inv := Felt.inverse? root | throw "noninvertible root"
  let some scale := Felt.inverse? (Felt.ofNat' n) | throw "noninvertible length"
  unless power root n 8 == 1 && power root (n/2) 8 == -1 do throw "wrong order"
  let a := matrix n root 1
  let b := matrix n inv scale
  let mut freq := 0
  let mut stack := #[]
  let stop := code.length - n
  for ins in code do
    let (i, imm) ← lowerPush slots ins
    let (v, next) ← step n a stack freq i imm
    unless (i.res == .op1) == decide (stack.size ≥ stop) do throw "bad kernel boundary"
    if stack.size ≥ stop then
      let some coeff := b[stack.size-stop]? | throw "unexpected output"
      unless v == ⟨.product, coeff⟩ do throw "changed inverse or coefficient order"
    stack := stack.push v
    freq := next
  unless freq == n && compact n (entry a) (entry b) do throw "invalid transform identity"

private def check (full : Bool) (target : String) (n : Nat) (raw : ByteArray) (cert : Json) :
    Except String Unit := do
  unless ["2.19.6", "2.22.0"].contains target && [4,8,16,32,64,128].contains n do
    throw "unsupported profile or size"
  let root := power 3 ((PRIME-1)/n) 252
  let some inv := Felt.inverse? root | throw "noninvertible root"
  let some scale := Felt.inverse? (Felt.ofNat' n) | throw "noninvertible length"
  unless power root n 8 == 1 && power root (n/2) 8 == -1 do throw "wrong order"
  let expected := Json.mkObj [
    ("format", toJson "hc-cyclic/v1"), ("target", toJson target), ("gas", toJson false),
    ("field", toJson (toString PRIME)), ("length", toJson n), ("entry", toJson 0),
    ("inputs", toJson [n,n]), ("outputs", toJson n), ("root", toJson (toString root.val)),
    ("inverse", toJson (toString inv.val)), ("scale", toJson (toString scale.val)),
    ("artifact", toJson (HairyCairoChecker.Sha256.hexDigest raw))]
  unless cert == expected do throw "certificate mismatch"
  let some text := String.fromUTF8? raw | throw "invalid UTF-8"
  let a := matrix n root 1
  let b := matrix n inv scale
  replay n a b (← Json.parse text)
  let verify := if full then valid else compact
  unless verify n (entry a) (entry b) do throw "character or inverse identity failed"

/-- Check a single complete NTT artifact under an independently supplied profile and length. -/
def run (args : List String) : IO UInt32 := do
  let (full, rest) := match args with
    | "--full" :: tail => (true, tail)
    | _ => (false, args)
  let [target, size, path, proof] := rest | do
    IO.eprintln "usage: hc-check cyclic-convolution [--full] TARGET N ARTIFACT CERT"
    return 2
  let raw ← IO.FS.readBinFile path
  let text ← IO.FS.readFile proof
  let result := do
    let some n := size.toNat? | throw "invalid length"
    check full target n raw (← Json.parse text)
  match result with
  | .ok _ => IO.println "checked cyclic convolution"; return 0
  | .error e => IO.eprintln e; return 1

end HairyCairoChecker.Opt.Convolution
