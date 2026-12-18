import HairyCairoChecker.Opt.Rewrite
import HairyCairoSpec.Opt.Unroll

/-! # Checked pointer unrolling

Recover the original cut and every exit from the two documents. Construct a
naively unrolled reference using the same steps and the same test at each
boundary. Compare the replacement to it under the identity relation by
checkLoop. The reference construction is part of the trusted CASM lift.
The iteration grouping law is Unroll.unroll_sound.
-/

namespace HairyCairoChecker.Opt.Unroll

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Opt
open Rewrite

private def ap (off : Int) : CellR := ⟨.ap, off⟩

private def test (off k : Int) : Ins := ⟨.jnz (.imm k) (ap off), false, []⟩

private def isEq (i : Ins) : Bool := match i.body with | .assert .. => true | _ => false

private def ret : Ins := ⟨.ret, false, []⟩

-- Each stack cell is a builtin pointer (true) or a field element (false).
-- This prevents applying field identities to relocatable cells, and catches
-- reads of unassigned cells even in expressions simplified away by the lift.
private abbrev Types := List Bool

private def frame (width : Nat) : Types := List.replicate (width-1) false ++ [true]

private def read (args homes stack : Types) (c : CellR) : Except String Bool := do
  let val := match c.reg with
    | .ap => if c.off < 0 then stack[(-c.off-1).toNat]? else none
    | .fp => if c.off ≤ -3 then args[(-c.off-3).toNat]? else
             if c.off ≥ 0 then homes[c.off.toNat]? else none
  let some t := val | throw s!"operand outside the live frame {repr c}"
  return t

private def infer (args homes initial : Types) (code : List Ins) : Except String Types := do
  let mut st := initial
  for i in code do
    let .assert a r := i.body | throw "expected an assertion"
    unless i.hints.isEmpty do throw "unexpected hint"
    let value := read args homes st
    let mem := fun (ptr : CellR) (k : Int) => do
      unless (← value ptr) && 0 ≤ k do throw "invalid builtin address"
      pure false
    if !i.incAp then
      let .dd ptr k := r | throw "expected a builtin access"
      let _ ← mem ptr k
      if ← value a then throw "storing an address in a builtin"
      continue
    let t ← if a == ap 0 then
      match r with
      | .cell c => value c
      | .imm _ => pure false
      | .dd ptr k => mem ptr k
      | .bin false x (.imm k) => do
        let ptr ← value x
        if ptr && !(0 < k && k ≤ 32767) then throw "invalid pointer increment"
        pure ptr
      | _ => throw "unsupported push"
    else do
      let .bin false x (.cell y) := r | throw "expected a subtraction"
      unless x == ap 0 && !(← value a) && !(← value y) do throw "invalid subtraction"
      pure false
    st := t :: st
  return st

private def localDoc (f : Fn) (code : List Ins) : Doc := Id.run do
  let mut ins := #[]
  let mut pc := 0
  for i in code do
    ins := ins.push (pc,i)
    pc := pc + i.size
  return ⟨[{f with entry := 0}], ins, pc⟩

-- Count cells, not Sierra type IDs. A helper can also return a unit
-- value for the loop expression. Require an actual empty struct and a
-- computed size of zero, independent of debug names and declared flags.
private def scalarWidth (p : V1.Sierra) (ts : List Nat) : Except String Nat := do
  let mut width := 0
  for t in ts do
    let some ty := p.types.lookup t | throw "unknown scalar type"
    let some cells := p.typeSize t | throw "unsized scalar type"
    if ty.generic == "Struct" then
      let [name] := ty.args | throw "nonempty struct"
      unless (name.getObjVal? "UserType").isOk && cells == 0 do throw "expected empty struct"
    else
      unless ty.args.isEmpty && cells == 1 &&
          ["felt252","u8","u16","u32","u64","u128"].contains ty.generic do
        throw "expected a scalar argument"
    width := width + cells
  pure width

private def checkTypes (p : V1.Sierra) (entry : Nat) (f : Fn) (stride : Nat) :
    Except String Unit := do
  let some sf := p.funcs.find? (·.entry == entry) | throw "no Sierra signature"
  let (_, ptr) :: args := sf.params | throw "missing builtin"
  let out :: rets := sf.rets | throw "missing outgoing builtin"
  let some d := p.types.lookup ptr | throw "unknown builtin"
  let size := match d.generic with
    | "Pedersen" => 3
    | "Poseidon" => 6
    | "Bitwise" => 5
    | _ => 0
  let inputs ← scalarWidth p (args.map Prod.snd)
  let outputs ← scalarWidth p rets
  unless stride == size && size > 0 && d.args.isEmpty && out == ptr &&
      p.typeSize ptr == some 1 && f.params == inputs + 1 && f.returns == outputs + 1 do
    throw "builtin ABI differs"

private def checkBlock (p : V1.Sierra) (entry : Nat) (f : Fn) (old new : List Ins) (j : Json) :
    Except String Unit := do
  let n ← j.getObjValAs? Nat "factor"
  let w ← j.getObjValAs? Nat "width"
  let stride ← j.getObjValAs? Nat "stride"
  unless 2 ≤ n && n ≤ 8 && 2 ≤ w && w ≤ 32 && old.length ≤ 512 && new.length ≤ 4096 do
    throw "unsupported unrolling dimensions"
  checkTypes p entry f stride
  let pro := old.takeWhile isEq
  let enter :: rest := old.drop pro.length | throw "missing zero test"
  let .jnz _ ⟨.ap,d⟩ := enter.body | throw "missing conditional entry"
  let out := rest.takeWhile isEq
  let ret0 :: nonzero := rest.drop out.length | throw "missing zero return"
  let exit := out ++ [ret]
  let step := nonzero.takeWhile isEq
  let back :: last := nonzero.drop step.length | throw "missing back edge"
  unless same ret0 ret && sameCode last exit && -(w : Int) < d && d < 0 &&
      same enter (test d (2 + words exit)) && same back (test d (-(words step : Int))) do
    throw "expected matching tests and return blocks"
  let head := pro ++ [enter] ++ exit
  unless sameCode (new.take head.length) head do throw "changed entry or zero exit"
  let args := frame f.params
  let homes ← infer args [] [] pro
  let initial := frame w
  unless homes.take w == initial do throw "unexpected initial frame"
  let env := infer args homes.reverse
  let next ← env initial step
  unless next.length == 2*w && next.take w == initial &&
      (← env initial out).take f.returns == frame f.returns do throw "incorrect source layout"
  let some bump := step.find? (·.incAp) | throw "missing pointer advance"
  unless same bump ⟨.assert (ap 0) (.bin false (ap (-(w : Int))) (.imm stride)), true, []⟩ do
    throw "expected the record increment first"
  let cut := words head
  let mut rest' := new.drop head.length
  let mut offset := 0
  let mut state := initial
  for i in [0:n] do
    let body := rest'.takeWhile isEq
    let edge :: exits := rest'.drop body.length | throw "missing internal exit test"
    let result := exits.takeWhile isEq
    let r :: more := exits.drop result.length | throw "missing early return"
    let final := i + 1 == n
    let displacement := if final then -((offset + words body : Nat) : Int) else (3 + words result : Nat)
    unless same r ret && same edge (test d displacement) do throw "incorrect test, jump or return"
    let st ← env state body
    unless st.length == state.length + (if final then w else w-1) && st[(-d-1).toNat]? == some false do
      throw "unexpected block width or condition type"
    unless (← env st result).take f.returns == frame f.returns do throw "incorrect result layout"
    rest' := more
    offset := offset + words body + 3 + words result
    state := st
  unless rest'.isEmpty && state.take w == initial do throw "unexpected tail or back-edge frame"
  let copies := (List.replicate (n-1) (step ++ [enter] ++ exit)).flatten
  let plain := head ++ copies ++ step ++ [test d (-((words copies + words step : Nat) : Int))] ++ exit
  let localFn := { f with entry := 0 }
  let ref ← liftLoop (localDoc f plain) localFn cut w
  let cand ← liftLoop (localDoc f new) localFn cut w
  let vars := (List.range w).map (fun (k : Nat) => -((k : Int)+1))
  let idRel : Rel := ⟨vars.map (fun k => (k, Poly.atom (.var k))), []⟩
  for t in [ref.prog.body, cand.prog.body] do
    unless (treeVars vars t).all vars.contains && Tree.covers vars t do throw "state outside checked window"
  unless checkLoop ref.prog cand.prog idRel do
    throw "grouped memory events, constraints, branches, returns or next state differ"

/-- Check the unrolled IR against the old program and the Sierra signature. -/
def check (s old new cert : Json) : Except String String := do
  let checked ← Rewrite.check "hc-cert/casm-unroll/v1" checkBlock s old new cert
  pure s!"accepted: casm-unroll, {checked} loop(s), unroll_sound and checkLoop_sound. \
    Unmetered, CASM lift, builtin segments and return-cell ABI trusted."

end HairyCairoChecker.Opt.Unroll
