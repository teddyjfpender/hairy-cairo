import HairyCairoChecker.Opt.Rewrite
import HairyCairoSpec.Opt.ZeroRange

/-! Check the zero-based unsigned interval at the public boundary of an
unmetered two-function program. The only other function must pass the
independent pure powering check. No updated range-check cursor is consumed
in the program. The public observation excludes final builtin cursors. -/

namespace HairyCairoChecker.Opt.ZeroRange

open Lean (Json)
open Rewrite

private def ap (i : Int) : CellR := ⟨.ap, i⟩

private def fp (i : Int) : CellR := ⟨.fp, i⟩

private def push (v : ResO) : Ins := ⟨.assert (ap 0) v, true, []⟩

private def flagHint : Json :=
  let cell := fun (i : Int) => Json.mkObj [("register", "AP"), ("offset", Lean.toJson i)]
  Json.mkObj [("TestLessThan", Json.mkObj [
    ("dst", cell 0), ("lhs", Json.mkObj [("Deref", cell (-1))]),
    ("rhs", Json.mkObj [("Immediate", "0x100000000000000000000000000000000")])])]

private def original (rc : CellR) : List Ins :=
  let last := push (.cell (fp (-3)))
  let next := push (.bin false rc (.imm 1))
  [⟨.addAp (.imm 1), false, []⟩, push (.imm 0),
   ⟨.assert (fp (-3)) (.bin false (ap 0) (.cell (ap (-1)))), true, []⟩,
   ⟨.jnz (.imm 7) (ap 0), true, [flagHint]⟩,
   push (.bin false (ap (-2)) (.imm (2^128))),
   ⟨.assert (ap (-1)) (.dd rc 0), false, []⟩, ⟨.jump (.imm 9) true, false, []⟩,
   ⟨.assert (ap (-2)) (.dd rc 0), false, []⟩,
   next, push (.cell (ap (-4))), last, ⟨.jump (.imm 6) true, false, []⟩,
   next, last, last]

private def basic (p : V1.Sierra) (id : Nat) (names : List String) : Bool :=
  match p.types.lookup id with
  | some t => t.args.isEmpty && names.contains t.generic
  | none => false

private def typed (p : V1.Sierra) (entry : Nat) (f : Fn) : Except String Nat := do
  let [first, loop] := p.funcs.mergeSort (fun a b => a.entry ≤ b.entry)
    | throw "expected one caller and one range loop"
  let rc :: args := first.params.map Prod.snd | throw "missing range checker"
  let bound :: inputs := args.reverse | throw "missing unsigned endpoint"
  let [token, result] := first.rets | throw "bad return layout"
  unless entry == 0 && first.entry == entry && loop.entry > entry && first.id != loop.id &&
      f.entry == 0 && f.params == first.params.length && f.returns == 2 &&
      rc == token && basic p rc ["RangeCheck"] &&
      basic p bound ["u8", "u16", "u32", "u64", "u128"] &&
      basic p result ["felt252"] && inputs.all (· == result) do
    throw "expected a typed unsigned endpoint, felt arguments and one felt result"
  let range :: carry := loop.params.map Prod.snd | throw "missing loop parameters"
  let some ty := p.types.lookup range | throw "unknown range type"
  let [elem] := ty.args | throw "bad range parameters"
  unless ty.generic == "IntRange" && V1.typeArg elem == some bound &&
      !carry.isEmpty && carry.all (· == result) && loop.rets == range :: carry do
    throw "incompatible range loop signature"
  return carry.length

private def carryArg (rc : Int) (i : Ins) : Bool :=
  match i.body with
  | .assert dst rhs => dst == ap 0 && i.incAp && i.hints.isEmpty && match rhs with
    | .imm _ => true
    | .cell ⟨.fp, off⟩ => rc < off && off < -3
    | _ => false
  | _ => false

/-- Check both arms, the cursor save, callee arguments, direct call and projected
return. The next function is precisely five words after the call. Requiring
both witnesses makes Power.check validate the entire callee too. -/
def check (p : V1.Sierra) (entry : Nat) (f : Fn) (a b : List Ins)
    (witness cert : Json) : Except String Unit := do
  unless witness == Json.mkObj [("function", f.name), ("kind", "zero_range")] &&
      (← cert.getObjValAs? (Array Json) "loops").size == 2 do
    throw "expected a paired zero-range and power witness"
  let k ← typed p entry f
  let off := -(f.params : Int) - 2
  let rc := fp off
  let pro := original rc
  let args := (a.drop pro.length).take k
  unless args.length == k && args.all (carryArg off) do throw "bad initial values"
  let [_, _, _, value, _] := a.drop (pro.length + k) | throw "bad range epilogue"
  let .assert _ (.cell ⟨.ap, slot⟩) := value.body | throw "bad result projection"
  unless -(k : Int) - 1 ≤ slot && slot ≤ -2 do throw "result outside carried values"
  let finish := fun ptr => [⟨.call (.imm 5) true, false, []⟩, push (.cell ptr),
    push (.cell (ap slot)), ⟨.ret, false, []⟩]
  let save : Ins := ⟨.assert (fp 0) (.cell (ap (-(k : Int) - 3))), false, []⟩
  unless sameCode a (pro ++ args ++ save :: finish (fp 0)) do
    throw "changed zero-based interval, cursor save, call or return"
  unless sameCode b ([push (.imm 0), push (.cell (fp (-3)))] ++ args ++ finish rc) do
    throw "changed unsigned endpoint, carried arguments, cursor, call or result"

end HairyCairoChecker.Opt.ZeroRange
