import MeteredStackScale

/-! Local instruction regressions on the pinned MultisigAccountUpgradeable
bytecode. PC, AP and FP come from the getter and setter paths. These checks
exercise the reader in isolation and make no assertion of path reachability. -/
open Lean CairoVM CairoVM.Contracts.Metered MeteredPayment MeteredPayment.Flow

namespace MeteredStackScaleCheck

private structure Site where
  load : Nat
  slot : Nat
  pc : Nat
  ap : Nat
  fp : Nat
  dst : Nat
  operand : Nat
  top : Nat
  left : Bool

private def sites : List Site :=
  [⟨4516,21,4533,29,16,26,27,29,true⟩,
   ⟨7773,43,7790,51,38,48,49,51,true⟩,
   ⟨5923,78,5935,85,32,85,81,86,false⟩,
   ⟨5923,78,5936,86,32,86,82,87,false⟩]

private def radix := 2^32

private def equation (q : Class) (s : Site) (k : Nat) (facts : List Fact) : Bool :=
  match stackScaled q s.pc s.ap s.fp k facts with
  | some row => row.dst == s.dst && row.operand == s.operand
  | none => false

private def loaded (q : Class) (s : Site) (k : Nat) : Bool :=
  match asserted q s.load s.slot s.fp with
  | some row => decide (row.fact = .lit s.slot k) && equation q s k [row.fact]
  | none => false

-- Test the continuation on a single real instruction followed by the
-- standard class return sentinel. The continuation must see the scale
-- fact and the exact final AP. This miniature class is synthetic.
private def continuation (i : Felt) (s : Site) (top : Nat) (facts : List Fact) : Bool :=
  let q : Class := ⟨#[i],[],[]⟩
  let t : Goal := ⟨top,[.scale s.dst s.operand radix],[],[]⟩
  (stackScale radix (prove q t 1) 0 s.ap s.fp [] facts).isSome

private def test (q : Class) (s : Site) : Except String Unit := do
  let here := s!"pc {s.pc}"
  let some i := q.code[s.pc]? | throw s!"{here} outside class"
  let facts := [Fact.lit s.slot radix]
  unless loaded q s radix && continuation i s s.top facts do
    throw s!"{here} missing scale fact or wrong register update"
  if equation q s radix [] || continuation i s s.top [] ||
      continuation i s (s.top+1) facts || equation q s radix [.lit (s.slot+1) radix] then
    throw s!"{here} accepted missing evidence, wrong slot or wrong AP"
  let changed := {q with code := q.code.setIfInBounds (s.load+1) (Felt.ofNat 17)}
  if loaded changed s radix || equation changed s radix [.lit s.slot 17] ||
      !loaded changed s 17 then throw s!"{here} failed changed coefficient check"
  -- Increase just the displacement of the literal operand. Then move
  -- just the other source. Neither produces the original equation.
  for delta in [2^16,2^32] do
    let moved := {q with code := q.code.setIfInBounds s.pc (Felt.ofNat (i.val+delta))}
    if equation moved s radix facts then throw s!"{here} retained a moved operand"
    let coefficient := if s.left then delta == 2^16 else delta == 2^32
    if coefficient && (stackScaled moved s.pc s.ap s.fp radix facts).isSome then
      throw s!"{here} reused a literal from another cell"

private def controls (q : Class) : Except String Json := do
  for s in sites do test q s
  -- Right factor at [fp-7] instead of [ap-7]. The two bases differ.
  let fpCase : Class := ⟨#[Felt.ofNat 0x48487ff97ffc8000],[],[]⟩
  let some row := stackScaled fpCase 0 85 32 radix [.lit 25 radix]
    | throw "FP-relative input rejected"
  unless row.dst == 85 && row.operand == 81 &&
      (stackScaled fpCase 0 85 32 radix [.lit 78 radix]).isNone do
    throw "FP-relative input used the AP base"
  -- Preserve the original immediate reader, including its continuation.
  let some immediate := scaled q 20 7 7 | throw "missing original immediate scale"
  let k := 313594649253062377472
  let small : Class := ⟨q.code.extract 20 22,[],[]⟩
  let goal : Goal := ⟨8,[.scale 7 5 k],[],[]⟩
  unless decide (immediate.fact = .scale 7 5 k) &&
      (prove small goal 2 0 7 7 [] []).isSome && (stackScaled q 20 7 7 k [.lit 5 k]).isNone do
    throw "immediate and stack scale rules disagree"
  return Json.mkObj [("stack_pcs",toJson (sites.map Site.pc)),("immediate_pc",toJson 20)]

/-- Read the decimal projection produced by the paired release driver. -/
def run (path : String) : IO Unit := do
  let raw ← IO.FS.readFile path
  let result : Except String Json := do
    let words : Array String ← Json.parse raw >>= fromJson?
    let code ← words.mapM fun (s : String) => do
      let some n := s.toNat? | throw "invalid field word"
      unless toString n == s && n < feltModulus do throw "noncanonical field word"
      pure (Felt.ofNat n)
    controls ⟨code,[],[]⟩
  match result with
  | .ok value => IO.println value.compress
  | .error reason => throw (IO.userError ("[OBL-STACK-SCALE] " ++ reason))

end MeteredStackScaleCheck

/-- Exercise the stack and immediate equation readers. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "[OBL-STACK-SCALE] expected bytecode")
  MeteredStackScaleCheck.run path
