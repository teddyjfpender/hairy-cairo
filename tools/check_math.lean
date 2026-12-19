import HairyCairoChecker.Math.Unsigned

/-! Standalone controls. Run from checker/ after building HairyCairoChecker.Math.Unsigned.
Only the Sierra input declarations are read from the corpus. No expected output
or compiler arithmetic implementation is used to construct the controls. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Math.Unsigned
open HairyCairoSpec.Refine.MathUnsigned
open HairyCairoChecker HairyCairoChecker.Math.Unsigned

private def failure (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] tools/check_math.lean: {message}"

private def requireTrue (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure s!"math control failed for {label}")

-- Literal IDs pin the approved set independently of Primitive.name,
-- generator loops, registry rows and the total entry count.
private def withWitness : List String :=
  ["u8_eq", "u16_eq", "u32_eq", "u64_eq", "u128_eq",
   "u8_is_zero", "u16_is_zero", "u32_is_zero", "u64_is_zero", "u128_is_zero",
   "u8_wide_mul", "u16_wide_mul", "u32_wide_mul", "u64_wide_mul",
   "u8_to_felt252", "u16_to_felt252", "u32_to_felt252", "u64_to_felt252", "u128_to_felt252",
   "u8_overflowing_add", "u16_overflowing_add", "u32_overflowing_add",
   "u64_overflowing_add", "u128_overflowing_add",
   "u8_overflowing_sub", "u16_overflowing_sub", "u32_overflowing_sub",
   "u64_overflowing_sub", "u128_overflowing_sub",
   "u8_safe_divmod", "u16_safe_divmod", "u32_safe_divmod", "u64_safe_divmod", "u128_safe_divmod",
   "u8_sqrt", "u16_sqrt", "u32_sqrt", "u64_sqrt", "u128_sqrt",
   "u8_try_from_felt252", "u16_try_from_felt252", "u32_try_from_felt252",
   "u64_try_from_felt252", "u128s_from_felt252"]

-- An exported name requires proofs of both nonvacuity and construction.
-- A new table entry cannot upgrade itself via a status flag.
private def ExecutableAtFrame (k : Primitive) : Prop :=
  (∃ xs, Domain k xs ∧ Placed k xs) ∧
  ∀ (program : V1.Sierra) (ctx : V1.ImplCtx) xs, Domain k xs → Placed k xs →
    ∃ a, check version program ⟨k.name, []⟩ ctx xs a = true ∧ Realized k xs a

private def evidence : List {k // ExecutableAtFrame k} :=
  inventory.attach.map fun ⟨k, member⟩ => ⟨k, frame_inhabited member,
    fun program ctx _ => complete_at_frame program ctx member⟩

private def witnessed := evidence.map fun e => e.val.name

#guard version == "hc-math/uint/v1"
#guard witnessed.mergeSort == withWitness.mergeSort
#guard witnessed.length == 44

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }
private def R : RunContext := ⟨fun _ => none, 0⟩
private def cell (x : Nat) : Value := [Felt.ofNat' x]
private def rc : Nat := 77

private def operands (k : Primitive) (x y : Nat) : List Value :=
  match k.op with
  | .add | .sub | .div => [cell rc, cell x, cell y]
  | .eq | .mul => [cell x, cell y]
  | .zero | .toField => [cell x]
  | .sqrt | .fromField => [cell rc, cell x]

private def binary (k : Primitive) : Bool :=
  match k.op with
  | .add | .sub | .div | .eq | .mul => true
  | _ => false

/- Exercise the two laws directly, using no remainder operation in either
reconstruction and testing the complete u8 product domain. -/
private def exhaustive : IO Unit := do
  for x in [:256] do
    for y in [:256] do
      unless equalNat x y == (x == y) do throw (failure s!"u8 equality failed at {x}, {y}")
      let a := unsignedAdd 8 x y
      let b := unsignedSub 8 x y
      unless a.value < 256 && a.overflow == (x + y ≥ 256) &&
          x + y == a.value + (if a.overflow then 256 else 0) do
        throw (failure s!"u8 addition failed at {x} + {y}")
      unless b.value < 256 && b.overflow == (x < y) &&
          x + (if b.overflow then 256 else 0) == y + b.value do
        throw (failure s!"u8 subtraction failed at {x} - {y}")
      let m := mulMod 256 x y
      let high := x * y / 256
      unless m.value < 256 && high < 256 && m.overflow == (high != 0) &&
          x * y == high * 256 + m.value do
        throw (failure s!"u8 product split failed at {x} * {y}")
      match divmod x y with
      | none => unless y == 0 do throw (failure "nonzero division rejected")
      | some (q, r) =>
        unless q * y + r == x && r < y do throw (failure s!"bad division {x} / {y}")

/- Compare real executable steps and the independently computed answer.
Perturb all branch labels and every returned cell, including pointers. -/
private def replay (program : V1.Sierra) (k : Primitive) (d : V1.Decl) (x y : Nat) : IO Unit := do
  let xs := operands k x y
  let label := s!"{k.name} ({x}, {y})"
  let some a := expected version program d ctx xs
    | throw (failure s!"missing mathematical answer for {label}")
  let some i := program.implFor d ctx
    | throw (failure s!"missing registry implementation for {label}")
  requireTrue label (Executable.run R 0 i xs == some (a.branch, a.outputs))
  let accepts := check version program d ctx xs
  requireTrue label (accepts a)
  requireTrue (label ++ " changed branch")
    (!accepts { a with branch := if a.branch == 0 then 1 else 0 })
  requireTrue (label ++ " extra output") (!accepts { a with outputs := a.outputs ++ [[]] })
  for j in [:a.outputs.length] do
    let some [v] := a.outputs[j]? | throw (failure s!"non-scalar result for {label}")
    let changed := a.outputs.set j [v + 1]
    requireTrue (label ++ s!" changed output {j}") (!accepts { a with outputs := changed })

private def boundaryCases (program : V1.Sierra) : IO Nat := do
  let mut count := 0
  for k in inventory do
    let d : V1.Decl := ⟨k.name, []⟩
    let m := k.width.bound
    let label := k.name
    requireTrue (label ++ " mapping") (resolve program d ctx == some k)
    requireTrue (label ++ " actual CASM builder") (k.impl.build 1000 (frameInputs k)).isSome
    requireTrue (label ++ " generic arguments")
      (resolve program {d with args := [Lean.Json.null]} ctx).isNone
    let xs := operands k 1 1
    let run := expected version program d ctx
    requireTrue (label ++ " stale rules") (expected "hc-math/uint/v0" program d ctx xs).isNone
    requireTrue (label ++ " missing argument") (run xs.tail).isNone
    requireTrue (label ++ " extra argument") (run (xs ++ [cell 1])).isNone
    requireTrue (label ++ " malformed cell") (run (xs.set 0 [0, 1])).isNone
    if k.op != .fromField then
      requireTrue (label ++ " first width") (run (operands k m 1)).isNone
    if binary k then
      requireTrue (label ++ " second width") (run (operands k 1 m)).isNone
    if k.op == .div then
      requireTrue (label ++ " zero divisor") (run (operands k 1 0)).isNone
    let points := [0, 1, 2, 3, m / 2 - 1, m / 2, m / 2 + 1, m - 2, m - 1]
    let square := (m.sqrt - 1) * (m.sqrt - 1)
    let extra := match k.op with
      | .sqrt => [square - 1, square, square + 1]
      | .fromField => [m, m + 1, 2 * m, PRIME - 1]
      | _ => []
    for x in points ++ extra do
      for y in (if binary k then points else [0]) do
        if k.op == .div && y == 0 then continue
        replay program k d x y
        count := count + 1
  return count

private def fixtures (program : V1.Sierra) : IO Unit := do
  let accepted := fun name xs b ys =>
    check version program ⟨name, []⟩ ctx (xs.map cell) ⟨b, ys.map cell⟩
  requireTrue "equal at boundary" (accepted "u8_eq" [255, 255] 1 [])
  requireTrue "unequal" (accepted "u128_eq" [2^128 - 1, 0] 0 [])
  requireTrue "reversed equality" (!accepted "u8_eq" [255, 255] 0 [])
  requireTrue "narrow alias" (!accepted "u8_eq" [0, 256] 1 [])
  requireTrue "exact carry" (accepted "u8_overflowing_add" [77, 255, 1] 1 [78, 0])
  requireTrue "next width" (accepted "u16_overflowing_add" [77, 255, 1] 0 [78, 256])
  requireTrue "borrow" (accepted "u8_overflowing_sub" [77, 0, 1] 1 [78, 255])
  requireTrue "no borrow" (accepted "u8_overflowing_sub" [77, 1, 1] 0 [78, 0])
  requireTrue "exact product" (accepted "u8_wide_mul" [255, 255] 0 [65025])
  requireTrue "division order" (accepted "u32_safe_divmod" [77, 17, 5] 0 [80, 3, 2])
  requireTrue "division cost" (accepted "u128_safe_divmod" [77, 17, 5] 0 [81, 3, 2])
  requireTrue "floor root" (accepted "u64_sqrt" [77, 80] 0 [81, 8])
  requireTrue "limb order" (accepted "u128s_from_felt252" [77, 2^128 + 9] 1 [80, 1, 9])
  requireTrue "failing cast" (accepted "u16_try_from_felt252" [77, 65536] 1 [80])
  requireTrue "unknown primitive" (!accepted "u24_overflowing_add" [77, 1, 2] 0 [78, 3])
  requireTrue "unsupported width" (!accepted "u128_wide_mul" [1, 1] 0 [1])
  -- Same wrong answer from two hypothetical producers. Compare each
  -- against the rules. A pairwise equality check would pass here.
  let candidates := [(0, [78, 0]), (0, [78, 0])]
  for (branch, ys) in candidates do
    requireTrue "identical missing carry"
      (!accepted "u8_overflowing_add" [77, 255, 1] branch ys)
  requireTrue "truncated product" (!accepted "u8_wide_mul" [255, 255] 0 [1])
  requireTrue "unbounded remainder" (!accepted "u32_safe_divmod" [77, 17, 5] 0 [80, 2, 7])
  requireTrue "rounded root" (!accepted "u64_sqrt" [77, 80] 0 [81, 9])
  requireTrue "truncating cast" (!accepted "u16_try_from_felt252" [77, 65536] 0 [79, 0])
  let mut seen := []
  for (_, d) in program.libfuncs do
    if let some k := resolve program d ctx then
      replay program k d 4294967295 1
      seen := d.generic :: seen
  for id in ["u32_overflowing_add", "u32_overflowing_sub", "u32_wide_mul", "u32_safe_divmod"] do
    requireTrue ("corpus declaration " ++ id) (seen.contains id)

-- Runtime export for the separate catalog comparison. The pinned list only
-- supplies the denominator and call names, never arithmetic results.
private def exportInventory : IO Unit := do
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "../libfuncs/index.json"))
  let ids ← IO.ofExcept (data.getObjValAs? (List String) "ids")
  let calls := ids.filter (fun id => V1.Decl.calls ⟨id, []⟩)
  IO.println (Lean.Json.mkObj [
    ("rules", Lean.toJson version),
    ("inventory", Lean.toJson (inventory.map Primitive.name)),
    ("witnesses", Lean.toJson witnessed),
    ("families", Lean.toJson (V1.families.map Prod.fst)),
    ("calls", Lean.toJson calls)]).compress

def main (args : List String) : IO Unit := do
  if args == ["--inventory"] then return ← exportInventory
  unless args.isEmpty do throw (failure "expected no options or --inventory")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "../conformance/corpus/u32_math/program.sierra.json"))
  let program ← IO.ofExcept (V1.Sierra.parse json)
  exhaustive
  fixtures program
  let count ← boundaryCases program
  IO.println (s!"{version} passed {inventory.length} registry entries, {count} boundary replays, " ++
    "all 65536 u8 pairs and negative controls.")
