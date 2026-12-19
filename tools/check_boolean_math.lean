import HairyCairoChecker.Math.Boolean

/-! Check all sixteen Boolean truth-table rows against actual specialized declarations. -/

open HairyCairoSpec HairyCairoSpec.Math.Boolean HairyCairoSpec.Refine
open HairyCairoSpec.Refine.MathUnsigned HairyCairoChecker HairyCairoChecker.Math.Boolean

private def fail (s : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] Boolean specialization: {s}"

private def require (s : String) (ok : Bool) : IO Unit :=
  unless ok do throw (fail s)

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }

-- Deliberately independent of the mathematical operation names and evaluator.
private def table : List (String × Op × List Felt) :=
  [("bool_and_impl", .conj, [0, 0, 0, 1]),
   ("bool_or_impl", .disj, [0, 1, 1, 1]),
   ("bool_xor_impl", .xor, [0, 1, 1, 0]),
   ("bool_not_impl", .negate, [1, 0]),
   ("bool_to_felt252", .toField, [0, 1])]

private def binary : List (List Sierra.Value) :=
  [[[0], [0]], [[0], [1]], [[1], [0]], [[1], [1]]]

private def unary : List (List Sierra.Value) := [[[0]], [[1]]]

private def evalCases (p : V1.Sierra) (d : V1.Decl) (op : Op) (bits : List Felt) : IO Unit := do
  let label := d.generic
  let some (k, n) := resolve p d ctx | throw (fail s!"unresolved {label}")
  require label (k == op && p.implFor d ctx == some (impl op))
  let some r := V1.Automatic.ruleFor p d (impl op) | throw (fail s!"untyped {label}")
  require label (r.inputs == MathBoolean.argumentTypes op n &&
    r.outputs == [[MathBoolean.resultType op n]])
  let cases := if bits.length == 4 then binary else unary
  require label (cases.length == bits.length)
  for (xs, z) in cases.zip bits do
    let ys := [[z]]
    let checkHere := check version p d ctx xs
    require s!"{label} {repr xs}" (checkHere ⟨0, ys⟩ && r.eval xs == (0, ys) &&
      Executable.run ⟨fun _ => none, 0⟩ 0 (impl op) xs == some (0, ys))
    for wrong in [Answer.mk 1 ys, ⟨0, [[1-z]]⟩, ⟨0, [[2]]⟩, ⟨0, []⟩, ⟨0, [[z, z]]⟩, ⟨0, ys ++ ys⟩] do
      require s!"{label} wrong candidate" (!checkHere wrong)
    require s!"{label} stale rules" (!check "hc-math/bool/v0" p d ctx xs ⟨0, ys⟩)
    for bad in [xs ++ [[0]], xs.drop 1, [[0,1]], [], [[]], [[2]], [[Felt.ofInt (-1)]],
        [[0], [2]], [[2], [1]], [[Felt.ofInt (-1)], [0]]] do
      require s!"{label} malformed inputs {repr bad}" (expected version p d ctx bad).isNone
  for bad in [V1.Decl.mk label [.null], ⟨label, [.null, .null]⟩, ⟨label ++ "_impl", []⟩] do
    require s!"{label} inexact specialization" (resolve p bad ctx).isNone

private def edit (p : V1.Sierra) (id : Nat) (f : V1.Decl → V1.Decl) : V1.Sierra :=
  { p with types := p.types.map fun (i, d) => (i, if i = id then f d else d) }

private def wrongUser (s : String) : Lean.Json :=
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj [
    ("id", Lean.toJson [1,2,3]), ("debug_name", Lean.toJson s)])]

private def nominalCases (p : V1.Sierra) : IO Unit := do
  let some (n, tag) := p.types.find? (fun (_, d) => d.generic == "Enum")
    | throw (fail "missing Boolean enum")
  let some unit := tag.args[1]? >>= V1.typeArg | throw (fail "missing unit")
  let some (f, _) := p.types.find? (fun (_, d) => d.generic == "felt252")
    | throw (fail "missing field")
  let field := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson f)])]
  let ambiguous := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson unit)]),
    ("Value", .null)]
  let mutate := fun i a => edit p i fun d => { d with args := d.args.set 0 a }
  let malformed : List (String × V1.Sierra) := [
    ("fake bool nominal", mutate n (wrongUser "core::bool")),
    ("fake unit nominal", mutate unit (wrongUser "Tuple")),
    ("extra variant", edit p n fun d => { d with args := d.args ++ [field] }),
    ("missing variant", edit p n fun d => { d with args := d.args.take 2 }),
    ("ambiguous argument", edit p n fun d => { d with args := d.args.set 1 ambiguous }),
    ("different variants", edit p n fun d => { d with args := d.args.set 2 field }),
    ("nonempty payload", edit p unit fun d => { d with args := d.args ++ [field] }),
    ("duplicate nominal", { p with types := (17171717, tag) :: p.types }),
    ("duplicate id", { p with types := (n, V1.Decl.mk "u8" []) :: p.types }),
    ("missing layout", { p with sizes := [] }),
    ("wrong tag size", { p with sizes := (n, ⟨2,true⟩) :: p.sizes }),
    ("wrong payload size", { p with sizes := (unit, ⟨1,true⟩) :: p.sizes }),
    ("wrong properties", { p with declared := [(n, [true,true,true,true])] })]
  for (why, bad) in malformed do
    for (id, _, _) in table do
      require s!"{id} accepted {why}" (resolve bad ⟨id, []⟩ ctx).isNone
  for bad in [edit p f (fun _ => ⟨"u8", []⟩), {p with types := (17171717, ⟨"felt252", []⟩) :: p.types},
      {p with declared := [(f, [true,true,true,true])]}] do
    require "wrong field destination" (resolve bad ⟨"bool_to_felt252", []⟩ ctx).isNone

private def load (path : String) : IO V1.Sierra := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  IO.ofExcept (V1.Sierra.parse json)

-- The Boolean fixture contains the three binary operations and conversion.
-- The NOT declaration occurs in the signed arithmetic fixture.
private def profile (folder : String) : IO Unit := do
  let mix ← load (folder ++ "/boolean_ops/program.sierra.json")
  let neg ← load (folder ++ "/i128_math/program.sierra.json")
  nominalCases mix
  for (id, op, bits) in table do
    let p := if op == .negate then neg else mix
    let [(_, d)] := p.libfuncs.filter (fun (_, d) => d.generic == id)
      | throw (fail s!"missing or duplicated corpus declaration {id}")
    evalCases p d op bits
  IO.println s!"{version} passed 5 exact declarations, 16 rows and negative controls in {folder}."

/-- Read the pinned corpus and the second release when built. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (fail "expected --require-latest or no option")
  profile "../conformance/corpus"
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest
