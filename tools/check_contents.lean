import HairyCairoChecker.SierraCasm.Declared

/-! Exercise the declared types and the reader of `Contents`.

Without files, small declarations and memories: every accepted case has one
expected value, and every refusal has a near miss that is accepted. With Sierra
files, count the functions whose signature can be stated, and the declarations
that prevent it. The counts are pinned: a reader that refused or accepted more
would show here. They are a measure of the reader. No function has a contract
because of them. -/

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Contents
open HairyCairoChecker.V1 HairyCairoChecker.V1.Declared
open Lean (Json)

private def ty (n : Nat) : Json := .mkObj [("Type", .mkObj [("id", (n : Nat))])]
private def value (n : Int) : Json := .mkObj [("Value", .mkObj [("id", .num n)])]
private def user : Json := .mkObj [("UserType", .mkObj [("id", (0 : Nat))])]

/-- A program with these types and no code. -/
private def program (types : List (Nat × Decl)) : Sierra where
  types
  libfuncs := []
  stmts := #[]
  funcs := []
  sizes := HairyCairoSpec.Sierra.typeSizes (types.map fun (id, d) => ⟨id, d.generic, d.args.map typeArgOf⟩)

private def sample : Sierra := program [
  (0, ⟨"felt252", []⟩), (1, ⟨"u8", []⟩), (2, ⟨"i8", []⟩),
  (3, ⟨"Struct", [user]⟩),                      -- unit
  (4, ⟨"Enum", [user, ty 3, ty 3]⟩),            -- bool
  (5, ⟨"Struct", [user, ty 0, ty 1]⟩),          -- (felt252, u8)
  (6, ⟨"Enum", [user, ty 3, ty 0, ty 5]⟩),      -- three variants
  (7, ⟨"Box", [ty 0]⟩), (8, ⟨"Array", [ty 0]⟩), (9, ⟨"Array", [ty 5]⟩), (10, ⟨"Array", [ty 8]⟩),
  (11, ⟨"Snapshot", [ty 10]⟩),
  (12, ⟨"Box", [ty 14]⟩),                       -- declared before the type it holds
  (13, ⟨"Struct", [user, ty 0, ty 12]⟩),
  (14, ⟨"Enum", [user, ty 3, ty 13]⟩),          -- a linked list
  (15, ⟨"Array", [ty 3]⟩),                      -- an array of units
  (16, ⟨"NonZero", [ty 5]⟩), (17, ⟨"RangeCheck", []⟩), (18, ⟨"Felt252Dict", [ty 0]⟩),
  (19, ⟨"Struct", [user, ty 0, ty 18]⟩),
  (20, ⟨"Enum", [user, ty 0]⟩),                 -- one variant
  (21, ⟨"Nullable", [ty 0]⟩), (22, ⟨"IntRange", [ty 1]⟩), (23, ⟨"U128MulGuarantee", []⟩),
  (24, ⟨"Uninitialized", [ty 0]⟩)]

private def cells (xs : List (Nat × Int)) : HairyCairoSpec.Sierra.Heap := fun a => (xs.lookup a).map Felt.ofInt

/-- Cells 100 to 109 hold 1 to 10. Two inner arrays at 200 overlap. The linked list
at 300 has two elements, and the one at 400 contains itself. -/
private def memory : HairyCairoSpec.Sierra.Heap := cells <|
  ((List.range 10).map fun (i : Nat) => ((100 + i, Int.ofNat i + 1) : Nat × Int)) ++
  [(200, 100), (201, 103), (202, 101), (203, 104),
   (300, 1), (301, 8), (302, 310), (310, 0), (311, 0), (312, 0), (320, 0), (321, 5), (322, 0),
   (400, 1), (401, 7), (402, 400)]

private def look (H : HairyCairoSpec.Sierra.Heap) (t : Nat) (c : List Int) : Option AVal :=
  read ⟨decls sample, 64, fun u => if u = 17 then some (Felt.ofInt 5000) else none, H⟩ 20 t (c.map Felt.ofInt)

private def nums (xs : List Int) : AVal := .arr (xs.map .num)
private def unit : AVal := .struct []
private def nil : AVal := .variant 0 unit
private def cons (x : Int) (rest : AVal) : AVal := .variant 1 (.struct [.num x, .box rest])

private def cases : List (String × Nat × List Int × Option AVal) := [
  ("number", 0, [7], some (.num 7)), ("two cells for one number", 0, [7, 7], none),
  ("the field has one name for each element", 0, [-1], some (.num (PRIME - 1))),
  ("largest u8", 1, [255], some (.num 255)), ("above u8", 1, [256], none),
  ("negative i8", 2, [-128], some (.num (-128))), ("below i8", 2, [-129], none), ("above i8", 2, [128], none),
  ("unit", 3, [], some unit), ("unit with a cell", 3, [0], none),
  ("false", 4, [0], some (.variant 0 unit)), ("true", 4, [1], some (.variant 1 unit)), ("no such bool", 4, [2], none),
  ("struct", 5, [7, 9], some (.struct [.num 7, .num 9])), ("bad member", 5, [7, 256], none),
  ("first of three", 6, [5, 0, 0], some (.variant 0 unit)), ("second of three", 6, [3, 0, 8], some (.variant 1 (.num 8))),
  ("third of three", 6, [1, 8, 9], some (.variant 2 (.struct [.num 8, .num 9]))),
  ("no such selector", 6, [0, 0, 0], none), ("padding is zero", 6, [3, 1, 8], none),
  ("only variant", 20, [0, 8], some (.variant 0 (.num 8))), ("not the only variant", 20, [1, 8], none),
  ("box", 7, [100], some (.box (.num 1))), ("box of nothing", 7, [99], none),
  ("array", 8, [100, 103], some (nums [1, 2, 3])), ("same cells, shifted", 8, [101, 104], some (nums [2, 3, 4])),
  ("same start, longer", 8, [100, 104], some (nums [1, 2, 3, 4])), ("empty anywhere", 8, [99, 99], some (nums [])),
  ("backwards", 8, [103, 100], none), ("past the memory", 8, [100, 111], none),
  ("elements of two cells", 9, [100, 104], some (.arr [.struct [.num 1, .num 2], .struct [.num 3, .num 4]])),
  ("half an element", 9, [100, 103], none),
  ("overlapping inner arrays", 10, [200, 204], some (.arr [nums [1, 2, 3], nums [2, 3, 4]])),
  ("snapshot", 11, [200, 204], some (.arr [nums [1, 2, 3], nums [2, 3, 4]])),
  ("recursive", 14, [1, 9, 300], some (cons 9 (cons 8 nil))), ("bad padding inside", 14, [1, 9, 320], none),
  ("cyclic", 14, [1, 9, 400], none),
  ("the length of an array of units is lost", 15, [100, 100], none),
  ("not zero", 16, [0, 9], some (.struct [.num 0, .num 9])), ("zero", 16, [0, 0], none),
  ("builtin pointer", 17, [5003], some (.used 3)), ("before its start", 17, [4999], none),
  ("null", 21, [0], some .null), ("not null", 21, [100], some (.full (.num 1))),
  ("nullable without contents", 21, [99], none),
  ("integer range", 22, [3, 7], some (.words [3, 7])), ("backwards range", 22, [7, 3], none),
  ("range above u8", 22, [3, 256], none),
  ("product token", 23, [2, 3, 9, 9], some (.words [2, 3, 9, 9])), ("a factor above u128", 23, [2 ^ 128, 3, 0, 0], none),
  ("dictionary", 18, [100], none), ("struct with a dictionary", 19, [1, 100], none), ("undeclared", 99, [1], none)]

/-- The type of a refused signature that has no contents, by its declaration. -/
private def missing (p : Sierra) (ts : List Nat) : List String := Id.run do
  let mut todo := ts
  let mut seen : List Nat := []
  let mut out : List String := []
  while !todo.isEmpty do
    let t := todo.headD 0
    todo := todo.drop 1
    if seen.contains t then continue
    seen := t :: seen
    match (decls p).node t with
    | some n => todo := inside n.shape ++ todo
    | none => out := ((unwrap p 100 t).map (·.2.generic)).getD "?" :: out
  return out.eraseDups

private def survey (files : List String) : IO (Nat × Nat × List (String × Nat)) := do
  let mut stated := 0
  let mut total := 0
  let mut blocked : List (String × Nat) := []
  for file in files do
    let p ← IO.ofExcept (Sierra.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile file))))
    for f in p.funcs do
      total := total + 1
      if (signature p f).isSome then stated := stated + 1
      else
        let names := missing p (f.params.map Prod.snd ++ f.rets)
        if names.isEmpty then throw (IO.userError s!"{file}: function {f.entry} is refused without a reason")
        for g in names do
          blocked := (g, (blocked.lookup g).getD 0 + 1) :: blocked.filter (·.1 != g)
  return (stated, total, blocked.mergeSort fun a b => a.1 ≤ b.1)

/-- Functions of the 2.22.0 corpus with a stated signature, all functions, and
how many of the others each declaration blocks. -/
private def EXPECTED : Nat × Nat × List (String × Nat) := (623, 650, [
  ("BuiltinCosts", 4), ("Felt252Dict", 20),
  ("Sha256StateHandle", 1), ("Sha512StateHandle", 1), ("SquashedFelt252Dict", 7), ("qm31", 1)])

def main (files : List String) : IO Unit := do
  for (name, t, c, want) in cases do
    let got := look memory t c
    unless toString (repr got) == toString (repr want) do
      throw (IO.userError s!"{name}: read {repr got}, not {repr want}")
  -- The same cell is a box with other contents in another memory, and is never a number.
  let other := look (cells [(100, 2)]) 7 [100]
  unless toString (repr other) == toString (repr (some (AVal.box (.num 2)))) do
    throw (IO.userError "the contents of a box are not read from memory")
  -- The bound counts cells: 64 are allowed, 65 are not.
  let long := fun n => (look (fun _ => some 0) 8 [100, 100 + n]).isSome
  unless long 64 && !long 65 do throw (IO.userError "the array bound is not applied")
  -- A signature is refused if a type below it has no contents, and only then.
  let states := fun (ins outs : List Nat) => (signature sample ⟨0, 0, ins.map (0, ·), outs⟩).isSome
  unless states [17, 14, 11] [6, 16] && states [21, 22] [23] && !states [24] [] && !states [15] [] && !states [] [19] && !states [99] [] do
    throw (IO.userError "a signature is stated or refused wrongly")
  if files.isEmpty then throw (IO.userError "no Sierra files")
  let found ← survey files
  unless found == EXPECTED do throw (IO.userError s!"the survey changed: {found}")
  IO.println s!"{cases.length} readings; {found.1} of {found.2.1} functions have a stated signature"
