import HairyCairoChecker.SierraCasm.AutomaticSafe

/-! Controls for safe typed returns. The first part proves what the contract does
not say: a program that never returns has it, and so does one with many returns.
The second part runs the check on small programs. The third part forges the table
of each accepted program, one row at a time, and requires a refusal. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

/-! ## The contract is weaker than one outcome -/

/-- `fn f() { f() }`. -/
def spin : Nat → Option PStmt
  | 0 => some (.call 0 [] [] [0])
  | 1 => some (.ret [0])
  | _ => none

/-- A row for each statement of `spin`. -/
def spinTable : Table
  | 0 => some (⟨0, [], [], [.none]⟩, [])
  | 1 => some (⟨0, [], [], [.none]⟩, [(0, .none)])
  | _ => none

/-- No return is claimed: `spin` may even declare a result without values. -/
theorem spin_is_safe : SafeTypedReturns spin 0 [] fun _ => False := by
  have ok : Consistent spin spinTable := by
    intro i f T h
    match i with
    | 0 => cases h; exact .call (g := ⟨0, [], [], [.none]⟩) 0 rfl rfl rfl rfl rfl ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    | 1 => cases h; exact .ret (ss := [.none]) rfl rfl rfl
    | n + 2 => cases h
  have s := ok.sound (n := 0) (f := ⟨0, [], [], [.none]⟩) (by decide) ⟨_, rfl, rfl⟩ .nil
  exact fun H => ⟨(s H).1, fun vs r => by cases (s H).2 vs r with | cons h _ => exact h⟩

/-- `fn f() -> Array { array_new() }`. -/
def fresh : Nat → Option PStmt
  | 0 => some (.invoke (fun _ => arrayNew) [] [(1, [0])])
  | 1 => some (.ret [0])
  | _ => none

/-- Two different returns of a program that has the contract. -/
theorem fresh_is_not_unique (H : RunContext) (p : Felt) : Returns fresh H 0 [] [[p, p]] :=
  .invoke (b := 0) (outs := [[p, p]]) rfl rfl rfl ⟨rfl, rfl, p, rfl⟩ rfl rfl (.ret rfl rfl)

-- An array does not say what it holds, and its length has no bound.
example (k : Nat) : (append k).outputs = [[.cells 2]] := rfl
example (k : Nat) : (length k).outputs = [[.cells 1]] := rfl
example (k : Nat) : (unboxed k).outputs = [[.cells k]] := rfl
example : Shape.sub (.cells 1) (.ty (scalar (.word 32))) = false := by decide
example : Shape.sub (.ty (scalar (.word 32))) (.cells 1) = true := by decide
-- Gas can lose slack and never gain it.
example : Shape.sub (.gas 5) (.gas 3) = true ∧ Shape.sub (.gas 3) (.gas 5) = false := by decide
example : passed 2 [.gas 5] [.gas 3] = true ∧ passed 3 [.gas 5] [.gas 3] = false := by decide

/-! ## Small programs -/

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def tid (n : Nat) : Json := Json.mkObj [("id", Json.num n)]
private def ty (n : Nat) : Json := Json.mkObj [("Type", tid n)]
private def user (n : Nat) : Json := Json.mkObj [("UserType", Json.mkObj [("id", .arr #[Json.num n])])]
private def int (n : Nat) : Json :=
  Json.mkObj [("Value", Json.arr #[Json.num (if n = 0 then 0 else 1), Json.arr (if n = 0 then #[] else #[Json.num n])])]

private def decl (n : Nat) (generic : String) (args : List Json := []) : Json :=
  Json.mkObj [("id", tid n), ("long_id",
    Json.mkObj [("generic_id", .str generic), ("generic_args", .arr args.toArray)])]

private def invoke (f : Nat) (args : List Nat) (brs : List (Option Nat × List Nat)) : Json :=
  Json.mkObj [("Invocation", Json.mkObj [("libfunc_id", tid f), ("args", .arr (args.map tid).toArray),
    ("branches", .arr (brs.map fun (t,xs) => Json.mkObj [
      ("target", match t with | none => .str "Fallthrough" | some k => Json.mkObj [("Statement", Json.num k)]),
      ("results", .arr (xs.map tid).toArray)]).toArray)])]

private def ret (args : List Nat) : Json := Json.mkObj [("Return", .arr (args.map tid).toArray)]

private def program (stmts : List Json) (params : List (Nat × Nat)) (rets : List Nat) :
    IO V1.Sierra := IO.ofExcept <| V1.Sierra.parse <| Json.mkObj [("version", Json.num 1),
  ("type_declarations", .arr #[
    decl 1 "RangeCheck", decl 2 "u32", decl 3 "felt252", decl 4 "Array" [ty 3], decl 5 "Box" [ty 3],
    decl 6 "GasBuiltin", decl 7 "Box" [ty 2], decl 8 "Array" [ty 2],
    decl 9 "Enum" [user 90, ty 4, ty 3, ty 2], decl 10 "Struct" [user 91, ty 4, ty 2]]),
  ("libfunc_declarations", .arr #[
    decl 20 "array_new" [ty 3], decl 21 "array_append" [ty 3], decl 22 "array_pop_front" [ty 3],
    decl 23 "unbox" [ty 3], decl 24 "unbox" [ty 2], decl 25 "array_len" [ty 3],
    decl 26 "withdraw_gas", decl 27 "redeposit_gas", decl 28 "branch_align",
    decl 29 "function_call" [Json.mkObj [("UserFunc", tid 100)]],
    decl 30 "enum_init" [ty 9, int 0], decl 31 "enum_init" [ty 9, int 1], decl 32 "enum_match" [ty 9],
    decl 33 "struct_construct" [ty 10], decl 34 "struct_deconstruct" [ty 10],
    decl 35 "drop" [ty 4], decl 36 "drop" [ty 3], decl 37 "u32_to_felt252", decl 38 "into_box" [ty 3]]),
  ("statements", .arr stmts.toArray),
  ("funcs", .arr #[Json.mkObj [("id", tid 100), ("entry_point", Json.num 0),
    ("params", .arr (params.map fun (x,t) => Json.mkObj [("id", tid x), ("ty", tid t)]).toArray),
    ("signature", Json.mkObj [("param_types", .arr (params.map fun (_,t) => tid t).toArray),
      ("ret_types", .arr (rets.map tid).toArray)])]])]

private def accepts (p : V1.Sierra) (md : Meta) (rows : AutomaticSafe.Rows) : Bool :=
  (AutomaticSafe.confirm p md rows).toOption.isSome

/-- Replace each part of each row by a stronger or a missing one. -/
private def forge (name : String) (p : V1.Sierra) (md : Meta) (rows : AutomaticSafe.Rows) : IO Nat := do
  let mut count := 0
  for i in List.range rows.size do
    let some (some (f, T)) := rows[i]? | continue
    let attack := fun (what : String) (row : Option (Fun × Refine.Env Shape)) => do
      require (!accepts p md (rows.setIfInBounds i row)) s!"{name}: {what} accepted at {i}"
    attack "missing row" none
    -- A result that has no value would make every claim true.
    attack "impossible result" (some ({ f with outs := f.outs.map fun _ => .none }, T))
    attack "other function" (some ({ f with entry := f.entry + 1 }, T))
    count := count + 3
    for (x, s) in T do
      attack "impossible variable" (some (f, (x, .none) :: T))
      count := count + 1
      if let .gas a := s then
        -- Slack that no predecessor and no caller has provided.
        attack "unpaid gas" (some (f, (x, .gas (a + 1)) :: T))
        count := count + 1
  return count

private def good (name : String) (p : V1.Sierra) (md : Meta := {}) : IO Nat := do
  let rows ← IO.ofExcept ((AutomaticSafe.propose p md).mapError (s!"{name}: {·}"))
  require (accepts p md rows) s!"{name}: refused"
  forge name p md rows

private def bad (name reason : String) (p : V1.Sierra) (md : Meta := {}) : IO Unit := do
  match AutomaticSafe.propose p md with
  | .ok _ => throw (IO.userError s!"{name}: accepted")
  | .error e => require ((e.splitOn reason).length == 2) s!"{name}: wrong reason: {e}"

def main : IO Unit := do
  let align := invoke 28 [] [(none,[])]
  let mut forged := 0
  -- A field element from an array, a box, a struct and an enum with an array inside.
  forged := forged + (← good "array" (← program [invoke 20 [] [(none,[1])], invoke 21 [1,0] [(none,[2])],
    ret [2]] [(0,3)] [4]))
  forged := forged + (← good "pop" (← program [invoke 22 [0] [(none,[1,2]),(some 5,[3])], align,
    invoke 35 [1] [(none,[])], invoke 23 [2] [(none,[4])], ret [4], align, invoke 35 [3] [(none,[])],
    ret [9]] [(0,4),(9,3)] [3]))
  forged := forged + (← good "struct" (← program [invoke 33 [0,1] [(none,[2])], invoke 34 [2] [(none,[3,4])],
    ret [3,4]] [(0,4),(1,2)] [4,2]))
  forged := forged + (← good "enum" (← program [invoke 30 [0] [(none,[1])],
    invoke 32 [1] [(none,[2]),(some 5,[3]),(some 8,[4])], align, invoke 31 [9] [(none,[5])], ret [5],
    align, invoke 31 [3] [(none,[6])], ret [6], align, invoke 37 [4] [(none,[7])],
    invoke 31 [7] [(none,[8])], ret [8]] [(0,4),(9,3)] [9]))
  -- The refund in front of the loop is paid by the withdrawal inside it.
  let loop := [invoke 26 [0,1] [(none,[2,3]),(some 5,[4,5])], align, invoke 27 [3] [(none,[6])],
    invoke 29 [2,6] [(none,[7,8])], ret [7,8], align, ret [4,5]]
  let metered := fun (k r : Nat) => ({ gas := [(0,k),(2,r)] } : Meta)
  let p ← program loop [(0,1),(1,6)] [1,6]
  forged := forged + (← good "loop" p (metered 10 10))
  -- One unit more on each round has no bound.
  bad "unpaid refund" "no prepaid gas" p (metered 10 11)
  -- The relations give no range for an opened box, and none for a length.
  bad "typed box" "incorrect return types: raw 1" (← program [invoke 24 [0] [(none,[1])], ret [1]] [(0,7)] [2])
  bad "typed length" "incorrect return types: raw 1" (← program [invoke 25 [0] [(none,[1])], ret [1]] [(0,4)] [2])
  bad "swapped results" "incorrect return types" (← program [ret [1,0]] [(0,4),(1,3)] [4,3])
  bad "wrong variant" "no typing rule" (← program [invoke 31 [0] [(none,[1])], ret [1]] [(0,4)] [9])
  IO.println s!"automatic safe: 5 programs accepted, 5 refused, {forged} forged tables refused"
