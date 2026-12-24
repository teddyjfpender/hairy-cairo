import HairyCairoChecker.SierraCasm.Semantic

/-! Controls for recursive functions. The first part proves that a program that
never returns has no book at all, whatever measure is claimed. The second part runs
the checker on small programs without gas. The third part takes the books of real
metered programs, forges one field at a time, and requires a refusal. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Book
open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

/-! ## A program that never returns -/

/-- `fn f() { f() }`. -/
def spin : Nat → Option PStmt
  | 0 => some (.call 0 [] [] [0])
  | 1 => some (.ret [0])
  | _ => none

theorem spin_diverges {H : RunContext} {i : Nat} {V : Refine.Env Refine.Value}
    (h : AllPaths spin H i V) : i ≠ 0 := by
  induction h with
  | ret hp _ => rintro rfl; cases hp
  | invoke hp => rintro rfl; cases hp
  | call hp _ _ _ _ callee _ =>
    rintro rfl
    cases hp
    exact callee rfl

/-- No signature, level, rank, credit or measure makes this function acceptable. -/
theorem spin_has_no_book {book : List Sig} {R : Nat} (all : Bodies spin book R book)
    {s : Sig} (member : s ∈ book) (entry : s.entry = 0) {vs : List Refine.Value} :
    ¬ s.Legal vs := fun legal =>
  spin_diverges (((all.correct member legal).2 ⟨fun _ => none, 0⟩).allPaths) entry

/-! ## Small programs without gas -/

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def tid (n : Nat) : Json := Json.mkObj [("id", Json.num n)]
private def ty (n : Nat) : Json := Json.mkObj [("Type", tid n)]
private def int (i : Int) : Json :=
  let rec digits : Nat → Nat → List Json
    | 0, _ => []
    | f+1, n => if n = 0 then [] else Json.num (n % 2^32 : Nat) :: digits f (n / 2^32)
  Json.mkObj [("Value", Json.arr #[Json.num (if i = 0 then 0 else if 0 < i then 1 else -1), Json.arr (digits 9 i.natAbs).toArray])]

private def decl (n : Nat) (generic : String) (args : List Json := []) : Json :=
  Json.mkObj [("id", tid n), ("long_id",
    Json.mkObj [("generic_id", .str generic), ("generic_args", .arr args.toArray)])]

private def typed (n : Nat) (generic : String) (args : List Json := []) (flags : List Bool) : Json :=
  (decl n generic args).setObjVal! "declared_type_info" (Json.mkObj
    (["storable","droppable","duplicatable","zero_sized"].zip (flags.map Json.bool)))

private def invoke (f : Nat) (args : List Nat) (brs : List (Option Nat × List Nat)) : Json :=
  Json.mkObj [("Invocation", Json.mkObj [("libfunc_id", tid f), ("args", .arr (args.map tid).toArray),
    ("branches", .arr (brs.map fun (t,xs) => Json.mkObj [
      ("target", match t with | none => .str "Fallthrough" | some k => Json.mkObj [("Statement", Json.num k)]),
      ("results", .arr (xs.map tid).toArray)]).toArray)])]

private def ret (args : List Nat) : Json := Json.mkObj [("Return", .arr (args.map tid).toArray)]

private def program (stmts : List Json) (params : List (Nat × Nat)) (rets : List Nat) : Json :=
  let word := [true,true,true,false]
  Json.mkObj [("version", Json.num 1),
    ("type_declarations", .arr #[
      typed 1 "RangeCheck" [] [true,false,false,false], typed 2 "u32" [] word,
      typed 3 "Const" [ty 2, int 1] [false,false,false,false],
      typed 4 "BoundedInt" [int 1, int (2^32-1)] word,
      typed 5 "BoundedInt" [int 0, int (2^32-2)] word,
      typed 6 "BoundedInt" [int 1, int 1] word,
      typed 7 "Const" [ty 6, int 1] [false,false,false,false]]),
    ("libfunc_declarations", .arr #[
      decl 10 "const_as_immediate" [ty 3], decl 11 "u32_overflowing_sub", decl 12 "u32_overflowing_add",
      decl 13 "function_call" [Json.mkObj [("UserFunc", tid 100)]], decl 14 "branch_align",
      decl 15 "dup" [ty 2], decl 16 "drop" [ty 2], decl 17 "bounded_int_trim_min" [ty 2],
      decl 18 "const_as_immediate" [ty 7], decl 19 "bounded_int_sub" [ty 4, ty 6],
      decl 20 "upcast" [ty 5, ty 2]]),
    ("statements", .arr stmts.toArray),
    ("funcs", .arr #[Json.mkObj [("id", tid 100), ("entry_point", Json.num 0),
      ("params", .arr (params.map fun (x,t) => Json.mkObj [("id", tid x), ("ty", tid t)]).toArray),
      ("signature", Json.mkObj [("param_types", .arr (params.map fun (_,t) => tid t).toArray),
        ("ret_types", .arr (rets.map tid).toArray)])]])]

-- One step of `op` by one. The recursive call uses the given results, in the given branch.
private def stepping (op : Nat) (again : Nat × Nat) (ordinary : Bool) : Json :=
  let call := [invoke 14 [] [(none,[])], invoke 13 [again.1,again.2] [(none,[7,8])], ret [7,8]]
  let stop := fun a b => [invoke 14 [] [(none,[])], ret [a,b]]
  let head := [invoke 10 [] [(none,[2])]]
  program (if ordinary then head ++ [invoke op [0,1,2] [(none,[3,4]),(some 5,[5,6])]] ++ call ++ stop 5 6
    else head ++ [invoke op [0,1,2] [(none,[3,4]),(some 4,[5,6])]] ++ stop 3 4 ++ call) [(0,1),(1,2)] [1,2]

private def sierra (j : Json) : IO V1.Sierra := IO.ofExcept (V1.Sierra.parse j)

private def reason (p : V1.Sierra) (md : Meta := {}) : String :=
  match AutomaticBook.compile p md with | .ok _ => "accepted" | .error e => e

private def refuses (name : String) (p : V1.Sierra) : IO Unit := do
  let some f := p.funcs.head? | throw (IO.userError "function")
  require (AutomaticBook.wanted p && !AutomaticOutcome.entryValid p {} f && (Automatic.evaluate p {} f (f.params.map fun _ => [1])).toOption.isNone)
    s!"{name}: accepted"
  require (((reason p).splitOn "needs gas measure").length == 2) s!"{name}: wrong reason: {reason p}"

private def small : IO Unit := do
  -- A falling argument, a rising argument, and a falling interval.
  let down ← sierra (stepping 11 (3,4) true)
  let up ← sierra (stepping 12 (3,4) true)
  let trimmed ← sierra (program [invoke 15 [1] [(none,[1,2])], invoke 17 [1] [(none,[]),(some 4,[3])],
    invoke 14 [] [(none,[])], ret [0,2], invoke 14 [] [(none,[])], invoke 16 [2] [(none,[])],
    invoke 18 [] [(none,[4])], invoke 19 [3,4] [(none,[5])], invoke 20 [5] [(none,[6])],
    invoke 13 [0,6] [(none,[7,8])], ret [7,8]] [(0,1),(1,2)] [1,2])
  for (name,p,start,rc,last) in [("down",down,5,6,2^32-1), ("up",up,2^32-3,3,0), ("trim",trimmed,5,0,0)] do
    let some f := p.funcs.head? | throw (IO.userError "function")
    require (AutomaticOutcome.entryValid p {} f) s!"{name}: refused: {reason p}"
    let o ← IO.ofExcept (AutomaticOutcome.evaluate p {} f [[0],[Felt.ofNat' start]])
    require (decide (o = .success [[Felt.ofNat' rc],[Felt.ofNat' last]])) s!"{name}: wrong value"
  -- No gas and no argument: the program of `spin_has_no_book`.
  refuses "spin" (← sierra (program [invoke 13 [] [(none,[0])], ret [0]] [] [2]))
  -- The argument does not change.
  refuses "constant" (← sierra (program [invoke 13 [0,1] [(none,[2,3])], ret [2,3]] [(0,1),(1,2)] [1,2]))
  -- The recursion follows the branch where the argument wrapped around.
  refuses "wrapped down" (← sierra (stepping 11 (5,6) false))
  refuses "wrapped up" (← sierra (stepping 12 (5,6) false))

/-! ## Forged books of metered programs -/

private def amounts (j : Json) : Except String Meta := do
  let rows ← (← j.getObjValAs? (Array Json) "gas").toList.mapM fun r => do
    return ((← r.getObjValAs? Nat "statement"), (← r.getObjValAs? Nat "amount"))
  return { gas := rows }

private def forged (name : String) (p : V1.Sierra) (md : Meta) : IO Nat := do
  let (book,R) ← IO.ofExcept (AutomaticBook.infer p md)
  let accepts := fun b r => (AutomaticBook.checkBook p md b r).toOption.isSome
  require (accepts book R) s!"{name}: inferred book refused"
  let mut count := 0
  let change := fun (e : Nat) (g : Sig → Sig) => book.map fun s => if s.entry = e then g s else s
  let called := (List.range p.stmts.size).filterMap fun i => (directCallAt p md i).map (·.1.entry)
  let cyclic := book.filter fun s => s.measure.isSome && s.credit > 0
  require (!cyclic.isEmpty) s!"{name}: no metered function with a credit"
  for s in book do
    if s.measure.isNone then continue
    let mut attacks : List (String × (Sig → Sig)) := [
      -- The measured argument is the range pointer, or nothing.
      ("counter", fun s => { s with measure := some (0,.gas) }),
      ("missing", fun s => { s with measure := none }),
      -- The returned counter is a different result.
      ("refund", fun s => { s with refund := some 0 }),
      -- A caller could no longer prepay this.
      ("result", fun s => { s with post := .ordinary s.ins })]
    -- Levels and ranks are claims to the callers, so they matter only for a callee.
    if called.contains s.entry then attacks := ("rank", fun s => { s with rank := R }) ::
      ("level", fun s => { s with level := s.level + book.length }) :: attacks
    if s.credit > 0 then attacks := ("credit", fun s => { s with credit := s.credit - 1 }) :: attacks
    for (what,g) in attacks do
      require (!accepts (change s.entry g) R) s!"{name}: forged {what} accepted at {s.entry}"
      count := count + 1
  -- All functions claim one level and one rank: then only gas can order the calls.
  require (!accepts (book.map fun s => { s with level := 0, rank := 0 }) R) s!"{name}: flat levels accepted"
  -- A function outside the book cannot be called, and has no outcome of its own.
  for e in called.eraseDups do
    require (!accepts (book.filter (·.entry != e)) R) s!"{name}: missing callee {e} accepted"
    count := count + 1
  let empty ← IO.ofExcept (AutomaticBook.checkBook p md [] R)
  for f in p.funcs do
    require (!((empty.entry f [] .payload).toOption.isSome)) s!"{name}: outcome without a body"
  -- Without the withdrawn amounts, the same loops have no measure.
  let free := { md with gas := md.gas.map fun (i,_) => (i,0) }
  require (!(AutomaticBook.compile p free).toOption.isSome) s!"{name}: free iterations accepted"
  return count + 2

/-! ## Forged sizes of returned data -/

/-- Raise the declared size of each returned type by one, and of the success tuple of a
panic result and its members. The function then has no postcondition and no outcome. -/
private def resized (name : String) (p : V1.Sierra) (md : Meta) : IO Nat := do
  let members := fun n => ((p.types.lookup n).map fun d => d.args.filterMap typeArg).getD []
  let mut count := 0
  for f in p.funcs do
    require (AutomaticBook.post p f).isSome s!"{name}: no postcondition at {f.entry}"
    require (AutomaticOutcome.entryValid p md f) s!"{name}: refused at {f.entry}"
    let some last := f.rets.getLast? | continue
    let inner := if (Automatic.successLayout p last).isSome then
        (members last).flatMap fun n => n :: members n
      else []
    for n in (f.rets ++ inner).eraseDups do
      let some size := p.sizes.lookup n | throw (IO.userError s!"{name}: type {n} has no size")
      let q := {p with sizes := (n,{size with size := size.size+1}) :: p.sizes.filter (·.1 != n)}
      require (AutomaticBook.wanted q && (AutomaticBook.post q f).isNone && (AutomaticOutcome.post q f).isNone &&
        !AutomaticOutcome.entryValid q md f) s!"{name}: forged size of type {n} accepted at {f.entry}"
      count := count + 1
  return count

private def load (path : System.FilePath) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile path))

/-- Arguments: pairs of a Sierra program and its gas metadata. -/
def main (args : List String) : IO Unit := do
  small
  let rec go : List String → Nat → Nat → IO (Nat × Nat)
    | s :: m :: rest, n, k => do
      let p ← sierra (← load s)
      let md ← IO.ofExcept (amounts (← load m))
      go rest (n + (← forged s p md)) (k + (← resized s p md))
    | [], n, k => return (n,k)
    | _, _, _ => throw (IO.userError "expected pairs of files")
  let (n,k) ← go args 0 0
  IO.println s!"automatic book: 3 measures without gas, 4 diverging programs refused, {n} forged books refused, {k} forged sizes refused"
