import HairyCairoChecker.Matching.Blocks

/-! # Functions outside a comparison

The comparison starts at the entry points in the price file. It says nothing about a function that
none of them reaches, so such a function and all that it calls must not change. Otherwise a price
file that leaves out an entry point would hide a rewrite. This is a check on the input. No theorem uses it. -/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.V1

/-- The rows that a row can continue at. -/
private def targets (i : Nat) : SStmt → List Nat
  | .ret _ => []
  | .invoke _ _ brs => brs.map fun b => b.target.getD (i + 1)

/-- The entries of all functions that the functions at `entries` can call, with themselves.
Calls to the functions at `ends` are not followed. -/
def reached (p : Sierra) (entries : List Nat) (ends : List Nat := []) : Std.HashSet Nat := Id.run do
  let libs : Std.HashMap Nat V1.Decl := .ofList p.libfuncs
  let mut seen : Std.HashSet Nat := {}
  let mut funcs : Std.HashSet Nat := .ofList entries
  let mut todo := entries
  -- Each row and each function enters the list at most once for each edge.
  let edges := p.stmts.foldl (init := entries.length + 1) fun n s => n + 2 + (targets 0 s).length
  for _ in [0:edges] do
    let i :: rest := todo | break
    todo := rest
    if seen.contains i then continue
    seen := seen.insert i
    let some s := p.stmts[i]? | continue
    todo := targets i s ++ todo
    if let .invoke lf _ _ := s then
      if let some f := libs[lf]? >>= calleeOf p then
        unless funcs.contains f.entry || ends.contains f.entry do
          funcs := funcs.insert f.entry
          todo := f.entry :: todo
  return funcs

/-- Equal rows up to their places. -/
private def sameRow : SStmt → SStmt → Bool
  | .ret xs, .ret ys => xs == ys
  | .invoke f xs bs, .invoke g ys cs =>
    f == g && xs == ys && bs.map (·.results) == cs.map (·.results)
  | _, _ => false

/-- Whether the code at `i` in `p` is the code at `j` in `q` up to its place. -/
def sameCode (p q : Sierra) (i j : Nat) : Bool := Id.run do
  let mut image : Std.HashMap Nat Nat := {}
  let mut todo := [(i, j)]
  let edges := p.stmts.foldl (init := 2) fun n s => n + (targets 0 s).length
  for _ in [0:edges] do
    let (a, b) :: rest := todo | return true
    todo := rest
    if let some c := image[a]? then
      if c == b then continue else return false
    image := image.insert a b
    match p.stmts[a]?, q.stmts[b]? with
    | some s, some t =>
      unless sameRow s t do return false
      todo := (targets a s).zip (targets b t) ++ todo
    | _, _ => return false
  return todo.isEmpty

/-- The first function of the old program that changed although a function that no entry point
reaches can run it. `old` are the rows where the entry points start. A call to one of those is
compared for all arguments, so it may change. Functions are matched by name,
and one that is missing has changed. A function that only the new program has is not a change. -/
def uncovered (p q : Sierra) (old : List Nat) : Option Nat :=
  let seen := reached p old
  let outside := reached p ((p.funcs.map (·.entry)).filter (!seen.contains ·)) old
  p.funcs.findSome? fun f =>
    if !outside.contains f.entry then none else match q.funcs.find? (·.id == f.id) with
    | some g =>
      if f.params == g.params && f.rets == g.rets && sameCode p q f.entry g.entry then none
      else some f.id
    | none => some f.id

end HairyCairoChecker.Improve
