import HairyCairoChecker.Same.Meaning

/-! # The address domain of storage reads

A steady read (`Reads.steady`) succeeds. On the network that holds in address domain 0 only: another
domain ends the transaction, or gives the contract an error that it can handle. The operand is in the
program, so this part of the premise is checked. A walk over the code that a function can reach collects
where each variable gets its value. The domain of a read is known if all these values are the constant 0.

The walk does not follow conditions, so it can refuse a program whose reads are fine. -/

namespace HairyCairoChecker.Same

open HairyCairoSpec.Improve (Val)
open HairyCairoSpec.Same (Decl Fun)
open HairyCairoSpec.Simulation (Listing)

/-- A variable of the function with this first statement. -/
abbrev Local := Nat × Nat

/-- Where a variable gets a value. -/
inductive Origin where
  /-- The constant 0. -/
  | zero
  /-- Another variable. -/
  | copy (x : Local)
  /-- Anything else. -/
  | other

/-- What the walk collects. -/
structure Flow where
  /-- Variables with the places of their values. -/
  bound : Array (Local × Origin) := #[]
  /-- Storage reads: the statement and the variable that holds the domain. -/
  reads : Array (Nat × Local) := #[]
  /-- Pairs of a function and a statement that were visited. -/
  seen : Std.HashSet Local := {}

/-- Bind the results of an operation, all with the same origin. -/
private def Flow.bind (s : Flow) (f : Nat) (from_ : Origin) (xs : List Nat) : Flow :=
  { s with bound := xs.foldl (fun b x => b.push ((f, x), from_)) s.bound }

/-- The results of an operation with one branch that only moves values. -/
private def origins (f : Nat) (d : Option Decl) (args : List Nat) : Origin :=
  match d, args with
  | some (.sure 0 (.fn (.const v)) _), _ => if v = .word 0 then .zero else .other
  | some (.sure 0 (.fn .keep) _), [x] | some (.sure 0 (.fn .copy) _), [x] => .copy (f, x)
  | some (.sure 0 (.fn .second) _), [_, x] => .copy (f, x)
  | _, _ => .other

/-- Walk over all statements that function `entry` and the functions that it calls can reach. -/
private def walk (decl : Nat → Option Decl) (l : Listing) (entry : Nat) (params : List Nat) : Flow := Id.run do
  let mut s := ({} : Flow).bind entry .other params
  let mut todo := [(entry, entry)]
  repeat
    let (f, i) :: rest := todo | break
    todo := rest
    if s.seen.contains (f, i) then continue
    s := { s with seen := s.seen.insert (f, i) }
    match l.rows[i]? with
    | some (.op lib _ args branches) =>
      let d := decl lib
      -- The operands are the gas, the system pointer, the domain and the address. The execution info
      -- hides two operands and has none left.
      if let (some (.sure _ (.sole ..) _), _ :: _ :: x :: _) := (d, args) then
        s := { s with reads := s.reads.push (i, (f, x)) }
      for (to, xs) in branches do
        s := s.bind f (origins f d args) xs
        todo := (f, to) :: todo
    | some (.call g params args results) =>
      for (p, x) in params.zip args do s := s.bind g (.copy (f, x)) [p]
      s := s.bind f .other results
      todo := (g, g) :: (f, i + 1) :: todo
    | some (.skip to) => todo := (f, to) :: todo
    | _ => pure ()
  return s

/-- Variables that can hold something else than 0: those with such an origin, and all copies of them. -/
private def spread (bound : Array (Local × Origin)) : Std.HashSet Local := Id.run do
  let mut bad : Std.HashSet Local := {}
  repeat
    let size := bad.size
    for (x, o) in bound do
      match o with
      | .zero => pure ()
      | .copy y => if bad.contains y then bad := bad.insert x
      | .other => bad := bad.insert x
    if bad.size == size then break
  return bad

/-- A storage read that this function can reach and whose address domain is not known to be 0. -/
def foreignRead (decl : Nat → Option Decl) (l : Listing) (entry : Nat) (params : List Nat) : Option Nat :=
  let s := walk decl l entry params
  if s.reads.isEmpty then none else
  let bad := spread s.bound
  let known := s.bound.foldl (init := ({} : Std.HashSet Local)) fun known b => known.insert b.1
  (s.reads.find? fun (_, x) => bad.contains x || !known.contains x).map (·.1)

end HairyCairoChecker.Same
