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

/-- Walk over all statements that function `f` and the functions that it calls can reach. -/
private partial def Flow.walk (decl : Nat → Option Decl) (l : Listing) (s : Flow) : List Local → Flow
  | [] => s
  | (f, i) :: rest =>
    if s.seen.contains (f, i) then s.walk decl l rest else
    let s := { s with seen := s.seen.insert (f, i) }
    match l.rows[i]? with
    | some (.op lib _ args branches) =>
      let d := decl lib
      let s := match d, args with
        -- The operands are the gas, the system pointer, the domain and the address. The execution info
        -- hides two operands and has none left.
        | some (.sure _ (.sole ..) _), _ :: _ :: x :: _ => { s with reads := s.reads.push (i, (f, x)) }
        | _, _ => s
      let s := branches.foldl (fun s b => s.bind f (origins f d args) b.2) s
      s.walk decl l (branches.map (fun b => (f, b.1)) ++ rest)
    | some (.call g params args results) =>
      let s := (params.zip args).foldl (fun s (p, x) => s.bind g (.copy (f, x)) [p]) s
      s.bind f .other results |>.walk decl l ((g, g) :: (f, i + 1) :: rest)
    | some (.skip to) => s.walk decl l ((f, to) :: rest)
    | _ => s.walk decl l rest

/-- Variables that can hold something else than 0: those with such an origin, and all copies of them. -/
private partial def spread (bound : Array (Local × Origin)) (bad : Std.HashSet Local) : Std.HashSet Local :=
  let next := bound.foldl (init := bad) fun bad (x, o) => match o with
    | .zero => bad
    | .copy y => if bad.contains y then bad.insert x else bad
    | .other => bad.insert x
  if next.size = bad.size then bad else spread bound next

/-- A storage read that this function can reach and whose address domain is not known to be 0. -/
def foreignRead (decl : Nat → Option Decl) (l : Listing) (entry : Nat) (params : List Nat) : Option Nat :=
  let s := (({} : Flow).bind entry .other params).walk decl l [(entry, entry)]
  if s.reads.isEmpty then none else
  let bad := spread s.bound {}
  let known := s.bound.foldl (init := ({} : Std.HashSet Local)) fun known b => known.insert b.1
  (s.reads.find? fun (_, x) => bad.contains x || !known.contains x).map (·.1)

end HairyCairoChecker.Same
