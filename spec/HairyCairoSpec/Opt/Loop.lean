import HairyCairoSpec.Opt.Poly

/-! # Loop programs: the model O1/O2 checker rules are stated in

A loop function is cut at one pc inside its loop (the **cut point**: for O2, the loop body's
first instruction, the target of the header test's `jnz`). Every run of the function is then:

* the **entry** segment, from the function's entry to the first arrival at the cut point or to
  its `ret`;
* zero or more **iterations**, each from the cut point back to the cut point or to `ret`.

Each segment is described by a `Tree`: a decision tree over symbolic values (`Poly`). A branch
is a `jnz` on a value. A leaf lists the assertions the path made between two known values (each
`Poly` must evaluate to `0`, else the run fails), the external events the path consumed (calls,
hints, pointer reads: `ev` atoms, recorded with their arguments for the checker; they do not
change the meaning below), and the outcome: `exit` with the returned values, or `next` with the
state cells for the next iteration (offsets below the new cut-point `ap`).

`LoopProg.run args χ fuel` runs the entry and then up to `fuel` iterations. `args` interprets the
`arg` atoms for the whole run, `χ i` the `ev` atoms of segment `i` (`i = 0` is the entry): the
run is meant for *every* choice of external values, which is how a call or a hint is treated
as an uninterpreted function of the iteration. A `var k` atom reads the state left by the
previous segment (`0` for a cell it did not list).

**What is trusted.** This is a model of the CASM function; the symbolic executor that builds
the trees from CASM (`HairyCairoChecker/Opt/Exec.lean`) is not proved against
`HairyCairoSpec.Casm` semantics. Its assumptions are listed there and in
docs/spec/04-certificates.o2-addendum.md (§O2C.5).
-/

namespace HairyCairoSpec.Opt

open HairyCairoSpec

/-- The end of a segment. -/
inductive Out where
  /-- The function returns these values. -/
  | exit (vals : List Poly)
  /-- The cut point is reached again; the next state's cells, by offset below `ap`. -/
  | next (cells : List (Int × Poly))
  deriving Repr, Inhabited

/-- A segment of a loop function: a decision tree over symbolic values. -/
inductive Tree where
  /-- The end of one path: assertions (each must be `0`), events consumed (key, arguments), and
  the outcome. -/
  | leaf (cs : List Poly) (evs : List (String × List Poly)) (out : Out)
  /-- `jnz c`: the first subtree if `c ≠ 0`, else the second. -/
  | branch (c : Poly) (nz z : Tree)
  deriving Repr, Inhabited

/-- What a segment does in one interpretation. -/
inductive Res where
  /-- An assertion failed. -/
  | fail
  /-- The function returned. -/
  | exit (vals : List Felt)
  /-- The next iteration starts in this state. -/
  | next (σ : Int → Felt)

/-- The state a `next` leaf leaves: listed cells evaluated, every other cell `0`. -/
def stateOf (ρ : Val) (cells : List (Int × Poly)) (k : Int) : Felt :=
  match cells.lookup k with
  | some p => Poly.eval ρ p
  | none => 0

/-- The meaning of an outcome. -/
def Out.eval (ρ : Val) : Out → Res
  | .exit vals => .exit (vals.map (Poly.eval ρ))
  | .next cells => .next (stateOf ρ cells)

/-- Every assertion holds. -/
def holds (ρ : Val) (cs : List Poly) : Bool := cs.all fun c => Poly.eval ρ c == 0

/-- The meaning of a segment. -/
def Tree.eval (ρ : Val) : Tree → Res
  | .leaf cs _ out => if holds ρ cs then Out.eval ρ out else .fail
  | .branch c nz z => if Poly.eval ρ c ≠ 0 then Tree.eval ρ nz else Tree.eval ρ z

/-- The interpretation of one segment: state `σ`, arguments, the segment's external values. -/
def env (σ : Int → Felt) (args : Int → Felt) (χ : String → Felt) : Val
  | .var k => σ k
  | .arg c => args c
  | .ev s => χ s

/-- A loop function, cut at one point. -/
structure LoopProg where
  /-- From the function entry to the cut point or `ret`. -/
  entry : Tree
  /-- From the cut point to the cut point or `ret`. -/
  body : Tree
  deriving Repr, Inhabited

/-- How a run ends. -/
inductive Outcome where
  /-- An assertion failed. -/
  | fail
  /-- The function returned these values. -/
  | exit (vals : List Felt)
  /-- Still looping when the fuel ran out. -/
  | running
  deriving DecidableEq, Repr

/-- Up to `fuel` iterations from state `σ`, segment `i` first. -/
def iterate (body : Tree) (args : Int → Felt) (χ : Nat → String → Felt) :
    Nat → Nat → (Int → Felt) → Outcome
  | 0, _, _ => .running
  | fuel + 1, i, σ =>
    match Tree.eval (env σ args (χ i)) body with
    | .fail => .fail
    | .exit v => .exit v
    | .next σ' => iterate body args χ fuel (i + 1) σ'

/-- A run: the entry segment, then up to `fuel` iterations. -/
def LoopProg.run (P : LoopProg) (args : Int → Felt) (χ : Nat → String → Felt) (fuel : Nat) :
    Outcome :=
  match Tree.eval (env (fun _ => 0) args (χ 0)) P.entry with
  | .fail => .fail
  | .exit v => .exit v
  | .next σ => iterate P.body args χ fuel 1 σ

/-- Two loop functions mean the same: for every argument, every choice of external values and
every fuel, the runs end alike. This is what an O2 checker rule proves of the old and new
function. -/
def LoopProg.Equiv (P Q : LoopProg) : Prop :=
  ∀ args χ fuel, P.run args χ fuel = Q.run args χ fuel

end HairyCairoSpec.Opt
