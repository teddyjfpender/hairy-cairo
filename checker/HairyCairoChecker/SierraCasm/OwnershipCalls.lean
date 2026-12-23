import HairyCairoChecker.SierraCasm.OwnershipAppend
import HairyCairoSpec.Refine.OwnershipFrame

/-! # Append rights across calls: the check

`Append.rightsOk` lets no right cross a call. Here a function may receive
rights and return them. The producer of the plan is `CallsSearch.solve` and is
not trusted; this file decides that a plan is an invariant.

* `Claim`: what a function wants from its caller (`wants`), the alternatives in
  which it returns (`posts`), and whether it, and every function it calls,
  places every read (`clean`).
* `Plan`: the claims, the function each offset belongs to (`owner`), and the
  alternatives known at each offset (`frames`).
* `edgeOk`: one instruction respects the plan. At a `call`, every alternative
  of the caller must supply what the callee wants, right by right
  (`Frame.give`), and what the caller keeps joined with what the callee returns must cover the return
  site. At a `ret`, every alternative covers one of the claimed `posts`.
* `entryOk`: a function may be the root of a run, so its first frame must follow
  from its signature alone (`shapeOf`). That is where the caller's promise enters:
  `EntryContract` for that shape is a hypothesis of the soundness theorem, not a default.
* `planOk` is the check of a program, `storesOk` asks that every store of every
  `array_append` is at the end of an owned right in every alternative.
-/

namespace HairyCairoChecker.V1.Calls

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Refine.Ownership.Abstract (moves)
open HairyCairoSpec.Refine.Ownership.Calls
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow HairyCairoChecker.V1.Write

/-! ## Plans -/

/-- What a function promises its callers, and what it wants from them. -/
structure Claim where
  /-- The rights and pointers every caller must supply. -/
  wants : Wants := {}
  /-- The alternatives at a `ret`: cells by `ap`, and `ap` above the function's `fp`. -/
  posts : List Frame := [⟨[], [], [], some 0⟩]
  /-- The cell whose zero test tells the alternatives apart. -/
  split : Option CellRef := none
  /-- It never reads through a pointer the check cannot place. -/
  clean : Bool := true
  deriving Repr, Inhabited

/-- A proposed proof that the rights of a program are respected. -/
structure Plan where
  /-- The alternatives at each offset: one of them holds. -/
  frames : Array (List Frame)
  /-- The function an offset belongs to, named by its entry. -/
  owner : Array Nat
  /-- The claims of the functions, by entry. -/
  claims : Array (Option Claim)
  deriving Inhabited

/-- The alternatives at `o`. -/
def Plan.at (π : Plan) (o : Nat) : List Frame := π.frames[o]?.getD []

/-- The function of offset `o`. -/
def Plan.fn (π : Plan) (o : Nat) : Nat := π.owner[o]?.getD 0

/-- The claim of the code at `x`. The runtime code after the image is a lone
`ret`: it wants nothing and moves nothing. -/
def Plan.claim (π : Plan) (t : Table) (x : Nat) : Claim :=
  if t.start x then ((π.claims[x]?).join).getD {} else {}

/-! ## The check -/

/-- Control may pass to `a` in frame `s`, within the function `x`. -/
def arrives (π : Plan) (x a : Nat) (s : Frame) : Bool := π.fn a == x && s.coversAny (π.at a)

/-- A `ret` in frame `s` is one the claim allows. -/
def returnOk (c : Claim) (s : Frame) : Bool :=
  s.coversAny c.posts || match c.split with
    | some g => [true, false].all fun b => (s.assume g b).all fun s => s.coversAny c.posts
    | none => false

/-- A `call` from frame `s` to `y`, which returns to `back`. -/
def callOk (t : Table) (π : Plan) (x y back : Nat) (s : Frame) : Bool :=
  let c := π.claim t y
  match s.give c.wants c.clean with
  | none => false
  | some k => c.posts.all fun q => arrives π x back (k.resume back q)

/-- Any other instruction from frame `s`. -/
def stepOk (len : Nat) (t : Table) (sites : List AllocSite) (π : Plan) (x o : Nat) (ins : Instr)
    (s : Frame) : Bool :=
  let r := s.exec len sites o ins
  (r.2 || !(π.claim t x).clean) &&
    match ins.body with
    | .assertEq .. | .qm31 .. | .blake .. | .addAp _ => arrives π x (o + ins.size) r.1
    | .jump (.imm v) _ => (target o v).all fun a => arrives π x a r.1
    | .jnz (.imm v) c =>
      (moveCell (moves ins) c).any fun c =>
        ((r.1.assume c true).all (arrives π x (o + ins.size))) &&
          (target o v).all fun a => (r.1.assume c false).all (arrives π x a)
    | _ => false

/-- **The instruction at `o` respects the plan.** -/
def edgeOk (len : Nat) (t : Table) (sites : List AllocSite) (π : Plan) (o : Nat) (ins : Instr) : Bool :=
  let x := π.fn o
  match ins.body with
  | .ret => (π.at o).all (returnOk (π.claim t x))
  | .call (.imm v) _ => (target o v).all fun y =>
      ((π.claim t y).clean || !(π.claim t x).clean) &&
        (!t.start y || (π.fn y == y && ((π.claim t y).wants.frame).coversAny (π.at y))) &&
        (π.at o).all (callOk t π x y (o + ins.size))
  | _ => dead ins || (π.at o).all (stepOk len t sites π x o ins)

/-! ## The entry function -/

/-- How a signature cell is passed. -/
inductive Pass
  /-- Not a pointer, or a type this check does not follow. -/
  | value
  /-- A pointer that is no owned array. -/
  | pointer
  /-- The start pointer of an owned array with elements of `w` words. -/
  | first (w : Nat)
  /-- The end pointer of an owned array. -/
  | last
  deriving DecidableEq, Repr

/-- Builtins and types whose one cell is a pointer. -/
def pointerTypes : List String :=
  ["RangeCheck", "RangeCheck96", "Pedersen", "Poseidon", "Bitwise", "EcOp", "SegmentArena",
    "System", "AddMod", "MulMod", "Box", "BuiltinCosts", "Felt252Dict", "SquashedFelt252Dict"]

/-- The cells of a parameter of type `ty`. An array in a snapshot is not owned. -/
def passes (p : Sierra) : Nat → Nat → List Pass
  | 0, ty => List.replicate ((p.typeSize ty).getD 0) .value
  | fuel + 1, ty =>
    let size := (p.typeSize ty).getD 0
    match p.types.lookup ty with
    | none => List.replicate size .value
    | some d =>
      let args := d.args.filterMap typeArg
      if d.generic == "Array" then [.first ((args.head?.bind p.typeSize).getD 0), .last]
      else if d.generic == "Struct" then args.flatMap (passes p fuel)
      else if d.generic == "Snapshot" then
        match args with
        | [t] => (passes p fuel t).map fun c => if c = .value then .value else .pointer
        | _ => List.replicate size .value
      else List.replicate size (if pointerTypes.contains d.generic then .pointer else .value)

/-- **The pointer arguments of a function, from its signature.** Argument cell
`i` of `n` is `[fp - n - 2 + i]`, as in `paramCells`. -/
def shapeOf (p : Sierra) (f : SFunc) : EntryShape :=
  let cells := f.params.flatMap fun q => passes p 8 q.2
  let cell := fun (i : Nat) => (⟨.fp, (i : Int) - cells.length - 2⟩ : CellRef)
  ⟨cells.zipIdx.filterMap fun (c, i) =>
      match c with
      | .first w => some ⟨cell i, cell (i + 1), w⟩
      | _ => none,
    cells.zipIdx.filterMap fun (c, i) => if c = .pointer then some (cell i) else none⟩

/-- The frame the entry contract gives for a shape. -/
def shapeFrame (s : EntryShape) : Frame :=
  ⟨s.arrays.map fun a => [(a.stop, .at 0), (a.start, .mul a.width 0)], s.pointers.map (·, .any), [], some 0⟩

/-- A run may start in `f` at `e`: its frame follows from the signature. -/
def entryOk (p : Sierra) (π : Plan) (f : SFunc) (e : Nat) : Bool :=
  arrives π e e (shapeFrame (shapeOf p f))

/-! ## The check of a program -/

/-- **The plan is an invariant of the table.** -/
def flowsOk (len : Nat) (t : Table) (sites : List AllocSite) (π : Plan) : Bool :=
  (List.range t.size).all fun o =>
    match t.at o with
    | some (ins, _) => edgeOk len t sites π o ins
    | none => true

/-- The instruction at `o` is `ins`, a store at the end of an owned right in every alternative. -/
def storeOk (t : Table) (π : Plan) (o : Nat) (ins : Instr) : Bool :=
  (t.at o).any (fun e => e.1 == ins) && ins.isAssert &&
    match ins.through with
    | some (b, off) => decide (0 ≤ off) &&
        (π.at o).all fun s => s.rights.any fun r => r.contains (norm s.up b, .at off.toNat)
    | none => false

/-- Every store of every `array_append` is at the end of an owned right. -/
def storesOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (π : Plan) : Bool :=
  let t := table p c cert md envs
  (List.range p.stmts.size).all fun i =>
    match instAt p c cert md i with
    | some (.arrayAppend, _, _) =>
      match compAt p c cert md envs i with
      | some comp => (List.range comp.code.length).all fun j =>
          comp.code[j]?.any fun ins => storeOk t π (posOf (pcOfCert cert i) comp.code j) ins
      | none => false
    | _ => true

/-- **The check of a program**, for the artifact's sites and a given plan. -/
def planOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (sites : List AllocSite) (π : Plan) : Bool :=
  let t := table p c cert md envs
  verifyWrite p c cert md envs sites && noBlake t && flowsOk c.bytecode.size t sites π &&
    ((p.funcs.zip cert.entries).all fun (f, e) => e.all (entryOk p π f)) &&
    storesOk p c cert md envs π

end HairyCairoChecker.V1.Calls
