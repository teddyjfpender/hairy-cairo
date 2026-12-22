import HairyCairoChecker.Source.IntPaths
import HairyCairoChecker.Source.Polynomial
import HairyCairoChecker.Source.SymbolicTrace

/-! # Machine frames of integer-core paths, found by symbolic execution

`frame` walks the decoded code of one function along one source path and
proposes the stack cells, the range columns and the instruction count. A cell
written by a hint is guessed: a branch flag is 0 or 1, and a split cell is a
witness atom of a rejected conversion. A guess survives only while every
condition the code imposes follows from the conditions of the path.

The search carries no authority. `verify` rechecks that each condition of the
plan follows from the path (`entails`), that the result cells equal the source
cells, and that `SymbolicTrace.verify` replays the plan instruction by
instruction. Nothing here names a program, a statement or an arrangement of
operations.
-/

namespace HairyCairoChecker.Source.IntFrames

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic
open HairyCairoChecker.V1 SymbolicTrace IntPaths

private theorem zero_add (x : Felt) : 0 + x = x := by
  have := x.isLt
  apply Fin.ext
  rw [Felt.val_add]
  simp [Nat.mod_eq_of_lt this]

/-- Prove a condition from the conditions of a path. Terms are compared as
polynomials. -/
def entails (pool : List Fact) : (f : Fact) → Option (PLift (∀ e, Valid pool e → f.Holds e))
  | .small (.lit x) => if h : x.val < 2^128 then some ⟨fun _ _ => h⟩ else none
  | .small x =>
    if h : Fact.small x ∈ pool then some ⟨fun _ valid => valid _ h⟩ else
    pool.attach.findSome? fun ⟨f, mem⟩ => match f, mem with
      | .small y, mem => do
        let ⟨eq⟩ ← Infer.sameValue ⟨#[], []⟩ x y
        return ⟨fun e valid => by
          have := valid _ mem
          simp only [Fact.Holds, eq e (by simp [Valid])] at this ⊢
          exact this⟩
      | _, _ => none
  | .nonzero x => do
    let ⟨b, h⟩ ← Infer.decideTest ⟨#[], pool⟩ x
    if no : b = false then
      return ⟨fun e valid zero => by have := (h e valid).mp zero; rw [no] at this; cases this⟩
    else none
  | .same x y => do
    if let some ⟨eq⟩ := Infer.sameValue ⟨#[], []⟩ x y then
      return ⟨fun e _ => eq e (by simp [Valid])⟩
    let ⟨b, h⟩ ← Infer.decideTest ⟨#[], pool⟩ (.minus x y)
    if yes : b = true then
      return ⟨fun e valid => by
        have zero : x.eval e - y.eval e = 0 := (h e valid).mpr yes
        have := CairoPrime.sub_add (x.eval e) (y.eval e)
        rw [zero, zero_add] at this
        exact this.symm⟩
    else none

private structure State where
  mem : Array (Option Term)
  rc : Array (Option Term)
  pc : Nat
  ap : Nat
  fp : Nat
  steps : Nat
  facts : List Fact

private def read (base : Nat) (q : State) (a : Nat) : Option Term :=
  if a < base then q.mem[a]?.join else q.rc[a - base]?.join

/-- Record a condition that the machine replay will use. -/
private def need (pool : List Fact) (q : State) (f : Fact) : Option State :=
  if f ∈ q.facts then some q else
    (entails pool f).map fun _ => { q with facts := f :: q.facts }

private def write (pool : List Fact) (base : Nat) (q : State) (a : Nat) (x : Term) : Option State :=
  if a < base then
    if a < q.mem.size then some { q with mem := q.mem.set! a (some x) } else none
  else if a - base < q.rc.size then
    let q := { q with rc := q.rc.set! (a - base) (some x) }
    match x with
    | .lit v => if v.val < 2^128 then some q else none
    | x => need pool q (.small x)
  else none

/-- The value of an unknown summand. -/
private def difference : Term → Term → Term
  | .lit a, .lit b => .lit (a - b)
  | x, y => .minus x y

private def agree (pool : List Fact) (q : State) (x y : Term) : Option State :=
  if x = y then some q else need pool q (.same x y)

private def advanceAp (i : Instruction) (q : State) (res : Option Term) : Option State :=
  match i.apUpdate, res with
  | .regular, _ => some q
  | .add1, _ => some { q with ap := q.ap + 1 }
  | .add2, _ => some { q with ap := q.ap + 2 }
  | .add, some (.lit v) => some { q with ap := (q.ap + v.val) % PRIME }
  | .add, _ => none

/-- All continuations of one instruction. A guess fills one cell and repeats
the instruction. -/
private def step (pool : List Fact) (guesses : List Term) (base : Nat) (q : State) : List State :=
  Option.getD (dflt := []) do
  let .lit w ← read base q q.pc | none
  let i ← decode w.val
  let s : Registers := ⟨q.pc, q.ap, q.fp⟩
  let d ← addr (s.base i.dstRegister) i.off0.val
  let a ← addr (s.base i.op0Register) i.off1.val
  let y := read base q a
  let b ← match i.op1Addr, y with
    | .op0, some (.lit v) => op1AddressOf i.op1Addr s v i.off2.val
    | .op0, _ => none
    | _, _ => op1AddressOf i.op1Addr s 0 i.off2.val
  let x := read base q d
  let z := read base q b
  let res : Option Term := match i.res, y, z with
    | .op1, _, some z => some z
    | .add, some y, some z => some (y.add z)
    | .mul, some y, some z => some (.times y z)
    | _, _, _ => none
  let guess (at_ : Nat) (xs : List Term) : List State := xs.filterMap fun t => write pool base q at_ t
  -- A witness atom that satisfies the equation, else the difference.
  let solve (sum : Term → Term) (x y : Term) : Term :=
    (guesses.find? fun t => (entails pool (.same (sum t) x)).isSome).getD (difference x y)
  let next (q : State) (pc : Nat) : Option (List State) :=
    (advanceAp i q res).map fun q => [{ q with pc := pc, steps := q.steps + 1 }]
  match i.opcode, i.pcUpdate with
  | .nop, .regular => next q (q.pc + i.size)
  | .nop, .jumpRel => do
    let some (.lit v) := res | none
    next q ((q.pc + v.val) % PRIME)
  | .nop, .jnz => do
    let some (.lit v) := z | none
    match x with
    | none => some (guess d [.lit 0, .lit 1])
    | some (.lit t) => next q (if t = 0 then q.pc + i.size else (q.pc + v.val) % PRIME)
    | some x => match need pool q (.nonzero x) with
      | some q => next q ((q.pc + v.val) % PRIME)
      | none => do next (← need pool q (.same x (.lit 0))) (q.pc + i.size)
  | .assertEq, .regular =>
    match x, res with
    | none, some r => do next (← write pool base q d r) (q.pc + i.size)
    | some x, some r => do next (← agree pool q r x) (q.pc + i.size)
    | x, none => match i.res, x, y, z with
      | .op1, some x, _, none => do next (← write pool base q b x) (q.pc + i.size)
      | .op1, none, _, none => some (guess d guesses)
      | .add, some x, some y, none => do
        let z := solve (fun t => y.add t) x y
        let q ← agree pool (← write pool base q b z) (y.add z) x
        next q (q.pc + i.size)
      | .add, some x, none, some z => do
        let y := solve (fun t => t.add z) x z
        let q ← agree pool (← write pool base q a y) (y.add z) x
        next q (q.pc + i.size)
      | .add, _, none, _ | .mul, _, none, _ => some (guess a guesses)
      | .add, _, _, none | .mul, _, _, none => some (guess b guesses)
      | _, _, _, _ => none
  | _, _ => none

private def search (pool : List Fact) (guesses : List Term) (base root : Nat) (accept : State → Bool) :
    Nat → State → Option State
  | 0, _ => none
  | n + 1, q =>
    let atEnd : Bool := match read base q q.pc with
      | some (.lit w) => (decode w.val).any fun i => i.opcode == .ret && q.fp == root
      | _ => false
    if atEnd then (if accept q then some q else none)
    else (step pool guesses base q).findSome? (search pool guesses base root accept n)

/-- Equality of lists of terms as polynomials. -/
private def sameAll : (xs ys : List Term) → Option (PLift (∀ e, xs.map (Term.eval e) = ys.map (Term.eval e)))
  | [], [] => some ⟨fun _ => rfl⟩
  | x :: xs, y :: ys => do
    let ⟨h⟩ ← Infer.sameValue ⟨#[], []⟩ x y
    let ⟨t⟩ ← sameAll xs ys
    return ⟨fun e => by simp only [List.map_cons, h e (by simp [Valid]), t e]⟩
  | _, _ => none

/-- Witness atoms of the conversions that fail on a path. -/
def guesses (s : IntPaths.State) : List Term := s.known.flatMap fun
  | (.cast w i, .lt) => [quotient w i, remainder w i]
  | _ => []

/-- Propose the frame of one path of a function with `n` flat parameters at
entry offset `o` and range cursor `rc`. -/
def frame (c : V1.Casm) (o rc n : Nat) (path : Path) (fuel : Nat := 20000) : Option Plan := do
  let args := (List.range n).map operand
  let init := (.lit 0 :: (c.bytecode.toList.map (Term.lit ∘ Felt.ofInt) ++ num rc :: args ++
    [.lit 0, .lit 0])).map some
  let root := init.length
  guard (root < rc)
  let mem := init.toArray ++ Array.replicate (rc - root) none
  let width := path.cells.length + 1
  -- The stack ends with the advanced pointer and the source result.
  let accept := fun (q : State) => root + width ≤ q.ap &&
    match (List.range width).mapM fun k => read rc q (q.ap - width + k) with
    | some top => (sameAll top (num (rc + path.state.used) :: path.cells)).isSome
    | none => false
  let q ← search path.state.facts (guesses path.state) rc root accept fuel
    ⟨mem, Array.replicate (path.state.used + path.state.slack) none, 1 + o, root, root, 0, []⟩
  let body := (List.range (q.ap - root)).map fun k => (q.mem[root + k]?.join).getD (.lit 0)
  guard (root + body.length ≤ rc)
  let top := body.drop (body.length - width)
  return ⟨[num rc] :: args.map fun t => [t], [top.take 1, top.drop 1], body,
    q.rc.toList.map (·.getD (.lit 0)), q.facts, o, q.steps, rc - (root + body.length)⟩

/-- The observation a path claims, at range cursor `rc`. -/
def claim (rc : Nat) (path : Path) (e : Valuation) : List Sierra.Value :=
  [[Felt.ofNat' (rc + path.state.used)], path.cells.map (Term.eval e)]

/-- Rechecked properties of a proposed frame. -/
structure Good (rc n o : Nat) (path : Path) (q : Plan) : Prop where
  /-- The pointer and the parameters. -/
  args : ∀ e, values e q.args = [Felt.ofNat' rc] :: (List.range n).map fun i => [(operand i).eval e]
  /-- Every condition of the replay follows from the path. -/
  facts : ∀ e, Valid path.state.facts e → Valid q.facts e
  /-- The stack holds the claimed observation. -/
  result : ∀ e, values e q.result = claim rc path e
  /-- The frame starts at the stated entry. -/
  offset : q.offset = o

private def allEntailed (pool : List Fact) : (fs : List Fact) → Option (PLift (∀ e, Valid pool e → Valid fs e))
  | [] => some ⟨fun _ _ => by simp [Valid]⟩
  | f :: fs => do
    let ⟨h⟩ ← entails pool f
    let ⟨t⟩ ← allEntailed pool fs
    return ⟨fun e valid g mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact h e valid
      · exact t e valid g mem⟩

/-- Recheck a proposed frame against its path. -/
def recheck (rc n o : Nat) (path : Path) (q : Plan) : Except String (PLift (Good rc n o path q)) := do
  let ⟨ha⟩ ← ProgramProof.verify (q.args = [num rc] :: (List.range n).map fun i => [operand i]) "path arguments"
  let some ⟨hf⟩ := allEntailed path.state.facts q.facts | throw "path conditions"
  let ⟨ho⟩ ← ProgramProof.verify (q.offset = o) "path entry offset"
  match hr : q.result with
  | [ptr, out] =>
    let some ⟨hp⟩ := sameAll ptr [num (rc + path.state.used)] | throw "path range consumption"
    let some ⟨hv⟩ := sameAll out path.cells | throw "path result differs from the source"
    return ⟨⟨fun e => by simp [ha, values, num, Term.eval], hf, fun e => by
      simp only [values, hr, claim, List.map_cons, List.map_nil, hp e, hv e]
      simp [num, Term.eval], ho⟩⟩
  | _ => throw "path result shape"

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

/-- Machine evidence for one path: the proposed frame exists, is good and replays. -/
def Covered (rc n o : Nat) (path : Path) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (r : Report) (f : SFunc) : Prop :=
  ∃ q, frame c o rc n path = some q ∧ Good rc n o path q ∧ Checked q p c cert md r f

/-- Propose, recheck and replay the frame of one path. -/
def verify (rc n o : Nat) (path : Path) (f : SFunc) (accepted : Automatic.check p c cert md = .ok r) :
    Except String (PLift (Covered rc n o path p c cert md r f)) := do
  match h : frame c o rc n path with
  | none => throw "no frame for a source path"
  | some q =>
    let ⟨good⟩ ← recheck rc n o path q
    let ⟨checked⟩ ← SymbolicTrace.verify q f accepted
    return ⟨⟨q, h, good, checked⟩⟩

end HairyCairoChecker.Source.IntFrames
