import Std.Data.HashMap
import HairyCairoChecker.Opt.Casm
import HairyCairoChecker.Opt.Canon
import HairyCairoSpec.Opt.Loop

/-! # Lifting a CASM loop function to a `LoopProg` (symbolic execution)

`liftLoop doc f cut` runs function `f` of `doc` symbolically, every path, and returns the entry
tree (from `f`'s entry to the cut pc or `ret`) and the body tree (from the cut pc back to it or
to `ret`), in the model of `HairyCairoSpec/Opt/Loop.lean`.

**This module is trusted, not proved** (the "lifting"). Its modelling assumptions, which
docs/spec/04-certificates.o2-addendum.md §O2C.5 lists as LIFT-1…LIFT-6:

* LIFT-1 memory at and above `ap` is unwritten when a segment starts; `[fp + c]` cells the entry
  wrote are fixed for the run; the cut point's state is the cells below `ap`.
* LIFT-2 a `call` to another function writes `[ap]`, `[ap + 1]` (saved `fp`, return pc; never
  read here) and the callee's frame, and returns with `ap` advanced by `2 + Δ`, `Δ` computed
  from the callee's code; its frame cells are values that depend only on the call (an `ev`).
* LIFT-3 a hint writes its bare-cell outputs with values that depend only on the hint (an `ev`).
* LIFT-4 `[[c] + k]` reads memory outside the execution segment, the same in the old and new
  programs when the address is (an `ev`, its address recorded as the event's argument).
* LIFT-5 an assertion between two known values is a constraint; between a known and an
  unknown cell it writes the cell (`+` either operand, `*` by a nonzero constant).
* LIFT-6 callers read only a loop function's return cells.

Anything outside these shapes (an absolute or indirect jump, `ap +=` a cell, a read of an
unwritten cell, a deduction through a symbolic product) makes the lift fail, and the checker
rejects.
-/

namespace HairyCairoChecker.Opt

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Opt

/-- Which segment is being lifted. -/
inductive Mode where
  /-- From the function entry: the origin is `fp`, cells below it are arguments. -/
  | entry
  /-- From the cut point: the origin is the cut point's `ap`, cells below it are `var`s. -/
  | loop
  /-- One call of a tail-recursive function (O1-LOOP's input): the origin is `fp`, the
  argument cells are `var`s, and a tail call to itself is the next iteration. -/
  | frame
  deriving DecidableEq

/-- What the lift of one segment knows. -/
structure Ctx where
  /-- The program. -/
  doc : Doc
  /-- Entry or loop segment. -/
  mode : Mode
  /-- The function's parameter cells. -/
  params : Nat
  /-- The function's return cells. -/
  returns : Nat
  /-- The function's code range `[lo, hi)`. -/
  lo : Nat
  /-- End of the code range. -/
  hi : Nat
  /-- The cut pc. -/
  cut : Nat
  /-- Loop segments: `[fp + c]` (`c ≥ 0`) as the entry left them. -/
  fpVals : List (Int × Poly)
  /-- How many cells below `ap` a `next` leaf records. -/
  window : Nat
  /-- Frame segments: the function's own entry (a call to it is a tail call). -/
  self : Option Nat := none

/-- One path's state. -/
structure St where
  /-- Current pc. -/
  pc : Nat
  /-- `ap`, relative to the segment's origin. -/
  ap : Int
  /-- Known cells, by coordinate relative to the origin. -/
  mem : List (Int × Poly)
  /-- Cells a `call` wrote with the saved `fp` / return pc. -/
  blocked : List Int
  /-- Constraints, newest first. -/
  cs : List Poly
  /-- Events, newest first. -/
  evs : List (String × List Poly)
  /-- Events so far (for keys). -/
  nev : Nat
  /-- Instructions executed. -/
  steps : Nat

/-- Where a cell reference points. -/
inductive Loc where
  /-- A coordinate relative to the segment origin. -/
  | coord (x : Int)
  /-- `[fp + c]` in a loop segment. -/
  | fpc (c : Int)

/-- The location of a cell reference. -/
def locOf (cx : Ctx) (st : St) (c : CellR) : Loc :=
  match c.reg with
  | .ap => .coord (st.ap + c.off)
  | .fp => match cx.mode with
    | .entry | .frame => .coord c.off
    | .loop => .fpc c.off

/-- An argument cell `[fp + x]`. -/
def argCell (cx : Ctx) (x : Int) : Except String Poly :=
  if x ≤ -3 && x ≥ -(2 + (cx.params : Int)) then pure (Poly.atom (.arg x))
  else throw s!"reads [fp + {x}], which is not an argument"

/-- The value of a cell: `none` if it is unwritten (and may be written). -/
def readCell (cx : Ctx) (st : St) (c : CellR) : Except String (Option Poly) :=
  match locOf cx st c with
  | .coord x =>
    if st.blocked.contains x then throw s!"reads the saved fp / return pc of a call (cell {x})"
    else match st.mem.lookup x with
      | some p => pure (some p)
      | none =>
        if x ≥ 0 then pure none
        else match cx.mode with
          | .loop => pure (some (Poly.atom (.var x)))
          | .entry => some <$> argCell cx x
          | .frame => do
            let _ ← argCell cx x
            pure (some (Poly.atom (.var x)))
  | .fpc c =>
    if c ≥ 0 then
      match cx.fpVals.lookup c with
      | some p =>
        if Poly.noEv p then pure (some p)
        else throw s!"[fp + {c}] holds an external value of the entry segment"
      | none => throw s!"[fp + {c}] is not a cell the entry segment wrote"
    else some <$> argCell cx c

/-- A cell that must be known. -/
def known (cx : Ctx) (st : St) (c : CellR) : Except String Poly := do
  match ← readCell cx st c with
  | some p => pure p
  | none => throw s!"reads an unwritten cell at pc {st.pc}"

/-- Writes an unwritten cell. -/
def writeCell (cx : Ctx) (st : St) (c : CellR) (p : Poly) : Except String St :=
  match locOf cx st c with
  | .coord x =>
    if x < 0 || (st.mem.lookup x).isSome || st.blocked.contains x then
      throw s!"writes a cell that is not fresh at pc {st.pc}"
    else pure { st with mem := (x, p) :: st.mem }
  | .fpc _ => throw s!"writes an fp cell inside the loop at pc {st.pc}"

/-- Records an event; returns its key. -/
def event (st : St) (kind : String) (args : List Poly) : String × St :=
  let key := s!"{kind}#{st.nev}"
  (key, { st with evs := (key, args) :: st.evs, nev := st.nev + 1 })

/-- `DerefOrImmediate`. -/
def readDoI (cx : Ctx) (st : St) : DoI → Except String (Option Poly)
  | .cell c => readCell cx st c
  | .imm v => pure (some (Poly.const (felt v)))

/-- `ResOperand`; a double dereference becomes a memory event. -/
def evalRes (cx : Ctx) (st : St) : ResO → Except String (Option Poly × St)
  | .cell c => do pure (← readCell cx st c, st)
  | .imm v => pure (some (Poly.const (felt v)), st)
  | .dd c k => do
    let base ← known cx st c
    let addr := Poly.add base (Poly.const (felt k))
    let (key, st) := event st "mem" [addr]
    pure (some (Poly.atom (.ev key)), st)
  | .bin mul a b => do
    let x ← readCell cx st a
    let y ← readDoI cx st b
    match x, y with
    | some x, some y => pure (some (if mul then Poly.mul x y else Poly.add x y), st)
    | _, _ => pure (none, st)

/-- `a ^ n` modulo the prime, by squaring. -/
def powFelt (a : Felt) (n : Nat) : Felt := Id.run do
  let mut r : Felt := 1
  let mut b := a
  let mut e := n
  for _ in [0:260] do
    if e % 2 == 1 then r := r * b
    b := b * b
    e := e / 2
  pure r

/-- The field inverse (of a nonzero element). -/
def invFelt (a : Felt) : Felt := powFelt a (PRIME - 2)

/-- The inverse of a value that normalises to a nonzero constant. -/
def invConst (st : St) (y : Poly) : Except String Felt :=
  match asConst y with
  | some k => if k == 0 then throw s!"division by zero at pc {st.pc}" else pure (invFelt k)
  | none => throw s!"deduction through a symbolic product at pc {st.pc}"

/-- `a = r`: a constraint between known values, or the write of the one unknown cell. -/
def doAssert (cx : Ctx) (st : St) (a : CellR) (r : ResO) : Except String St := do
  let av ← readCell cx st a
  let (rv, st) ← evalRes cx st r
  match av, rv with
  | some x, some y => pure { st with cs := Poly.sub x y :: st.cs }
  | none, some y => writeCell cx st a y
  | some x, none =>
    match r with
    | .cell c => writeCell cx st c x
    | .bin false ac b => do
      match ← readCell cx st ac, ← readDoI cx st b, b with
      | none, some y, _ => writeCell cx st ac (Poly.sub x y)
      | some u, none, .cell bc => writeCell cx st bc (Poly.sub x u)
      | _, _, _ => throw s!"two unknowns in an addition at pc {st.pc}"
    | .bin true ac b => do
      match ← readCell cx st ac, ← readDoI cx st b, b with
      | none, some y, _ => writeCell cx st ac (Poly.scale (← invConst st y) x)
      | some u, none, .cell bc => writeCell cx st bc (Poly.scale (← invConst st u) x)
      | _, _, _ => throw s!"two unknowns in a product at pc {st.pc}"
    | _ => throw s!"unsupported deduction at pc {st.pc}"
  | none, none => throw s!"assertion with no known side at pc {st.pc}"

/-- Applies one hint: inputs evaluated, bare-cell outputs written with the hint's event. -/
def applyHint (cx : Ctx) (st0 : St) (h : Json) : Except String St := do
  let (kind, body) ← single h
  let fields ← match body with
    | .obj kvs => pure kvs.toArray.toList
    | _ => throw s!"hint {kind}: object expected"
  let mut st := st0
  let mut ins : List Poly := []
  let mut lits : String := ""
  let mut outs : List (String × CellR) := []
  for ⟨k, v⟩ in fields do
    if isCellObj v then
      outs := outs ++ [(k, ← parseCell v)]
    else match parseRes v with
      | .ok r =>
        let (p?, st') ← evalRes cx st r
        st := st'
        match p? with
        | some p => ins := ins ++ [p]
        | none => throw s!"hint {kind} reads an unwritten cell at pc {st0.pc}"
      | .error _ =>
        match v with
        | .num _ | .str _ | .bool _ | .null => lits := lits ++ s!";{k}={v.compress}"
        | _ => throw s!"hint {kind}: unsupported field {k} at pc {st0.pc}"
  let (key, st') := event st s!"hint:{kind}{lits}" ins
  st := st'
  for (k, c) in outs do
    match ← readCell cx st c with
    | some _ => throw s!"hint {kind} writes a known cell at pc {st0.pc}"
    | none => st ← writeCell cx st c (Poly.atom (.ev s!"{key}.{k}"))
  pure st

/-- A function's `ap` change, the same on every `ret` (callees analysed recursively). -/
def apChange (doc : Doc) : Nat → Nat → Except String Int
  | 0, e => throw s!"call depth exceeded at the function at {e}"
  | d + 1, e => do
    let some f := doc.fnAt? e | throw s!"no function at pc {e}"
    let (lo, hi) := doc.range f
    let mut work : List (Nat × Int) := [(e, 0)]
    let mut seen : Std.HashMap Nat Int := {}
    let mut rets : List Int := []
    for _ in [0:200000] do
      match work with
      | [] => break
      | (pc, ap) :: rest =>
        work := rest
        match seen.get? pc with
        | some a =>
          if a != ap then throw s!"pc {pc} of {f.name} is reached with two ap offsets"
        | none =>
          seen := seen.insert pc ap
          unless lo ≤ pc && pc < hi do throw s!"{f.name} leaves its code at pc {pc}"
          let some i := doc.at? pc | throw s!"no instruction at pc {pc}"
          let ap' := ap + (if i.incAp then 1 else 0)
          let fall := pc + i.size
          match i.body with
          | .assert _ _ => work := (fall, ap') :: work
          | .addAp (.imm k) => work := (fall, ap' + k) :: work
          | .jump (.imm k) true => work := ((pc + k).toNat, ap') :: work
          | .jnz (.imm k) _ => work := (fall, ap') :: ((pc + k).toNat, ap') :: work
          | .call (.imm k) true =>
            let dc ← apChange doc d (pc + k).toNat
            work := (fall, ap + 2 + dc) :: work
          | .ret => rets := ap :: rets
          | _ => throw s!"unsupported instruction in {f.name} at pc {pc}"
    unless work.isEmpty do throw s!"{f.name} is too large to analyse"
    match rets.eraseDups with
    | [d] => pure d
    | ds => throw s!"{f.name} has ap changes {ds}"

/-- The state a `next` leaf records: every known cell in the window below `ap`. -/
def nextCells (cx : Ctx) (st : St) : List (Int × Poly) :=
  (List.range cx.window).filterMap fun (i : Nat) =>
    let k : Int := -((i : Int) + 1)
    match readCell cx st ⟨.ap, k⟩ with
    | .ok (some p) => some (k, p)
    | _ => none

/-- The code after a self call only returns the callee's return values, in order: the call is a
tail call. (After a call whose `ap` change is unknown, upstream can only copy `[ap - k]`.) -/
def tailReturn (doc : Doc) (r : Nat) (pc0 : Nat) : Except String Unit := do
  let mut ap : Int := 0
  let mut mem : List (Int × Nat) := (List.range r).map fun (j : Nat) => (-(r : Int) + j, j)
  let mut pc := pc0
  for _ in [0:256] do
    let some i := doc.at? pc | throw s!"no instruction at pc {pc}"
    match i.body, i.incAp, i.hints.isEmpty with
    | .assert ⟨.ap, 0⟩ (.cell ⟨.ap, k⟩), true, true =>
      match mem.lookup (ap + k) with
      | some j => mem := (ap, j) :: mem; ap := ap + 1; pc := pc + i.size
      | none => throw s!"the code after the self call at pc {pc} reads beyond its return values"
    | .ret, _, true =>
      for j in List.range r do
        unless mem.lookup (ap - r + j) == some j do
          throw s!"the self call is not a tail call: return value {j} is not the callee's"
      return
    | _, _, _ => throw s!"the self call is not a tail call (pc {pc})"
  throw "the code after the self call does not return"

/-- A leaf. -/
def leafOf (st : St) (out : Out) : Tree := .leaf st.cs.reverse st.evs.reverse out

/-- Instructions `explore` may visit over all paths of one segment. Paths double at every
symbolic `jnz` whose sides meet again; without a bound a 66-instruction u64 loop took 49 GB
before it was killed (review 4, finding 6). Past the bound the lift is refused (incomplete, never
unsound: a refused lift accepts nothing). -/
def exploreBudget : Nat := 1000000

/-- Every path from `st`: the tree, and the memory at each `next` leaf. The budget counts the
instructions visited over every path so far; past it the lift is refused. -/
def explore (cx : Ctx) : Nat → St → Nat → Except String (Tree × List (List (Int × Poly)) × Nat)
  | 0, st, _ => throw s!"path too long at pc {st.pc}"
  | _, st, 0 => throw s!"too many paths: the lift visited {exploreBudget} instructions (at pc {st.pc})"
  | fuel + 1, st0, budget + 1 => do
    if st0.steps > 0 && st0.pc == cx.cut then
      return (leafOf st0 (.next (nextCells cx st0)), [st0.mem], budget)
    -- every segment is acyclic (entry to cut, cut to cut, entry to tail call): a path longer
    -- than the function's code revisits a pc, i.e. loops without passing the cut. Refused
    -- before the symbolic values it would carry round grow (review 4, finding 6).
    if st0.steps > cx.hi - cx.lo then
      throw s!"a path loops without reaching the cut point (at pc {st0.pc})"
    unless cx.lo ≤ st0.pc && st0.pc < cx.hi do throw s!"the path leaves the function at pc {st0.pc}"
    let some ins := cx.doc.at? st0.pc | throw s!"no instruction at pc {st0.pc}"
    let mut st := { st0 with steps := st0.steps + 1 }
    for h in ins.hints do st ← applyHint cx st h
    let inc : Int := if ins.incAp then 1 else 0
    let fall := st.pc + ins.size
    match ins.body with
    | .assert a r =>
      let st1 ← doAssert cx st a r
      explore cx fuel { st1 with pc := fall, ap := st1.ap + inc } budget
    | .jump (.imm k) true =>
      explore cx fuel { st with pc := (st.pc + k).toNat, ap := st.ap + inc } budget
    | .jnz (.imm k) c =>
      let v ← known cx st c
      let st1 := { st with ap := st.ap + inc }
      let taken := { st1 with pc := (st1.pc + k).toNat }
      let notTaken := { st1 with pc := fall }
      match asConst v with
      | some x => if x == 0 then explore cx fuel notTaken budget else explore cx fuel taken budget
      | none =>
        let (nz, m1, b1) ← explore cx fuel taken budget
        let (z, m2, b2) ← explore cx fuel notTaken b1
        pure (.branch v nz z, m1 ++ m2, b2)
    | .call (.imm k) true =>
      let target := (st.pc + k).toNat
      if cx.mode == .frame && cx.self == some target then
        -- a tail call to itself: the next iteration starts with these arguments
        tailReturn cx.doc cx.returns fall
        let mut cells : List (Int × Poly) := []
        for i in List.range cx.params do
          cells := cells ++ [(-(2 + (cx.params : Int)) + i, ← known cx st ⟨.ap, -((cx.params : Int)) + i⟩)]
        return (leafOf st (.next cells), [], budget)
      let some fn := cx.doc.fnAt? target | throw s!"call to pc {target}, not a function entry"
      let delta ← apChange cx.doc 32 target
      let mut args : List Poly := []
      for i in List.range fn.params do
        args := args ++ [← known cx st ⟨.ap, -((fn.params : Int)) + i⟩]
      let (key, st') := event st s!"call:{fn.name}" args
      let mut mem := st'.mem
      for j in List.range delta.toNat do
        mem := (st.ap + 2 + j, Poly.atom (.ev s!"{key}.{j}")) :: mem
      explore cx fuel { st' with mem, blocked := st.ap :: (st.ap + 1) :: st.blocked,
                                  ap := st.ap + 2 + delta, pc := fall } budget
    | .ret =>
      let mut vals : List Poly := []
      for i in List.range cx.returns do
        vals := vals ++ [← known cx st ⟨.ap, -((cx.returns : Int)) + i⟩]
      pure (leafOf st (.exit vals), [], budget)
    | .addAp (.imm k) =>
      -- `ap` never moves down: cells at and above `ap` stay unwritten (LIFT-1)
      if k < 0 then throw s!"ap += {k} at pc {st.pc}"
      explore cx fuel { st with pc := fall, ap := st.ap + k } budget
    | _ => throw s!"unsupported instruction at pc {st.pc}"

/-- The empty path state. -/
def St.init (pc : Nat) : St := { pc, ap := 0, mem := [], blocked := [], cs := [], evs := [], nev := 0, steps := 0 }

/-- What the lift of a loop function gives. -/
structure Lifted where
  /-- The model. -/
  prog : LoopProg
  /-- `[fp + c]`, `c ≥ 0`, as the entry segment left them. -/
  fpVals : List (Int × Poly)

/-- Lifts function `f` cut at `cut`. -/
def liftLoop (doc : Doc) (f : Fn) (cut : Nat) (window : Nat := 256) : Except String Lifted := do
  let (lo, hi) := doc.range f
  let base : Ctx := { doc, mode := .entry, params := f.params, returns := f.returns, lo, hi, cut,
                      fpVals := [], window }
  let (entry, mems, _) ← explore base 100000 (St.init f.entry) exploreBudget
  let fpVals ← match mems with
    | [m] => pure m
    | [] => throw s!"{f.name}: the entry never reaches the cut point {cut}"
    | _ => throw s!"{f.name}: {mems.length} entry paths reach the cut point"
  let (body, _, _) ← explore { base with mode := .loop, fpVals } 100000 (St.init cut) exploreBudget
  pure { prog := { entry, body }, fpVals }

/-- Lifts a tail-recursive function: each call is one iteration, from its entry to a tail call
to itself (`next`, the call's arguments as the new argument cells) or `ret`. The entry segment
only hands the arguments over. -/
def liftRec (doc : Doc) (f : Fn) : Except String LoopProg := do
  let (lo, hi) := doc.range f
  let cx : Ctx := { doc, mode := .frame, params := f.params, returns := f.returns, lo, hi,
                    cut := doc.size + 1, fpVals := [], window := 0, self := some f.entry }
  let (body, _, _) ← explore cx 100000 (St.init f.entry) exploreBudget
  let argCells := (List.range f.params).map fun (i : Nat) => (-(2 + (f.params : Int)) + i)
  pure { entry := .leaf [] [] (.next (argCells.map fun c => (c, Poly.atom (.arg c)))), body }

/-! ## Atoms of a tree (for the coverage checks) -/

/-- `var` offsets of a polynomial. -/
def polyVars (p : Poly) : List Int :=
  p.flatMap fun t => t.2.filterMap fun a => match a with
    | .var k => some k
    | _ => none

/-- `var` offsets a tree reads, counting a `next` leaf's cells only where `keep` lists them. -/
def treeVars (keep : List Int) : Tree → List Int
  | .leaf cs evs out =>
    cs.flatMap polyVars ++ evs.flatMap (fun e => e.2.flatMap polyVars) ++
      (match out with
       | .exit vals => vals.flatMap polyVars
       | .next cells => (cells.filter fun c => keep.contains c.1).flatMap fun c => polyVars c.2)
  | .branch c nz z => polyVars c ++ treeVars keep nz ++ treeVars keep z

/-- The least set of state cells containing `seed` and every cell the tree reads when its `next`
leaves keep that set. -/
def closeVars (t : Tree) (seed : List Int) : List Int := Id.run do
  let mut v := seed.eraseDups
  for _ in [0:64] do
    let v' := (v ++ treeVars v t).eraseDups
    if v'.length == v.length then break
    v := v'
  pure v

/-- Keeps only the listed cells of every `next` leaf. -/
def Tree.restrict (keep : List Int) : Tree → Tree
  | .leaf cs evs (.next cells) => .leaf cs evs (.next (cells.filter fun c => keep.contains c.1))
  | .leaf cs evs out => .leaf cs evs out
  | .branch c nz z => .branch c (Tree.restrict keep nz) (Tree.restrict keep z)

/-- Every `next` leaf lists every one of these cells. -/
def Tree.covers (need : List Int) : Tree → Bool
  | .leaf _ _ (.next cells) => need.all fun k => (cells.lookup k).isSome
  | .leaf _ _ _ => true
  | .branch _ nz z => Tree.covers need nz && Tree.covers need z

/-- The cells of every `next` leaf. -/
def Tree.nexts : Tree → List (List (Int × Poly))
  | .leaf _ _ (.next cells) => [cells]
  | .leaf _ _ _ => []
  | .branch _ nz z => Tree.nexts nz ++ Tree.nexts z

/-- Leaves of a tree. -/
def Tree.leaves : Tree → Nat
  | .leaf _ _ _ => 1
  | .branch _ nz z => Tree.leaves nz + Tree.leaves z

end HairyCairoChecker.Opt
