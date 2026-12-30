import HairyCairoChecker.Starknet.Sound
import HairyCairoChecker.Starknet.Typing

/-! # The check of one contract class

`certify` takes a Sierra program, its CASM, a certificate, a cost table and the entry points of both
classes. It accepts or gives the first reason against the class, and acceptance carries the proof
that `Certified.sound` needs. Nobody has to write a proof for a contract.

`follow` guesses where the System pointer and the builtin pointers are. Like the certificate and the
type table the guess is not trusted: `threadOk` checks it. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker.V1.Target (Artifact gasOf widths tableOf growthOk insideOk Priced)
open HairyCairoChecker.V1.Flow
open HairyCairoSpec.Target (maxGrowth)

/-! ## Where a pointer is -/

/-- The place of the pointer with this type at the entry of a function. -/
private def enters (p : Sierra) (type : String) (f : SFunc) : Place :=
  match f.params.find? fun x => plainType p x.2 type with
  | some (x, _) => ⟨some x, (f.rets.findIdx? fun t => plainType p t type).getD 0⟩
  | none => ⟨none, 0⟩

private def nexts (p : Sierra) (md : Meta) (type : String) (port : Port) (i : Nat) (here : Place) : List (Nat × Place) :=
  match p.stmts[i]? with
  | some (.invoke _ args brs) =>
    match directCallAt p md i with
    | some (g, _, xs) =>
      let inner := enters p type g
      let after := if here.var.any args.contains then xs[inner.out]? else here.var
      [(g.entry, inner), (i + 1, { here with var := after })]
    | none =>
      let moved := here.var.bind fun x =>
        if args.contains x then (port i).or (keep p md i (args.idxOf x)) else none
      (branchTargets i brs).map fun (t, xs) =>
        (t, { here with var := match moved with | some k => xs[k]? | none => here.var })
  | _ => []

private def walk (p : Sierra) (md : Meta) (type : String) (port : Port) :
    Nat → List (Nat × Place) → Array (Option Place) → Array (Option Place)
  | 0, _, rows | _, [], rows => rows
  | fuel + 1, (i, here) :: todo, rows =>
    if ((rows[i]?).join).isSome then walk p md type port fuel todo rows
    else walk p md type port fuel (nexts p md type port i here ++ todo) (rows.setIfInBounds i (some here))

/-- A guess for the place of the pointer with this type at every reachable statement. -/
def follow (p : Sierra) (md : Meta) (type : String) (port : Port) (doors : List SFunc) : Array (Option Place) :=
  let edges := p.stmts.foldl (init := 0) fun n s =>
    n + match s with | .invoke _ _ brs => brs.length + 2 | _ => 1
  walk p md type port (edges + doors.length) (doors.map fun f => (f.entry, enters p type f))
    (Array.replicate p.stmts.size none)

/-- The first statement that breaks a plan, for the report. -/
private def broken (p : Sierra) (md : Meta) (port : Port) (plan : Array (Option Place)) : Option Nat :=
  (List.range plan.size).find? fun i =>
    match (plan[i]?).join, recordedStrict p md i with
    | some here, some st => !stmtOk (fun i => (plan[i]?).join) port (keep p md) i here st
    | _, _ => false

/-! ## The decision -/

/-- An entry point of both classes: selector, index of the Sierra function, offset in the code. -/
abbrev Point := Felt × Nat × Nat

/-- The rows of the Sierra class. -/
def inSierra (ps : List Point) : List (Felt × Nat) := ps.map fun x => (x.1, x.2.1)

/-- The rows of the compiled class. -/
def inCasm (ps : List Point) : List (Felt × Nat) := ps.map fun x => (x.1, x.2.2)

private def refuse {α : Type} (why : String) : Except String α := .error s!"HOST-CLASS: {why}"

/-- A property of every kind of segment, or the first kind without it. -/
private def everyKind {P : Trust.Kind → Prop} (one : ∀ K, Except String (PLift (P K))) :
    Except String (PLift (∀ K, P K)) := do
  let ⟨a⟩ ← one .pedersen
  let ⟨b⟩ ← one .poseidon
  let ⟨c⟩ ← one .bitwise
  let ⟨d⟩ ← one .ecOp
  let ⟨e⟩ ← one .rc96
  let ⟨f⟩ ← one .addMod
  let ⟨g⟩ ← one .mulMod
  return ⟨fun | .pedersen => a | .poseidon => b | .bitwise => c | .ecOp => d | .rc96 => e | .addMod => f | .mulMod => g⟩

/-- An entry point that takes the pointer and returns it, or has none. -/
private def carriedAt (p : Sierra) (plan : Array (Option Place)) (K : Trust.Kind) (f : SFunc) (n : Nat) :
    Except String (PLift (Carried p plan K f n)) :=
  match at_ : (plan[f.entry]?).join with
  | some ⟨none, out⟩ => .ok ⟨⟨out, .inl at_⟩⟩
  | some ⟨some y, out⟩ =>
    match inn : slot p K (f.params.map Prod.snd) with
    | none => refuse s!"no {K.typeName} parameter"
    | some j =>
      if h : j < n ∧ out < n ∧ bound (f.params.map Prod.fst) j = some y ∧ slot p K f.rets = some out then
        .ok ⟨⟨out, .inr ⟨y, j, at_, h.1, h.2.1, h.2.2.1, inn, h.2.2.2⟩⟩⟩
      else refuse s!"the {K.typeName} pointer is not among the builtins of an entry point"
  | none => refuse s!"no place for {K.typeName}"

private def threaded (p : Sierra) (md : Meta) (type : String) (port : Port) (plan : Array (Option Place)) :
    Except String (PLift (threadOk p md port plan = true)) :=
  if h : threadOk p md port plan = true then .ok ⟨h⟩
  else refuse s!"the {type} pointer is lost at statement {(broken p md port plan).getD 0}"

/-- The segments that a program uses. -/
abbrev Used (p : Sierra) (md : Meta) := {u : List Trust.Kind // ∀ K, employs p md K = true → K ∈ u}

/-- Look through the program once. -/
def used (p : Sierra) (md : Meta) : Used p md :=
  ⟨Trust.Kind.all.filter (employs p md), fun K h => List.mem_filter.mpr ⟨K.mem_all, h⟩⟩

/-- Pointer plans checked for System and every builtin segment the program employs. -/
structure PointerChecks (p : Sierra) (md : Meta) where
  /-- System placement at reachable statements. -/
  plan : Array (Option Place)
  /-- Placement of each builtin pointer. -/
  plans : Plans
  /-- System moves only as the plan states. -/
  thread : threadOk p md (port p md) plan = true
  /-- The same holds for each employed builtin. -/
  segments : ∀ K, employs p md K = true → threadOk p md (portOf p md K) (plans K) = true

/-- Construct and validate the plans once per group of entry points. -/
def pointerChecks (p : Sierra) (md : Meta) (kinds : Used p md) (funs : List SFunc) :
    Except String (PointerChecks p md) := do
  let plan := follow p md "System" (port p md) funs
  let ⟨thread⟩ ← threaded p md "System" (port p md) plan
  -- One array for each kind, so that no plan is computed twice.
  let guesses := Trust.Kind.all.map fun K =>
    (K, if K ∈ kinds.val then follow p md K.typeName (portOf p md K) funs else #[])
  let plans : Plans := fun K => (guesses.lookup K).getD #[]
  let ⟨segments⟩ ← everyKind (P := fun K => K ∈ kinds.val → threadOk p md (portOf p md K) (plans K) = true)
    fun K => if there : K ∈ kinds.val then
      (threaded p md K.typeName (portOf p md K) (plans K)).map fun ⟨h⟩ => ⟨fun _ => h⟩
      else .ok ⟨fun h => absurd h there⟩
  return ⟨plan, plans, thread, fun K h => segments K (kinds.property K h)⟩

/-- Verify that every employed builtin pointer enters and leaves this entry in its declared slot. -/
def allCarried (p : Sierra) (md : Meta) (kinds : Used p md) (plans : Plans) (f : SFunc) (n : Nat) :
    Except String (PLift (∀ K, employs p md K = true → Carried p (plans K) K f n)) := do
  let ⟨carried⟩ ← everyKind (P := fun K => K ∈ kinds.val → Carried p (plans K) K f n) fun K =>
    if there : K ∈ kinds.val then (carriedAt p (plans K) K f n).map fun ⟨h⟩ => ⟨fun _ => h⟩
    else .ok ⟨fun h => absurd h there⟩
  return ⟨fun K h => carried K (kinds.property K h)⟩

private def doorAt (p : Sierra) (A : Artifact) (kinds : Used p A.md) (plan : Array (Option Place)) (plans : Plans)
    (tab : Safe.Table) (ok : Safe.Consistent (given (Tabled p A.md) (strictMeaning p A.md)) tab) (k e : Nat) :
    Except String (PLift (Door p A.md A plan plans k e)) :=
  match hk : p.funcs[k]? with
  | none => refuse s!"function {k} does not exist"
  | some f =>
    let n := f.params.length - 3
    if types : signed p f = false then refuse s!"entry point {k} does not have the signature of an entry point"
    else if there : home p A e = some f then
      match hs : p.sizesOf (f.params.map Prod.snd), hb : bound (f.params.map Prod.fst) (n + 1) with
      | .ok sizes, some x =>
        if shape : sizes = List.replicate n 1 ++ [1, 1, 2] ∧ widths p f = List.replicate n 1 ++ [1, 1, 3] then
          if place : (plan[f.entry]?).join = some ⟨some x, n + 1⟩ then
            if typed : doorTyped tab f n = true then do
              let ⟨carried⟩ ← allCarried p A.md kinds plans f n
              .ok ⟨⟨f, hk, by simpa using types⟩, ⟨f, n, x, hk, there, by rw [hs, shape.1], shape.2, hb, place, typed_door ok typed,
                carried⟩⟩
            else refuse s!"entry point {k} is not typed for every input"
          else refuse s!"entry point {k} does not take System after the gas counter"
        else refuse s!"entry point {k} has parameters or results of other sizes"
      | _, _ => refuse s!"entry point {k} has parameters of unknown size"
    else refuse s!"offset {e} is not the start of function {k}"

private def doors (p : Sierra) (A : Artifact) (kinds : Used p A.md) (plan : Array (Option Place)) (plans : Plans)
    (tab : Safe.Table) (ok : Safe.Consistent (given (Tabled p A.md) (strictMeaning p A.md)) tab) : (ps : List Point) →
    Except String (PLift (Rows (Door p A.md A plan plans) (inSierra ps) (inCasm ps)))
  | [] => .ok ⟨.nil⟩
  | (_, k, e) :: ps => do
    let ⟨one⟩ ← doorAt p A kinds plan plans tab ok k e
    let ⟨rest⟩ ← doors p A kinds plan plans tab ok ps
    return ⟨.cons one rest⟩

/-- The first part of the control-flow class that fails, for the report. -/
private def outside (p : Sierra) (A : Artifact) : String :=
  let t := tableOf p A
  let ws := A.casm.bytecode.toList
  if !flowOk ws t (retAt p A.cert) (entriesOf A.cert) then "control flow"
  else if !growthOk t maxGrowth then "dynamic ap"
  else if !nearTail ws t then "a call beyond the word after the code"
  else if !insideOk t (pcOfCert A.cert p.stmts.size) then "a constant segment"
  else "the range-check pointer"

/-- The first statement that is not `definite`, for the report. -/
private def vague (p : Sierra) (md : Meta) : Option Nat := (List.range p.stmts.size).find? fun i =>
  match sourceAt p md i with
  | some (op, _, _) => !(((Provenance.needs op).isEmpty || (segmentAt p md i).isSome) && !loose op && !exportsAt p md i)
  | none => false

/-- The two classes that a check is about. -/
structure Pair where
  /-- The Sierra class. -/
  source : Class Gas.Costs
  /-- The compiled class. -/
  target : Class Artifact

/-- **What holds for compiled code whatever its entry points are.** -/
structure Whole (p : Sierra) (table : Gas.Costs) (A : Artifact) : Prop where
  /-- The kernel accepted, and accepted runs stay in the code. -/
  enclosed : Enclosed p A
  /-- The gas amounts come from the solver. -/
  priced : Priced p table A
  /-- All system calls are in the reader. -/
  modelled : modelled p A.md = true
  /-- The Sierra program fixes its results. -/
  definite : definite p A.md = true
  /-- The program is not absurdly large. -/
  small : p.stmts.size < 2 ^ 64

/-- Check the code of a class. The gas amounts are computed here from the cost table, so nobody can
propose them. -/
def certifyCode (p : Sierra) (c : Casm) (cert : Cert) (table : Gas.Costs) :
    Except String {A : Artifact // Whole p table A ∧ A.casm = c} := do
  let ⟨md, priced⟩ ← Automatic.attach (gasOf p table)
  let ⟨r, complete⟩ ← Automatic.attach (checkComplete p c cert md)
  let A : Artifact := ⟨c, cert, md, r⟩
  if inside : enclosed p A = true then
    if known : modelled p md = true then
      if fixed : definite p md = true then
        if small : p.stmts.size < 2 ^ 64 then
          have whole := checkComplete_ok complete
          return ⟨A, ⟨⟨whole.1, whole.2, inside⟩, priced, known, fixed, small⟩, rfl⟩
        else refuse "too many statements"
      else refuse s!"the Sierra program leaves results open at statement {(vague p md).getD 0}"
    else refuse "a system call that the host model does not have"
  else refuse (outside p A)

/-- Check entry points of checked code. A caller with many questions can compute `kinds` once. -/
def certifyEntries {p : Sierra} {table : Gas.Costs} {A : Artifact} (whole : Whole p table A)
    (external constructor : List Point) (kinds : Used p A.md := used p A.md) : Except String (PLift (Certified p
      ⟨table, inSierra external, inSierra constructor⟩ ⟨A, inCasm external, inCasm constructor⟩)) := do
  let md := A.md
  -- A second row of a selector would never be used, so no claim should count it.
  for rows in [external, constructor] do
    unless (rows.map (·.1)).Nodup do refuse "two entry points with one selector"
  let funs := (external ++ constructor).filterMap fun x => p.funcs[x.2.1]?
  let ⟨tab, ok⟩ ← typeProgram p md funs
  let ⟨plan, plans, thread, segments⟩ ← pointerChecks p md kinds funs
  let ⟨calls⟩ ← doors p A kinds plan plans tab ok external
  let ⟨make⟩ ← doors p A kinds plan plans tab ok constructor
  return ⟨⟨whole.enclosed, whole.priced, whole.modelled, whole.definite, whole.small, plan, plans, thread,
    segments, calls, make⟩⟩

/-- **Check one contract class.** -/
def certify (p : Sierra) (c : Casm) (cert : Cert) (table : Gas.Costs) (external constructor : List Point) :
    Except String {x : Pair // Certified p x.source x.target ∧ x.target.code.casm = c ∧
      x.source = ⟨table, inSierra external, inSierra constructor⟩ ∧
      x.target = ⟨x.target.code, inCasm external, inCasm constructor⟩} := do
  let ⟨A, whole, same⟩ ← certifyCode p c cert table
  let ⟨h⟩ ← certifyEntries whole external constructor
  return ⟨⟨⟨table, _, _⟩, ⟨A, _, _⟩⟩, h, same, rfl, rfl⟩

end HairyCairoChecker.V1.Starknet
