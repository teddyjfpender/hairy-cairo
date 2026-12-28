import HairyCairoChecker.Source.CompiledScalar

/-!
# Validating field preservation and integer constants

The checks for two source files. An open entry uses the symbolic run of `CompiledScalar`, and a closed entry is
evaluated and replayed. Every entry has a fixed signature, statement, program counter, set of inputs and number of
steps, and the number of steps does not depend on the input.
-/

namespace HairyCairoChecker.Source.ScalarPrograms

open HairyCairoSpec HairyCairoSpec.Source HairyCairoSpec.Refine HairyCairoChecker.V1
open CompiledScalar ProgramProof PlainField

private def fieldId (p : V1.Sierra) : Option Nat := do
  let n ← Automatic.uniqueType p "felt252" typeArg []
  guard (plainType p n "felt252" && p.declared.lookup n == some [true,true,true,false])
  return n

private theorem canonical (x : Felt) : Felt.ofNat' x.val = x :=
  Fin.ext ((Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt x.isLt))

private def scalar (x : Option Nat) : Option (List Sierra.Value) :=
  x.map fun v => [[Felt.ofNat' v]]

private def independent {I : Type} (text : ByteArray) (eval : I → Option (List Sierra.Value)) :
    Semantics ByteArray I (List Sierra.Value) where
  admissible bytes := bytes = text
  possible _ i vs := eval i = some vs
  honest _ i o := eval i = o
  honest_possible h := h

variable {v : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert}
  {md : Meta} {r : Report}

private def replay {I L : Type} (d : Policy I L) (l : L) (i : I)
    (accepted : Automatic.check p c t md = .ok r) :
    Except String (PLift (d.Ran p c t md r l i)) := do
  let ⟨unique⟩ ← verify (∀ pair ∈ p.funcs.zip t.entries,
    pair.1.entry = (d.function l i).entry → pair.2 = some (d.offset i)) "closed entry PC"
  d.replay l i accepted fun h => Option.some.inj (unique _ h rfl)

/-- The same dependent evidence for each verified source family. -/
structure Bound {I : Type} {L : Report → Type} (v : Upstream) (bytes : ByteArray)
    (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (d : (r : Report) → Policy I (L r)) where
  /-- Verified release of this particular program. -/
  profile : t.upstream = v ∧ Release v p c
  /-- Complete report for this program. -/
  report : Report
  /-- Semantic typing under the same costs. -/
  accepted : Automatic.check p c t md = .ok report
  /-- Exact entries of this program. -/
  layout : L report
  /-- Source definedness, ABI and execution for every input. -/
  evidence : Evidence (d report) bytes p c t md report layout

/-- Every legal target input comes from an invocation of the source.
The entry point matters even for a zero-argument function. -/
def Exhaustive {I L : Type} (d : Policy I L) (l : L) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) (r : Report) : Prop :=
  ∀ f ∈ p.funcs, ∀ xs, Automatic.Admissible p f xs →
    ∃ i, d.function l i = f ∧ d.args i = xs ∧ d.Ran p c t md r l i

private theorem closed {f : SFunc} {xs : List Sierra.Value}
    (domain : Automatic.inputDomains p f = some []) (ok : Automatic.Admissible p f xs) :
    [] = xs := by
  obtain ⟨_,h,valid⟩ := ok
  rw [domain] at h
  cases h
  cases valid
  rfl

private theorem fieldHead {ds : List TypedFlow.Ty} {xs : List Sierra.Value}
    (ok : TypedFlow.Typed (TypedFlow.scalar .field :: ds) xs) :
    ∃ x rest, [x] :: rest = xs ∧ TypedFlow.Typed ds rest := by
  cases ok with
  | cons a tail =>
    change TypedFlow.Good [.field] _ at a
    cases a with
    | cons _ empty =>
      cases empty
      exact ⟨_,_,rfl,tail⟩

namespace Keep

/-- The open entry ranges over the full field product. -/
inductive Input where
  /-- The two arguments retained across a revoke instruction. -/
  | pair (x y : Felt)
  /-- No inputs, one nested call. -/
  | main

/-- Exact release spelling. -/
def text (_ : Upstream) := preserveText

/-- One value group per source operand. -/
def args : Input → List Sierra.Value
  | .pair x y => [[x],[y]]
  | .main => []

/-- The mathematical computation, prior to seeing the target. -/
def meaning : Input → Option (List Sierra.Value)
  | .pair x y => scalar (preserve x.val y.val)
  | .main => scalar preserveMain

/-- The result expected on the machine stack. -/
def answer : Input → List Sierra.Value
  | .pair x y => [[retained x y]]
  | .main => [[retained 14 6]]

theorem meaning_eq (i : Input) : meaning i = some (answer i) := by
  cases i <;> simp only [meaning, scalar, preserve_eq, preserve_main, Option.map_some, canonical, answer]

/-- Exact independent source semantics. -/
def model (v : Upstream) := independent (text v) meaning

theorem possible_iff (i : Input) (vs : List Sierra.Value) :
    (model v).possible bytes i vs ↔ vs = answer i := by
  change meaning i = some vs ↔ _
  rw [meaning_eq, Option.some.injEq, eq_comm]

/-- Both entries use the same uniquely declared field type. -/
def abi (p : V1.Sierra) (f g : SFunc) : Bool := Id.run do
  let some ty := fieldId p | return false
  return f.params.map Prod.snd == [ty,ty] && g.params.isEmpty && f.rets == [ty] && g.rets == [ty]

/-- Both entries must refer to this precise code and its certified returns. -/
structure Layout (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (r : Report) where
  /-- Leaf with two field parameters. -/
  child : SFunc
  /-- Zero-argument caller. -/
  main : SFunc
  /-- The program declares exactly these two functions. -/
  funcs : p.funcs = [child,main]
  /-- Exact Sierra entry and code points. -/
  locations : child.entry = 0 ∧ main.entry = 7 ∧ p.stmts.size = 14 ∧
    t.entries = [some 0,some 3] ∧ (p.funcs.map SFunc.id).Nodup
  /-- Every bytecode word and hint. -/
  code : c.bytecode.toList = keep.words ∧ c.hints = []
  /-- Live PCs up to the final return of the open entry. -/
  ready : keep.ready (annotOf p c t md r.envs)
  /-- No hidden input restrictions. -/
  domains : Automatic.inputDomains p child = some [TypedFlow.scalar .field,TypedFlow.scalar .field] ∧
    Automatic.inputDomains p main = some []
  /-- Exactly one result cell. -/
  output : (Automatic.outputDomains p child).map (·.map (·.cells.length)) = some [1]

/-- Pair every original entry with its exact memory image and ABI. -/
def policy (v : Upstream) (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (r : Report) :
    Policy Input (Layout p c t md r) where
  source := model v
  args := args
  result := answer
  exactResult := possible_iff
  image _ i := keep.image (match i with
    | .pair x y => preserveStack x y
    | .main => [19,19,14,6,13,10,84,98])
  steps i := match i with | .pair .. => 2 | .main => 6
  offset i := match i with | .pair .. => 0 | .main => 3
  function l i := match i with | .pair .. => l.child | .main => l.main
  nominal l := abi p l.child l.main

private theorem run (ok : Automatic.check p c t md = .ok r) (l : Layout p c t md r) (x y : Felt) :
    (policy v p c t md r).Ran p c t md r l (.pair x y) := by
  have entry : (l.child,some keep.offset) ∈ p.funcs.zip t.entries := by
    rw [l.funcs,l.locations.2.2.2.1]
    exact .head _
  exact ⟨_, (preserve_trace x y).execution ok entry l.code.1 (by decide) l.ready
    ⟨_,l.domains.1,.cons (.cons trivial .nil) (.cons (.cons trivial .nil) .nil)⟩ l.output⟩

/-- Require both entries even when the caller has only a single input. -/
def validate (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) (release : Release v p c) :
    Except String (Bound v bytes p c t md (policy v p c t md)) := do
  let ⟨legal⟩ ← verify (bytes = text v) "source bytes"
  let ⟨pin⟩ ← verify (t.upstream = v) "certificate release"
  let ⟨r,ok⟩ ← Automatic.attach (Automatic.check p c t md)
  match eq : p.funcs with
  | [f,g] =>
    let ⟨nom⟩ ← verify (abi p f g) "preserve signature"
    let ⟨loc⟩ ← verify (f.entry = 0 ∧ g.entry = 7 ∧ p.stmts.size = 14 ∧
      t.entries = [some 0,some 3] ∧ (p.funcs.map SFunc.id).Nodup) "preserve entries"
    let ⟨code⟩ ← verify (c.bytecode.toList = keep.words ∧ c.hints = []) "preserve words or hints"
    let ⟨ready⟩ ← verify (keep.ready (annotOf p c t md r.envs)) "preserve return interval"
    let ⟨ins⟩ ← verify (Automatic.inputDomains p f = some [TypedFlow.scalar .field,TypedFlow.scalar .field] ∧
      Automatic.inputDomains p g = some []) "preserve domains"
    let ⟨out⟩ ← verify ((Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1]) "preserve output"
    let l : Layout p c t md r := ⟨f,g,eq,loc,code,ready,ins,out⟩
    let ⟨caller⟩ ← replay (policy v p c t md r) l .main ok
    return ⟨⟨pin,release⟩,r,ok,l,⟨⟨.main⟩,legal,fun i => ⟨_,meaning_eq i⟩,
      fun i h => Option.some_ne_none _ ((meaning_eq i).symm.trans h)⟩,nom,by
      intro i
      cases i with
      | pair x y => exact run ok l x y
      | main => exact caller⟩
  | _ => throw "preserve function count"


theorem all_inputs (b : Bound v bytes p c t md (policy v p c t md)) :
    Exhaustive (policy v p c t md b.report) b.layout p c t md b.report := by
  intro f hf xs legal
  rw [b.layout.funcs] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · obtain ⟨_,h,valid⟩ := legal
    rw [b.layout.domains.1] at h
    cases h
    obtain ⟨x,_,rfl,rest⟩ := fieldHead valid
    obtain ⟨y,_,rfl,tail⟩ := fieldHead rest
    cases tail
    exact ⟨.pair x y,rfl,rfl,b.evidence.execution _⟩
  · exact ⟨.main,rfl,closed b.layout.domains.2 legal,b.evidence.execution _⟩

end Keep

namespace Integers

/-- A zero-argument function is distinguished by its own entry point. -/
inductive Input where
  /-- Five nonnegative widths. -/
  | unsignedSum
  /-- Five signed widths. -/
  | signedSum
  /-- The whole field, including zero. -/
  | openValue (x : Felt)
  /-- A tuple of the three calls. -/
  | main

/-- Exact release spelling. -/
def text (_ : Upstream) := constantsText

/-- Only the field expression has an explicit operand. -/
def args : Input → List Sierra.Value
  | .openValue x => [[x]]
  | _ => []

/-- The closed result forms a single tuple group. -/
def meaning : Input → Option (List Sierra.Value)
  | .unsignedSum => scalar (total false unsigned)
  | .signedSum => scalar (total true signed)
  | .openValue x => scalar (withConstants x.val)
  | .main => constantsMain.map fun xs => [xs.map Felt.ofNat']

/-- Exact target components. -/
def answer : Input → List Sierra.Value
  | .unsignedSum => [[unsignedSum]]
  | .signedSum => [[signedSum]]
  | .openValue x => [[expression x]]
  | .main => [[unsignedSum,signedSum,expression 12345]]

theorem meaning_eq (i : Input) : meaning i = some (answer i) := by
  cases i <;> simp only [meaning, scalar, unsigned_eq, signed_eq, expression_eq, constants_main,
    Option.map_some, List.map_cons, List.map_nil, canonical, answer]

/-- Exact independent source semantics. -/
def model (v : Upstream) := independent (text v) meaning

theorem possible_iff (i : Input) (vs : List Sierra.Value) :
    (model v).possible bytes i vs ↔ vs = answer i := by
  change meaning i = some vs ↔ _
  rw [meaning_eq, Option.some.injEq, eq_comm]

/-- All field cells, including the tuple, use the same unique nominal type. -/
def abi (p : V1.Sierra) (u s f g : SFunc) : Bool := Id.run do
  let some ty := fieldId p | return false
  let [triple] := g.rets | return false
  return u.params.isEmpty && s.params.isEmpty && f.params.map Prod.snd == [ty] && g.params.isEmpty &&
    [u,s,f].all (fun h => h.rets == [ty]) && fields p triple "Struct" tupleId == some [ty,ty,ty] &&
    p.typeSize triple == some 3 && p.declared.lookup triple == some [true,true,true,false]

/-- Bind all four Sierra entries, including both no-argument sums. -/
structure Layout (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (r : Report) where
  /-- Unsigned sum. -/
  pos : SFunc
  /-- Signed sum. -/
  neg : SFunc
  /-- Open expression. -/
  child : SFunc
  /-- Caller with a single three-cell tuple. -/
  main : SFunc
  /-- Exact program. -/
  funcs : p.funcs = [pos,neg,child,main]
  /-- The scope and PC table has no other entries. -/
  locations : pos.entry = 0 ∧ neg.entry = 20 ∧ child.entry = 40 ∧ main.entry = 54 ∧
    p.stmts.size = 62 ∧ t.entries = [some 0,some 11,some 22,some 37] ∧ (p.funcs.map SFunc.id).Nodup
  /-- The exact bytecode and entire hint list. -/
  code : c.bytecode.toList = constants.words ∧ c.hints = []
  /-- Safe PC interval of the expression. -/
  ready : constants.ready (annotOf p c t md r.envs)
  /-- All field values and every closed input are permitted. -/
  domains : Automatic.inputDomains p child = some [TypedFlow.scalar .field] ∧
    Automatic.inputDomains p pos = some [] ∧ Automatic.inputDomains p neg = some [] ∧
    Automatic.inputDomains p main = some []
  /-- Exactly one expression result. -/
  output : (Automatic.outputDomains p child).map (·.map (·.cells.length)) = some [1]

/-- Stack contents include the caller links, nested returns and the tuple copy. -/
def stack : Input → List Felt
  | .unsignedSum => [57,57] ++ partials posWords
  | .signedSum => [57,57] ++ partials negWords
  | .openValue x => constStack x
  | .main =>
    [79,79,52,40] ++ partials posWords ++ [52,42] ++ partials negWords ++
    [12345,52,46] ++ values 12345 ++ [unsignedSum,signedSum,expression 12345]

/-- All four entries are declared separately, regardless of argument overlap. -/
def policy (v : Upstream) (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (r : Report) :
    Policy Input (Layout p c t md r) where
  source := model v
  args := args
  result := answer
  exactResult := possible_iff
  image _ i := constants.image (stack i)
  steps i := match i with | .unsignedSum | .signedSum => 5 | .openValue .. => 7 | .main => 27
  offset i := match i with | .unsignedSum => 0 | .signedSum => 11 | .openValue .. => 22 | .main => 37
  function l i := match i with
    | .unsignedSum => l.pos
    | .signedSum => l.neg
    | .openValue .. => l.child
    | .main => l.main
  nominal l := abi p l.pos l.neg l.child l.main

private theorem run (ok : Automatic.check p c t md = .ok r) (l : Layout p c t md r) (x : Felt) :
    (policy v p c t md r).Ran p c t md r l (.openValue x) := by
  have entry : (l.child,some constants.offset) ∈ p.funcs.zip t.entries := by
    rw [l.funcs,l.locations.2.2.2.2.2.1]
    exact .tail _ (.tail _ (.head _))
  exact ⟨_, (constants_trace x).execution ok entry l.code.1 (by decide) l.ready
    ⟨_,l.domains.1,.cons (.cons trivial .nil) .nil⟩ l.output⟩

/-- Even the three nullary invocations are recoverable given entry and argument cells. -/
theorem distinct (l : Layout p c t md r) (x y : Input)
    (entry : ((policy v p c t md r).function l x).entry = ((policy v p c t md r).function l y).entry)
    (eq : (args x).flatten = (args y).flatten) : x = y := by
  obtain ⟨u,s,f,g,_⟩ := l.locations
  cases x <;> cases y <;> simp [args,policy,u,s,f,g] at entry eq ⊢
  exact eq

/-- The two literal sums and the caller run on concrete complete images.
The remaining proof ranges over every field element. -/
def validate (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) (release : Release v p c) :
    Except String (Bound v bytes p c t md (policy v p c t md)) := do
  let ⟨legal⟩ ← verify (bytes = text v) "source bytes"
  let ⟨pin⟩ ← verify (t.upstream = v) "certificate release"
  let ⟨r,ok⟩ ← Automatic.attach (Automatic.check p c t md)
  match eq : p.funcs with
  | [u,s,f,g] =>
    let ⟨nom⟩ ← verify (abi p u s f g) "integer constants signature"
    let ⟨loc⟩ ← verify (u.entry = 0 ∧ s.entry = 20 ∧ f.entry = 40 ∧ g.entry = 54 ∧
      p.stmts.size = 62 ∧ t.entries = [some 0,some 11,some 22,some 37] ∧
      (p.funcs.map SFunc.id).Nodup) "integer constants entries"
    let ⟨code⟩ ← verify (c.bytecode.toList = constants.words ∧ c.hints = []) "integer constants words or hints"
    let ⟨ready⟩ ← verify (constants.ready (annotOf p c t md r.envs)) "integer constants return interval"
    let ⟨ins⟩ ← verify (Automatic.inputDomains p f = some [TypedFlow.scalar .field] ∧
      Automatic.inputDomains p u = some [] ∧ Automatic.inputDomains p s = some [] ∧
      Automatic.inputDomains p g = some []) "integer constants domains"
    let ⟨out⟩ ← verify ((Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1])
      "integer constants output"
    let l : Layout p c t md r := ⟨u,s,f,g,eq,loc,code,ready,ins,out⟩
    let ⟨pos⟩ ← replay (policy v p c t md r) l .unsignedSum ok
    let ⟨neg⟩ ← replay (policy v p c t md r) l .signedSum ok
    let ⟨caller⟩ ← replay (policy v p c t md r) l .main ok
    return ⟨⟨pin,release⟩,r,ok,l,⟨⟨.main⟩,legal,fun i => ⟨_,meaning_eq i⟩,
      fun i h => Option.some_ne_none _ ((meaning_eq i).symm.trans h)⟩,nom,by
      intro i
      cases i with
      | unsignedSum => exact pos
      | signedSum => exact neg
      | openValue x => exact run ok l x
      | main => exact caller⟩
  | _ => throw "integer constants function count"


theorem all_inputs (b : Bound v bytes p c t md (policy v p c t md)) :
    Exhaustive (policy v p c t md b.report) b.layout p c t md b.report := by
  intro f hf xs legal
  rw [b.layout.funcs] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨.unsignedSum,rfl,closed b.layout.domains.2.1 legal,b.evidence.execution _⟩
  · exact ⟨.signedSum,rfl,closed b.layout.domains.2.2.1 legal,b.evidence.execution _⟩
  · obtain ⟨_,h,valid⟩ := legal
    rw [b.layout.domains.1] at h
    cases h
    obtain ⟨x,_,rfl,tail⟩ := fieldHead valid
    cases tail
    exact ⟨.openValue x,rfl,rfl,b.evidence.execution _⟩
  · exact ⟨.main,rfl,closed b.layout.domains.2.2.2 legal,b.evidence.execution _⟩

end Integers

end HairyCairoChecker.Source.ScalarPrograms
