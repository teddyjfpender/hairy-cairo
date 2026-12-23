import HairyCairoChecker.Source.Derive
import HairyCairoChecker.Source.DirectCall
import HairyCairoSpec.Source.Core.Program

/-! # Generic metered proofs for derived source programs (`derived-core/v1`)

A derived program is any unit the field reader accepts, other than the closed
exact-source files. Every declaration is an entry. Declaration `j` is the
`j`-th Sierra function, so a reordered, inlined or missing function fails.

The policy rebuilds the machine image of every input from the deterministic
search (`Infer.propose`) and the leaf the input selects (`Cover.select`).
Acceptance replays the cover once per declaration (`Infer.checkExact`), which
proves that every input runs through the outer RET on exactly that image, with
the source result. The search itself carries no authority: a different cover
gives a different image, and the replay has to accept that one.

The call plan below is also untrusted search. `Invocations.verify` rechecks
each proposed site against the parent's real execution.
-/

namespace HairyCairoChecker.Source.Derived

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Source HairyCairoChecker.V1 ProgramProof
open HairyCairoChecker.Source.Infer (Cover inputs propose checkExact)
open SymbolicTrace (values Plan)

/-- Placeholder, never selected for a valid input of a checked program. -/
def missing : SFunc := ⟨0, 0, [], []⟩

/-- Declaration `j` is implemented by the `j`-th Sierra function. -/
def function (p : V1.Sierra) {src : ByteArray} (i : Core.Input src) : SFunc :=
  p.funcs.getD i.entry missing

/-- Certified offset of a function, or 0 when absent. -/
def offset (p : V1.Sierra) (cert : Cert) (f : SFunc) : Nat :=
  ((Automatic.entryOf p cert f).map (·.val)).getD 0

/-- One single-cell Sierra value per field argument. -/
def cells (xs : List Felt) : List Sierra.Value := xs.map fun x => [x]

/-- Symbolic arguments of a declaration of arity `n`. -/
def atoms (n : Nat) : List (List Term) := inputs 0 (List.replicate n 1)

/-- The deterministic cover of the code at an offset, for `n` field arguments. -/
def cover (c : V1.Casm) (o n : Nat) : Option Cover :=
  match propose c o (atoms n) with
  | .ok (t, _) => some t
  | .error _ => none

/-- The leaf shape an argument list selects in that cover. -/
def shape (c : V1.Casm) (o : Nat) (xs : List Felt) : Option Plan :=
  (cover c o xs.length).map fun t => t.select (atoms xs.length) [1] o (Core.env xs) []

/-- Verifier-owned ABI: every declaration takes and returns plain field cells. -/
def Nominal (p : V1.Sierra) (src : ByteArray) : Prop :=
  ∀ i : Core.Input src, Automatic.inputDomains p (function p i) =
      some (List.replicate i.args.length (scalar .field)) ∧
    Automatic.outputDomains p (function p i) = some [scalar .field]

/-- The policy depends on the source, the program, the code and the
certificate only. The image is recomputed from the same deterministic search. -/
def policy (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) :
    Policy (Core.Input src) Unit where
  source := Core.model src
  args i := cells i.args
  result := Core.result src
  exactResult _ _ := Iff.rfl
  image code i := match shape code (offset p cert (function p i)) i.args with
    | some q => (q.image code).render (Core.env i.args)
    | none => #[]
  steps i := match shape c (offset p cert (function p i)) i.args with
    | some q => q.steps
    | none => 0
  offset i := offset p cert (function p i)
  function _ i := function p i
  nominal _ := Nominal p src

theorem values_atoms (e : Valuation) : ∀ (n k : Nat),
    values e (inputs k (List.replicate n 1)) = (List.range' k n).map fun j => [e j]
  | 0, _ => rfl
  | n+1, k => by
    rw [List.replicate_succ, Infer.inputs, values, List.map_cons, List.range'_succ, List.map_cons]
    congr 1
    all_goals first | rfl | exact values_atoms e n (k+1) | simp [Term.eval]

/-- The symbolic arguments evaluate to exactly the argument cells. -/
theorem values_cells (xs : List Felt) : values (Core.env xs) (atoms xs.length) = cells xs := by
  rw [atoms, values_atoms]
  apply List.ext_getElem
  · simp [cells]
  · intro j _ h
    have hj : j < xs.length := by simpa [cells] using h
    simp [cells, Core.env, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Exact evidence for one artifact, checked once per declaration. -/
structure Bound (version : Upstream) (src : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (cert : Cert) (md : Meta) where
  /-- The certificate and independent release evidence agree. -/
  profile : cert.upstream = version ∧ Release version p c
  /-- Report of the complete backend check. -/
  r : Report
  /-- The backend accepted this exact artifact. -/
  accepted : Automatic.check p c cert md = .ok r
  /-- All declarations of the unit. -/
  decls : Core.Program
  /-- The reader produced them from these bytes. -/
  parsed : Core.read src = .ok decls
  /-- There is at least one entry. -/
  nonempty : decls ≠ []
  /-- One Sierra function per declaration. -/
  count : p.funcs.length = decls.length
  /-- Distinct functions have distinct entry statements. -/
  entries : (p.funcs.map SFunc.entry).Nodup
  /-- Every declaration has the field ABI. -/
  nominal : Nominal p src
  /-- Every input runs through RET on the policy image with the source result. -/
  execution : ∀ i, (policy src p c cert).Ran p c cert md r () i

variable {version : Upstream} {src raw : ByteArray} {p : V1.Sierra} {c : V1.Casm}
  {cert : Cert} {md : Meta}

/-- The reader admits the unit. -/
theorem Bound.admitted (b : Bound version src p c cert md) : Core.Admitted src := by
  obtain ⟨parsed, nonempty⟩ := (⟨b.parsed, b.nonempty⟩ : _ ∧ _)
  match h : b.decls, parsed, nonempty with
  | f :: fs, parsed, _ => exact ⟨f, fs, h ▸ parsed⟩

/-- Obligations shared with every metered source policy. -/
theorem Bound.evidence (b : Bound version src p c cert md) (legal : raw = src) :
    Evidence (policy src p c cert) raw p c cert md b.r () :=
  ⟨by rw [legal]; exact Core.defined b.admitted, b.nominal, b.execution⟩

/-- Both inputs of an equal entry and equal argument cells are the same input. -/
theorem Bound.distinct (b : Bound version src p c cert md) (x y : Core.Input src)
    (entry : (function p x).entry = (function p y).entry)
    (eq : (cells x.args).flatten = (cells y.args).flatten) : x = y := by
  have range (i : Core.Input src) : i.entry < p.funcs.length := by
    obtain ⟨g, hg, _, _⟩ := Core.Input.lookup b.parsed i b.nonempty
    rw [b.count]
    exact (List.getElem?_eq_some_iff.mp hg).1
  have flat (xs : List Felt) : (cells xs).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [cells] at ih ⊢; exact ih
  rw [flat, flat] at eq
  have hx := range x
  have hy := range y
  simp only [function, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy, Option.getD_some] at entry
  have same : x.entry = y.entry := by
    exact b.entries.eq_of_getElem_eq (by simpa using hx) (by simpa using hy) (by simpa using entry)
  cases x
  cases y
  simp only at same eq
  subst same eq
  rfl

/-- Prove one declaration for every argument list, from one replayed cover. -/
def prove (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) {r : Report}
    (accepted : Automatic.check p c cert md = .ok r) {decls : Core.Program}
    (parsed : Core.read src = .ok decls) (nonempty : decls ≠ []) (j : Nat) :
    Except String (PLift (∀ i : Core.Input src, i.entry = j →
      (policy src p c cert).Ran p c cert md r () i)) := do
  match hg : decls[j]? with
  | none => throw s!"declaration {j}"
  | some g =>
  match hf : p.funcs[j]? with
  | none => throw s!"declaration {j} has no Sierra function"
  | some f =>
  match he : Automatic.entryOf p cert f with
  | none => throw s!"uncertified entry {j}"
  | some ⟨o, _⟩ =>
  match hc : propose c o (atoms g.2.arity) with
  | .error e => throw s!"declaration {j}: {e}"
  | .ok (tree, _) =>
  let ⟨run⟩ ← checkExact accepted f g.2 o tree
  return ⟨by
    intro i hi
    subst hi
    obtain ⟨g', hg', len, val⟩ := Core.Input.lookup parsed i nonempty
    rw [hg] at hg'
    cases hg'
    have hfun : function p i = f := by simp [function, List.getD_eq_getElem?_getD, hf]
    have hoff : offset p cert f = o := by simp [offset, he]
    have hshape : shape c o i.args =
        some (tree.select (atoms i.args.length) [1] o (Core.env i.args) []) := by
      simp [shape, cover, len, hc]
    obtain ⟨t, exec⟩ := run (Core.env i.args)
    refine ⟨t, ?_⟩
    simp only [policy, hfun, hoff, hshape, Core.result, val]
    rw [← values_cells, len]
    exact exec⟩

/-- Check the release, the backend, the reader and every declaration. -/
def validate (version : Upstream) (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (md : Meta) (release : Release version p c) : Except String (Bound version src p c cert md) := do
  if pin : cert.upstream = version then
    let ⟨r, accepted⟩ ← Automatic.attach (Automatic.check p c cert md)
    let ⟨decls, parsed⟩ ← Automatic.attach (Core.read src)
    if nonempty : decls = [] then throw "no declarations"
    else
    let ⟨count⟩ ← verify (p.funcs.length = decls.length) "one Sierra function per declaration"
    let ⟨entries⟩ ← verify (p.funcs.map SFunc.entry).Nodup "distinct function entries"
    let ⟨each⟩ ← ProgramProof.each (fun j => ∀ i : Core.Input src, i.entry = j →
        (policy src p c cert).Ran p c cert md r () i)
      (prove src p c cert md accepted parsed nonempty) (List.range decls.length)
    let ⟨shapes⟩ ← ProgramProof.each (fun j => ∀ g, decls[j]? = some g →
        Automatic.inputDomains p (p.funcs.getD j missing) =
          some (List.replicate g.2.arity (scalar .field)) ∧
        Automatic.outputDomains p (p.funcs.getD j missing) = some [scalar .field])
      (fun j => if h : ∀ g, decls[j]? = some g →
          Automatic.inputDomains p (p.funcs.getD j missing) =
            some (List.replicate g.2.arity (scalar .field)) ∧
          Automatic.outputDomains p (p.funcs.getD j missing) = some [scalar .field]
        then .ok ⟨h⟩ else .error s!"declaration {j}: field ABI") (List.range decls.length)
    have range (i : Core.Input src) : ∃ g, decls[i.entry]? = some g ∧ i.args.length = g.2.arity ∧
        i.entry < decls.length := by
      obtain ⟨g, hg, len, _⟩ := Core.Input.lookup parsed i nonempty
      exact ⟨g, hg, len, (List.getElem?_eq_some_iff.mp hg).1⟩
    return ⟨⟨pin, release⟩, r, accepted, decls, parsed, nonempty, count, entries, by
      intro i
      obtain ⟨g, hg, len, lt⟩ := range i
      rw [len]
      exact shapes i.entry (List.mem_range.mpr lt) g hg, by
      intro i
      obtain ⟨_, _, _, lt⟩ := range i
      exact each i.entry (List.mem_range.mpr lt) i rfl⟩
  else throw "artifact profile"

/-- Build an input from a declaration position and argument list, if valid. -/
def input? {decls : Core.Program} (parsed : Core.read src = .ok decls) (j : Nat) (xs : List Felt) :
    Option (Core.Input src) :=
  match decls, parsed with
  | [], _ => none
  | f :: fs, h =>
    match g : (f :: fs)[j]? with
    | none => none
    | some d =>
      if a : xs.length = d.2.arity then
        some ⟨j, xs, by unfold Core.Valid; rw [h]; exact ⟨d, g, a⟩⟩
      else none

/-- Small argument lists tried, in order, when searching for a reaching caller. -/
def candidates (n : Nat) : List (List Felt) :=
  if n ≤ 3 then
    (List.range n).foldr (fun _ acc => [0,1,2,3].flatMap fun x => acc.map (x :: ·)) [[]]
  else [List.replicate n 0, List.replicate n 1, (List.range n).map fun k => Felt.ofNat' (k+1)]

/-- Owning function of a statement: the last entry at or before it. -/
def owner (p : V1.Sierra) (i : Nat) : Option Nat :=
  ((List.range p.funcs.length).filter fun j => (p.funcs.getD j missing).entry ≤ i).getLast?

/-- Untrusted call plan: for each direct call, a caller input whose run reaches
it and the child input read at that call. -/
def calls (b : Bound version src p c cert md) : List (Nat × Core.Input src × Core.Input src) :=
  (List.range p.stmts.size).filterMap fun i => do
    let (child, _, _) ← directCallAt p md i
    let j := p.funcs.findIdx (·.id == child.id)
    let g ← owner p i
    let caller ← b.decls[g]?
    let callee ← b.decls[j]?
    let d := policy src p c cert
    (candidates caller.2.arity).findSome? fun xs => do
      let parent ← input? b.parsed g xs
      let s := Automatic.start c (d.offset parent) (d.args parent)
      let ys ← DirectCall.observe cert (d.image c parent) s (d.steps parent) i callee.2.arity
      let x ← input? b.parsed j ys
      return (i, parent, x)

/-- One zero-argument input per declaration, exercising every function. -/
def samples (b : Bound version src p c cert md) : List (Core.Input src) :=
  (List.range b.decls.length).filterMap fun j => do
    let d ← b.decls[j]?
    input? b.parsed j (List.replicate d.2.arity 0)

end HairyCairoChecker.Source.Derived
