import FiniteSource
import ProgramProof

/-! # Turn complete finite replay into a proof for every source input

The artifact cannot supply the domain, its enumeration, the ABI, the entry
map or the source meaning. The memory witness can be untrusted. It must
actually execute the checked program and restore the sentinel pointers.
-/

namespace FiniteTranslation

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Source HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1 ProgramProof

/-- The verifier's expectation for the open function and its caller. -/
structure Template (I : Type) where
  /-- Independent specification, including exact release-specific bytes. -/
  source : Upstream → FiniteSource.Spec I
  /-- Nominal signatures of the two entries. -/
  abi : V1.Sierra → SFunc → SFunc → Bool
  /-- The first entry starts at Sierra statement zero. This is the second entry. -/
  callerStatement : Nat
  /-- The caller's offset in the original signed bytecode. -/
  callerPc : Nat
  /-- Instructions of the accepted layout. -/
  code : List Instr
  /-- Exact count before the top-level RET. -/
  steps : Option I → Nat
  /-- Cells after the program, including arguments, pointers and temporaries. -/
  frame : Option I → List Felt

variable {I : Type} {d : Template I} {version : Upstream} {bytes : ByteArray}
  {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

/-- Typed argument groups and the single complete return group. -/
def args (s : FiniteSource.Spec I) (i : Option I) : List Sierra.Value :=
  ((i.map s.encode).getD []).map fun x => [Felt.ofNat' x]

/-- Nested tuples occupy a single Sierra value, in source order. -/
def result (s : FiniteSource.Spec I) (i : Option I) : List Sierra.Value :=
  [(s.result i).map Felt.ofNat']

/-- Refuse a wraparound that could identify distinct source inputs or outputs. -/
def canonical (s : FiniteSource.Spec I) (i : Option I) : Prop :=
  (args s i).flatten.map Fin.val = (i.map s.encode).getD [] ∧
    (result s i).flatten.map Fin.val = s.result i

private instance (s : FiniteSource.Spec I) (i : Option I) : Decidable (canonical s i) := by
  unfold canonical
  infer_instance

/-- Exact source meaning, with no partial or stuck input. -/
def model (s : FiniteSource.Spec I) : Semantics ByteArray (Option I) (List Sierra.Value) where
  admissible raw := raw = s.text
  possible _ i vs := vs = result s i
  honest _ i o := o = some (result s i)
  honest_possible h := Option.some.inj h

/-- Bind the two actual functions to the selected entry offsets and machine layout. -/
structure Layout (t : Template I) (program : V1.Sierra) (code : V1.Casm) (receipt : Cert) where
  /-- The open function. -/
  callee : SFunc
  /-- The closed entry. -/
  caller : SFunc
  /-- Each function of the actual artifact is included. -/
  funcs : program.funcs = [callee, caller]
  /-- No alias between entries, even if their returns coincide. -/
  distinct : callee.id ≠ caller.id
  /-- Original Sierra statement locations. -/
  locations : callee.entry = 0 ∧ caller.entry = t.callerStatement
  /-- Original machine entry offsets. -/
  offsets : receipt.entries = [some 0, some t.callerPc]
  /-- Exact signed word sequence and no hints. -/
  words : code.bytecode.toList = wordsOf t.code ∧ code.hints = []

/-- Select the closed entry only for the dedicated caller invocation. -/
def Layout.function (l : Layout d p c cert) (i : Option I) :=
  if i.isSome then l.callee else l.caller

/-- An execution matched by function identity has a unique certified starting PC. -/
theorem Layout.entry (l : Layout d p c cert) (i : Option I) {e : Nat}
    (h : (l.function i, some e) ∈ p.funcs.zip cert.entries) :
    e = if i.isSome then 0 else d.callerPc := by
  have ne : l.callee ≠ l.caller := fun eq => l.distinct (congrArg SFunc.id eq)
  rw [l.funcs, l.offsets] at h
  cases i <;> simp [Layout.function, ne, Ne.symm ne] at h ⊢ <;> exact h

/-- The selector, source and designated execution images used in the common theorem. -/
def policy (t : Template I) (v : Upstream) (program : V1.Sierra) (code : V1.Casm) (receipt : Cert) :
    Policy (Option I) (Layout t program code receipt) where
  source := model (t.source v)
  args := args (t.source v)
  result := result (t.source v)
  exactResult _ _ := Iff.rfl
  image c i := #[0] ++ c.bytecode.map Felt.ofInt ++ (t.frame i).toArray
  steps := t.steps
  offset i := if i.isSome then 0 else t.callerPc
  function := Layout.function
  nominal l := t.abi program l.callee l.caller

/-- This recursion returns evidence for all members of the original list.
An empty success can only establish the empty-list proposition. -/
private def each {α : Type} (P : α → Prop) (test : (i : α) → Except String (PLift (P i))) :
    (xs : List α) → Except String (PLift (∀ i ∈ xs, P i))
  | [] => .ok ⟨by simp⟩
  | x :: xs => do
    let h ← test x
    let tail ← each P test xs
    return ⟨by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | rest
      · exact h.down
      · exact tail.down i rest⟩

/-- Bind the replay of one invocation to the same report and the unique entry PC. -/
private def test (v : Upstream) (l : Layout d p c cert) (accepted : Automatic.check p c cert md = .ok r)
    (i : Option I) :
    let a := policy d v p c cert
    Except String (PLift (canonical (d.source v) i ∧ ∃ t, Automatic.Execution p c cert md
      (l.function i) (a.args i) (a.image c i) (d.steps i) (a.result i) r (a.offset i) t)) := do
  let a := policy d v p c cert
  let s := d.source v
  let ⟨vs, run⟩ ← Automatic.attach
    (Automatic.checkRun p c cert md (l.function i) (a.image c i) (d.steps i) (a.args i))
  if ok : canonical s i then
    if eq : vs = a.result i then
      return ⟨ok, by
        obtain ⟨q, e, t, exec⟩ := Automatic.checkRun_sound run
        have same := Except.ok.inj (exec.accepted.symm.trans accepted)
        have entry : e = a.offset i := l.entry i exec.entry
        rw [eq, same, entry] at exec
        exact ⟨t, exec⟩⟩
    else throw "source value"
  else throw "noncanonical source cell"

/-- The result includes the selected profile, the full input domain, and proof of all executions. -/
structure Bound (t : Template I) (v : Upstream) (raw : ByteArray) (program : V1.Sierra)
    (code : V1.Casm) (receipt : Cert) (metadata : Meta) where
  /-- Profile of the actual CASM or the verified native LIR. -/
  profile : receipt.upstream = v ∧ Release v program code
  /-- Selected entries of the actual artifact. -/
  layout : Layout t program code receipt
  /-- Report for the entire typed program. -/
  report : Report
  /-- The raw natural numbers are represented exactly in the field. -/
  exactCells : ∀ i, canonical (t.source v) i
  /-- Honest execution and agreement with the independent source meaning. -/
  evidence : Evidence (policy t v program code receipt) raw program code receipt metadata report layout

/-- No two legal open invocations can alias at the machine input boundary. -/
theorem Bound.distinct (b : Bound d version bytes p c cert md) (x y : I)
    (eq : (args (d.source version) (some x)).flatten = (args (d.source version) (some y)).flatten) :
    x = y := by
  apply (d.source version).distinct
  exact (b.exactCells (some x)).1.symm.trans
    ((congrArg (List.map Fin.val) eq).trans (b.exactCells (some y)).1)

private def verify (P : Prop) [Decidable P] (msg : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error msg

private def validate (t : Template I) (v : Upstream) (raw : ByteArray) (program : V1.Sierra)
    (code : V1.Casm) (receipt : Cert) (metadata : Meta) (release : Release v program code) :
    Except String (Bound t v raw program code receipt metadata) := do
  let s := t.source v
  let ⟨legal⟩ ← verify (raw = s.text) "source bytes"
  let ⟨pin⟩ ← verify (receipt.upstream = v) "artifact profile"
  match fs : program.funcs with
  | [f, g] =>
    let ⟨entries⟩ ← verify (f.id ≠ g.id ∧ (f.entry = 0 ∧ g.entry = t.callerStatement) ∧
      receipt.entries = [some 0, some t.callerPc]) "entry points"
    let ⟨words⟩ ← verify (code.bytecode.toList = wordsOf t.code ∧ code.hints = []) "machine code or hints"
    let ⟨nominal⟩ ← verify (t.abi program f g) "nominal signature"
    let l : Layout t program code receipt := ⟨f, g, fs, entries.1, entries.2.1, entries.2.2, words⟩
    let ⟨r, accepted⟩ ← Automatic.attach (Automatic.check program code receipt metadata)
    let all ← each _ (test v l accepted) s.calls
    have total := fun i => all.down i (s.complete i)
    have defined : Defined (model s) raw :=
      ⟨⟨none⟩, legal, fun _ => ⟨_, rfl⟩, fun _ h => Option.some_ne_none _ (Eq.symm h)⟩
    return ⟨⟨pin, release⟩, l, r, fun i => (total i).1, defined, nominal, fun i => (total i).2⟩
  | _ => throw "function count"

/-- Check reference CASM for the verifier-selected profile. -/
def bind (t : Template I) (v : Upstream) (raw : ByteArray) (program : V1.Sierra)
    (code : V1.Casm) (receipt : Cert) (metadata : Meta) :
    Except String (Bound t v raw program code receipt metadata) :=
  if label : code.upstream = some v then validate t v raw program code receipt metadata (.pinned label)
  else .error "artifact profile"

/-- Check a native translation only with the identical, metered LIR replay. -/
def bindNative (t : Template I) (v : Upstream) (raw : ByteArray) (code : V1.Casm)
    (receipt : Cert) (metadata : Meta) {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (checked : LirSierra.check l s w lh sh = .ok tr) :
    Except String (Bound t v raw tr.target code receipt metadata) :=
  if pin : tr.source.upstream = v ∧ tr.source.metered = true ∧ code.upstream = none then
    validate t v raw tr.target code receipt metadata (.placed checked rfl pin.1 pin.2.1 pin.2.2)
  else .error "artifact profile"

/-- The native target must realize the very same source as the pinned translation.
The proof also covers the placed LIR at both entries, under every execution context. -/
def paired (ref : Bound d version bytes p c cert md)
    {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (h : LirSierra.check l s k lh sh = .ok tr) (code : V1.Casm) (receipt : Cert) (m : Meta) :
    let q := policy d version tr.target code receipt
    Except String {b : Bound d version bytes tr.target code receipt m //
      (∀ H, Preserves (model (d.source version)) (q.lowered tr m H) bytes b.layout) ∧
      Preserves ((policy d version p c cert).machine p c cert md ref.report)
        (q.machine tr.target code receipt m b.report) ref.layout b.layout} := do
  let b ← bindNative d version bytes code receipt m h
  return ⟨b, b.evidence.lowered h, ref.evidence.preserves.parallel b.evidence.preserves⟩

end FiniteTranslation
