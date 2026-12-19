import HairyCairoChecker.Source.FieldTranslation
import HairyCairoChecker.Source.FiniteLayouts
import HairyCairoChecker.Source.Guarantees

/-! # Closed selection of exact-source metered proofs

The verifier selects a program by the complete source bytes and the chosen
release. Each branch retains its original dependent proof. The common
projection supplies the same safety, reflection and realization statements
for every program, including the native LIR boundary where applicable.
-/

namespace HairyCairoChecker.Source.Metered

open HairyCairoSpec HairyCairoSpec.Source HairyCairoChecker.V1 ProgramProof

/-- A closed list of independently specified programs. -/
inductive Kind where
  /-- Two field arguments and a nested caller. -/
  | field
  /-- All Boolean pairs. -/
  | boolean
  /-- All 42 members of the positive interval. -/
  | bounded
  /-- The signed zero test, word split and nested caller. -/
  | guarantees

/-- Verifier-owned label for diagnostics and receipts. -/
def Kind.name : Kind → String
  | .field => "felt_arith"
  | .boolean => "boolean_ops"
  | .bounded => "bounded_nonzero"
  | .guarantees => "bounded_guarantees"

/-- Exact release-specific source, independent of all compiler artifacts. -/
def Kind.text (v : Upstream) : Kind → ByteArray
  | .field => FieldMix.text
  | .boolean => FiniteSource.boolean.text
  | .bounded => (FiniteSource.bounded (v == .cairo222)).text
  | .guarantees => GuaranteeSource.text (v == .cairo222)

/-- Only the split has deferred words, discharged by exactly four verifiers. -/
def Kind.scopes : Kind → List (String × Nat)
  | .guarantees => [("deferred", 1), ("range_check", 4)]
  | _ => []

/-- Reject any program outside the supported files, including partial matches. -/
def select (v : Upstream) (bytes : ByteArray) : Except String {k : Kind // bytes = k.text v} :=
  if h : bytes = Kind.field.text v then .ok ⟨.field, h⟩
  else if h : bytes = Kind.boolean.text v then .ok ⟨.boolean, h⟩
  else if h : bytes = Kind.bounded.text v then .ok ⟨.bounded, h⟩
  else if h : bytes = Kind.guarantees.text v then .ok ⟨.guarantees, h⟩
  else .error "OBL-SRC-SCOPE: no exact metered source specification for this release"

/-- Preserve the actual proof and its additional program-specific obligations. -/
def Binding (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert)
    (md : Meta) : Kind → Type
  | .field => FieldTranslation.Bound v bytes p c t md
  | .boolean => FiniteTranslation.Bound FiniteTranslation.boolean v bytes p c t md
  | .bounded => FiniteTranslation.Bound FiniteTranslation.bounded v bytes p c t md
  | .guarantees => GuaranteeProof.Bound v bytes p c t md

variable {v : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

/-- The report comes from the proof about these exact inputs. -/
def report : (k : Kind) → Binding v bytes p c t md k → Report
  | .field, b => b.proof.r
  | .boolean, b => b.report
  | .bounded, b => b.report
  | .guarantees, b => b.report

/-- The input sort is fixed by the verifier, including all open arguments. -/
def Kind.Input : Kind → Type
  | .field => CompiledField.Case
  | .boolean => Option (Bool × Bool)
  | .bounded => Option (Fin 42)
  | .guarantees => GuaranteeSource.Call

/-- A layout is specific to the parsed program, its metadata and its checked report. -/
def Layout (program : V1.Sierra) (code : V1.Casm) (receipt : Cert) (metadata : Meta)
    (r : Report) : Kind → Type
  | .field => CompiledField.Layout program code receipt metadata r
  | .boolean => FiniteTranslation.Layout FiniteTranslation.boolean program code receipt
  | .bounded => FiniteTranslation.Layout FiniteTranslation.bounded program code receipt
  | .guarantees => GuaranteeProof.Layout program code receipt

/-- Each row designates the exact source interpretation, ABI and execution images. -/
def policy (version : Upstream) (program : V1.Sierra) (code : V1.Casm) (receipt : Cert)
    (metadata : Meta) (r : Report) :
    (k : Kind) → Policy k.Input (Layout program code receipt metadata r k)
  | .field => FieldTranslation.policy program code receipt metadata r
  | .boolean => FiniteTranslation.policy FiniteTranslation.boolean version program code receipt
  | .bounded => FiniteTranslation.policy FiniteTranslation.bounded version program code receipt
  | .guarantees => GuaranteeProof.policy version program code receipt

/-- Link the exact entry data to the report of the selected proof. -/
def layout : (k : Kind) → (b : Binding v bytes p c t md k) → Layout p c t md (report k b) k
  | .field, b => b.proof.layout
  | .boolean, b => b.layout
  | .bounded, b => b.layout
  | .guarantees, b => b.layout

/-- A successful result retains all obligations needed to interpret its scope. -/
structure Checked (version : Upstream) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (receipt : Cert) (metadata : Meta) where
  /-- The selected source model. -/
  kind : Kind
  /-- Selection compared the full file. -/
  exactSource : raw = kind.text version
  /-- The entire proof, including program-specific laws. -/
  binding : Binding version raw program code receipt metadata kind
  /-- No partial acceptance and no external scope outside the selected proof. -/
  complete : let r := report kind binding
    receipt.complete ∧ r.kernel ∧ r.uncertified = [] ∧ r.scopes = kind.scopes

/-- Common proof of source definedness, nominal ABI and an actual execution
with exactly the expected result for every admissible source input. -/
theorem evidence (b : Checked v bytes p c t md) :
    let r := report b.kind b.binding
    Evidence (policy v p c t md r b.kind) bytes p c t md r (layout b.kind b.binding) := by
  cases b with
  | mk k _ h _ =>
    cases k <;> exact h.evidence

/-- No ill-typed alternative. All Sierra contexts and every admitted returning
machine image agree with the source. Every source result is realizable. -/
theorem sound (b : Checked v bytes p c t md) :
    let r := report b.kind b.binding
    let d := policy v p c t md r b.kind
    let l := layout b.kind b.binding
    (∀ H, Preserves d.source (d.sierra p md H) bytes l) ∧
      Preserves d.source (d.machine p c t md r) bytes l :=
  ⟨(evidence b).sierra, (evidence b).preserves⟩

/-- The same source semantics hold on the actual verified placed blocks. -/
theorem lowered {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (b : Checked v bytes tr.target c t md) (replay : LirSierra.check l s k lh sh = .ok tr) :
    let d := policy v tr.target c t md (report b.kind b.binding) b.kind
    ∀ H, Preserves d.source (d.lowered tr md H) bytes (layout b.kind b.binding) :=
  (evidence b).lowered replay

/-- The release evidence is specific to the parsed program and its actual code. -/
theorem release (b : Checked v bytes p c t md) : t.upstream = v ∧ Release v p c := by
  cases b with
  | mk k _ binding _ =>
    cases k <;> exact binding.profile

private def build (version : Upstream) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (receipt : Cert) (metadata : Meta) (pin : Release version program code) :
    (k : Kind) → Except String (Binding version raw program code receipt metadata k)
  | .field => FieldTranslation.validate version raw program code receipt metadata pin
  | .boolean => FiniteTranslation.validate FiniteTranslation.boolean version raw program code receipt metadata pin
  | .bounded => FiniteTranslation.validate FiniteTranslation.bounded version raw program code receipt metadata pin
  | .guarantees => GuaranteeProof.validate version raw program code receipt metadata pin

/-- Bind the proof to the solver output on the original Sierra, metadata and cost files. -/
structure Receipt (version : Upstream) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (cert : Cert) (sierra metaJson costs : Lean.Json) (digest : String) where
  /-- Pricing and execution refer to the very same parsed Sierra program. -/
  parsed : V1.Sierra.parse sierra = .ok program
  /-- Metadata reconstructed from verifier-supplied inputs. -/
  metadata : Meta
  /-- Gas statements, alignment rows, profile and program identity are checked. -/
  solved : metered version program cert sierra metaJson costs digest = .ok metadata
  /-- The same metadata was used in the proof for this artifact. -/
  checked : Checked version raw program code cert metadata

/-- Check the exact source and its metered translation. Each supported file
has its own execution proof and exact list of permitted proof scopes. -/
def check (version : Upstream) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (receipt : Cert) (sierra metaJson costs : Lean.Json) (digest : String)
    (parsed : V1.Sierra.parse sierra = .ok program)
    (pin : Release version program code) :
    Except String (Receipt version raw program code receipt sierra metaJson costs digest) := do
  let ⟨k, source⟩ ← select version raw
  let ⟨metadata, solved⟩ ← (Automatic.attach (metered version program receipt sierra metaJson costs digest)).mapError
    fun msg => s!"OBL-SRC-META: {msg}"
  let binding ← (build version raw program code receipt metadata pin k).mapError
    fun msg => s!"OBL-SRC-TRANSLATION: {msg}"
  let r := report k binding
  let ⟨scope⟩ ← verify (receipt.complete ∧ r.kernel ∧ r.uncertified = [] ∧ r.scopes = k.scopes)
    "OBL-SRC-SCOPE: incomplete kernel proof or unexpected proof scopes"
  return ⟨parsed, metadata, solved, k, source, binding, scope⟩

end HairyCairoChecker.Source.Metered
