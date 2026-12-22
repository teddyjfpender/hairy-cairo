import HairyCairoChecker.Source.Constants
import HairyCairoChecker.Source.FieldTranslation
import HairyCairoChecker.Source.FiniteLayouts
import HairyCairoChecker.Source.Guarantees
import HairyCairoChecker.Source.ScalarPrograms
import HairyCairoChecker.Source.GasBalance
import HairyCairoChecker.Source.Conversions
import HairyCairoChecker.Source.Addresses
import HairyCairoChecker.Source.Derived
import HairyCairoChecker.Source.IntDerived

/-! # Closed selection of exact-source metered proofs

The verifier selects a program by the complete source bytes and the chosen
release. Each branch retains its original dependent proof. The common
projection supplies the same safety, reflection and realization statements
for every program, including the native LIR boundary where applicable.
-/

namespace HairyCairoChecker.Source.Metered

open HairyCairoSpec HairyCairoSpec.Source HairyCairoChecker.V1 ProgramProof

/-- Source model of a derived (non-closed) program. -/
inductive Model where
  /-- The felt fragment (`derived-core/v1`). -/
  | felt
  /-- The integer core (`derived-int/v1`). -/
  | int
  deriving DecidableEq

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
  /-- Closed tuple of signed and unsigned literals. -/
  | constants
  /-- All pairs of field elements across AP revocation. -/
  | ap
  /-- Two literal sums, one open expression and a closed tuple caller. -/
  | integers
  /-- The gas token and both forms of observation. -/
  | gas
  /-- Three independently checked narrowing conversions. -/
  | conversions
  /-- Two field-wide checked address helpers and all six calls. -/
  | addresses
  /-- Any other unit a derived reader accepts, proved by the generic derived
  policy of its model. Selected only after every closed file; the felt reader
  is tried before the integer reader. -/
  | derived (m : Model) (src : ByteArray)
  deriving DecidableEq

/-- Verifier-owned label for diagnostics and receipts. -/
def Kind.name : Kind → String
  | .field => "felt_arith"
  | .boolean => "boolean_ops"
  | .bounded => "bounded_nonzero"
  | .guarantees => "bounded_guarantees"
  | .constants => "legacy_constants"
  | .ap => "ap_revocation"
  | .integers => "int_consts"
  | .gas => "gas_balance"
  | .conversions => "conversions"
  | .addresses => "sn_addresses"
  | .derived _ _ => "derived"

/-- Exact release-specific source, independent of all compiler artifacts. -/
def Kind.text (v : Upstream) : Kind → ByteArray
  | .field => FieldMix.text
  | .boolean => FiniteSource.boolean.text
  | .bounded => (FiniteSource.bounded (v == .cairo222)).text
  | .guarantees => GuaranteeSource.text (v == .cairo222)
  | .constants => Constants.text v
  | .ap => ScalarPrograms.Keep.text v
  | .integers => ScalarPrograms.Integers.text v
  | .gas => HairyCairoSpec.Source.GasBalance.text
  | .conversions => HairyCairoSpec.Source.Conversions.text
  | .addresses => HairyCairoSpec.Source.Addresses.text
  | .derived _ src => src

/-- The producer route of a checked artifact. Reference CASM carries the
upstream release label; the native route is placed through LIR and has none.
See `Release`: the label alone distinguishes the two constructors. -/
inductive Route where
  /-- Upstream Sierra and reference CASM. -/
  | reference
  /-- Native Sierra placed through verified LIR. -/
  | native
  deriving DecidableEq

/-- Route of a CASM artifact, computed from its release label. -/
def Route.of (c : V1.Casm) : Route :=
  match c.upstream with
  | some _ => .reference
  | none => .native

/-- A pinned release is the reference route. -/
theorem Route.of_pinned {version : Upstream} {c : V1.Casm} (label : c.upstream = some version) :
    Route.of c = .reference := by
  simp [Route.of, label]

/-- A placed release is the native route. -/
theorem Route.of_placed {c : V1.Casm} (label : c.upstream = none) : Route.of c = .native := by
  simp [Route.of, label]

/-- The split proof covers the witness and range cells. The gas proof
requires the solved reserve on the unspent reading alone. The policy is keyed
by producer route; every closed program has the same list on both routes. An
integer-core program's list is computed from the Sierra program by the
covering laws (`IntDerived.required`), so it follows each route's own code. -/
def Kind.required (k : Kind) (p : V1.Sierra) (_route : Route) : ScopeUses :=
  match k with
  | .guarantees => [(10,.deferred), (11,.range_check), (12,.range_check),
                     (13,.range_check), (14,.range_check)]
  | .gas => [(1,.gas_metadata)]
  | .conversions => [(1,.range_check), (13,.range_check), (25,.range_check)]
  | .addresses => [(0,.range_check), (11,.range_check)]
  | .field | .boolean | .bounded | .constants | .ap | .integers => []
  | .derived .felt _ => []
  | .derived .int src => IntDerived.required src p

/-- Verifier-owned metering mode for receipts. -/
def Kind.metering : Kind → String
  | .gas => "fixed-gas-reads"
  | .field | .boolean | .bounded | .guarantees | .constants | .ap | .integers | .conversions
    | .addresses => "empty-gas-ledger"
  | .derived _ _ => "empty-gas-ledger"

/-- Verifier-owned source model label, present only on derived proofs. -/
def Kind.model? : Kind → Option String
  | .derived .felt _ => some "derived-core/v1"
  | .derived .int _ => some "derived-int/v1"
  | _ => none

/-- The aggregate is a consequence of the exact site policy. -/
def Kind.scopes (k : Kind) (p : V1.Sierra) (route : Route) : List (String × Nat) :=
  ScopeUses.summary (k.required p route)

/-- A matching total never substitutes for a different statement.
Use a separate expression for the four consecutive consumers. -/
theorem Kind.scopes_exact (k : Kind) (p : V1.Sierra) (route : Route) (r : Report)
    (h : r.uses = k.required p route) :
    r.scopes = k.scopes p route ∧
      (if k = .guarantees then
        r.uses = (10,.deferred) :: (List.range 4).map (fun n => (11+n, .range_check)) ∧
        r.scopes = [("deferred", 1), ("range_check", 4)]
      else if k = .gas then r.uses = [(1,.gas_metadata)] ∧ r.scopes = [("gas_metadata",1)]
      else if k = .conversions then
        r.uses = (List.range 3).map (fun n => (1 + 12*n, .range_check)) ∧
        r.scopes = [("range_check",3)]
      else if k = .addresses then
        r.uses = [(0,.range_check), (11,.range_check)] ∧ r.scopes = [("range_check",2)]
      else if k.model? = some "derived-int/v1" then
        ∀ i s, (i, s) ∈ r.uses → s = .range_check
      else r.uses = []) := by
  rw [Report.scopes, h]
  cases route <;> cases k <;> try (rename_i m _; cases m)
  all_goals refine ⟨rfl, ?_⟩
  all_goals first
    | (simp only [Kind.required]; done)
    | (clear h; simp only [Kind.required, reduceCtorEq, ite_true, ite_false]; decide +kernel)
    | (simp only [Kind.required, Kind.model?, reduceCtorEq, ite_false, ite_true]
       exact fun _ _ m => (IntDerived.justified_exact.mp m).1)
    | simp [Kind.required]

/-- Reject any program outside the supported files, including partial matches. -/
def select (v : Upstream) (bytes : ByteArray) : Except String {k : Kind // bytes = k.text v} :=
  if h : bytes = Kind.field.text v then .ok ⟨.field, h⟩
  else if h : bytes = Kind.boolean.text v then .ok ⟨.boolean, h⟩
  else if h : bytes = Kind.bounded.text v then .ok ⟨.bounded, h⟩
  else if h : bytes = Kind.guarantees.text v then .ok ⟨.guarantees, h⟩
  else if h : bytes = Kind.constants.text v then .ok ⟨.constants, h⟩
  else if h : bytes = Kind.ap.text v then .ok ⟨.ap, h⟩
  else if h : bytes = Kind.integers.text v then .ok ⟨.integers, h⟩
  else if h : bytes = Kind.gas.text v then .ok ⟨.gas, h⟩
  else if h : bytes = Kind.conversions.text v then .ok ⟨.conversions, h⟩
  else if h : bytes = Kind.addresses.text v then .ok ⟨.addresses, h⟩
  else match Core.read bytes with
    | .ok (_ :: _) => .ok ⟨.derived .felt bytes, rfl⟩
    | _ => match Core.Int.read bytes with
      | .ok _ => .ok ⟨.derived .int bytes, rfl⟩
      | _ => .error "OBL-SRC-SCOPE: no exact metered source specification for this release"

/-- The derived arm never shadows a closed file. It is selected only for bytes
that differ from every closed text of the release and that a reader accepts:
the felt reader with at least one declaration, otherwise the integer reader.
The selected program is those very bytes. -/
theorem select_derived {v : Upstream} {bytes s : ByteArray} {m : Model}
    {h : bytes = (Kind.derived m s).text v} (sel : select v bytes = .ok ⟨.derived m s, h⟩) :
    s = bytes ∧ (m = .felt → Core.Admitted bytes) ∧
      (m = .int → ¬ Core.Admitted bytes ∧ ∃ ds, Core.Int.read bytes = .ok ds) ∧
      ∀ k : Kind, k.model? = none → bytes ≠ k.text v := by
  unfold select at sel
  by_cases h0 : bytes = Kind.field.text v
  · simp [h0] at sel
  simp only [h0, ↓reduceDIte] at sel
  by_cases h1 : bytes = Kind.boolean.text v
  · simp [h1] at sel
  simp only [h1, ↓reduceDIte] at sel
  by_cases h2 : bytes = Kind.bounded.text v
  · simp [h2] at sel
  simp only [h2, ↓reduceDIte] at sel
  by_cases h3 : bytes = Kind.guarantees.text v
  · simp [h3] at sel
  simp only [h3, ↓reduceDIte] at sel
  by_cases h4 : bytes = Kind.constants.text v
  · simp [h4] at sel
  simp only [h4, ↓reduceDIte] at sel
  by_cases h5 : bytes = Kind.ap.text v
  · simp [h5] at sel
  simp only [h5, ↓reduceDIte] at sel
  by_cases h6 : bytes = Kind.integers.text v
  · simp [h6] at sel
  simp only [h6, ↓reduceDIte] at sel
  by_cases h7 : bytes = Kind.gas.text v
  · simp [h7] at sel
  simp only [h7, ↓reduceDIte] at sel
  by_cases h8 : bytes = Kind.conversions.text v
  · simp [h8] at sel
  simp only [h8, ↓reduceDIte] at sel
  by_cases h9 : bytes = Kind.addresses.text v
  · simp [h9] at sel
  simp only [h9, ↓reduceDIte] at sel
  have closed : ∀ k : Kind, k.model? = none → bytes ≠ k.text v := by
    intro k plain
    cases k
    case derived m _ => cases m <;> simp [Kind.model?] at plain
    all_goals assumption
  split at sel
  · next x xs read =>
    have same := congrArg Subtype.val (Except.ok.inj sel)
    simp only [Kind.derived.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, fun _ => ⟨x, xs, read⟩, (fun e => by cases e), closed⟩
  · next none =>
    split at sel
    · next ds read =>
      have same := congrArg Subtype.val (Except.ok.inj sel)
      simp only [Kind.derived.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      refine ⟨rfl, (fun e => by cases e), fun _ => ⟨fun ⟨x, xs, h⟩ => none x xs h, ds, read⟩, closed⟩
    · simp at sel

/-- Preserve the actual proof and its additional program-specific obligations. -/
def Binding (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert)
    (md : Meta) : Kind → Type
  | .field => FieldTranslation.Bound v bytes p c t md
  | .boolean => FiniteTranslation.Bound FiniteTranslation.boolean v bytes p c t md
  | .bounded => FiniteTranslation.Bound FiniteTranslation.bounded v bytes p c t md
  | .guarantees => GuaranteeProof.Bound v bytes p c t md
  | .constants => Constants.Bound v bytes p c t md
  | .ap => ScalarPrograms.Bound v bytes p c t md (ScalarPrograms.Keep.policy v p c t md)
  | .integers => ScalarPrograms.Bound v bytes p c t md (ScalarPrograms.Integers.policy v p c t md)
  | .gas => GasBalance.Bound v bytes p c t md
  | .conversions => Conversions.Bound v bytes p c t md
  | .addresses => Addresses.Bound v bytes p c t md
  | .derived .felt src => Derived.Bound v src p c t md
  | .derived .int src => IntDerived.Bound v src p c t md

variable {v : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

/-- The report comes from the proof about these exact inputs. -/
def report : (k : Kind) → Binding v bytes p c t md k → Report
  | .field, b => b.proof.r
  | .boolean, b => b.report
  | .bounded, b => b.report
  | .guarantees, b => b.report
  | .constants, b => b.report
  | .ap, b => b.report
  | .integers, b => b.report
  | .gas, b => b.report
  | .conversions, b => b.report
  | .addresses, b => b.report
  | .derived .felt _, b => b.r
  | .derived .int _, b => b.r

/-- The input sort is fixed by the verifier, including all open arguments. -/
def Kind.Input : Kind → Type
  | .field => CompiledField.Case
  | .boolean => Option (Bool × Bool)
  | .bounded => Option (Fin 42)
  | .guarantees => GuaranteeSource.Call
  | .constants => Unit
  | .ap => ScalarPrograms.Keep.Input
  | .integers => ScalarPrograms.Integers.Input
  | .gas => HairyCairoSpec.Source.GasBalance.Input
  | .conversions => HairyCairoSpec.Source.Conversions.Input
  | .addresses => HairyCairoSpec.Source.Addresses.Input
  | .derived .felt src => Core.Input src
  | .derived .int src => Core.Int.Input src

/-- The source interpretation depends only on the release and the selected
file. No target code, metadata or certificate can supply an interpretation. -/
def Kind.specification (version : Upstream) :
    (k : Kind) → Semantics ByteArray k.Input (List Sierra.Value)
  | .field => CompiledField.model
  | .boolean => FiniteTranslation.model FiniteSource.boolean
  | .bounded => FiniteTranslation.model (FiniteSource.bounded (version == .cairo222))
  | .guarantees => GuaranteeProof.model version
  | .constants => Constants.model version
  | .ap => ScalarPrograms.Keep.model version
  | .integers => ScalarPrograms.Integers.model version
  | .gas => GasBalance.model
  | .conversions => Conversions.model version
  | .addresses => Addresses.model version
  | .derived .felt src => Core.model src
  | .derived .int src => Core.Int.model src

/-- The source verifier fixes the argument cells before seeing either translation. -/
def Kind.arguments (version : Upstream) : (k : Kind) → k.Input → List Sierra.Value
  | .field => CompiledField.Case.args
  | .boolean => FiniteTranslation.args FiniteSource.boolean
  | .bounded => FiniteTranslation.args (FiniteSource.bounded (version == .cairo222))
  | .guarantees => GuaranteeProof.args
  | .constants => Constants.args
  | .ap => ScalarPrograms.Keep.args
  | .integers => ScalarPrograms.Integers.args
  | .gas => GasBalance.args
  | .conversions => Conversions.args
  | .addresses => Addresses.args
  | .derived .felt _ => fun i => Derived.cells i.args
  | .derived .int src => Core.Int.args src

/-- Complete result in declaration order, including the implicit cells. -/
def Kind.expected (version : Upstream) : (k : Kind) → k.Input → List Sierra.Value
  | .field => CompiledField.answer
  | .boolean => FiniteTranslation.result FiniteSource.boolean
  | .bounded => FiniteTranslation.result (FiniteSource.bounded (version == .cairo222))
  | .guarantees => GuaranteeProof.result
  | .constants => Constants.result
  | .ap => ScalarPrograms.Keep.answer
  | .integers => ScalarPrograms.Integers.answer
  | .gas => GasBalance.answer
  | .conversions => Conversions.result
  | .addresses => Addresses.result
  | .derived .felt src => Core.result src
  | .derived .int src => Core.Int.result src

/-- A layout is specific to the parsed program, its metadata and its checked report. -/
def Layout (program : V1.Sierra) (code : V1.Casm) (receipt : Cert) (metadata : Meta)
    (r : Report) : Kind → Type
  | .field => CompiledField.Layout program code receipt metadata r
  | .boolean => FiniteTranslation.Layout FiniteTranslation.boolean program code receipt
  | .bounded => FiniteTranslation.Layout FiniteTranslation.bounded program code receipt
  | .guarantees => GuaranteeProof.Layout program code receipt
  | .constants => Constants.Layout program code receipt
  | .ap => ScalarPrograms.Keep.Layout program code receipt metadata r
  | .integers => ScalarPrograms.Integers.Layout program code receipt metadata r
  | .gas => CompiledGas.Layout program code receipt metadata r
  | .conversions => Conversions.Layout program code receipt
  | .addresses => Addresses.Layout program code receipt
  | .derived _ _ => Unit

/-- Each row designates the exact source interpretation, ABI and execution images. -/
def policy (version : Upstream) (program : V1.Sierra) (code : V1.Casm) (receipt : Cert)
    (metadata : Meta) (r : Report) :
    (k : Kind) → Policy k.Input (Layout program code receipt metadata r k)
  | .field => FieldTranslation.policy program code receipt metadata r
  | .boolean => FiniteTranslation.policy FiniteTranslation.boolean version program code receipt
  | .bounded => FiniteTranslation.policy FiniteTranslation.bounded version program code receipt
  | .guarantees => GuaranteeProof.policy version program code receipt
  | .constants => Constants.policy version program code receipt
  | .ap => ScalarPrograms.Keep.policy version program code receipt metadata r
  | .integers => ScalarPrograms.Integers.policy version program code receipt metadata r
  | .gas => GasBalance.policy program code receipt metadata r
  | .conversions => Conversions.policy version program code receipt
  | .addresses => Addresses.policy version program code receipt
  | .derived .felt src => Derived.policy src program code receipt
  | .derived .int src => IntDerived.policy src program code receipt

/-- Every artifact-dependent policy must use precisely the verifier's source semantics. -/
theorem policy_source (r : Report) (k : Kind) :
    (policy v p c t md r k).source = k.specification v := by
  cases k <;> try (rename_i m _; cases m)
  all_goals rfl

/-- No translation may replace the verifier's arguments or choose a result projection. -/
theorem policy_abi (r : Report) (k : Kind) :
    (policy v p c t md r k).args = k.arguments v ∧
    (policy v p c t md r k).result = k.expected v := by
  cases k <;> try (rename_i m _; cases m)
  all_goals exact ⟨rfl, rfl⟩

/-- Link the exact entry data to the report of the selected proof. -/
def layout : (k : Kind) → (b : Binding v bytes p c t md k) → Layout p c t md (report k b) k
  | .field, b => b.proof.layout
  | .boolean, b => b.layout
  | .bounded, b => b.layout
  | .guarantees, b => b.layout
  | .constants, b => b.layout
  | .ap, b => b.layout
  | .integers, b => b.layout
  | .gas, b => b.layout
  | .conversions, b => b.layout
  | .addresses, b => b.layout
  | .derived _ _, _ => ()

/-- A successful result retains all obligations needed to interpret its scope. -/
structure Checked (version : Upstream) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (receipt : Cert) (metadata : Meta) where
  /-- The selected source model. -/
  kind : Kind
  /-- Selection compared the full file. -/
  exactSource : raw = kind.text version
  /-- The same source and release select the same model for both producers. -/
  selected : select version raw = .ok ⟨kind, exactSource⟩
  /-- The entire proof, including program-specific laws. -/
  binding : Binding version raw program code receipt metadata kind
  /-- No partial acceptance and no external scope outside the selected proof. -/
  complete : let r := report kind binding
    receipt.complete ∧ r.kernel ∧ r.uncertified = [] ∧ r.uses = kind.required program (Route.of code)

/-- Common proof of source definedness, nominal ABI and an actual execution
with exactly the expected result for every admissible source input. -/
theorem evidence (b : Checked v bytes p c t md) :
    let r := report b.kind b.binding
    Evidence (policy v p c t md r b.kind) bytes p c t md r (layout b.kind b.binding) := by
  cases b with
  | mk k exact sel h full =>
    cases k
    case derived m _ => cases m <;> exact h.evidence exact
    all_goals first | exact h.evidence | exact h.evidence exact

/-- Recover complete backend acceptance from an actual source execution.
Inhabitation prevents vacuous success with no checked entry. -/
theorem Checked.accepted (b : Checked v bytes p c t md) :
    checkComplete p c t md = .ok (report b.kind b.binding) := by
  have e := evidence b
  obtain ⟨i⟩ := e.defined.inhabited
  obtain ⟨_, run⟩ := e.execution i
  exact Automatic.complete run.accepted

/-- A source certificate fixes the exact indexed list reconstructed by the
kernel. Quantity alone cannot authorize a restriction on any other row. -/
theorem Checked.obligations (b : Checked v bytes p c t md) :
    let r := report b.kind b.binding
    obligationsFor p c t md r.envs = b.kind.required p (Route.of c) ∧
      r.scopes = b.kind.scopes p (Route.of c) := by
  obtain ⟨ok,full⟩ := checkComplete_ok b.accepted
  have sites := b.complete.2.2.2
  exact ⟨(check_obligations ok full).symm.trans sites, (Kind.scopes_exact _ _ _ _ sites).1⟩

/-- Every compiled fragment with a positive range use occurs at exactly
one of the range sites authorized by the source proof, and conversely. -/
theorem Checked.range_sites (b : Checked v bytes p c t md) (i : Nat) :
    let r := report b.kind b.binding
    (i, ProofScope.range_check) ∈ b.kind.required p (Route.of c) ↔ i < p.stmts.size ∧
      ∃ comp, compAt p c t md r.envs i = some comp ∧ 0 < comp.rcUses.upper := by
  obtain ⟨ok,full⟩ := checkComplete_ok b.accepted
  simpa only [b.complete.2.2.2] using check_range_site ok full i

/-- Any static premise of a selected registry operation is authorized at
that very statement by the selected source policy. -/
theorem Checked.static_site (b : Checked v bytes p c t md)
    {i : Nat} {op : Impl} {args : List Nat} {bs : List SBranch} {scope : ProofScope}
    (selected : instAt p c t md i = some (op, args, bs))
    (classified : ProofScope.classify op = some scope) :
    (i, scope) ∈ b.kind.required p (Route.of c) := by
  obtain ⟨ok,full⟩ := checkComplete_ok b.accepted
  rw [← b.complete.2.2.2]
  exact check_static_site ok full selected classified

/-- All static assumptions admitted by these exact sources are limited to
one deferred split or the priced read. New policies must prove their bound. -/
theorem Checked.static_limit (b : Checked v bytes p c t md)
    {i : Nat} {op : Impl} {args : List Nat} {bs : List SBranch} {scope : ProofScope}
    (selected : instAt p c t md i = some (op, args, bs))
    (classified : ProofScope.classify op = some scope) :
    (b.kind = .guarantees ∧ i = 10 ∧ scope = .deferred) ∨
    (b.kind = .gas ∧ i = 1 ∧ scope = .gas_metadata) := by
  have site := b.static_site selected classified
  have notRange : scope ≠ .range_check := fun eq => (ProofScope.static_only op).1 (eq ▸ classified)
  cases h : b.kind
  case derived m src =>
    cases m
    · simp [h, Kind.required] at site
    · simp only [h, Kind.required] at site
      exact absurd (IntDerived.justified_exact.mp site).1 notRange
  all_goals simp [h, Kind.required, notRange] at site ⊢
  all_goals exact site

/-- Neither an exported four-word verification nor a runtime-supplied RET
can occur at a selected implementation in these accepted source proofs.
The local four-consumer sequence is required at every word producer. -/
theorem Checked.local_requirements (b : Checked v bytes p c t md)
    {i : Nat} {op : Impl} {args : List Nat} {bs : List SBranch}
    (selected : instAt p c t md i = some (op, args, bs)) :
    (op = .wordWitness → pairedAt p md i = true) ∧
    op.helper.any (·.kind == .runtime) = false := by
  have hi : i < p.stmts.size := by
    by_cases good : i < p.stmts.size
    · exact good
    · simp [instAt, Array.getElem?_eq_none (Nat.le_of_not_lt good)] at selected
  have limited (s : ProofScope)
      (occurs : s ∈ obligationsAt p c t md (report b.kind b.binding).envs i) :
      s = .deferred ∨ s = .range_check ∨ s = .gas_metadata := by
    have site : (i,s) ∈ b.kind.required p (Route.of c) := by
      rw [← b.obligations.1, obligationsFor, ScopeUses.mem_collect]
      exact ⟨hi, occurs⟩
    cases h : b.kind
    case derived m src =>
      cases m
      · simp [h, Kind.required] at site
      · simp only [h, Kind.required] at site
        exact .inr (.inl (IntDerived.justified_exact.mp site).1)
    all_goals simp [h,Kind.required] at site
    · rcases site with h | h | h | h | h
      · exact .inl h.2
      all_goals exact .inr (.inl h.2)
    · exact .inr (.inr site.2)
    · rcases site with h | h | h <;> exact .inr (.inl h.2)
    · rcases site with h | h <;> exact .inr (.inl h.2)
  constructor
  · intro word
    cases h : pairedAt p md i with
    | true => rfl
    | false =>
      have bad := limited .external_boxed_guarantee (by
        simp [obligationsAt,selected,word,h])
      simp at bad
  · cases h : op.helper.any (·.kind == .runtime) with
    | false => rfl
    | true =>
      have bad := limited .runtime_return (by simp [obligationsAt,selected,h])
      simp at bad

private theorem distinctCalls (x y : GuaranteeSource.Call)
    (h : (GuaranteeProof.args x).flatten = (GuaranteeProof.args y).flatten) : x = y := by
  have separate : ∀ i : Fin 11, Felt.ofInt (GuaranteeSource.signed i) ≠ 118 := by decide
  cases x <;> cases y <;> simp [GuaranteeProof.args, CompiledSplit.inputs] at h ⊢
  · exact GuaranteeProof.zero_injective _ _ (by simp only [GuaranteeProof.args, h])
  · exact separate _ h
  · have eq := congrArg Fin.val h
    rw [GuaranteeProof.split_input, GuaranteeProof.split_input] at eq
    exact Fin.ext eq
  · exact separate _ h.symm

/-- The entry and operand cells uniquely determine a source invocation.
Nullary functions may share their argument cells with other entries. -/
theorem distinct (b : Checked v bytes p c t md) (x y : b.kind.Input)
    (entry : let d := policy v p c t md (report b.kind b.binding) b.kind
             let l := layout b.kind b.binding
             (d.function l x).entry = (d.function l y).entry)
    (eq : (b.kind.arguments v x).flatten = (b.kind.arguments v y).flatten) : x = y := by
  cases b with
  | mk k _ _ h _ =>
    cases k with
    | field =>
      cases x <;> cases y <;> simp [Kind.arguments, CompiledField.Case.args] at eq ⊢
      · obtain ⟨rfl, rfl⟩ := eq
        rfl
      · rfl
    | boolean =>
      cases x <;> cases y
      · rfl
      · contradiction
      · contradiction
      · exact congrArg some (h.distinct _ _ eq)
    | bounded =>
      cases x <;> cases y
      · rfl
      · contradiction
      · contradiction
      · exact congrArg some (h.distinct _ _ eq)
    | guarantees => exact distinctCalls x y eq
    | constants => cases x; cases y; rfl
    | ap =>
      cases x <;> cases y <;> simp [Kind.arguments, ScalarPrograms.Keep.args] at eq ⊢
      obtain ⟨rfl,rfl⟩ := eq
      rfl
      rfl
    | integers => exact ScalarPrograms.Integers.distinct (v := v) h.layout x y entry eq
    | gas => exact GasBalance.distinct x y eq
    | conversions => exact Conversions.distinct x y eq
    | addresses => exact Addresses.distinct h.layout x y entry eq
    | derived m _ => cases m <;> exact h.distinct x y entry eq

/-- No ill-typed alternative. All Sierra contexts and every admitted returning
machine image agree with the source. Every source result is realizable. -/
theorem sound (b : Checked v bytes p c t md) :
    let r := report b.kind b.binding
    let d := policy v p c t md r b.kind
    let l := layout b.kind b.binding
    (∀ H, Preserves (b.kind.specification v) (d.sierra p md H) bytes l) ∧
      Preserves (b.kind.specification v) (d.machine p c t md r) bytes l := by
  rw [← policy_source (p := p) (c := c) (t := t) (md := md) (report b.kind b.binding)]
  exact ⟨(evidence b).sierra, (evidence b).preserves⟩

/-- The same source semantics hold on the actual verified placed blocks. -/
theorem lowered {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (b : Checked v bytes tr.target c t md) (replay : LirSierra.check l s k lh sh = .ok tr) :
    let d := policy v tr.target c t md (report b.kind b.binding) b.kind
    ∀ H, Preserves (b.kind.specification v) (d.lowered tr md H) bytes (layout b.kind b.binding) := by
  rw [← policy_source (p := tr.target) (c := c) (t := t) (md := md) (report b.kind b.binding)]
  exact (evidence b).lowered replay

/-- The machine relation with its inputs indexed by the verifier's source selection. -/
abbrev Checked.machine (b : Checked v bytes p c t md) :=
  let r := report b.kind b.binding
  (policy v p c t md r b.kind).machine p c t md r

theorem Kind.specification_iff (k : Kind) (i : k.Input) (vs : List Sierra.Value) :
    (k.specification v).possible bytes i vs ↔ vs = k.expected v i := by
  cases k with
  | field => exact FieldTranslation.possible_iff (bytes := bytes) i vs
  | boolean | bounded | guarantees | constants => exact Iff.rfl
  | ap => exact ScalarPrograms.Keep.possible_iff (v := v) (bytes := bytes) i vs
  | integers => exact ScalarPrograms.Integers.possible_iff (v := v) (bytes := bytes) i vs
  | gas => exact GasBalance.possible_iff (bytes := bytes) i vs
  | conversions => exact Conversions.possible_iff (v := v) (raw := bytes) i vs
  | addresses => exact Addresses.possible_iff (v := v) (raw := bytes) i vs
  | derived m _ => cases m <;> exact Iff.rfl

/-- Every returning image has the complete independent answer. -/
theorem exact_return (b : Checked v bytes p c t md) (i : b.kind.Input) (vs : List Sierra.Value) :
    b.machine.possible (layout b.kind b.binding) i vs ↔ vs = b.kind.expected v i :=
  ((sound b).2.possible_iff i vs).trans (b.kind.specification_iff i vs)

/-- The expected execution exists through RET. An honest execution can
neither get stuck nor return a different result. -/
theorem exact_execution (b : Checked v bytes p c t md) (i : b.kind.Input)
    (o : Option (List Sierra.Value)) :
    b.machine.honest (layout b.kind b.binding) i o ↔ o = some (b.kind.expected v i) := by
  rw [(sound b).2.honest_iff]
  simp only [Kind.specification_iff, exists_eq_right]

/-- Reindex only by a proof of identical source selection. -/
def Checked.atKind (b : Checked v bytes p c t md) {k : Kind} (same : b.kind = k) :
    Semantics (Layout p c t md (report b.kind b.binding) b.kind) k.Input (List Sierra.Value) :=
  Eq.ndrec (motive := fun j => Semantics (Layout p c t md (report b.kind b.binding) b.kind)
    j.Input (List Sierra.Value)) b.machine same

/-- Two accepted translations of the same file and release realize every
permitted observation of one another. No equality of artifacts is assumed. -/
theorem compatible {q : V1.Sierra} {d : V1.Casm} {cert : Cert} {m : Meta}
    (a : Checked v bytes p c t md) (b : Checked v bytes q d cert m) :
    ∃ same : b.kind = a.kind, Preserves a.machine (b.atKind same)
      (layout a.kind a.binding) (layout b.kind b.binding) := by
  have same := congrArg Subtype.val (Except.ok.inj (b.selected.symm.trans a.selected))
  have sa := (sound a).2
  have sb := (sound b).2
  cases a with
  | mk ka _ _ _ _ =>
    cases b with
    | mk kb _ _ _ _ =>
      change kb = ka at same
      cases same
      exact ⟨rfl, sa.parallel sb⟩

/-- Equality of all returned cells even for different allowed machine images. -/
theorem agree {q : V1.Sierra} {d : V1.Casm} {cert : Cert} {m : Meta}
    (a : Checked v bytes p c t md) (b : Checked v bytes q d cert m)
    (same : b.kind = a.kind) (i : a.kind.Input) {x y : List Sierra.Value}
    (left : a.machine.possible (layout a.kind a.binding) i x)
    (right : (b.atKind same).possible (layout b.kind b.binding) i y) : x = y := by
  obtain ⟨_, pair⟩ := compatible a b
  exact ((exact_return a i x).mp left).trans ((exact_return a i y).mp (pair.reflect i y right)).symm

/-- The release evidence is specific to the parsed program and its actual code. -/
theorem release (b : Checked v bytes p c t md) : t.upstream = v ∧ Release v p c := by
  cases b with
  | mk k exact sel binding full =>
    cases k
    case derived m _ => cases m <;> exact binding.profile
    all_goals exact binding.profile

/-- Keep the solver witness when the selected source actually reads gas. -/
def pricing : (k : Kind) → Binding v bytes p c t md k → Option (Math.Redeposit.Pricing p md)
  | .gas, b => some b.pricing
  | _, _ => none

/-- The source selection fixes the pricing policy. Empty-ledger policies
still reject any gas statement. The read policy retains the entire solution. -/
def charge (k : Kind) (v : Upstream) (p : V1.Sierra) (t : Cert) (s m a : Lean.Json) (digest : String) :
    Except String (Σ md : Meta, Option (Math.Redeposit.Pricing p md)) := do
  match k with
  | .gas =>
    let ⟨md,paid⟩ ← GasBalance.price v p t s m a digest
    return ⟨md,some paid⟩
  | .addresses => return ⟨← AddressPlan.solve v p t s m a digest,none⟩
  | .derived _ _ => return ⟨← ProgramProof.certified v p t s m a digest,none⟩
  | _ => return ⟨← ProgramProof.metered v p t s m a digest,none⟩

private def build (version : Upstream) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (receipt : Cert) (metadata : Meta) (pin : Release version program code) :
    (k : Kind) → (paid : Option (Math.Redeposit.Pricing program metadata)) →
      Except String {b : Binding version raw program code receipt metadata k // pricing k b = paid}
  | .gas, some paid => do
    let ⟨b,same⟩ ← GasBalance.bind version raw program code receipt metadata pin paid
    return ⟨b,congrArg some same⟩
  | .field, none => do
    return ⟨← FieldTranslation.validate version raw program code receipt metadata pin,rfl⟩
  | .boolean, none => do
    return ⟨← FiniteTranslation.validate FiniteTranslation.boolean version raw program code receipt metadata pin,rfl⟩
  | .bounded, none => do
    return ⟨← FiniteTranslation.validate FiniteTranslation.bounded version raw program code receipt metadata pin,rfl⟩
  | .guarantees, none => do
    return ⟨← GuaranteeProof.validate version raw program code receipt metadata pin,rfl⟩
  | .constants, none => do
    return ⟨← Constants.validate version raw program code receipt metadata pin,rfl⟩
  | .ap, none => do
    return ⟨← ScalarPrograms.Keep.validate version raw program code receipt metadata pin,rfl⟩
  | .integers, none => do
    return ⟨← ScalarPrograms.Integers.validate version raw program code receipt metadata pin,rfl⟩
  | .conversions, none => do
    return ⟨← Conversions.validate version raw program code receipt metadata pin,rfl⟩
  | .addresses, none => do
    return ⟨← Addresses.validate version raw program code receipt metadata pin,rfl⟩
  | .derived .felt src, none => do
    return ⟨← Derived.validate version src program code receipt metadata pin,rfl⟩
  | .derived .int src, none => do
    return ⟨← IntDerived.validate version src program code receipt metadata pin,rfl⟩
  | _, _ => .error "gas solver policy mismatch"

/-- Bind the proof to the solver output on the original Sierra, metadata and cost files. -/
structure Receipt (version : Upstream) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (cert : Cert) (sierra metaJson costs : Lean.Json) (digest : String) where
  /-- Pricing and execution refer to the very same parsed Sierra program. -/
  parsed : V1.Sierra.parse sierra = .ok program
  /-- Metadata reconstructed from verifier-supplied inputs. -/
  metadata : Meta
  /-- The same metadata was used in the proof for this artifact. -/
  checked : Checked version raw program code cert metadata
  /-- The original solve returned exactly the retained pricing proof. -/
  solved : charge checked.kind version program cert sierra metaJson costs digest =
    .ok ⟨metadata,pricing checked.kind checked.binding⟩

/-- Check the exact source and its metered translation. Each supported file
has its own execution proof and exact list of permitted proof scopes. -/
def check (version : Upstream) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (receipt : Cert) (sierra metaJson costs : Lean.Json) (digest : String)
    (parsed : V1.Sierra.parse sierra = .ok program)
    (pin : Release version program code) :
    Except String (Receipt version raw program code receipt sierra metaJson costs digest) := do
  let ⟨⟨k, source⟩, selected⟩ ← Automatic.attach (select version raw)
  let ⟨⟨metadata, paid⟩, solved⟩ ←
      (Automatic.attach (charge k version program receipt sierra metaJson costs digest)).mapError
    fun msg => s!"OBL-SRC-META: {msg}"
  let ⟨binding,same⟩ ← (build version raw program code receipt metadata pin k paid).mapError
    fun msg => s!"OBL-SRC-TRANSLATION: {msg}"
  let r := report k binding
  let ⟨scope⟩ ← verify (receipt.complete ∧ r.kernel ∧ r.uncertified = [] ∧ r.uses = k.required program (Route.of code))
    "OBL-SRC-SCOPE: incomplete kernel proof or unexpected proof scopes"
  let b : Checked version raw program code receipt metadata := ⟨k,source,selected,binding,scope⟩
  return ⟨parsed,metadata,b,by
    change charge k _ _ _ _ _ _ _ = .ok ⟨metadata,pricing k binding⟩
    rw [same]
    exact solved⟩

end HairyCairoChecker.Source.Metered
