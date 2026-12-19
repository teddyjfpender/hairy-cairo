import HairyCairoChecker.Source.AddressChecks
import HairyCairoChecker.Source.DirectCall
import HairyCairoChecker.SierraCasm.EntryRuns

/-! # Exact source correctness for the four sn_addresses entries

Both open conversions have a symbolic execution for every field input.
Every caller and constant helper runs through its own final RET. The six
nested executions use the caller's original memory. No range witness or
branch flag is accepted merely because it produced the expected result.
-/

namespace HairyCairoChecker.Source.Addresses

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Source V1 ProgramProof
open HairyCairoSpec.Source.Addresses HairyCairoSpec.Math.Address
open AddressFrames (words hints field atCursor cursor returned resultAt)

/-- Source arguments including the implicit range cursor. -/
abbrev args := AddressFrames.args

/-- Source grouping including the advanced range cursor. -/
abbrev result := AddressFrames.result

/-- Actual bytecode and the source proof's stack and ranges. -/
abbrev image := AddressFrames.image

/-- Instruction count before the final RET. -/
abbrev steps := AddressFrames.steps

/-- Nominal source signatures and every original statement. -/
abbrev abi := AddressPlan.abi

/-- Exact source policy for external builtin obligations. -/
def required : ScopeUses := [(0,.range_check),(11,.range_check)]

private def observable (i : Input) (vs : List Sierra.Value) :=
  ∃ y, HairyCairoSpec.Source.Addresses.Returns i y ∧ vs = returned i (Felt.ofNat' (cursor i)) y

/-- Every possible source outcome follows from the interval relation and
the ordered sum over the six child calls. -/
def model (_ : Upstream) : Semantics ByteArray Input (List Sierra.Value) where
  admissible raw := raw = text
  possible _ i vs := observable i vs
  honest _ i o := match o with
    | some vs => observable i vs
    | none => False
  honest_possible h := h

theorem possible_iff {v : Upstream} {raw : ByteArray} (i : Input) (vs : List Sierra.Value) :
    (model v).possible raw i vs ↔ vs = result i := by
  change observable i vs ↔ _
  simp only [observable,returns_iff,exists_eq_left]
  rfl

/-- The ordered source entries must exhaust the whole artifact. -/
structure Layout (p : V1.Sierra) (c : V1.Casm) (t : Cert) where
  /-- Open contract address conversion. -/
  address : SFunc
  /-- Open class hash conversion. -/
  hash : SFunc
  /-- The two typed constants. -/
  consts : SFunc
  /-- The closed caller. -/
  main : SFunc
  /-- Original functions, in exact order. -/
  funcs : p.funcs = [address,hash,consts,main]
  /-- Original Sierra entries. -/
  entries : address.entry = 0 ∧ hash.entry = 11 ∧ consts.entry = 22 ∧ main.entry = 30
  /-- Bytecode offsets in order. -/
  pcs : t.entries = [some 0,some 33,some 66,some 71]
  /-- All signed words and hint texts. -/
  code : c.bytecode.toList = words ∧ c.hints = hints

variable {v : Upstream} {raw : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

/-- Entry dispatch is independent of debug metadata. -/
def Layout.function (l : Layout p c t) : Input → SFunc
  | .cast .address _ => l.address
  | .cast .hash _ => l.hash
  | .consts => l.consts
  | .caller => l.main

theorem Layout.entry (l : Layout p c t) (i : Input) {e : Nat}
    (h : (l.function i,some e) ∈ p.funcs.zip t.entries) : e = AddressFrames.offset i := by
  obtain ⟨a,b,d,m⟩ := l.entries
  rw [l.funcs,l.pcs] at h
  have hs := List.mem_map_of_mem (f := fun q : SFunc × Option Nat => (q.1.entry,q.2)) h
  cases i with
  | cast k x =>
    cases k <;> simp [function,a,b,d,m,AddressFrames.offset,AddressFrames.entry] at hs ⊢ <;> exact hs
  | consts | caller =>
    simp [function,a,b,d,m,AddressFrames.offset] at hs ⊢
    exact hs

/-- Entry, argument, result and machine policy for both routes. -/
def policy (v : Upstream) (p : V1.Sierra) (c : V1.Casm) (t : Cert) : Policy Input (Layout p c t) where
  source := model v
  args := args
  result := result
  exactResult := possible_iff
  image := image
  steps := steps
  offset := AddressFrames.offset
  function := Layout.function
  nominal l := abi p l.address l.hash l.consts l.main

/-- The two nominally different scalar helpers may receive identical cells.
Their entry coordinates distinguish them. -/
theorem distinct (l : Layout p c t) (x y : Input)
    (entry : (l.function x).entry = (l.function y).entry)
    (eq : (args x).flatten = (args y).flatten) : x = y := by
  obtain ⟨a,b,d,m⟩ := l.entries
  cases x <;> cases y <;> simp [args,AddressFrames.args,atCursor,field] at eq ⊢
  rename_i k u j w
  cases k <;> cases j <;> simp [Layout.function,a,b] at entry ⊢
  all_goals exact Fin.ext (congrArg Fin.val eq.2)

/-- One real call in the source caller. -/
structure Site where
  /-- Sierra statement. -/
  index : Nat
  /-- Source-selected entry and argument. -/
  input : Input
  /-- Cursor at this child entry, ignored for the nullary function. -/
  pointer : Felt

/-- Six exact caller arguments in evaluation order. -/
def calls : List Site :=
  [⟨33,.cast .address (HairyCairoSpec.Source.Addresses.raw 0x123),179⟩,
   ⟨37,.cast .address (HairyCairoSpec.Source.Addresses.raw (-1)),182⟩,
   ⟨41,.cast .address (HairyCairoSpec.Source.Addresses.raw limit),185⟩,
   ⟨45,.cast .hash (HairyCairoSpec.Source.Addresses.raw 0x456),188⟩,
   ⟨49,.cast .hash (HairyCairoSpec.Source.Addresses.raw (-5)),191⟩,⟨50,.consts,0⟩]

theorem positions : calls.map Site.index = AddressChecks.calls := rfl

/-- Exact call replay on this caller's memory, including cursor movement. -/
def Nested (v : Upstream) (md : Meta) (r : Report) (l : Layout p c t) (e : Site) : Prop :=
  DirectCall.Checked (policy v p c t) p c t md r l .caller e.index (l.function e.input)
    (atCursor e.pointer e.input) (resultAt e.pointer e.input)

/-- Required input and output groups for each open function. -/
def Domains (p : V1.Sierra) (f : SFunc) : Prop :=
  Automatic.inputDomains p f = some [TypedFlow.scalar .rc,TypedFlow.scalar .field] ∧
    (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1,1]

instance (p : V1.Sierra) (f : SFunc) : Decidable (Domains p f) := by unfold Domains;infer_instance

/-- All obligations, including the precise declaration and producer
evidence for each conversion and projection site. -/
structure Bound (v : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) where
  /-- Exact original source. -/
  legal : raw = text
  /-- Pinned release or verified native lowering. -/
  profile : t.upstream = v ∧ Release v p c
  /-- Empty gas ledger and exact certificate alignment amounts. -/
  ledger : md.gas = [] ∧ md.usages = [] ∧ AddressPlan.certified t
  /-- All original function and machine boundaries. -/
  layout : Layout p c t
  /-- All declarations, row signatures and successors. -/
  nominal : abi p layout.address layout.hash layout.consts layout.main
  /-- Receipt from the deterministic checker. -/
  report : Report
  /-- Whole-program semantic acceptance. -/
  accepted : Automatic.check p c t md = .ok report
  /-- Exact original sites of the two range obligations. -/
  complete : t.complete ∧ report.kernel ∧ report.uncertified = [] ∧ report.uses = required
  /-- Both return-free prefixes and actual compiled code of each open entry. -/
  ready : AddressLaw.Ready (annotOf p c t md report.envs)
  /-- The four input ABIs, including empty parameters for the literal helper. -/
  domains : Domains p layout.address ∧ Domains p layout.hash ∧
    Automatic.inputDomains p layout.consts = some [] ∧
    Automatic.inputDomains p layout.main = some [TypedFlow.scalar .rc]
  /-- Every remaining local operation. -/
  locals : AddressChecks.localProofs
    (Math.Coverage.rows p c t md (some ⟨report,Automatic.complete accepted⟩))
  /-- The two address checks and four actual projections. -/
  special : ∀ e ∈ AddressChecks.targets,
    AddressChecks.Site (p := p) (c := c) (t := t) (md := md) ⟨report,Automatic.complete accepted⟩ e
  /-- Every checked child execution on the caller's stack. -/
  nested : ∀ e ∈ calls, Nested v md report layout e
  /-- All source entries through the final RET. -/
  evidence : Evidence (policy v p c t) raw p c t md report layout

/-- Verify exact source, signatures, machine code and accounting. Successful
construction contains a total symbolic witness for both field arguments. -/
def validate (v : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert)
    (md : Meta) (release : Release v p c) : Except String (Bound v raw p c t md) := do
  let ⟨legal⟩ ← verify (raw = text) "source bytes"
  let ⟨profile⟩ ← verify (t.upstream = v) "artifact profile"
  let ⟨ledger⟩ ← verify (md.gas = [] ∧ md.usages = [] ∧ AddressPlan.certified t) "cost schedule"
  match fs : p.funcs with
  | [address,hash,consts,main] =>
    let ⟨entries⟩ ← verify (address.entry = 0 ∧ hash.entry = 11 ∧ consts.entry = 22 ∧ main.entry = 30)
      "entry statements"
    let ⟨pcs⟩ ← verify (t.entries = [some 0,some 33,some 66,some 71]) "entry points"
    let ⟨code⟩ ← verify (c.bytecode.toList = words ∧ c.hints = hints) "machine code or hints"
    let ⟨nominal⟩ ← verify (abi p address hash consts main) "nominal signature or body"
    let l : Layout p c t := ⟨address,hash,consts,main,fs,entries,pcs,code⟩
    let ⟨r,accepted⟩ ← Automatic.attach (Automatic.check p c t md)
    let ⟨all⟩ ← verify (t.complete ∧ r.kernel ∧ r.uncertified = [] ∧ r.uses = required)
      "unexpected proof scope"
    let ann := annotOf p c t md r.envs
    let ⟨ready⟩ ← verify (AddressLaw.Ready ann) "checked range sites"
    let ⟨arms⟩ ← verify (CompiledAddresses.Ready ann .address ∧ CompiledAddresses.Ready ann .hash)
      "range locations"
    let ⟨domains⟩ ← verify (Domains p address ∧ Domains p hash ∧
      Automatic.inputDomains p consts = some [] ∧
      Automatic.inputDomains p main = some [TypedFlow.scalar .rc]) "entry domains"
    let receipt : Math.LocalStore.Checked p c t md := ⟨r,Automatic.complete accepted⟩
    let ⟨locals⟩ ← verify (AddressChecks.localProofs (Math.Coverage.rows p c t md (some receipt)))
      "missing operation proof"
    let ⟨special⟩ ← each (AddressChecks.Site receipt) (AddressChecks.check receipt) AddressChecks.targets
    let d := policy v p c t
    let ⟨closed⟩ ← d.replay l .caller accepted (l.entry .caller)
    let ⟨constants⟩ ← d.replay l .consts accepted (l.entry .consts)
    let ⟨nested⟩ ← each (Nested v md r l) (fun e =>
      DirectCall.verify d p c t md r l .caller closed e.index (l.function e.input)
        (atCursor e.pointer e.input) (resultAt e.pointer e.input)) calls
    have defined : Defined (model v) raw :=
      ⟨⟨.caller⟩,legal,fun i => ⟨_,(possible_iff (v := v) (raw := raw) i _).mpr rfl⟩,fun _ h => h⟩
    have total : ∀ i, d.Ran p c t md r l i := by
      intro i
      cases i with
      | cast k x =>
        cases k with
        | address =>
          have entry : (address,some 0) ∈ p.funcs.zip t.entries := by rw [fs,pcs];simp
          exact ⟨_,CompiledAddresses.execution accepted .address entry code.1 arms.1
            domains.1.1 domains.1.2 x⟩
        | hash =>
          have entry : (hash,some 33) ∈ p.funcs.zip t.entries := by rw [fs,pcs];simp
          exact ⟨_,CompiledAddresses.execution accepted .hash entry code.1 arms.2
            domains.2.1.1 domains.2.1.2 x⟩
      | consts => exact constants
      | caller => exact closed
    return ⟨legal,⟨profile,release⟩,ledger,l,nominal,r,accepted,all,ready,domains,
      locals,special,nested,defined,nominal,total⟩
  | _ => throw "entry count"

/-- A reference translation must present the target release. -/
def bind (v : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) :
    Except String (Bound v raw p c t md) :=
  if label : c.upstream = some v then validate v raw p c t md (.pinned label)
  else .error "artifact profile"

/-- A native translation needs metered LIR replay for this exact Sierra image. -/
def bindNative (v : Upstream) (raw : ByteArray) (c : V1.Casm) (t : Cert) (md : Meta)
    {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (checked : LirSierra.check l s w lh sh = .ok tr) :
    Except String (Bound v raw tr.target c t md) :=
  if pin : tr.source.upstream = v ∧ tr.source.metered = true ∧ c.upstream = none then
    validate v raw tr.target c t md (.placed checked rfl pin.1 pin.2.1 pin.2.2)
  else .error "artifact profile"

/-- Agreement on the full domain of the four entries. -/
def paired (ref : Bound v raw p c t md)
    {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (h : LirSierra.check l s k lh sh = .ok tr) (code : V1.Casm) (receipt : Cert) (m : Meta) :
    let q := policy v tr.target code receipt
    Except String {b : Bound v raw tr.target code receipt m //
      (∀ H,Preserves (model v) (q.lowered tr m H) raw b.layout) ∧
      Preserves ((policy v p c t).machine p c t md ref.report)
        (q.machine tr.target code receipt m b.report) ref.layout b.layout} := do
  let b ← bindNative v raw code receipt m h
  return ⟨b,b.evidence.lowered h,ref.evidence.preserves.parallel b.evidence.preserves⟩

end HairyCairoChecker.Source.Addresses
