import HairyCairoChecker.Source.CompiledConversions
import HairyCairoChecker.Source.ConversionLaw
import HairyCairoChecker.Source.ConversionPlan
import HairyCairoChecker.Source.DirectCall
import HairyCairoChecker.SierraCasm.EntryRuns
import HairyCairoChecker.Math.Coverage

/-! # Complete source preservation for conversions

The open helper ranges over all unsigned 128-bit inputs. Its proof
constructs a complete execution symbolically. The closed caller has a
single replay with a nested call on the source operand. Both entries
use the same three-cell range segment in their respective images.
-/

namespace HairyCairoChecker.Source.Conversions

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Source V1 ProgramProof
open HairyCairoSpec.Source.Conversions
open ConversionFrames (words hints body field field_val)

/-- The range pointer is the first implicit argument. -/
abbrev args := ConversionFrames.args

/-- Source payload together with the advanced pointer. -/
abbrev result := ConversionFrames.result

/-- Program image and the complete stack and range frame. -/
abbrev image := ConversionFrames.image

/-- Number of steps to the outer RET. -/
abbrev steps := ConversionFrames.steps

/-- The nominal ABI includes both ordered statement sequences. -/
abbrev abi := ConversionPlan.abi

/-- The only external use sites in order. -/
def required : ScopeUses := [(1,.range_check),(13,.range_check),(25,.range_check)]

private def observable (i : Input) (vs : List Sierra.Value) :=
  ∃ xs, HairyCairoSpec.Source.Conversions.Returns i xs ∧
    vs = [[Felt.ofNat' (147 + i.checks.length)],xs.map Felt.ofNat']

/-- The source semantics are determined by unsigned interval membership,
the original call argument and the three unwrap defaults. -/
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

theorem distinct (x y : Input) (eq : (args x).flatten = (args y).flatten) : x = y := by
  cases x <;> cases y <;> simp only [args,ConversionFrames.args,List.flatten_cons,List.flatten_nil,
    List.cons_append,List.nil_append,List.cons.injEq,reduceCtorEq,
    Input.helper.injEq,true_and,and_true] at eq ⊢
  · exact Fin.ext ((field_val _).symm.trans ((congrArg Fin.val eq).trans (field_val _)))
  all_goals first | contradiction | rfl

/-- Only two compiled functions in this precise order are accepted. -/
structure Layout (p : V1.Sierra) (c : V1.Casm) (t : Cert) where
  /-- Arbitrary legal source input. -/
  helper : SFunc
  /-- Closed caller. -/
  main : SFunc
  /-- No unaudited entries. -/
  funcs : p.funcs = [helper,main]
  /-- Original Sierra entry coordinates. -/
  entries : helper.entry = 0 ∧ main.entry = 41
  /-- Certified offsets in the same order. -/
  pcs : t.entries = [some 0,some 78]
  /-- Signed words and hint text on both routes. -/
  code : c.bytecode.toList = words ∧ c.hints = hints

variable {v : Upstream} {raw : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

/-- Select the actual function for each source input. -/
def Layout.function (l : Layout p c t) : Input → SFunc
  | .helper _ => l.helper
  | .caller => l.main

theorem Layout.entry (l : Layout p c t) (i : Input) {e : Nat}
    (h : (l.function i,some e) ∈ p.funcs.zip t.entries) : e = ConversionFrames.offset i := by
  obtain ⟨a,b⟩ := l.entries
  have fg : l.helper ≠ l.main := fun eq => by rw [eq] at a; omega
  rw [l.funcs,l.pcs] at h
  cases i <;> simp [function,ConversionFrames.offset,fg,Ne.symm fg] at h ⊢ <;> exact h

/-- Program policy shared by abstract semantics and both actual backends. -/
def policy (v : Upstream) (p : V1.Sierra) (c : V1.Casm) (t : Cert) : Policy Input (Layout p c t) where
  source := model v
  args := args
  result := result
  exactResult := possible_iff
  image := image
  steps := steps
  offset := ConversionFrames.offset
  function := Layout.function
  nominal l := abi v p l.helper l.main

/-- No skipped local statement. Only the designated direct call is
proved by a nested execution instead of a standalone specialization. -/
def localProofs (rows : List Math.Coverage.Row) : Bool :=
  (List.range rows.length).all fun i => i == 44 || rows[i]?.any Math.Coverage.Row.covered

/-- The whole-artifact obligations used to construct the translation. -/
structure Bound (v : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) where
  /-- Byte-exact source. -/
  legal : raw = text
  /-- Pinned reference or placed native replay. -/
  profile : t.upstream = v ∧ Release v p c
  /-- Exactly the non-gas mode of the ordinary checked solver. -/
  ledger : md.gas = [] ∧ md.usages = []
  /-- Complete original functions and boundaries. -/
  layout : Layout p c t
  /-- Every statement and declaration. -/
  nominal : abi v p layout.helper layout.main
  /-- Typed report. -/
  report : Report
  /-- Kernel and automatic evaluator accepted this artifact. -/
  accepted : Automatic.check p c t md = .ok report
  /-- Range checks at the three actual narrowing sites. -/
  complete : t.complete ∧ report.kernel ∧ report.uncertified = [] ∧ report.uses = required
  /-- The complete RC schedule on the helper. -/
  ready : body.ready (annotOf p c t md report.envs)
  /-- Actual narrowing sites and return-free prefixes of the two entry points. -/
  ranges : ConversionLaw.Ready (annotOf p c t md report.envs)
  /-- RangeCheck followed by a full u128. -/
  inputs : Automatic.inputDomains p layout.helper =
    some [TypedFlow.scalar .rc,TypedFlow.scalar (.word 128)]
  /-- The caller admits precisely the implicit builtin pointer. -/
  callerInput : Automatic.inputDomains p layout.main = some [TypedFlow.scalar .rc]
  /-- Exactly one pointer and seven payload cells at the helper. -/
  outputs : (Automatic.outputDomains p layout.helper).map (·.map (·.cells.length)) = some [1,7]
  /-- Exact coverage of all non-call operations. -/
  locals : localProofs (Math.Coverage.rows p c t md (some ⟨report,Automatic.complete accepted⟩))
  /-- The child is checked on the caller's own frame and memory. -/
  nested : DirectCall.Checked (policy v p c t) p c t md report layout .caller 44 layout.helper
    (args (.helper sample)) (result (.helper sample))
  /-- Honest execution and preservation for every source invocation. -/
  evidence : Evidence (policy v p c t) raw p c t md report layout

/-- The checked solver supplies no gas amounts. ProgramProof.metered
also requires zero alignment metadata at every branch. -/
def validate (v : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert)
    (md : Meta) (release : Release v p c) : Except String (Bound v raw p c t md) := do
  let ⟨legal⟩ ← verify (raw = text) "source bytes"
  let ⟨profile⟩ ← verify (t.upstream = v) "artifact profile"
  let ⟨ledger⟩ ← verify (md.gas = [] ∧ md.usages = []) "unexpected gas"
  match fs : p.funcs with
  | [helper,main] =>
    let ⟨entries⟩ ← verify (helper.entry = 0 ∧ main.entry = 41) "entry statements"
    let ⟨pcs⟩ ← verify (t.entries = [some 0,some 78]) "entry points"
    let ⟨code⟩ ← verify (c.bytecode.toList = words ∧ c.hints = hints) "machine code or hints"
    let ⟨nominal⟩ ← verify (abi v p helper main) "nominal signature or body"
    let l : Layout p c t := ⟨helper,main,fs,entries,pcs,code⟩
    let ⟨r,accepted⟩ ← Automatic.attach (Automatic.check p c t md)
    let ⟨all⟩ ← verify (t.complete ∧ r.kernel ∧ r.uncertified = [] ∧ r.uses = required)
      "unexpected proof scope"
    let ⟨ready⟩ ← verify (body.ready (annotOf p c t md r.envs)) "range locations"
    let ⟨ranges⟩ ← verify (ConversionLaw.Ready (annotOf p c t md r.envs)) "checked range sites"
    let ⟨ins⟩ ← verify (Automatic.inputDomains p helper =
      some [TypedFlow.scalar .rc,TypedFlow.scalar (.word 128)]) "helper arguments"
    let ⟨callerInput⟩ ← verify (Automatic.inputDomains p main = some [TypedFlow.scalar .rc])
      "caller arguments"
    let ⟨outs⟩ ← verify ((Automatic.outputDomains p helper).map (·.map (·.cells.length)) =
      some [1,7]) "helper result grouping"
    let ⟨locals⟩ ← verify
      (localProofs (Math.Coverage.rows p c t md (some ⟨r,Automatic.complete accepted⟩)))
      "missing operation proof"
    let d := policy v p c t
    let ⟨closed⟩ ← d.replay l .caller accepted (l.entry .caller)
    let ⟨nested⟩ ← DirectCall.verify d p c t md r l .caller closed 44 helper
      (args (.helper sample)) (result (.helper sample))
    have defined : Defined (model v) raw :=
      ⟨⟨.caller⟩,legal,fun i => ⟨_,(possible_iff (v := v) (raw := raw) i _).mpr rfl⟩,fun _ h => h⟩
    have total : ∀ i, d.Ran p c t md r l i := by
      intro i
      cases i with
      | helper x =>
        have entry : (helper,some 0) ∈ p.funcs.zip t.entries := by rw [fs,pcs]; simp
        exact ⟨_,CompiledConversions.execution accepted entry code.1 ready ins outs x⟩
      | caller => exact closed
    return ⟨legal,⟨profile,release⟩,ledger,l,nominal,r,accepted,all,ready,ranges,ins,callerInput,outs,
      locals,nested,defined,nominal,total⟩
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

/-- Agreement on the full domain of the open helper as well as main. -/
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

/-- The three narrowing sites are the complete set of external obligations. -/
theorem Bound.obligations (b : Bound v raw p c t md) :
    obligationsFor p c t md b.report.envs = required ∧
    b.report.scopes = [("range_check",3)] := by
  obtain ⟨ok,full⟩ := checkComplete_ok (Automatic.complete b.accepted)
  refine ⟨(check_obligations ok full).symm.trans b.complete.2.2.2,?_⟩
  rw [Report.scopes,b.complete.2.2.2]
  rfl

/-- Both entry points have total execution witnesses. -/
theorem Bound.entries (b : Bound v raw p c t md) :
    EntryRuns.Covered p c t md b.report .deterministic := by
  intro f hf
  rw [b.layout.funcs] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · obtain ⟨_,exec⟩ := b.evidence.execution (.helper 0)
    exact ⟨_,_,_,_,_,_,EntryRuns.deterministic exec⟩
  · obtain ⟨_,exec⟩ := b.evidence.execution .caller
    exact ⟨_,_,_,_,_,_,EntryRuns.deterministic exec⟩

/-- Sierra safety and agreement for every invocation context. -/
theorem Bound.sierra (b : Bound v raw p c t md) (H : Sierra.RunContext) :
    Preserves (model v) ((policy v p c t).sierra p md H) raw b.layout :=
  b.evidence.sierra H

/-- The same statement for the actual metered native lowering. -/
theorem Bound.lowered {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (b : Bound v raw tr.target c t md) (replay : LirSierra.check l s k lh sh = .ok tr)
    (H : Sierra.RunContext) :
    Preserves (model v) ((policy v tr.target c t).lowered tr md H) raw b.layout :=
  b.evidence.lowered replay H

/-- The returning-image quantifier includes arbitrary permitted memory witnesses. -/
abbrev Bound.machine (b : Bound v raw p c t md) :=
  (policy v p c t).machine p c t md b.report

theorem Bound.preserves (b : Bound v raw p c t md) :
    Preserves (model v) b.machine raw b.layout :=
  b.evidence.preserves

theorem Bound.exact_return (b : Bound v raw p c t md) (i : Input) (vs : List Sierra.Value) :
    b.machine.possible b.layout i vs ↔ vs = result i :=
  (b.preserves.possible_iff i vs).trans (possible_iff i vs)

theorem Bound.exact_execution (b : Bound v raw p c t md) (i : Input)
    (o : Option (List Sierra.Value)) :
    b.machine.honest b.layout i o ↔ o = some (result i) := by
  rw [b.preserves.honest_iff]
  simp only [possible_iff, exists_eq_right]

/-- Agreement is independent of sparse IDs, producer and target release. -/
theorem Bound.compatible {w : Upstream} {other : V1.Sierra} {code : V1.Casm} {cert : Cert} {m : Meta}
    (left : Bound v raw p c t md) (right : Bound w raw other code cert m) :
    Preserves left.machine right.machine left.layout right.layout :=
  left.preserves.parallel right.preserves

/-- Every normal ABI input, retaining the physical range-check address. -/
def atCursor (rc : Felt) : Input → List Sierra.Value
  | .helper x => [[rc],[field x]]
  | .caller => [[rc]]

/-- All three cells are forced in the memory of any returning execution
starting with the indicated range cursor, including the nested call. -/
theorem Bound.range_values (b : Bound v raw p c t md) (i : Input) (rc : Felt)
    {mem : HairyCairoSpec.Casm.Memory} {base : Nat} {s u : HairyCairoSpec.Casm.Registers}
    (run : Automatic.Run p c t md b.report (b.layout.function i) (atCursor rc i) mem base s u) :
    ConversionLaw.readCells mem rc = some i.checks := by
  obtain ⟨e,entry,here⟩ := run.entry
  rw [b.layout.entry i entry] at here
  cases i with
  | helper x => exact ConversionLaw.helper x b.layout.code.1 b.ranges run here
  | caller => exact ConversionLaw.caller b.layout.code.1 b.ranges run here

/-- All permitted returning memories for this source invocation have the
specified stack and physical builtin cells, in the same execution. -/
theorem Bound.returning (b : Bound v raw p c t md) (i : Input)
    {mem : HairyCairoSpec.Casm.Memory} {base : Nat} {s u : HairyCairoSpec.Casm.Registers}
    (run : Automatic.Run p c t md b.report (b.layout.function i) (args i) mem base s u) :
    (stackRef (result i).flatten.length).eval mem u = some (result i).flatten ∧
    ConversionLaw.readCells mem 147 = some i.checks := by
  obtain ⟨_,exec⟩ := b.evidence.execution i
  refine ⟨(Automatic.check_evaluated_sound b.accepted exec.evaluated run).1,?_⟩
  apply b.range_values i 147
  cases i <;> exact run

set_option maxRecDepth 8192 in
/-- Both complete frames contain exactly the specified range cells at
three adjacent addresses, all below the ordinary 128-bit bound. -/
theorem Bound.cells (b : Bound v raw p c t md) (i : Input) :
    ((List.range 3).mapM fun j => ((image c i)[147+j]?).map Fin.val) = some i.checks ∧
    ∀ n ∈ i.checks, n < 2^128 := by
  refine ⟨?_,range i⟩
  cases i with
  | helper x => exact CompiledConversions.cells b.layout.code.1 x
  | caller =>
    unfold image ConversionFrames.image
    rw [b.layout.code.1]
    rfl

/-- The same concrete run realizes both observables and executes the
final RET. At the open entry this holds for every unsigned 128-bit input. -/
theorem Bound.composed (b : Bound v raw p c t md) (i : Input) :
    let mem := Automatic.memoryAt (image c i)
    let start := Automatic.start c (ConversionFrames.offset i) (args i)
    ∃ u, Automatic.Execution p c t md (b.layout.function i) (args i) (image c i)
        (steps i) (result i) b.report (ConversionFrames.offset i) u ∧
      HairyCairoSpec.Casm.Run mem (steps i + 1) start (Automatic.exit u) ∧
      (stackRef (result i).flatten.length).eval mem u = some (result i).flatten ∧
      ConversionLaw.readCells mem 147 = some i.checks := by
  obtain ⟨u,exec⟩ := b.evidence.execution i
  exact ⟨u,exec,Automatic.finish exec.stepsToReturn exec.last,b.returning i exec.machine⟩

/-- There are no other legal inputs to the emitted entries. The implicit
cursor can be any field element, and the source operand any u128. -/
theorem Bound.all_inputs (b : Bound v raw p c t md) (f : SFunc) (xs : List Sierra.Value) :
    (f ∈ p.funcs ∧ Automatic.Admissible p f xs) ↔
      ∃ i rc, f = b.layout.function i ∧ xs = atCursor rc i := by
  constructor
  · rintro ⟨hf,ts,domain,typed⟩
    rw [b.layout.funcs] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · rw [b.inputs,Option.some.injEq] at domain
      subst ts
      obtain ⟨rc,_,rfl,_,rest⟩ := TypedFlow.takeCell typed
      obtain ⟨x,_,rfl,ok,more⟩ := TypedFlow.takeCell rest
      cases more
      let operand : Word := ⟨x.val,ok⟩
      have eq : field operand = x := Fin.ext (field_val operand)
      exact ⟨.helper operand,rc,rfl,by rw [atCursor,eq]⟩
    · rw [b.callerInput,Option.some.injEq] at domain
      subst ts
      obtain ⟨rc,_,rfl,_,rest⟩ := TypedFlow.takeCell typed
      cases rest
      exact ⟨.caller,rc,rfl,rfl⟩
  · rintro ⟨i,rc,rfl,rfl⟩
    constructor
    · rw [b.layout.funcs]
      cases i <;> simp [Layout.function]
    · cases i with
      | caller => exact ⟨_,b.callerInput,.cons (.cons trivial .nil) .nil⟩
      | helper x =>
        have small : (field x).val < 2^128 := by rw [field_val]; exact x.isLt
        exact ⟨_,b.inputs,.cons (.cons trivial .nil) (.cons (.cons small .nil) .nil)⟩

end HairyCairoChecker.Source.Conversions
