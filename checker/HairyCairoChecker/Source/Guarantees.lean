import HairyCairoChecker.Source.GuaranteeFrames
import HairyCairoChecker.Source.CallerLaw

/-! # Total translation of the three bounded_guarantees entries

Finite replay discharges every signed input and the nested caller. The
open split instead uses a symbolic construction for all 2^128 inputs.
Every returning split and caller is also constrained by the physical range cells.
-/

namespace HairyCairoChecker.Source.GuaranteeProof

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Source HairyCairoSpec.Refine
open HairyCairoChecker.V1 ProgramProof GuaranteeSource

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}
  {version : Upstream} {bytes : ByteArray}

/-- The source's power-indexed digits and the machine's four quotients agree. -/
theorem split_cells (x : Word) : SplitLaw.cells x.val = (Call.split x).rangeCells := by
  change _ = ([x.val / 1 % 2^32, x.val / 2^32 % 2^32,
    x.val / 2^64 % 2^32, x.val / 2^96 % 2^32].flatMap fun n => [n, n + (2^128 - 2^32)])
  rw [Nat.div_one]
  rfl

/-- Signed source results are recoverable from the actual encoded cells. -/
theorem signed_exact (i : Call) : (i.values.map Felt.ofInt).map Sierra.asInt = i.values := by
  cases i with
  | zero j =>
    have h : -5 ≤ signed j ∧ signed j ≤ 5 := (signed_iff _).mp ⟨j,rfl⟩
    simp only [Call.values, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    apply Sierra.asInt_ofInt <;> unfold zeroTest <;> split <;> omega
  | split => rfl
  | caller => decide

private theorem openSplit (v : Upstream) (l : Layout p c cert)
    (accepted : Automatic.check p c cert md = .ok r)
    (ok : CompiledSplit.ValidLayout p c cert md r l.split)
    (ins : Automatic.inputDomains p l.split =
      some [TypedFlow.scalar .rc, TypedFlow.scalar (.word 128)])
    (outs : (Automatic.outputDomains p l.split).map (·.map (·.cells.length)) = some [1])
    (x : Word) : (policy v p c cert).Ran p c cert md r l (.split x) := by
  have small : (Felt.ofNat' x.val).val < 2^128 := by rw [split_input]; exact x.isLt
  have adm : Automatic.Admissible p l.split (CompiledSplit.inputs x) :=
    ⟨_, ins, .cons (.cons trivial .nil) (.cons (.cons small .nil) .nil)⟩
  have run := CompiledSplit.execute ok x
  have eval := (Automatic.evaluate_iff_stack (vs := [[90]]) accepted adm run.1 outs).mpr run.2.2
  exact ⟨_, CompiledSplit.execution ok x accepted eval⟩

/-- Evidence for the entire program under the selected release. -/
structure Bound (v : Upstream) (raw : ByteArray) (program : V1.Sierra)
    (code : V1.Casm) (receipt : Cert) (metadata : Meta) where
  /-- Profile of the actual CASM or the verified native LIR. -/
  profile : receipt.upstream = v ∧ Release v program code
  /-- Exact function list, machine words, hints, and entry points. -/
  layout : Layout program code receipt
  /-- Whole-program semantic typing report. -/
  report : Report
  /-- Validated offsets and verifier annotations of the open split. -/
  ready : CompiledSplit.ValidLayout program code receipt metadata report layout.split
  /-- The caller cannot return early during either of its two split calls. -/
  calls : CallerLaw.ready (annotOf program code receipt metadata report.envs)
  /-- Honest execution and agreement with the independent source meaning. -/
  evidence : Evidence (policy v program code receipt) raw program code receipt metadata report layout

/-- Every returning trace has the prescribed range cells for the original word,
at any frame location and for any incoming pointer. -/
theorem Bound.split (b : Bound version bytes p c cert md) (x : Word)
    {mem : Memory} {base : Nat} {s t : Registers} {rc : Felt}
    (run : Automatic.Run p c cert md b.report b.layout.split [[rc],[Felt.ofNat' x.val]] mem base s t) :
    SplitLaw.readCells mem rc = some (Call.split x).rangeCells := by
  obtain ⟨e, he, pc⟩ := run.entry
  have off : e = 7 := b.layout.entry (.split x) he
  rw [off] at pc
  have h := (SplitLaw.runs b.ready run pc).range
  rwa [split_input, split_cells] at h

/-- The two nested split calls have the prescribed physical cells even when
the witness, initial pointer and machine frame differ from our construction. -/
theorem Bound.caller (b : Bound version bytes p c cert md)
    {mem : Memory} {base : Nat} {s t : Registers} {rc : Felt}
    (run : Automatic.Run p c cert md b.report b.layout.main [[rc]] mem base s t) :
    CallerLaw.readCells mem rc = some Call.caller.rangeCells := by
  obtain ⟨e, he, pc⟩ := run.entry
  have off : e = 37 := b.layout.entry .caller he
  rw [off] at pc
  have ok := b.ready
  simp only [CompiledSplit.ValidLayout, Bool.and_eq_true] at ok
  exact CallerLaw.runs b.layout.code.1 ok.2 b.calls run pc

/-- The actual constructed caller uses a contiguous, nonwrapping segment. -/
theorem Bound.callerCells (b : Bound version bytes p c cert md) :
    ((List.range 16).mapM fun j =>
      (Automatic.memoryAt (image c .caller) (118 + j)).map Fin.val) =
      some Call.caller.rangeCells := by
  obtain ⟨_, exec⟩ := b.evidence.execution .caller
  have h := b.caller (rc := 118) exec.machine
  rw [CallerLaw.contiguous _ 118 (by decide)] at h
  exact h

/-- Check the original program using independently established release evidence. -/
def validate (v : Upstream) (raw : ByteArray) (program : V1.Sierra)
    (code : V1.Casm) (receipt : Cert) (metadata : Meta) (release : Release v program code) :
    Except String (Bound v raw program code receipt metadata) := do
  let ⟨legal⟩ ← verify (raw = text (v == .cairo222)) "source bytes"
  let ⟨pin⟩ ← verify (receipt.upstream = v) "artifact profile"
  match fs : program.funcs with
  | [z,f,g] =>
    let _ ← verify ([z.id,f.id,g.id].Nodup) "function ids"
    let ⟨entries⟩ ← verify (z.entry = 0 ∧ f.entry = 10 ∧ g.entry = 17) "entry statements"
    let ⟨pcs⟩ ← verify (receipt.entries = [some 0, some 7, some 37]) "entry points"
    let ⟨word⟩ ← verify (code.bytecode.toList = CompiledSplit.words ∧ code.hints = hints)
      "machine code or hints"
    let ⟨nominal⟩ ← verify (abi program z f g) "nominal signature"
    let l : Layout program code receipt := ⟨z,f,g,fs,entries,pcs,word⟩
    let ⟨r, accepted⟩ ← Automatic.attach (Automatic.check program code receipt metadata)
    let ⟨ok⟩ ← verify (CompiledSplit.ValidLayout program code receipt metadata r f) "split layout"
    let ⟨calls⟩ ← verify (CallerLaw.ready (annotOf program code receipt metadata r.envs)) "caller layout"
    let ⟨ins⟩ ← verify (Automatic.inputDomains program f =
      some [TypedFlow.scalar .rc, TypedFlow.scalar (.word 128)]) "split arguments"
    let ⟨outs⟩ ← verify ((Automatic.outputDomains program f).map (·.map (·.cells.length)) =
      some [1]) "split return"
    let d := policy v program code receipt
    let ⟨signed⟩ ← each (fun i : Fin 11 => d.Ran program code receipt metadata r l (.zero i))
      (fun i => d.replay l (.zero i) accepted (l.entry (.zero i))) (List.finRange 11)
    let ⟨closed⟩ ← d.replay l .caller accepted (l.entry .caller)
    have defined : Defined (model v) raw :=
      ⟨⟨.caller⟩, legal, fun _ => ⟨_, rfl⟩, fun _ h => Option.some_ne_none _ (Eq.symm h)⟩
    have total : ∀ i, d.Ran program code receipt metadata r l i := by
      intro i
      cases i with
      | zero k => exact signed k (by simp)
      | split x => exact openSplit v l accepted ok ins outs x
      | caller => exact closed
    return ⟨⟨pin, release⟩, l, r, ok, calls, defined, nominal, total⟩
  | _ => throw "function count"

/-- Check reference CASM for the verifier-selected profile. -/
def bind (v : Upstream) (raw : ByteArray) (program : V1.Sierra)
    (code : V1.Casm) (receipt : Cert) (metadata : Meta) :
    Except String (Bound v raw program code receipt metadata) :=
  if label : code.upstream = some v then validate v raw program code receipt metadata (.pinned label)
  else .error "artifact profile"

/-- Check a native translation only with the identical, metered LIR replay. -/
def bindNative (v : Upstream) (raw : ByteArray) (code : V1.Casm)
    (receipt : Cert) (metadata : Meta) {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (checked : LirSierra.check l s w lh sh = .ok tr) :
    Except String (Bound v raw tr.target code receipt metadata) :=
  if pin : tr.source.upstream = v ∧ tr.source.metered = true ∧ code.upstream = none then
    validate v raw tr.target code receipt metadata (.placed checked rfl pin.1 pin.2.1 pin.2.2)
  else .error "artifact profile"

/-- The native target must realize the very same source as the pinned translation.
The proof also covers the placed LIR at all three entries, under every execution context. -/
def paired (ref : Bound version bytes p c cert md)
    {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (h : LirSierra.check l s k lh sh = .ok tr) (code : V1.Casm) (receipt : Cert) (m : Meta) :
    let q := policy version tr.target code receipt
    Except String {b : Bound version bytes tr.target code receipt m //
      (∀ H, Preserves (model version) (q.lowered tr m H) bytes b.layout) ∧
      Preserves ((policy version p c cert).machine p c cert md ref.report)
        (q.machine tr.target code receipt m b.report) ref.layout b.layout} := do
  let b ← bindNative version bytes code receipt m h
  return ⟨b, b.evidence.lowered h, ref.evidence.preserves.parallel b.evidence.preserves⟩

end HairyCairoChecker.Source.GuaranteeProof
