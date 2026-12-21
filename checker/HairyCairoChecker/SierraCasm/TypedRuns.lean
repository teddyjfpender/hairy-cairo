import HairyCairoChecker.Source.ProgramProof

/-! # Realized deterministic Sierra entries

The whole artifact is checked once. Every supplied call then has its own
verified VM trace, grouped ABI arguments and unique strict Sierra result.
Entry coverage is existential per function. No claim about constructing
traces for other inputs or about source elaboration is made here.
-/

namespace HairyCairoChecker.V1.TypedRuns

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoChecker.Source.ProgramProof

/-- Untrusted invocation and complete machine observation. -/
structure Trial where
  /-- Position in the ordered function and entry tables. -/
  index : Nat
  /-- Sierra function identifier, independent of the table position. -/
  fid : Nat
  /-- Entry statement in Sierra. -/
  sierra : Nat
  /-- Certified entry offset in machine words. -/
  entry : Nat
  /-- Complete input tuple including builtin pointers. -/
  args : List Sierra.Value
  /-- Complete expected output tuple, retaining zero-width values. -/
  results : List Sierra.Value
  /-- Total memory with zero default. -/
  image : Array Felt
  /-- Number of instructions before the top-level return. -/
  steps : Nat
  /-- Returning frame immediately before RET. -/
  stop : Registers
  deriving DecidableEq

/-- Alternative memory images of the same call do not add input coverage. -/
def Trial.key (w : Trial) := (w.index, w.args)

/-- The exact row, entry, ABI and complete execution, including the final RET. -/
structure Realized (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (w : Trial) (f : SFunc) : Prop where
  /-- No lookup by debug names or the first entry of matching shape. -/
  selected : p.funcs[w.index]? = some f
  /-- Match the declared function id. -/
  functionId : f.id = w.fid
  /-- Match its entry statement. -/
  statement : f.entry = w.sierra
  /-- Match the offset at this very position in the certificate. -/
  offset : cert.entries[w.index]? = some (some w.entry)
  /-- Declaration-order groups for all parameters. -/
  parameters : p.sizesOf (f.params.map Prod.snd) = .ok (w.args.map List.length)
  /-- Declaration-order groups for all results. -/
  returns : p.sizesOf f.rets = .ok (w.results.map List.length)
  /-- The strict evaluator and machine agree on the advertised values. -/
  execution : Automatic.Execution p c cert md f w.args w.image w.steps w.results r w.entry w.stop

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
  {w : Trial} {f : SFunc} {rows : List Trial}

/-- Check every value group against the nominal signature, including zero-width values. -/
def widths (p : Sierra) (ids : List Nat) (values : List Sierra.Value) :
    Except String (PLift (p.sizesOf ids = .ok (values.map List.length))) := do
  match h : p.sizesOf ids with
  | .error i => throw s!"OBL-TYPED-RUN: unknown size for type {i}"
  | .ok ns =>
    let ⟨same⟩ ← verify (ns = values.map List.length) "OBL-TYPED-RUN: ABI widths"
    return ⟨h.trans (congrArg Except.ok same)⟩

/-- Replay against a single, already checked artifact. The proof of acceptance
is required even when this function is used outside a batch. -/
def checkOne (accepted : Automatic.check p c cert md = .ok r) (w : Trial) :
    Except String (PLift (∃ f, Realized p c cert md r w f)) := do
  let some ⟨f, h⟩ := (p.funcs[w.index]?).attach | throw "OBL-TYPED-RUN: function index"
  let ⟨ids⟩ ← verify (f.id = w.fid ∧ f.entry = w.sierra ∧
    cert.entries[w.index]? = some (some w.entry)) "OBL-TYPED-RUN: entry identity"
  let ⟨params⟩ ← widths p (f.params.map Prod.snd) w.args
  let ⟨returns⟩ ← widths p f.rets w.results
  let ⟨vs, eval⟩ ← Automatic.attach (Automatic.evaluate p md f w.args)
  let ⟨out⟩ ← verify (vs = w.results) "OBL-TYPED-RUN: strict return"
  let ⟨(e,t), run⟩ ← Automatic.machineRun p c cert md f w.image w.steps w.args r
  let ⟨registers⟩ ← verify (e = w.entry ∧ t = w.stop) "OBL-TYPED-RUN: register claim"
  return ⟨by
    change Automatic.Machine p c cert md f w.args w.image w.steps r e t at run
    rw [registers.1, registers.2] at run
    rw [out] at eval
    exact ⟨f, h, ids.1, ids.2.1, ids.2.2, params, returns, accepted, eval,
      run.entry, run.run, run.path, (Automatic.check_evaluated_sound accepted eval run.run).1,
      run.ret, run.frame, run.pc, run.last⟩⟩

/-- All rows must pass, and every declared entry must occur at least once. -/
structure Batch (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (rows : List Trial) : Prop where
  /-- Native CASM needs a checked metered LIR translation of this target. -/
  release : Release cert.upstream p c
  /-- The full deterministic backend proof. -/
  accepted : Automatic.check p c cert md = .ok r
  /-- Prevent count inflation by resubmitting a previous call. -/
  distinct : (rows.map Trial.key).Nodup
  /-- No helper or entry can be omitted. -/
  covered : ∀ i < p.funcs.length, ∃ w ∈ rows, w.index = i
  /-- No unrelated or failing row can be hidden by one valid example. -/
  every : ∀ w ∈ rows, ∃ f, Realized p c cert md r w f

/-- Check the invocation set independently of the expensive machine traces. -/
def checkCoverage (p : Sierra) (rows : List Trial) :
    Except String (PLift ((rows.map Trial.key).Nodup ∧
      ∀ i < p.funcs.length, ∃ w ∈ rows, w.index = i)) := do
  let ⟨distinct⟩ ← verify (rows.map Trial.key).Nodup "OBL-TYPED-RUN: duplicate call"
  let ⟨all⟩ ← verify ((List.range p.funcs.length).all fun i =>
    rows.any (fun w => w.index == i)) "OBL-TYPED-RUN: omitted entry"
  return ⟨by
    refine ⟨distinct, fun i hi => ?_⟩
    obtain ⟨v, hv, ix⟩ := List.any_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    exact ⟨v, hv, beq_iff_eq.mp ix⟩⟩

/-- Produce evidence for precisely the input list, preserving its order and grouping. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (release : Release cert.upstream p c) (rows : List Trial) :
    Except String {r // Batch p c cert md r rows} := do
  let ⟨shape⟩ ← checkCoverage p rows
  let ⟨r, accepted⟩ ← Automatic.attach (Automatic.check p c cert md)
  let ⟨traces⟩ ← each (fun w => ∃ f, Realized p c cert md r w f) (checkOne accepted) rows
  return ⟨r, release, accepted, shape.1, shape.2, traces⟩

/-- Every function has an actual checked invocation. -/
theorem Batch.total (b : Batch p c cert md r rows) (hf : f ∈ p.funcs) :
    ∃ w ∈ rows, Realized p c cert md r w f := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨w, hw, eq⟩ := b.covered i (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨g, trace⟩ := b.every w hw
  have same := trace.selected
  rw [eq, hi] at same
  cases same
  exact ⟨w, hw, trace⟩

/-- The witness realizes the exact grouped Sierra result in every context.
The stack is observed before RET restores the caller's saved registers. -/
theorem Realized.total (a : Realized p c cert md r w f) :
    let mem := Automatic.memoryAt w.image
    let start := Automatic.start c w.entry w.args
    let V := Refine.Env.ofList (f.params.map Prod.fst) w.args
    (paramCells w.args.flatten.length).eval mem start = some w.args.flatten ∧
    HairyCairoSpec.Casm.Run mem (w.steps + 1) start (Automatic.exit w.stop) ∧
    (stackRef w.results.flatten.length).eval mem w.stop = some w.results.flatten ∧
    ∀ H, Automatic.Admissible p f w.args ∧
      ¬ IllTyped (strictMeaning p md) H f.entry V ∧
      ∀ vs, Returns (strictMeaning p md) H f.entry V vs ↔ vs = w.results := by
  have x := a.execution
  refine ⟨x.machine.params, Automatic.finish x.stepsToReturn x.last, x.result, fun H => ?_⟩
  obtain ⟨ha, _, safe, run, unique⟩ := Automatic.evaluate_sound x.evaluated H
  exact ⟨ha, safe, fun vs => ⟨unique vs, fun eq => eq.symm ▸ run⟩⟩

/-- Transfer the strict result to checked post-placement LIR, with the same
metadata and the actual function parameter bindings. -/
def Placed (tr : LirSierra.Translation) (md : Meta) (w : Trial) (f : SFunc) : Prop :=
  let layout := tr.source.layout
  let g := layout.scope f.entry
  let args := Core.Lir.parameters (Core.Lir.names g (f.params.map Prod.fst)) w.args
  ∀ H, ¬ Core.Lir.IllTyped (tr.code md) H g (layout.point f.entry) args ∧
    ∀ vs, Core.Lir.Returns (tr.code md) H g (layout.point f.entry) args vs ↔ vs = w.results

theorem Realized.placed {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (a : Realized tr.target c cert md r w f) (replay : LirSierra.check l s k lh sh = .ok tr) :
    Placed tr md w f := by
  intro H
  obtain ⟨_, safe, returns⟩ := a.total.2.2.2 H
  refine ⟨fun bad => safe ?_, fun vs => ⟨fun run => (returns vs).mp ?_, fun eq => ?_⟩⟩
  · simp only [LirSierra.Translation.code, LirSierra.exact_image replay] at bad
    exact Core.Lir.forward_ill bad (Core.Lir.parameters_related _ (f.params.map Prod.fst) w.args)
  · simp only [LirSierra.Translation.code, LirSierra.exact_image replay] at run
    exact Core.Lir.forward run (Core.Lir.parameters_related _ (f.params.map Prod.fst) w.args)
  · exact LirSierra.backward replay (md := md) (params := f.params.map Prod.fst)
      (entry := f.entry) (args := w.args) ((returns vs).mpr eq)

/-- Untagged code requires a metered native translation for this exact target.
The same translation realizes every row, including calls to helpers. -/
theorem Batch.native (b : Batch p c cert md r rows) (untagged : c.upstream = none) :
    ∃ l s k lh sh tr, LirSierra.check l s k lh sh = .ok tr ∧ tr.target = p ∧
      tr.source.upstream = cert.upstream ∧ tr.source.metered = true ∧
      ∀ w ∈ rows, ∃ f, Realized p c cert md r w f ∧ Placed tr md w f := by
  cases b.release with
  | pinned label => rw [untagged] at label; cases label
  | placed replay target profile metered _ =>
    subst p
    refine ⟨_, _, _, _, _, _, replay, rfl, profile, metered, fun w hw => ?_⟩
    obtain ⟨f, a⟩ := b.every w hw
    exact ⟨f, a, a.placed replay⟩

end HairyCairoChecker.V1.TypedRuns
