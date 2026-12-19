import HairyCairoChecker.SierraCasm.ChargedNetwork
import HairyCairoChecker.SierraCasm.ChargedRun

/-! # Charged machine witnesses

The external headroom gate is part of the actual execution contract.
Every entry needs an execution. A finite witness set does not establish
that a VM trace has been constructed for every admissible input.
-/

namespace HairyCairoChecker.V1.Charged.Network

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.Charged
open HairyCairoChecker.Source.ProgramProof
open EntryRuns (Claim)

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {rates : Pricing p md}
  {r : Report} {f : SFunc} {w : Claim} {rows : List Claim}

/-- All real machine and declared ABI obligations for one concrete call. -/
structure Frame (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (rates : Pricing p md)
    (r : Report) (w : Claim) (f : SFunc) : Prop where
  /-- The checked artifact and all its functions. -/
  accepted : check p c cert md rates = .ok r
  /-- Declaration order. -/
  selected : p.funcs[w.index]? = some f
  /-- Function, statement and certified machine entry must agree. -/
  identity : f.id = w.fid ∧ f.entry = w.sierra ∧ cert.entries[w.index]? = some (some w.entry)
  /-- Preserve grouping, including all zero-size values. -/
  widths : p.sizesOf (f.params.map Prod.snd) = .ok (w.args.map List.length) ∧
    p.sizesOf f.rets = .ok (w.results.map List.length)
  /-- Through the actual final RET, with exact sentinel pointers. -/
  machine : Automatic.Machine p c cert md f w.args w.image w.steps r w.entry w.stop
  /-- The observed return includes both resources on user calls. -/
  stack : (stackRef w.results.flatten.length).eval (Automatic.memoryAt w.image) w.stop =
    some w.results.flatten

/-- A checked frame at an admissible input. -/
structure Realized (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (rates : Pricing p md)
    (r : Report) (w : Claim) (f : SFunc) : Prop extends Frame p c cert md rates r w f where
  /-- The verified function and complete pointer-dependent result. -/
  data : ∃ o, evaluate rates f w.args = .ok o ∧ w.results = o.render w.pointer ∧
    AutomaticOutcome.payload w.image w.stop w.pointer o.outcome w.word

/-- Replay the finite path before evaluating the open function. -/
private def observe (accepted : check p c cert md rates = .ok r) (w : Claim) :
    Except String {f // Frame p c cert md rates r w f} := do
  let some ⟨f,atIndex⟩ := (p.funcs[w.index]?).attach | throw "OBL-CHARGED-NETWORK: function index"
  let ⟨ids⟩ ← verify (f.id = w.fid ∧ f.entry = w.sierra ∧ cert.entries[w.index]? = some (some w.entry))
    "OBL-CHARGED-NETWORK: entry identity"
  let ⟨params⟩ ← TypedRuns.widths p (f.params.map Prod.snd) w.args
  let ⟨results⟩ ← TypedRuns.widths p f.rets w.results
  let ⟨(e,t),run⟩ ← Automatic.machineRun p c cert md f w.image w.steps w.args r
  let ⟨regs⟩ ← verify (e = w.entry ∧ t = w.stop) "OBL-CHARGED-NETWORK: final registers"
  let ⟨stack⟩ ← verify ((stackRef w.results.flatten.length).eval (Automatic.memoryAt w.image) w.stop =
    some w.results.flatten) "OBL-CHARGED-NETWORK: return frame"
  return ⟨f,by
    change Automatic.Machine p c cert md f w.args w.image w.steps r e t at run
    rw [regs.1,regs.2] at run
    exact ⟨accepted,atIndex,ids,⟨params,results⟩,run,stack⟩⟩

/-- Check the exact interpreter result at the corresponding machine entry. -/
def checkOne (accepted : check p c cert md rates = .ok r) (w : Claim) :
    Except String (PLift (∃ f, Realized p c cert md rates r w f)) := do
  let ⟨f,frame⟩ ← observe accepted w
  let ⟨o,ev⟩ ← Automatic.attach (evaluate rates f w.args)
  let ⟨same⟩ ← verify (w.results = o.render w.pointer ∧
    AutomaticOutcome.payload w.image w.stop w.pointer o.outcome w.word ∧
    (w.word = none → w.pointer = 0)) "OBL-CHARGED-NETWORK: allocation or grouped result"
  return ⟨f,frame,o,ev,same.1,same.2.1⟩

/-- A real CPU path and its observed stack before and after RET, with
the very same strict family in every Sierra context. -/
theorem Realized.total (a : Realized p c cert md rates r w f) :
    let mem := Automatic.memoryAt w.image
    let start := Automatic.start c w.entry w.args
    let V := Refine.Env.ofList (f.params.map Prod.fst) w.args
    Admissible rates f w.args ∧
    (paramCells w.args.flatten.length).eval mem start = some w.args.flatten ∧
    HairyCairoSpec.Casm.Run mem (w.steps+1) start (Automatic.exit w.stop) ∧
    (stackRef w.results.flatten.length).eval mem w.stop = some w.results.flatten ∧
    (stackRef w.results.flatten.length).eval mem (Automatic.exit w.stop) = some w.results.flatten ∧
    ∃ goal o, post rates f = some goal ∧ goal.valid (counter w.args) o ∧
      evaluate rates f w.args = .ok o ∧ w.results = o.render w.pointer ∧
      AutomaticOutcome.payload w.image w.stop w.pointer o.outcome w.word ∧
      Exact (strictMeaning p md) f.entry V o.render ∧
      ∀ H, Returns (strictMeaning p md) H f.entry V w.results := by
  obtain ⟨o,ev,same,data⟩ := a.data
  obtain ⟨ha,⟨goal,ok,valid⟩,sem⟩ := evaluate_sound ev
  exact ⟨ha,a.machine.run.params,Automatic.finish a.machine.path a.machine.last,a.stack,
    (stackRef_eval_ap (s := w.stop) (t := Automatic.exit w.stop) rfl _).trans a.stack,
    goal,o,ok,valid,ev,same,data,sem,fun H => (sem.exact H _).mpr ⟨_,same⟩⟩

/-- No entry may be omitted or inflated by repeating an existing input. -/
structure Batch (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (rates : Pricing p md)
    (r : Report) (rows : List Claim) : Prop where
  /-- The pinned reference or a verified metered native translation. -/
  release : Release cert.upstream p c
  /-- One accepted certificate for every row. -/
  accepted : check p c cert md rates = .ok r
  /-- Different witnesses do not count twice for the same entry and input. -/
  distinct : (rows.map (TypedRuns.Trial.key ∘ Claim.toTrial)).Nodup
  /-- All declared entries, even the terminal maker. -/
  covered : ∀ i < p.funcs.length, ∃ w ∈ rows, w.index = i
  /-- Reject every invalid row. -/
  every : ∀ w ∈ rows, ∃ f, Realized p c cert md rates r w f

/-- Check the full list of invocations under an already accepted certificate. -/
def batch (accepted : check p c cert md rates = .ok r)
    (release : Release cert.upstream p c) (rows : List Claim) :
    Except String (PLift (Batch p c cert md rates r rows)) := do
  let ⟨distinct,covers⟩ ← TypedRuns.checkCoverage p (rows.map Claim.toTrial)
  let ⟨all⟩ ← each (fun w => ∃ f, Realized p c cert md rates r w f) (checkOne accepted) rows
  return ⟨release,accepted,by simpa [List.map_map] using distinct,by
    intro i hi
    obtain ⟨w,hw,e⟩ := covers i hi
    obtain ⟨x,member,rfl⟩ := List.mem_map.mp hw
    exact ⟨x,member,e⟩,all⟩

theorem Batch.total (b : Batch p c cert md rates r rows) (hf : f ∈ p.funcs) :
    ∃ w ∈ rows, Realized p c cert md rates r w f := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨w,hw,eq⟩ := b.covered i (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨g,trace⟩ := b.every w hw
  have same := trace.selected
  rw [eq,hi] at same
  cases same
  exact ⟨w,hw,trace⟩

/-- Exact placed-LIR return family for every admissible input on a
verified native translation. No frontend equivalence premise. -/
theorem placed {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    {rates : Pricing tr.target md}
    (accepted : check tr.target c cert md rates = .ok r)
    (ok : LirSierra.check l s k lh sh = .ok tr) (hf : f ∈ tr.target.funcs)
    {vs : List Sierra.Value} (ha : Admissible rates f vs) :
    let layout := tr.source.layout
    let g := layout.scope f.entry
    let V := Core.Lir.parameters (Core.Lir.names g (f.params.map Prod.fst)) vs
    ∃ o, evaluate rates f vs = .ok o ∧ ∀ H,
      ¬ Core.Lir.IllTyped (tr.code md) H g (layout.point f.entry) V ∧
      ∀ ys, Core.Lir.Returns (tr.code md) H g (layout.point f.entry) V ys ↔
        ∃ ptr, ys = o.render ptr := by
  obtain ⟨_,_,o,_,_,ev,sem,_⟩ := progress accepted hf ha
  refine ⟨o,ev,fun H => ⟨fun bad => sem.safe H ?_,fun ys => ?_⟩⟩
  · simp only [LirSierra.Translation.code,LirSierra.exact_image ok] at bad
    exact Core.Lir.forward_ill bad (Core.Lir.parameters_related _ (f.params.map Prod.fst) vs)
  rw [← sem.exact H ys]
  constructor
  · intro run
    simp only [LirSierra.Translation.code,LirSierra.exact_image ok] at run
    exact Core.Lir.forward run (Core.Lir.parameters_related _ (f.params.map Prod.fst) vs)
  · exact LirSierra.backward ok (md := md) (params := f.params.map Prod.fst)
      (entry := f.entry) (args := vs)

end HairyCairoChecker.V1.Charged.Network
