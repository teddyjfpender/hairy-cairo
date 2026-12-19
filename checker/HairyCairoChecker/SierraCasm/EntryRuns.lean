import HairyCairoChecker.SierraCasm.Semantic
import HairyCairoChecker.SierraCasm.TypedRuns

/-! # Non-vacuous execution for every function of one artifact

Each declared entry has at least one legal input whose actual machine
execution realizes a member of its exact Sierra family. The quantified
all-input typing result remains separate from this existential witness.
-/

namespace HairyCairoChecker.V1.EntryRuns

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoChecker.Source.ProgramProof

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
  {mode : Semantic.Mode} {f : SFunc} {args vs : List Sierra.Value}
  {img : Array Felt} {steps e : Nat} {stop : Registers}

/-- A typed result, an actual returning frame, and the same stack after RET.
Every admissible run on this input must select from the same family. -/
def Realizes (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (mode : Semantic.Mode) (f : SFunc) (args vs : List Sierra.Value)
    (img : Array Felt) (steps e : Nat) (stop : Registers) : Prop :=
  let mem := Automatic.memoryAt img
  let start := Automatic.start c e args
  Automatic.Admissible p f args ∧ Automatic.Machine p c cert md f args img steps r e stop ∧
    (paramCells args.flatten.length).eval mem start = some args.flatten ∧
    Casm.Run mem (steps+1) start (Automatic.exit stop) ∧
    (stackRef vs.flatten.length).eval mem stop = some vs.flatten ∧
    (stackRef vs.flatten.length).eval mem (Automatic.exit stop) = some vs.flatten ∧
    ∃ o ptr, Semantic.Allowed p f o mode ∧ Semantic.Exact p md f args o ∧
      Semantic.Machine p c cert md r f args o ∧ vs = o.render ptr

/-- Execution existence must quantify over *every* function, regardless of
which functions are reachable from main on the proposed calls. -/
def Covered (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) (mode : Semantic.Mode) : Prop :=
  ∀ f ∈ p.funcs, ∃ args vs img steps e stop, Realizes p c cert md r mode f args vs img steps e stop

private theorem realize (h : Semantic.Accepted p c cert md r mode)
    (a : Automatic.Admissible p f args) (m : Automatic.Machine p c cert md f args img steps r e stop)
    (stack : (stackRef vs.flatten.length).eval (Automatic.memoryAt img) stop = some vs.flatten)
    (ret : Returns (strictMeaning p md) ⟨fun _ => none,0⟩ f.entry
      (Refine.Env.ofList (f.params.map Prod.fst) args) vs) :
    Realizes p c cert md r mode f args vs img steps e stop := by
  obtain ⟨_,o,good,exactness,machine⟩ := h.sound (List.of_mem_zip m.entry).1 a
  obtain ⟨ptr,actual⟩ := ((exactness _).2 vs).mp ret
  refine ⟨a,m,m.run.params,Automatic.finish m.path m.last,stack,?_,o,ptr,good,exactness,machine,actual⟩
  exact (stackRef_eval_ap (s := stop) (t := Automatic.exit stop) rfl _).trans stack

/-- Raw-unique policies also include the source programs with all-input
execution proofs. No fresh memory choice is needed for their result. -/
theorem deterministic (x : Automatic.Execution p c cert md f args img steps vs r e stop) :
    Realizes p c cert md r .deterministic f args vs img steps e stop := by
  obtain ⟨a,_,_,ret,_⟩ := Automatic.evaluate_sound x.evaluated ⟨fun _ => none,0⟩
  exact realize (.deterministic x.accepted) a
    ⟨x.entry,x.machine,x.stepsToReturn,x.ret,x.savedFrame,x.savedPc,x.last⟩ x.result ret

/-- The rendering is the one reached by the VM, including both end points. -/
theorem family {o : Outcome} {ptr : Felt} {word : Option Felt}
    (x : AutomaticOutcome.Realized p c cert md f img steps args r ptr word o e stop) :
    Realizes p c cert md r .family f args (o.render ptr) img steps e stop := by
  obtain ⟨a,_,_,_,stack,returns⟩ := x.total
  exact realize (.family x.accepted) a x.machine stack (returns ⟨fun _ => none,0⟩).2.1

/-- The same execution realizes an actual placed LIR result in every
context. No claim about the source frontend is involved. -/
theorem Covered.placed {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (h : Covered tr.target c cert md r mode) (ok : LirSierra.check l s k lh sh = .ok tr)
    (hf : f ∈ tr.target.funcs) :
    let layout := tr.source.layout
    let g := layout.scope f.entry
    ∃ args vs image n offset u, Realizes tr.target c cert md r mode f args vs image n offset u ∧
      ∀ H, Core.Lir.Returns (tr.code md) H g (layout.point f.entry)
        (Core.Lir.parameters (Core.Lir.names g (f.params.map Prod.fst)) args) vs := by
  obtain ⟨a,out,image,n,offset,u,run⟩ := h f hf
  refine ⟨a,out,image,n,offset,u,run,fun H => ?_⟩
  obtain ⟨_,_,_,_,_,_,o,ptr,_,eq,_,actual⟩ := run
  exact LirSierra.backward ok (md := md) (entry := f.entry) (params := f.params.map Prod.fst)
    (args := a) (((eq H).2 out).mpr ⟨ptr,actual⟩)

/-- The return address choice and the payload word belong to this execution. -/
structure Claim extends TypedRuns.Trial where
  /-- Zero unless the return family uses a free address. -/
  pointer : Felt
  /-- Exact panic or payload word when present. -/
  word : Option Felt

/-- No unverified rows can be hidden behind a successful existential check. -/
structure Checked (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (mode : Semantic.Mode) (w : Claim) (f : SFunc) : Prop where
  /-- Function index resolves to the actual entry. -/
  selected : p.funcs[w.index]? = some f
  /-- Certificate position, statement and nominal identity. -/
  identity : f.id = w.fid ∧ f.entry = w.sierra ∧ cert.entries[w.index]? = some (some w.entry)
  /-- Retain the entire ABI, including zero-sized groups. -/
  widths : p.sizesOf (f.params.map Prod.snd) = .ok (w.args.map List.length) ∧
    p.sizesOf f.rets = .ok (w.results.map List.length)
  /-- The full run and return. -/
  live : Realizes p c cert md r mode f w.args w.results w.image w.steps w.entry w.stop
  /-- The payload in this very machine image. -/
  data : ∃ o, Semantic.Allowed p f o mode ∧ w.results = o.render w.pointer ∧
    AutomaticOutcome.payload w.image w.stop w.pointer o w.word

/-- Resolve and prove one proposed input and its result on the admitted artifact. -/
def checkOne (accepted : Semantic.Accepted p c cert md r mode) (w : Claim) :
    Except String (PLift (∃ f, Checked p c cert md r mode w f)) := do
  match hm : mode with
  | .deterministic =>
    have h : Automatic.check p c cert md = .ok r := by rw [hm] at accepted; cases accepted with | deterministic ok => exact ok
    let ⟨real⟩ ← TypedRuns.checkOne h w.toTrial
    let ⟨data⟩ ← verify (w.pointer = 0 ∧ w.word = none) "allocation on deterministic result"
    return ⟨by
      rw [hm]
      obtain ⟨f,trace⟩ := real
      obtain ⟨_,types,_⟩ := Automatic.evaluate_sound trace.execution.evaluated ⟨fun _ => none,0⟩
      obtain ⟨ts,decl,typed⟩ := types
      exact ⟨f,trace.selected,⟨trace.functionId,trace.statement,trace.offset⟩,⟨trace.parameters,trace.returns⟩,
        deterministic trace.execution,.success w.results,⟨w.results,ts,rfl,decl,typed⟩,rfl,data.2⟩⟩
  | .family =>
    have h : AutomaticOutcome.check p c cert md = .ok r := by rw [hm] at accepted; cases accepted with | family ok => exact ok
    let some ⟨f,atIndex⟩ := (p.funcs[w.index]?).attach | throw "function index"
    let ⟨ids⟩ ← verify (f.id = w.fid ∧ f.entry = w.sierra ∧ cert.entries[w.index]? = some (some w.entry))
      "entry identity"
    let ⟨params⟩ ← TypedRuns.widths p (f.params.map Prod.snd) w.args
    let ⟨results⟩ ← TypedRuns.widths p f.rets w.results
    let ⟨o,ev⟩ ← Automatic.attach (AutomaticOutcome.evaluate p md f w.args)
    let ⟨same⟩ ← verify (w.results = o.render w.pointer) "grouped result"
    if w.word.isNone && w.pointer != 0 then throw "pointer on success"
    let ⟨(entry,last),run⟩ ← Automatic.machineRun p c cert md f w.image w.steps w.args r
    let ⟨pos⟩ ← verify (entry = w.entry ∧ last = w.stop) "entry or final registers"
    let ⟨output⟩ ← verify ((stackRef (o.render w.pointer).flatten.length).eval
      (Automatic.memoryAt w.image) w.stop = some (o.render w.pointer).flatten) "returned cells"
    let ⟨data⟩ ← verify (AutomaticOutcome.payload w.image w.stop w.pointer o w.word) "payload cell"
    return ⟨by
      rw [hm]
      change Automatic.Machine p c cert md f w.args w.image w.steps r entry last at run
      rw [pos.1,pos.2] at run
      have realized : AutomaticOutcome.Realized p c cert md f w.image w.steps w.args r w.pointer
          w.word o w.entry w.stop := ⟨h,ev,run,output,data⟩
      refine ⟨f,atIndex,ids,⟨params,results⟩,?_,o,realized.total.2.1,same,data⟩
      rw [same]
      exact family realized⟩

/-- Evidence is bound to the complete ordered list of claims. -/
structure Batch (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (r : Report) (mode : Semantic.Mode) (rows : List Claim) : Prop where
  /-- Pinned or checked native release, covering the identical artifact. -/
  release : Release cert.upstream p c
  /-- The whole semantic proof. -/
  accepted : Semantic.Accepted p c cert md r mode
  /-- Different images for one input cannot inflate the count. -/
  distinct : (rows.map (TypedRuns.Trial.key ∘ Claim.toTrial)).Nodup
  /-- Every position is covered, including unused helpers. -/
  covered : ∀ i < p.funcs.length, ∃ w ∈ rows, w.index = i
  /-- All proposed results really occur. -/
  every : ∀ w ∈ rows, ∃ f, Checked p c cert md r mode w f

/-- The only path to batch acceptance validates all rows for the same
program, solver data, certificate and return policy. -/
def check (accepted : Semantic.Accepted p c cert md r mode)
    (release : Release cert.upstream p c) (rows : List Claim) :
    Except String (PLift (Batch p c cert md r mode rows)) := do
  let ⟨distinct,covers⟩ ← TypedRuns.checkCoverage p (rows.map Claim.toTrial)
  let ⟨all⟩ ← each (fun w => ∃ f, Checked p c cert md r mode w f) (checkOne accepted) rows
  return ⟨release,accepted,by simpa [List.map_map] using distinct,by
    intro i hi
    obtain ⟨w,hw,e⟩ := covers i hi
    obtain ⟨x,member,rfl⟩ := List.mem_map.mp hw
    exact ⟨x,member,e⟩,all⟩

/-- Kernel proof of execution existence for each function, with no
externally supplied assumptions concerning its actual machine trace. -/
theorem Batch.sound {rows : List Claim} (b : Batch p c cert md r mode rows) :
    Covered p c cert md r mode := by
  intro g hg
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hg
  obtain ⟨w,hw,eq⟩ := b.covered i (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨f,trace⟩ := b.every w hw
  have same := trace.selected
  rw [eq,hi] at same
  cases same
  exact ⟨_,_,_,_,_,_,trace.live⟩

-- Sparse, canonical, zero-default images. The input format bounds one
-- trial and the enclosing file. These are reader limits, not VM theorems.
private structure Proposal where
  index : Nat
  fid : Nat
  sierra : Nat
  entry : Nat
  args : List (List Nat)
  results : List (List Nat)
  cells : List (Nat × Nat)
  steps : Nat
  pc : Nat
  ap : Nat
  fp : Nat
  pointer : Nat
  word : Option Nat
  deriving Lean.FromJson

/-- A claimed payload must occur explicitly even if its value is zero. -/
def decode (j : Lean.Json) : Except String Claim := do
  certFields j "execution" ["index","fid","sierra","entry","args","results",
    "cells","steps","pc","ap","fp","pointer","word"]
  let x : Proposal ← Lean.fromJson? j
  unless x.args.flatten.all (· < PRIME) && x.results.flatten.all (· < PRIME) &&
    x.steps ≤ 4096 && x.fp ≤ x.ap && x.ap < 4096 && x.pc < 4096 &&
    (x.pointer == if x.word.isSome then 5120 else 0) && x.word.all (· < PRIME) do throw "argument, result or frame bounds"
  if let some v := x.word then
    unless x.cells.contains (x.pointer,v) do throw "missing explicit payload"
  -- v1 reserves [4096,5120) for range cells. The VM checks the maximum
  -- branch consumption even if the chosen path writes fewer cells.
  let size := if x.word.isSome then 5121 else 5120
  let mut image := Array.replicate size (0 : Felt)
  let mut last := 0
  for (i,v) in x.cells do
    unless last < i && i < size && v < PRIME do throw "noncanonical cell"
    last := i
    image := image.setIfInBounds i (Felt.ofNat' v)
  return ⟨⟨x.index,x.fid,x.sierra,x.entry,x.args.map (·.map Felt.ofNat'),
    x.results.map (·.map Felt.ofNat'),image,x.steps,⟨x.pc,x.ap,x.fp⟩⟩,
    Felt.ofNat' x.pointer,x.word.map Felt.ofNat'⟩

/-- The caller supplies the exact independently recomputed artifact binding.
The decoded list has to be covered in full before it can be reported. -/
def certify (accepted : Semantic.Accepted p c cert md r mode)
    (release : Release cert.upstream p c) (expected j : Lean.Json) :
    Except String {rows // Batch p c cert md r mode rows} := do
  certFields j "batch" ["format","bindings","calls"]
  unless (← j.getObjValAs? String "format") == "hc-executions/v1" &&
    (← j.getObjVal? "bindings") == expected do throw "wrong binding or format"
  let all ← j.getObjValAs? (Array Lean.Json) "calls"
  unless 0 < all.size && all.size ≤ 1024 do throw "empty or oversized invocation set"
  let rows ← all.toList.mapM decode
  let ⟨proof⟩ ← check accepted release rows
  return ⟨rows,proof⟩

end HairyCairoChecker.V1.EntryRuns
