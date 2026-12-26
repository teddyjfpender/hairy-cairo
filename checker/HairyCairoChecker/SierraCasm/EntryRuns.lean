import HairyCairoChecker.SierraCasm.Payload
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
  deriving DecidableEq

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

/-- Every claimed invocation, through its top-level RET, with the payload
isolated from all other CPU accesses in that very assignment. -/
def Isolated (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (w : Claim) : Prop :=
  Payload.Path p c cert md (Automatic.memoryAt w.image) w.pointer w.word (w.steps+1)
    (Automatic.start c w.entry w.args) (Automatic.exit w.stop)

/-- Recover the first return of the initial frame. The fuel limits search,
never the meaning of a successful proof. The machine verifier subsequently
checks the entire prefix, all builtin premises and the actual final RET. -/
private def discover (A : Annot) (image rcImage : Array Felt) (fp : Nat) :
    Nat → Nat → Registers → Option (Nat × Registers)
  | 0, _, _ => none
  | fuel+1, steps, s => do
    guard (s.pc < 4096 && s.ap < 4096 && s.fp < 4096)
    -- Exclude the payload even for the maximum branch consumption.
    guard (Automatic.rangesOk A rcImage 4096 s)
    if s.fp == fp && Automatic.atReturn A s.pc then return (steps,s)
    let ⟨u,_⟩ ← Automatic.hop (Automatic.memoryAt image) s
    discover A image rcImage fp fuel (steps+1) u

/-- Only a table index, grouped arguments and the finite assignment are
proposed. Compute the result through the strict Sierra interpreter, never
by cutting values from the final machine stack. -/
def derive (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (mode : Semantic.Mode) (index : Nat) (args : List Sierra.Value) (image : Array Felt) :
    Except String Claim := do
  let some f := p.funcs[index]? | throw "unknown function position"
  let some (some offset) := cert.entries[index]? | throw "missing entry offset"
  let o ← match mode with
    | .deterministic => Outcome.success <$> Automatic.evaluate p md f args
    | .family => AutomaticOutcome.evaluate p md f args
  let word := image[Payload.address]?
  match o with
  | .success _ => unless word.isNone do throw "unexpected allocation on a success"
  | _ => unless word.isSome do throw "absent allocation on a payload"
  let pointer := if word.isSome then Felt.ofNat' Payload.address else 0
  let initial := Automatic.start c offset args
  let some (steps,stop) := discover (annotOf p c cert md r.envs) image
      (image.extract 0 Payload.address) initial.fp 4097 0 initial
    | throw "could not construct a returning run"
  return ⟨⟨index,f.id,f.entry,offset,args,o.render pointer,image,steps,stop⟩,pointer,word⟩

/-- A fixed point of independent construction, with no supplied results,
control-flow decisions, pointers or lengths as inputs to the algorithm. -/
def Generated (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (mode : Semantic.Mode) (w : Claim) : Prop :=
  derive p c cert md r mode w.index w.args w.image = .ok w

private def reconstruct (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (mode : Semantic.Mode) (w : Claim) : Except String (PLift (Generated p c cert md r mode w)) := do
  let ⟨guess,h⟩ ← Automatic.attach (derive p c cert md r mode w.index w.args w.image)
  if equal : guess = w then return ⟨h.trans (congrArg Except.ok equal)⟩
  else throw "generated claim differs from the supplied observation"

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
  /-- No row can borrow a separate, more convenient allocation witness. -/
  isolated : ∀ w ∈ rows, Isolated p c cert md w
  /-- Each result is reconstructed using only the independent seed. -/
  generated : ∀ w ∈ rows, Generated p c cert md r mode w

/-- The only path to batch acceptance validates all rows for the same
program, solver data, certificate and return policy. -/
def check (accepted : Semantic.Accepted p c cert md r mode)
    (release : Release cert.upstream p c) (rows : List Claim) :
    Except String (PLift (Batch p c cert md r mode rows)) := do
  let ⟨distinct,covers⟩ ← TypedRuns.checkCoverage p (rows.map Claim.toTrial)
  let ⟨made⟩ ← each (Generated p c cert md r mode) (reconstruct p c cert md r mode) rows
  let ⟨all⟩ ← each (fun w => ∃ f, Checked p c cert md r mode w f) (checkOne accepted) rows
  let ⟨isolated⟩ ← each (Isolated p c cert md) (fun w =>
    Payload.certify p c cert md w.image w.pointer w.word (w.steps+1)
      (Automatic.start c w.entry w.args) (Automatic.exit w.stop)) rows
  return ⟨release,accepted,by simpa [List.map_map] using distinct,by
    intro i hi
    obtain ⟨w,hw,e⟩ := covers i hi
    obtain ⟨x,member,rfl⟩ := List.mem_map.mp hw
    exact ⟨x,member,e⟩,all,isolated,made⟩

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

/-- Connect each typed execution, its control-flow ownership proof, and the
physical payload proof. The returned data, program and same frame are fixed
by the one batch row. Includes every helper, even without a call from main. -/
theorem Batch.owned {rows : List Claim} (b : Batch p c cert md r mode rows) :
    ∀ f ∈ p.funcs, ∃ w ∈ rows, Generated p c cert md r mode w ∧ Checked p c cert md r mode w f ∧
      Isolated p c cert md w ∧
      ∀ H, let V := Refine.Env.ofList (f.params.map Prod.fst) w.args
           ¬ IllTyped (strictMeaning p md) H f.entry V ∧
           Linear.Execution (strictMeaning p md) H f.entry V w.results := by
  intro f member
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨w,hw,eq⟩ := b.covered i (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨g,trace⟩ := b.every w hw
  have same := trace.selected
  rw [eq,hi] at same
  cases same
  refine ⟨w,hw,b.generated w hw,trace,b.isolated w hw,fun H => ?_⟩
  obtain ⟨ha,_,_,_,_,_,o,ptr,_,exactness,_,out⟩ := trace.live
  obtain ⟨ins,params,typed⟩ := ha
  have n := congrArg List.length typed.sizes
  have k := Automatic.inputDomains_length params
  simp only [List.length_map] at n k
  obtain ⟨ok,full⟩ := checkComplete_ok b.accepted.complete.1
  exact ⟨(exactness H).1,Linear.at_entry (check_linear ok full) member (by omega)
    (((exactness H).2 _).mpr ⟨ptr,out⟩)⟩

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

private def assignment (cells : List (Nat × Nat)) : Except String (Array Felt) := do
  let size := if cells.any (·.1 == Payload.address) then Payload.address+1 else Payload.address
  let mut image := Array.replicate size (0 : Felt)
  let mut last := 0
  for (i,v) in cells do
    unless last < i && i < size && v < PRIME do throw "noncanonical cell"
    last := i
    image := image.setIfInBounds i (Felt.ofNat' v)
  return image

private structure Seed where
  index : Nat
  args : List (List Nat)
  cells : List (Nat × Nat)
  deriving Lean.FromJson

/-- Minimal generator input. Check exact fields and canonical field elements
before any conversion. An explicit zero payload differs from an absent one. -/
def seed (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (mode : Semantic.Mode) (j : Lean.Json) : Except String Claim := do
  certFields j "seed" ["index","args","cells"]
  let x : Seed ← Lean.fromJson? j
  unless x.args.flatten.all (· < PRIME) do throw "noncanonical arguments"
  derive p c cert md r mode x.index (x.args.map (·.map Felt.ofNat')) (← assignment x.cells)

/-- A claimed payload must occur explicitly even if its value is zero. -/
def decode (j : Lean.Json) : Except String Claim := do
  certFields j "execution" ["index","fid","sierra","entry","args","results",
    "cells","steps","pc","ap","fp","pointer","word"]
  let x : Proposal ← Lean.fromJson? j
  unless x.args.flatten.all (· < PRIME) && x.results.flatten.all (· < PRIME) &&
    x.steps ≤ 4096 && x.fp ≤ x.ap && x.ap < 4096 && x.pc < 4096 &&
    (x.pointer == if x.word.isSome then Payload.address else 0) && x.word.all (· < PRIME) do throw "argument, result or frame bounds"
  if let some v := x.word then
    unless x.cells.contains (x.pointer,v) do throw "missing explicit payload"
  -- v1 reserves [4096,5120) for range cells. The VM checks the maximum
  -- branch consumption even if the chosen path writes fewer cells.
  let image ← assignment x.cells
  unless image.size == (if x.word.isSome then Payload.address+1 else Payload.address) do
    throw "payload slot does not match observation"
  return ⟨⟨x.index,x.fid,x.sierra,x.entry,x.args.map (·.map Felt.ofNat'),
    x.results.map (·.map Felt.ofNat'),image,x.steps,⟨x.pc,x.ap,x.fp⟩⟩,
    Felt.ofNat' x.pointer,x.word.map Felt.ofNat'⟩

/-- The caller supplies the exact independently recomputed artifact binding.
The decoded list has to be covered in full before it can be reported. -/
def certify (accepted : Semantic.Accepted p c cert md r mode)
    (release : Release cert.upstream p c) (expected j : Lean.Json) :
    Except String {rows // Batch p c cert md r mode rows} := do
  certFields j "batch" ["format","bindings","calls"]
  let format ← j.getObjValAs? String "format"
  unless (format == "hc-executions/v1" || format == "hc-execution-seeds/v1") &&
    (← j.getObjVal? "bindings") == expected do throw "wrong binding or format"
  let all ← j.getObjValAs? (Array Lean.Json) "calls"
  unless 0 < all.size && all.size ≤ 1024 do throw "empty or oversized invocation set"
  let rows ← if format == "hc-execution-seeds/v1" then
    all.toList.mapM (seed p c cert md r mode)
  else all.toList.mapM decode
  let ⟨proof⟩ ← check accepted release rows
  return ⟨rows,proof⟩

end HairyCairoChecker.V1.EntryRuns
