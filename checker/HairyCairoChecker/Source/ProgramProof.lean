import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoSpec.Source.Contract
import HairyCairoChecker.LirSierra
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.LirSierra.Format

/-!
# What a proof about one source program needs

The interface that the exact-source files share. The verifier supplies the meaning of the source and the ABI. An
accepted artifact has to supply, for every input, a checked run through the last `ret`. The set of inputs may have
any size, so nothing here depends on an enumeration.
-/

namespace HairyCairoChecker.Source.ProgramProof

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

/-- The selected programs have no gas statements. The solver requires one
cost entry per branch alignment and no extras. Each amount must match both
the independent source policy and the certificate at the same statement. -/
def aligned (expected : Nat → Nat) (version : Upstream) (p : V1.Sierra) (cert : Cert) (s m k : Json) (digest : String) :
    Except String Meta := do
  certFields s "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
  unless (← s.getObjValAs? Nat "version") == 1 do throw "Sierra version"
  LirSierra.typedShape s
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  version.require m "metadata profile"
  unless (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == digest &&
      (← m.getObjValAs? (Array Json) "gas").isEmpty do throw "metadata binding or nonempty gas"
  let table ← Gas.Costs.parse k version
  let solved ← Gas.solveMeta p table digest
  unless solved.isEmpty && table.usages.isEmpty && table.entries.isEmpty do
    throw "unexpected gas or entry costs"
  for (i, amount) in table.apChanges do
    unless amount == expected i && (cert.stmts[i]?.map (·.align)) == some amount do
      throw s!"unexpected alignment at {i}"
  return {gas := solved, usages := table.usages}

/-- The default policy rejects every nonzero AP change. -/
def metered (version : Upstream) (p : V1.Sierra) (cert : Cert) (s m k : Json) (digest : String) :
    Except String Meta :=
  aligned (fun _ => 0) version p cert s m k digest

/-- Every branch alignment is the certified one. The complete kernel check,
not this solver, then validates the certificate against the code. -/
def certified (version : Upstream) (p : V1.Sierra) (cert : Cert) (s m k : Json) (digest : String) :
    Except String Meta :=
  aligned (fun i => ((cert.stmts[i]?).map (·.align)).getD 0) version p cert s m k digest

/-- The native route obtains its target version from verified placed LIR.
An upstream label can never replace this evidence on that route. -/
inductive Release (version : Upstream) (p : V1.Sierra) (c : V1.Casm) : Prop where
  /-- External reference CASM carries the selected release. -/
  | pinned (label : c.upstream = some version)
  /-- Require the exact parsed target of metered LIR replay and no reference CASM label. -/
  | placed {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
      (checked : LirSierra.check l s w lh sh = .ok tr) (target : tr.target = p)
      (profile : tr.source.upstream = version) (metered : tr.source.metered = true)
      (label : c.upstream = none)

/-- Canonical u32 limbs of the tuple identifier. -/
def tupleId := [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]

/-- Check the nominal identifier and return the component type references. -/
def fields (p : V1.Sierra) (id : Nat) (tag : String) (key : List Nat) : Option (List Nat) := do
  let d ← p.types.lookup id
  let user :: args := d.args | none
  guard (d.generic == tag && (certFields user "nominal type" ["UserType"]).isOk)
  let u ← (user.getObjVal? "UserType").toOption
  guard ((u.getObjValAs? (List Nat) "id").toOption == some key)
  args.mapM V1.typeArg

/-- A fixed interpretation of each supported invocation and its machine ABI.
The layout type can carry dependent evidence for the whole artifact. -/
structure Policy (I L : Type) where
  /-- Independent semantics on the original file. -/
  source : Semantics ByteArray I (List Sierra.Value)
  /-- Arguments as groups of cells in declared order. -/
  args : I → List Sierra.Value
  /-- Complete encoded source result. -/
  result : I → List Sierra.Value
  /-- The complete result accounts for every possible source observation. -/
  exactResult : ∀ {bytes} i vs, source.possible bytes i vs ↔ vs = result i
  /-- Honest witness image, including original bytecode. -/
  image : V1.Casm → I → Array Felt
  /-- Instructions before the top-level RET. -/
  steps : I → Nat
  /-- Certified offset in machine words. -/
  offset : I → Nat
  /-- Actual Sierra entry for this invocation. -/
  function : L → I → SFunc
  /-- Exact nominal signatures. -/
  nominal : L → Prop

variable {I L : Type} {d : Policy I L} {layout : L}
  {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

/-- This recursion returns evidence for all members of the original list.
An empty success can only establish the empty-list proposition. -/
def each {α : Type} (P : α → Prop) (test : (i : α) → Except String (PLift (P i))) :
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

/-- Fail with a specific reason unless the required proposition holds. -/
def verify (P : Prop) [Decidable P] (msg : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error msg

/-- One complete execution with the selected input, designated start and expected return. -/
def Policy.Ran (policy : Policy I L) (program : V1.Sierra) (code : V1.Casm) (receipt : Cert)
    (metadata : Meta) (report : Report) (entries : L) (i : I) : Prop :=
  ∃ t, Automatic.Execution program code receipt metadata (policy.function entries i)
    (policy.args i) (policy.image code i) (policy.steps i) (policy.result i) report (policy.offset i) t

/-- Convert an actual replay to evidence for the unique requested entry, result
and report. Both the finite and mixed symbolic tests use the same check. -/
def Policy.replay (policy : Policy I L) (entries : L) (i : I)
    (accepted : Automatic.check p c cert md = .ok r)
    (unique : ∀ {e}, (policy.function entries i, some e) ∈ p.funcs.zip cert.entries → e = policy.offset i) :
    Except String (PLift (policy.Ran p c cert md r entries i)) := do
  let ⟨vs, run⟩ ← Automatic.attach (Automatic.checkRun p c cert md (policy.function entries i)
    (policy.image c i) (policy.steps i) (policy.args i))
  let ⟨eq⟩ ← verify (vs = policy.result i) "source value"
  return ⟨by
    obtain ⟨q, e, t, exec⟩ := Automatic.checkRun_sound run
    have same := Except.ok.inj (exec.accepted.symm.trans accepted)
    rw [eq, same, unique exec.entry] at exec
    exact ⟨t, exec⟩⟩

/-- Obligations shared by symbolic construction and exhaustive finite replay. -/
structure Evidence (policy : Policy I L) (raw : ByteArray) (program : V1.Sierra) (code : V1.Casm)
    (receipt : Cert) (metadata : Meta) (report : Report) (entries : L) : Prop where
  /-- Legal source with an inhabited domain and no stuck executions. -/
  defined : Defined policy.source raw
  /-- The artifact implements the specified ABI. -/
  abi : policy.nominal entries
  /-- Concrete target execution through RET, for all inputs. -/
  execution : ∀ i, policy.Ran program code receipt metadata report entries i

private def env (f : SFunc) (args : List Sierra.Value) :=
  Refine.Env.ofList (f.params.map Prod.fst) args

/-- The original Sierra relations in an arbitrary execution context. -/
def Policy.sierra (policy : Policy I L) (program : V1.Sierra) (m : Meta) (H : Sierra.RunContext) :
    Semantics L I (List Sierra.Value) :=
  let returns := fun l i =>
    let f := policy.function l i
    Returns (strictMeaning program m) H f.entry (env f (policy.args i))
  { admissible := policy.nominal
    possible := returns
    honest := fun l i o => match o with
      | some vs => returns l i vs
      | none =>
        let f := policy.function l i
        IllTyped (strictMeaning program m) H f.entry (env f (policy.args i))
    honest_possible := fun h => h }

/-- All returns agree with the source and no entry can be ill-typed. -/
theorem Evidence.sierra (b : Evidence d bytes p c cert md r layout) (H : Sierra.RunContext) :
    Preserves d.source (d.sierra p md H) bytes layout := by
  have sound := fun i => Automatic.evaluate_sound (b.execution i).choose_spec.evaluated H
  refine ⟨b.defined, b.abi, fun i => (sound i).2.2.1, ?_, ?_⟩
  · exact fun i vs h => (d.exactResult i vs).mpr ((sound i).2.2.2.2 vs h)
  · intro i vs h
    rw [(d.exactResult i vs).mp h]
    exact (sound i).2.2.2.1

private def place (tr : LirSierra.Translation) (f : SFunc) (args : List Sierra.Value) :=
  let g := tr.source.layout.scope f.entry
  Core.Lir.parameters (Core.Lir.names g (f.params.map Prod.fst)) args

/-- The actual placed blocks at each entry, under the same solved metadata. -/
def Policy.lowered (policy : Policy I L) (tr : LirSierra.Translation) (m : Meta) (H : Sierra.RunContext) :
    Semantics L I (List Sierra.Value) :=
  let returns := fun l i =>
    let f := policy.function l i
    Core.Lir.Returns (tr.code m) H (tr.source.layout.scope f.entry)
      (tr.source.layout.point f.entry) (place tr f (policy.args i))
  { admissible := policy.nominal
    possible := returns
    honest := fun l i o => match o with
      | some vs => returns l i vs
      | none =>
        let f := policy.function l i
        Core.Lir.IllTyped (tr.code m) H (tr.source.layout.scope f.entry)
          (tr.source.layout.point f.entry) (place tr f (policy.args i))
    honest_possible := fun h => h }

/-- Transfer totality, safety and exact results through native LIR replay. -/
theorem Evidence.lowered {l s k : Json} {lh sh : String} {tr : LirSierra.Translation}
    (b : Evidence d bytes tr.target c cert md r layout) (replay : LirSierra.check l s k lh sh = .ok tr)
    (H : Sierra.RunContext) : Preserves d.source (d.lowered tr md H) bytes layout := by
  have a := b.sierra H
  refine ⟨a.source, a.legal, ?_, ?_, ?_⟩
  · intro i bad
    apply a.safe i
    simp only [Policy.lowered, LirSierra.Translation.code, LirSierra.exact_image replay] at bad
    exact Core.Lir.forward_ill bad
      (Core.Lir.parameters_related _ ((d.function layout i).params.map Prod.fst) (d.args i))
  · intro i vs run
    apply a.reflect i vs
    simp only [Policy.lowered, LirSierra.Translation.code, LirSierra.exact_image replay] at run
    exact Core.Lir.forward run
      (Core.Lir.parameters_related _ ((d.function layout i).params.map Prod.fst) (d.args i))
  · intro i vs h
    let f := d.function layout i
    exact LirSierra.backward replay (md := md) (params := f.params.map Prod.fst)
      (args := d.args i) (entry := f.entry) (a.realize i vs h)

private def observed (policy : Policy I L) (program : V1.Sierra) (code : V1.Casm) (receipt : Cert)
    (m : Meta) (report : Report) (l : L) (i : I) (a : Memory) (addr : Nat) (s t : Registers)
    (vs : List Sierra.Value) : Prop :=
  Automatic.Run program code receipt m report (policy.function l i) (policy.args i) a addr s t ∧
    vs.map List.length = (policy.result i).map List.length ∧
    (stackRef vs.flatten.length).eval a t = some vs.flatten

/-- All returning machine images count. An honest execution on the supplied
image goes through the top-level RET. A stuck prefix counts as failure. -/
def Policy.machine (policy : Policy I L) (program : V1.Sierra) (code : V1.Casm) (receipt : Cert)
    (m : Meta) (report : Report) : Semantics L I (List Sierra.Value) :=
  let mem := fun i => Automatic.memoryAt (policy.image code i)
  let start := fun i => Automatic.start code (policy.offset i) (policy.args i)
  let live := fun i => (annotOf program code receipt m report.envs).Live (mem i) false 1 (start i).fp
  let output := observed policy program code receipt m report
  let done := fun l i t vs => output l i (mem i) 1 (start i) t vs ∧ Step (mem i) t (Automatic.exit t)
  { admissible := policy.nominal
    possible := fun l i vs => ∃ a addr s t, output l i a addr s t vs
    honest := fun l i o => match o with
      | some vs => ∃ t, RunS (mem i) (live i) (policy.steps i) (start i) t ∧ done l i t vs
      | none => ∃ k t, RunS (mem i) (live i) k (start i) t ∧
          ¬ ((k = policy.steps i ∧ ∃ vs, done l i t vs) ∨
            (k < policy.steps i ∧ live i t ∧ ∃ u, Step (mem i) t u))
    honest_possible := by
      rintro l i vs ⟨t, _, h, _⟩
      exact ⟨mem i, 1, start i, t, h⟩ }

/-- Reflection for every admitted returning image and progress through RET for each input. -/
theorem Evidence.preserves (b : Evidence d bytes p c cert md r layout) :
    Preserves d.source (d.machine p c cert md r) bytes layout := by
  refine ⟨b.defined, b.abi, ?_, ?_, ?_⟩
  · rintro i ⟨k, t, path, stuck⟩
    obtain ⟨_, exec⟩ := b.execution i
    apply stuck
    rcases exec.progress path with ⟨eq, rfl, last⟩ | more
    · exact .inl ⟨eq, d.result i, ⟨exec.machine, rfl, exec.result⟩, last⟩
    · exact .inr more
  · rintro i vs ⟨a, addr, _, _, run, shape, stack⟩
    obtain ⟨_, exec⟩ := b.execution i
    have good := Automatic.evaluate_sound exec.evaluated ⟨a, addr + c.bytecode.size⟩
    obtain ⟨_, ho, ht⟩ := good.2.1
    have ok := (Automatic.evaluate_iff_stack (vs := vs) exec.accepted good.1 run
      (by rw [shape, ho, Option.map_some, ← ht.sizes])).mpr stack
    exact (d.exactResult i vs).mpr (Except.ok.inj (ok.symm.trans exec.evaluated))
  · intro i vs possible
    rw [(d.exactResult i vs).mp possible]
    obtain ⟨_, exec⟩ := b.execution i
    exact ⟨_, exec.stepsToReturn, ⟨exec.machine, rfl, exec.result⟩, exec.last⟩

end HairyCairoChecker.Source.ProgramProof
