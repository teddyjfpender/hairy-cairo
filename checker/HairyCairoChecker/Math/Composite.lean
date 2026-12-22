import HairyCairoChecker.Math.CompositeSource

/-! # Concrete, provenance-checked packet movement

Every credited site is a checked kernel fragment with a unique nominal
specialization. Exits use the actual references and signed words. Existence
uses the separate canonical frame. Neither part infers an inhabited heap.
-/

namespace HairyCairoChecker.Math.Composite

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Math.Composite HairyCairoSpec.Math.Struct V1

/-- Receipt-bound rules versions. None is shared with a declaration-only
rule for the same generic ID: a packet row also needs the receipt, the
physical placement and the producer slots. -/
def version : Rule → String
  | .store _ => "hc-math/packet-store/v1"
  | .move .. => "hc-math/packet-move/v1"
  | .snapshot .. => snapshotVersion
  | .record .. => "hc-math/packet-struct/v1"
  | .inject _ => "hc-math/packet-enum/v1"

/-- Every version a packet row can report. -/
def versions := ["hc-math/packet-store/v1", "hc-math/packet-move/v1", snapshotVersion,
  "hc-math/packet-struct/v1", "hc-math/packet-enum/v1"]

theorem version_mem (r : Rule) : version r ∈ versions := by
  cases r <;> simp [version, versions]

/-- Check the mathematical prediction, including nominal inputs and every effect. -/
def check (rules : String) (r : Rule) (xs : List (Packet Felt)) (e : Effect Felt) : Bool :=
  decide (rules = version r ∧ r.Fits ∧ (r.read xs).map (MathComposite.effect r) = some e)

theorem check_iff {rules : String} {r : Rule} {xs : List (Packet Felt)} {e : Effect Felt} :
    check rules r xs e ↔ rules = version r ∧ r.Fits ∧
      ∃ ms, ms.map stamp = r.fields ∧ xs = r.arguments ms ∧ MathComposite.effect r ms = e := by
  simp only [check,decide_eq_true_eq,Option.map_eq_some_iff,Rule.read_iff,and_assoc]

/-- Actual emitted instruction list and both sides of the invocation. -/
structure Instance where
  /-- Concrete libfunc id in the statement. -/
  lf : Nat
  /-- Exact nominal recipe. -/
  rule : Rule
  /-- Names introduced on the single continuation. -/
  results : List Nat
  /-- Argument references in source order. -/
  inputs : List RefExpr
  /-- Result references in source order. -/
  outputs : List RefExpr
  /-- Actual instruction sequence. -/
  code : List Instr

/-- Movement writes and advances once per cell. All other operations are free. -/
def delta : Rule → Nat
  | .store slot => slot.2
  | _ => 0

/-- Exactly one fallthrough branch, no range checks. -/
def Instance.compiled (q : Instance) : Compiled :=
  let n := delta q.rule
  ⟨q.code,[⟨.fallthrough,n,n,q.outputs⟩],0,none⟩

/-- A physical invocation, including its actual argument and output variable lists. -/
def invocation (p : V1.Sierra) (i : Nat) : Option (Nat × List Nat × List Nat) := do
  let .invoke lf xs [⟨none,ys⟩] ← p.stmts[i]? | none
  return (lf,xs,ys)

variable {p : V1.Sierra} {site : Option Site}

/-- All input slots, including empty fields, in order. -/
def required (s : Site) (r : Rule) : List Need := s.args.zip (r.inputs.map Prod.fst)

/-- An operand is consumed once. A fresh output may only reuse an input name. -/
def Names (p : V1.Sierra) (s : Site) (r : Report) (q : Instance) : Prop :=
  invocation p s.index = some (q.lf,s.args,q.results) ∧
    s.branches.map (fun b => (b.target,b.results)) = [(none,q.results)] ∧
    s.args.Nodup ∧ q.results.Nodup ∧ s.args.length = q.rule.inputs.length ∧
    q.results.length = q.rule.outputs.length ∧
    (s.args.mapM (live r s.index)) = some q.inputs ∧
    (q.results.mapM (live r (s.index+1))) = some q.outputs ∧
    s.args.all (fun x => q.results.contains x || (LocalStore.binding r (s.index+1) x).isNone) ∧
    q.results.all (fun x => s.args.contains x || (LocalStore.binding r s.index x).isNone) ∧
    Messages.owner p s.index = Messages.owner p (s.index+1)

instance (p : V1.Sierra) (s : Site) (r : Report) (q : Instance) : Decidable (Names p s r q) := by
  unfold Names
  infer_instance

/-- Bind input widths, result widths, offsets, words, hints, and all actual
physical references to both the receipt and the mathematical implementation. -/
def Placed (u : Scope p) (ctx : ImplCtx) (q : Instance) : Prop :=
  let s := u.site
  let c := q.compiled
  q.inputs.map List.length = q.rule.inputs.map Prod.snd ∧
    q.outputs.map List.length = q.rule.outputs.map Prod.snd ∧
    (envAt u.report.envs s.index).bind (fun e => Refine.Env.get e s.args) = some q.inputs ∧
    (impl q.rule).build 0 q.inputs = some c ∧
    compAt p s.image s.cert u.md u.report.envs s.index = some c ∧
    s.Fallthrough p (impl q.rule) q.inputs.length c.size (some (delta q.rule)) q.outputs ∧
    ctx.outs = [q.outputs] ∧ (ctx.code ()).take c.size = wordsOf q.code ∧
    s.image.slice s.pc c.size = wordsOf q.code ∧ s.image.hintsIn s.pc (s.pc+c.size) = []

instance (u : Scope p) (ctx : ImplCtx) (q : Instance) : Decidable (Placed u ctx q) := by
  unfold Placed
  infer_instance

/-- The checked active closure, with no external provenance witnesses. -/
def Supported (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance) : Prop :=
  Declared p d ctx q.lf q.rule ∧ Names p u.site u.report q ∧ Placed u ctx q ∧
    let need := required u.site q.rule
    Verified u (candidate u need) need

instance (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance) :
    Decidable (Supported u d ctx q) := by
  unfold Supported
  infer_instance

/-- Only generic names with an independently checked packet law. -/
def families := ["store_temp","drop","dup","rename","struct_construct","struct_deconstruct",
  "struct_snapshot_deconstruct","enum_init","snapshot_take"]

/-- Build a candidate from the actual program and replay. -/
def identify (u : Scope p) (d : V1.Decl) : Option Instance := do
  guard (families.contains d.generic)
  let (lf,_,results) ← invocation p u.site.index
  let k ← specialize p d
  let rs ← u.site.args.mapM (live u.report u.site.index)
  let c ← (impl k).build 0 rs
  let [b] := c.branches | none
  return ⟨lf,k,results,rs,b.outs,c.code⟩

/-- Only the matched site and its own checked report may be used. -/
def scope (g : Graph p) (b : LocalStore.Bound p site) : Scope p :=
  ⟨g,b.site,b.md,b.checked.val⟩

/-- Refuse unsupported signatures, missing source proofs, or physical mismatches. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : LocalStore.Bound p site) (g : Graph p) :
    Option {q // Supported (scope g b) d ctx q} := do
  let q ← identify (scope g b) d
  if ok : Supported (scope g b) d ctx q then return ⟨q,ok⟩ else none

private theorem productEval (op : Op) (l : Layout) {ms : List (Packet Felt)}
    (shape : ms.map stamp = l.fields) (R : RunContext) (fresh : Felt) :
    Executable.run R fresh (impl (.record op l)) (MathStruct.inputs op (ms.map Prod.snd)) =
      some (0, MathStruct.outputs op (ms.map Prod.snd)) := by
  by_cases pack : op = .pack
  · subst op
    rfl
  · have used : impl (.record op l) = .structDeconstruct (l.fields.map Prod.snd) := by
      cases op <;> first | rfl | contradiction
    let v := (ms.map Prod.snd).flatten
    let widths := l.fields.map Prod.snd
    have size : v.length = widths.sum := by
      rw [show v = _ from rfl, List.length_flatten, MathComposite.lengths shape]
    have step : Executable.step R fresh (.structDeconstruct widths) [v] =
        if h : v.length = widths.sum then
          some ⟨0, splitBy widths v, ⟨v,rfl,h⟩, ⟨rfl,v,rfl,rfl⟩⟩
        else none := rfl
    rw [used,MathStruct.inputs,MathStruct.outputs,ite_eq_right pack,ite_eq_right pack,Executable.run,step,
      dite_eq_left size]
    change some (0,splitBy widths v) = _
    rw [show widths = _ from (MathComposite.lengths shape).symm, MathStruct.partition]

/-- The executable interpreter computes the same branch and all the same
cells for each opaque input. In particular no heap filler affects this answer. -/
theorem evaluator {r : Rule} {ms : List (Packet Felt)} (shape : ms.map stamp = r.fields)
    (R : RunContext) (fresh : Felt) :
    let e := MathComposite.effect r ms
    Executable.run R fresh (impl r) ((r.arguments ms).map Prod.snd) =
      some (e.branch,e.outputs.map Prod.snd) := by
  cases r with
  | record op l =>
    simp only [Rule.arguments,MathComposite.effect,Rule.effect,MathStruct.input_cells,
      MathStruct.output_cells]
    exact productEval op l shape R fresh
  | move k s =>
    obtain ⟨⟨id,x⟩,rfl,_⟩ := List.map_eq_singleton_iff.mp shape
    simp only [MathComposite.effect,Rule.effect,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    cases k <;> rfl
  | inject v =>
    obtain ⟨⟨id,x⟩,rfl,_⟩ := List.map_eq_singleton_iff.mp shape
    simp only [MathComposite.effect,Rule.effect,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change some (0,[Felt.ofInt (selector v.count v.index : Int) ::
      (List.replicate v.padding 0 ++ x)]) = _
    rw [Felt.ofInt_natCast]
    rfl
  | store s | snapshot s _ =>
    obtain ⟨⟨id,x⟩,rfl,_⟩ := List.map_eq_singleton_iff.mp shape
    simp only [MathComposite.effect,Rule.effect,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

/-- The physical domain is nonempty even at zero width. This witness is
a packet, not a claim of numeric validity or ownership. -/
theorem inhabited (r : Rule) : ∃ ms : List (Packet Felt), ms.map stamp = r.fields := by
  refine ⟨r.fields.map (fun s => (s.1,List.replicate s.2 0)),?_⟩
  rw [List.map_map]
  simp [Function.comp_def,stamp]

/-- Every assertion concerns the actual checked declaration, producer slots
and machine code, in addition to the standalone constructive witness. -/
structure Evidence (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance) : Prop where
  /-- Exact binding at this instruction. -/
  selected : Supported u d ctx q
  /-- All demanded variables have a finite nominal derivation. -/
  sources : ∀ a ∈ required u.site q.rule, Origin u u.site.index a
  /-- The value-level law is nonvacuous. -/
  packet : ∃ ms : List (Packet Felt), ms.map stamp = q.rule.fields
  /-- Universal mathematical and implementation agreement. -/
  total : ∀ ms : List (Packet Felt), ms.map stamp = q.rule.fields →
    let xs := q.rule.arguments ms
    let e := MathComposite.effect q.rule ms
    check (version q.rule) q.rule xs e ∧
      xs.map stamp = q.rule.inputs ∧ e.outputs.map stamp = q.rule.outputs ∧
      ∀ R fresh, Executable.run R fresh (impl q.rule) (xs.map Prod.snd) =
        some (e.branch,e.outputs.map Prod.snd) ∧
        MathComposite.Agreement ((impl q.rule).sem R) ((impl q.rule).build 0) (xs.map Prod.snd) e

variable {u : Scope p} {d : V1.Decl} {ctx : ImplCtx} {q : Instance}

theorem complete (ok : Supported u d ctx q) : Evidence u d ctx q := by
  have fit : q.rule.Fits := ok.1.2.2.2.2.2.2.2.2.1
  refine ⟨ok,fun _ ha => rooted ok.2.2.2 ha,inhabited _,?_⟩
  intro ms shape
  have tags := nominal fit Felt.ofNat' shape
  refine ⟨check_iff.mpr ⟨rfl,fit,ms,shape,rfl,rfl⟩,tags.1,tags.2,?_⟩
  intro R fresh
  refine ⟨evaluator shape R fresh,?_⟩
  rw [sem_eq,build_eq]
  exact MathComposite.agree fit shape

/-- The layout domain needs no width or copy guard beyond `Fits`. The
packet law holds for every rule it resolves, including the zero-width
payloads and duplicatable snapshots that the exact tree refuses, because
every cell is opaque to every operation except a selector and its fill. -/
theorem layout_law {p : V1.Sierra} {d : V1.Decl} {r : Rule} (_ : layoutRule p d = some r)
    (fit : r.Fits) {ms : List (Packet Felt)} (shape : ms.map stamp = r.fields) (R : RunContext) :
    MathComposite.Agreement ((impl r).sem R) ((impl r).build 0) ((r.arguments ms).map Prod.snd)
      (MathComposite.effect r ms) := by
  rw [sem_eq,build_eq]
  exact MathComposite.agree fit shape

/-- All exits of the actual fragment agree, including every physical store
cell. The memory and starting registers may differ from the standalone frame. -/
theorem actual (ok : Evidence u d ctx q) {ms : List (Packet Felt)} (shape : ms.map stamp = q.rule.fields)
    (R : RunContext) {mem : Memory} {s t : Registers} {steps : Nat}
    (ready : q.compiled.Setting ((impl q.rule).sem R) q.inputs mem s
      ((q.rule.arguments ms).map Prod.snd))
    (trace : RunIn mem (InRange s.pc q.compiled.size) steps s t)
    (exit : ¬ InRange s.pc q.compiled.size t.pc) :
    MathComposite.Observation ((impl q.rule).sem R) ((q.rule.arguments ms).map Prod.snd)
      (MathComposite.effect q.rule ms) q.compiled mem s t steps :=
  ((ok.total ms shape).2.2.2 R 0).2.exits _ _ _ _ _ _
    ok.selected.2.2.1.2.2.2.1 ready trace exit

end HairyCairoChecker.Math.Composite
