import HairyCairoChecker.Math.Composite
import HairyCairoChecker.Math.InspectTrace

/-! # Matching the entire branch table to an actual accepted statement -/

namespace HairyCairoChecker.Math.Inspect

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.Inspect HairyCairoSpec.Refine.MathInspect V1

/-- Complete candidate. Its two builds differ only in operand references. -/
structure Instance where
  /-- Actual declaration. -/
  lf : Nat
  /-- Operand variable. -/
  x : Nat
  /-- Fully specialized input and outputs. -/
  layout : Layout
  /-- Physical expression for the entire operand. -/
  ref : RefExpr
  /-- Actual machine fragment. -/
  code : Compiled
  /-- Standalone fragment for totality. -/
  localCode : Compiled

/-- Exact variable lists and source targets, retaining all branches in order. -/
def invocation (p : V1.Sierra) (i : Nat) :
    Option (Nat × List Nat × List (Option Nat × List Nat)) := do
  let .invoke lf args bs ← p.stmts[i]? | none
  return (lf,args,bs.map fun b => (b.target,b.results))

/-- Word address of a source successor. The arm check requires a real target. -/
def target (s : Site) (k : Nat) : Nat :=
  pcOfCert s.cert ((s.branches[k]?.bind (·.target)).getD (s.index+1))

/-- If a successor returns immediately, require the correct nominal slot
in that same function's declared signature. -/
def immediate (p : V1.Sierra) (i y typ : Nat) : Bool := Id.run do
  match p.stmts[i]? with
  | none => return false
  | some (.invoke ..) => return true
  | some (.ret ys) =>
    let [f] := p.funcs.filter (fun f => f.entry == Messages.owner p i) | return false
    return decide ys.Nodup && ys.length == f.rets.length && ys.contains y &&
      f.rets[ys.idxOf y]? == some typ

variable {p : V1.Sierra}

/-- Exact result names, references, shifted suffix, signed jump displacement,
scope, output identity and consumption on this branch. -/
def edge (u : Composite.Scope p) (q : Instance) (k : Nat) : Bool := Id.run do
  let s := u.site
  let some ⟨dest,[y]⟩ := s.branches[k]? | return false
  let some br := q.code.branches[k]? | return false
  let j := dest.getD (s.index+1)
  let (typ,width) := q.layout.arm k
  let out := RefExpr.shift br.apChange (q.ref.tail.drop (q.layout.capacity-width))
  return dest.isNone == (k == 0) && (br.exit == .fallthrough) == (k == 0) &&
    (s.pc : Int) + exitOffset q.code.size br.exit == (target s k : Int) &&
    j < p.stmts.size && Messages.owner p j == Messages.owner p s.index &&
    p.typeSize typ == some width && out.length == width && br.outs == [out] &&
    Composite.live u.report j y == some out && immediate p j y typ &&
    (q.x == y || ((LocalStore.binding u.report j q.x).isNone &&
      (LocalStore.binding u.report s.index y).isNone))

/-- All arms, including singleton and zero-width outputs, are live and
associated with their exact mathematical AP, target and time. -/
def Arm (u : Composite.Scope p) (q : Instance) (k : Nat) : Prop :=
  let s := u.site
  let pc := target s k
  pc < s.cert.codeSize ∧ edge u q k ∧ Aligned q.layout q.code s.pc k pc ∧
    Aligned q.layout q.localCode s.pc k pc ∧ InspectTrace.ready q.layout q.localCode s.pc k

instance (u : Composite.Scope p) (q : Instance) (k : Nat) : Decidable (Arm u q k) := by
  unfold Arm
  infer_instance

/-- Both physical and canonical code use the registry with the same jump
offsets. Only the actual code is compared with serialized instructions. -/
def Placed (u : Composite.Scope p) (ctx : ImplCtx) (q : Instance) : Prop :=
  let s := u.site
  let op := impl ctx q.layout
  let c := q.code
  let T := jumpOffset s.cert s.index s.branches
  let hints := (op.hints [q.ref]).map fun (i,h) => (s.pc+i,h)
  op.build T [q.ref] = some c ∧
    op.build T (InspectTrace.refs q.layout.capacity) = some q.localCode ∧
    s.cert.codeSize ≤ 2^64 ∧ (q.layout.modern → s.cert.upstream = .cairo222) ∧
    s.cert.stmts.size = p.stmts.size ∧ s.cert.codeSize ≤ s.image.bytecode.size ∧
    s.image.upstream.all (· == s.cert.upstream) ∧
    s.pc + c.size = pcOfCert s.cert (s.index+1) ∧ q.localCode.size = c.size ∧
    c.rcBase = none ∧ c.rcUses = 0 ∧ c.branches.length = q.layout.count ∧
    q.localCode.branches.length = q.layout.count ∧
    compAt p s.image s.cert u.md u.report.envs s.index = some c ∧
    s.image.slice s.pc c.size = wordsOf c.code ∧ (ctx.code ()).take c.size = wordsOf c.code ∧
    s.image.hintsIn s.pc (s.pc+c.size) = hints ∧
    (s.cert.stmts[s.index]?.map fun st => (st.impl,st.align,st.hints)) =
      some (op.certName,0,hints.map fun (pc,_) => (pc,op.lemmaName.toString)) ∧
    (s.cert.stmts[s.index]?.map fun st => st.branches.map fun b => (b.apChange,b.refsOut)) =
      some (c.branches.map fun br => (some br.apChange,br.outs)) ∧
    ctx.outs = c.branches.map (·.outs)

instance (u : Composite.Scope p) (ctx : ImplCtx) (q : Instance) :
    Decidable (Placed u ctx q) := by unfold Placed; infer_instance

/-- All physical and nominal claims use the same program, site and report. -/
def Supported (u : Composite.Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance) : Prop :=
  let s := u.site
  let need := [(q.x,q.layout.id)]
  Declared p d ctx q.lf q.layout ∧ Placed u ctx q ∧
    (List.range q.layout.count).all (fun k => decide (Arm u q k)) ∧
    Composite.Verified u (Composite.candidate u need) need ∧
    invocation p s.index = some (q.lf,s.args,s.branches.map fun b => (b.target,b.results)) ∧
    s.args = [q.x] ∧ s.branches.length = q.layout.count ∧
    q.ref.length = q.layout.capacity + 1 ∧ Composite.live u.report s.index q.x = some q.ref ∧
    (envAt u.report.envs s.index).bind (fun e => Refine.Env.get e s.args) = some [q.ref]

instance (u : Composite.Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance) :
    Decidable (Supported u d ctx q) := by unfold Supported; infer_instance

/-- Recover the actual kernel fragment from the physical certificate. -/
theorem compiled {u : Composite.Scope p} {d : V1.Decl} {ctx : ImplCtx} {q : Instance}
    (ok : Supported u d ctx q) :
    compAt p u.site.image u.site.cert u.md u.report.envs u.site.index = some q.code := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := ok.2.1
  exact eq

/-- Recover any arm without assuming it was taken in a test execution. -/
theorem arm {u : Composite.Scope p} {d : V1.Decl} {ctx : ImplCtx} {q : Instance}
    (ok : Supported u d ctx q) {k : Nat} (hk : k < q.layout.count) : Arm u q k :=
  of_decide_eq_true (List.all_eq_true.mp ok.2.2.1 k (List.mem_range.mpr hk))

/-- Match only these exact generic IDs. -/
def families := ["enum_match","enum_snapshot_match","enum_match_v2"]

/-- Build candidates using the actual and standalone input frames. -/
def identify (u : Composite.Scope p) (d : V1.Decl) (ctx : ImplCtx) : Option Instance := do
  guard (families.contains d.generic)
  let s := u.site
  let (lf,[x],_) ← invocation p s.index | none
  let l ← specialize p d
  let ref ← Composite.live u.report s.index x
  let T := jumpOffset s.cert s.index s.branches
  let op := impl ctx l
  return ⟨lf,x,l,ref,← op.build T [ref],← op.build T (InspectTrace.refs l.capacity)⟩

/-- Fail closed on every unresolved declaration, branch, producer or trace. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : LocalStore.Bound p site) (g : Composite.Graph p) :
    Option {q // Supported (Composite.scope g b) d ctx q} := do
  let q ← identify (Composite.scope g b) d ctx
  if ok : Supported (Composite.scope g b) d ctx q then return ⟨q,ok⟩ else none

end HairyCairoChecker.Math.Inspect
