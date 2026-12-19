import HairyCairoChecker.Math.NarrowSource

/-! # Binding a checked two-branch cast to its precise artifact -/

namespace HairyCairoChecker.Math.NarrowSite

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine V1 NarrowSource

/-- The declaration, inputs, outputs and destinations of the cast. -/
structure Row where
  /-- Libfunc declaration. -/
  lf : Nat
  /-- Range-check variable. -/
  rc : Nat
  /-- Tested value. -/
  x : Nat
  /-- Updated cursor on success. -/
  advanced : Nat
  /-- Successful conversion. -/
  result : Nat
  /-- Updated cursor on failure. -/
  rejected : Nat
  /-- Failure destination. -/
  target : Nat
  deriving DecidableEq, Repr

/-- No extra input, output, reversed fallthrough or extra arm. -/
def read (p : V1.Sierra) (i : Nat) : Option Row := do
  let .invoke lf [rc,x] [⟨none,[next,y]⟩,⟨some j,[fail]⟩] ← p.stmts[i]? | none
  return ⟨lf,rc,x,next,y,fail,j⟩

/-- Ordered two-arm checked cast. -/
def role (op : Impl) (rc src dst : Nat) : Role := ⟨op,[rc,src],[[rc,dst],[rc]]⟩

/-- The instruction hint strings and their associated proof name. -/
structure Hints where
  /-- Relative hint positions, in order. -/
  entries : List (Nat × String)
  /-- The lemma cited by the artifact certificate. -/
  proof : String

/-- The two exact branches, their targets, variable names and declaration. -/
def Source (p : V1.Sierra) (s : Site) (roles : Producers) (row : Row) (k : Role) : Prop :=
  read p s.index = some row ∧ row.lf < 2^64 ∧ row.rc ≠ row.x ∧ row.advanced ≠ row.result ∧
    (p.libfuncs.map Prod.fst).Nodup ∧ (p.libfuncs.lookup row.lf).bind roles = some k ∧
    (p.libfuncs.filter fun (_,d) => roles d == some k).map Prod.fst = [row.lf] ∧
    s.args = [row.rc,row.x] ∧ s.branches.map (fun b => (b.target,b.results)) =
      [(none,[row.advanced,row.result]),(some row.target,[row.rejected])] ∧
    s.index+1 < p.stmts.size ∧ row.target < p.stmts.size ∧
    Messages.owner p s.index = Messages.owner p (s.index+1) ∧
    Messages.owner p s.index = Messages.owner p row.target

instance (p : V1.Sierra) (s : Site) (roles : Producers) (row : Row) (k : Role) :
    Decidable (Source p s roles row k) := by
  unfold Source
  infer_instance

/-- Exact checked words, relocated branch, hint text, reference changes,
AP deltas and actual registry build, all on the same receipt. -/
def Placed (p : V1.Sierra) (ctx : ImplCtx) (m : Meta) (s : Site) (r : Report) (row : Row)
    (op : Impl) (refs : List RefExpr) (target : Nat) (code : Compiled) (hints : Hints) : Prop :=
  s.cert.stmts.size = p.stmts.size ∧ s.cert.codeSize ≤ s.image.bytecode.size ∧
    s.cert.codeSize ≤ 2^64 ∧ s.image.upstream.all (· == s.cert.upstream) ∧
    pcOfCert s.cert (s.index+1) = s.pc + code.size ∧
    pcOfCert s.cert row.target = s.pc + target ∧ s.pc + target < s.cert.codeSize ∧
    jumpOffset s.cert s.index s.branches = target ∧
    ((envAt r.envs s.index).bind fun e => Refine.Env.get e s.args) = some refs ∧
    op.build target refs = some code ∧
    compAt p s.image s.cert m r.envs s.index = some code ∧
    s.image.slice s.pc code.size = wordsOf code.code ∧ (ctx.code ()).take code.size = wordsOf code.code ∧
    s.image.hintsIn s.pc (s.pc + code.size) = hints.entries.map (fun (i,h) => (s.pc+i,h)) ∧
    (s.cert.stmts[s.index]?.map fun st => (st.impl, st.align, st.hints)) =
      some (op.certName, 0, hints.entries.map fun (i,_) => (s.pc+i,hints.proof)) ∧
    (s.cert.stmts[s.index]?.map fun st => st.branches.map fun b => (b.apChange,b.refsOut)) =
      some (code.branches.map fun b => (some b.apChange,b.outs)) ∧
    ctx.outs = code.branches.map (·.outs)

instance (p : V1.Sierra) (ctx : ImplCtx) (m : Meta) (s : Site) (r : Report) (row : Row)
    (op : Impl) (refs : List RefExpr) (target : Nat) (code : Compiled) (hints : Hints) :
    Decidable (Placed p ctx m s r row op refs target code hints) := by
  unfold Placed
  infer_instance

theorem compiled {p : V1.Sierra} {ctx : ImplCtx} {m : Meta} {s : Site} {r : Report} {row : Row}
    {op : Impl} {refs : List RefExpr} {target : Nat} {code : Compiled} {hints : Hints}
    (placed : Placed p ctx m s r row op refs target code hints) :
    compAt p s.image s.cert m r.envs s.index = some code := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, equal, _⟩ := placed
  exact equal

/-- Assemble the source check from exactly this kernel receipt. -/
def context {p : V1.Sierra} {site : Option Site} (b : LocalStore.Bound p site)
    (roles : Producers) : Context := ⟨p,b.site.image,b.site.cert,b.md,b.checked.val,roles⟩

/-- Both input types must have independent derivations, including all joins. -/
def Inputs (u : Context) (i : Nat) (row : Row) (rc src : Nat) : Prop :=
  Origin u i row.rc rc ∧ Origin u i row.x src

/-- Exhaustion or either failed derivation denies coverage. -/
def inputs (u : Context) (i : Nat) (row : Row) (rc src : Nat) :
    Option (PLift (Inputs u i row rc src)) :=
  if a : verify u (i+1) i row.rc rc then
    if b : verify u (i+1) i row.x src then some ⟨verified a, verified b⟩ else none
  else none

end HairyCairoChecker.Math.NarrowSite
