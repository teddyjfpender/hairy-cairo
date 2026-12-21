import HairyCairoChecker.Source.ProgramProof

/-! # A direct function call inside a realized parent trace

Resolve the actual Sierra declaration and fallthrough. Replay from the parent's
start in its own memory, enter the child with its real frame, and check the
child's return through the continuation. Determinism then identifies the
replayed segment inside the already realized execution of the parent.
-/

namespace HairyCairoChecker.Source.DirectCall

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1 ProgramProof

/-- A PC can be shared by several zero-length statements. Use the exact
function position and its statement interval instead of guessing from PCs. -/
def index (p : V1.Sierra) (f : SFunc) : Nat := p.funcs.findIdx (·.id == f.id)

/-- A statement belongs to the indexed function, in increasing entry order. -/
def Owns (p : V1.Sierra) (f : SFunc) (i : Nat) : Prop :=
  p.funcs[index p f]? = some f ∧ f.entry ≤ i ∧ i < p.stmts.size ∧
    i < (p.funcs[index p f+1]?.map (·.entry)).getD p.stmts.size

private instance (p : V1.Sierra) (f : SFunc) (i : Nat) : Decidable (Owns p f i) := by
  unfold Owns
  infer_instance

/-- The signed immediate displacement is fixed by the actual two statement offsets. -/
def displacement (cert : Cert) (site : Nat) (child : SFunc) : Int :=
  (pcOfCert cert child.entry : Int) - pcOfCert cert site

private def callRow (s : CStmt) (change : Option Nat) : Bool :=
  s.impl == "function_call" && s.hints.isEmpty && s.align == 0 &&
    s.branches.map (·.apChange) == [change]

/-- A declaration at the actual child entry selects the tracking policy.
The producer cannot request it merely by reporting an unknown delta. -/
def revokes (p : V1.Sierra) (child : SFunc) : Bool :=
  match p.stmts[child.entry]? with
  | some (.invoke lf _ _) =>
    (p.libfuncs.lookup lf).any (·.generic == "revoke_ap_tracking")
  | _ => false

/-- Match the nullary, result-free entry and its exact fallthrough.
The tracking operation itself must have zero code length. -/
def revocation (p : V1.Sierra) (cert : Cert) (child : SFunc) : Bool :=
  match p.stmts[child.entry]?, cert.stmts[child.entry]? with
  | some (.invoke lf [] [⟨none,[]⟩]), some row =>
    (p.libfuncs.lookup lf).any (fun d => d.generic == "revoke_ap_tracking" && d.args.isEmpty) &&
    row.impl == "revoke_ap_tracking" && row.align == 0 && row.hints.isEmpty &&
    cert.stmts[child.entry+1]?.map (·.pc) == some row.pc &&
    match row.branches with
    | [⟨none,[]⟩] => true
    | _ => false
  | _, _ => false

/-- Known AP changes are measured on the actual segment. Only the proved
revoking leaf has an unknown static change. Its two links and two target
cells still have to be accounted for by physical execution. -/
def Change (p : V1.Sierra) (cert : Cert) (child : SFunc) (site change : Nat) : Prop :=
  if revokes p child then
    revocation p cert child ∧ change = 4 ∧ cert.stmts[site]?.any (callRow · none)
  else cert.stmts[site]?.any (callRow · (some change)) = true

private instance (p : V1.Sierra) (cert : Cert) (child : SFunc) (site change : Nat) :
    Decidable (Change p cert child site change) := by
  unfold Change
  infer_instance

/-- Bind both signatures to real entries. The continuation is the next
Sierra statement in the same function and starts at the saved return PC. -/
def Layout (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (caller child : SFunc)
    (callerOffset site exitRow change : Nat) : Prop :=
  (p.funcs.map SFunc.id).Nodup ∧ (p.funcs.map SFunc.entry).Pairwise (· < ·) ∧
  (p.libfuncs.map Prod.fst).Nodup ∧ index p caller ≠ index p child ∧
  Owns p caller site ∧ Owns p caller (site+1) ∧ Owns p child exitRow ∧
  cert.entries[index p caller]? = some (some callerOffset) ∧
  cert.entries[index p child]? = some (some (pcOfCert cert child.entry)) ∧
  callerOffset = pcOfCert cert caller.entry ∧
  Change p cert child site change ∧
  cert.stmts[site+1]?.map (·.pc) = some (pcOfCert cert site + 2) ∧
  cert.stmts[exitRow]?.any (fun s => s.impl == "return" && s.branches.isEmpty) ∧
  c.slice (pcOfCert cert site) 2 = (callInstr (displacement cert site child)).words ∧
  c.slice (pcOfCert cert exitRow) 1 = retInstr.words

private instance (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (caller child : SFunc)
    (callerOffset site exitRow change : Nat) :
    Decidable (Layout p c cert caller child callerOffset site exitRow change) := by
  unfold Layout
  infer_instance

/-- The declaration used by the strict interpreter has exactly this callee
and a single fallthrough. The child returns from the checked statement. -/
def Direct (p : V1.Sierra) (md : Meta) (site exitRow : Nat) (child : SFunc) : Prop :=
  ∃ actual results xs, directCallAt p md site = some (child,actual,results) ∧
    strictMeaning p md site = some (.call child.entry (child.params.map Prod.fst) actual results) ∧
    strictMeaning p md exitRow = some (.ret xs) ∧
    actual.length = child.params.length ∧ results.length = child.rets.length ∧
    xs.length = child.rets.length

private def direct (p : V1.Sierra) (md : Meta) (site row : Nat) (child : SFunc) :
    Except String (PLift (Direct p md site row child)) := do
  match hc : directCallAt p md site, hr : p.stmts[row]? with
  | some (g,a,r), some (.ret xs) =>
    if h : g = child ∧ a.length = child.params.length ∧ r.length = child.rets.length ∧
        xs.length = child.rets.length then
      match src : sourceAt p md site with
      | none =>
        return ⟨a,r,xs,h.1 ▸ hc,Automatic.direct src (h.1 ▸ hc),strictRet hr,h.2⟩
      | _ => throw "local implementation"
    else throw "target or arity"
  | _, _ => throw "not a direct call and return"

/-- Instruction counts and boundaries within this one parent execution. -/
structure Window where
  /-- Steps preceding CALL. -/
  preceding : Nat
  /-- Child steps before RET. -/
  inner : Nat
  /-- Registers at the certified CALL statement. -/
  before : Registers
  /-- Registers at the actual child entry. -/
  entry : Registers
  /-- Child return statement index. -/
  row : Nat
  /-- Registers at the checked child RET. -/
  final : Registers
  /-- Original caller frame, after RET. -/
  resume : Registers

private abbrev AnyPath (m : Memory) := RunS m (fun _ => True)

private def seek (m : Memory) (hit : Registers → Bool) :
    Nat → (s : Registers) → Option {z : Nat × Registers // AnyPath m z.1 s z.2}
  | 0, s => if hit s then some ⟨(0,s),.done _⟩ else none
  | fuel+1, s => do
    if hit s then return ⟨(0,s),.done _⟩
    let ⟨t,step⟩ ← Automatic.hop m s
    let ⟨(n,u),path⟩ ← seek m hit fuel t
    return ⟨(n+1,u),.step trivial step path⟩

/-- Untrusted search for a call plan: the `width` cells below AP at the first
visit of `site` in the frame of `s`. Nothing returned here carries authority;
`verify` rechecks the cells, the frame and the call against the parent run. -/
def observe (cert : Cert) (img : Array Felt) (s : Registers) (steps site width : Nat) :
    Option (List Felt) := do
  let mem := Automatic.memoryAt img
  let here := fun u : Registers => u.pc == 1 + pcOfCert cert site && u.fp == s.fp
  let ⟨(_,before),_⟩ ← seek mem here steps s
  (stackRef width).eval mem before

private def firstRC (img : Array Felt) (s : Registers) : Nat :=
  ((img[s.fp-1]?).getD 0).val

/-- No default zeros outside the witness. Every cell between the declared
input and output RangeCheck pointers is present and below the field bound
for a range-check cell. Each pointer is the one used in this frame. -/
def Range (p : V1.Sierra) (child : SFunc) (img : Array Felt) (s : Registers)
    (args outs : List Sierra.Value) : Prop :=
  ((child.params.map Prod.snd ++ child.rets).any (plainType p · "RangeCheck")) →
    ∃ x y, args.head? = some [x] ∧ outs.head? = some [y] ∧
      firstRC img s ≤ x.val ∧ x.val ≤ y.val ∧ y.val ≤ img.size ∧
      ∀ j, x.val ≤ j → j < y.val → ∃ v, img[j]? = some v ∧ v.val < 2^128

private def ranges (p : V1.Sierra) (child : SFunc) (img : Array Felt) (s : Registers)
    (args outs : List Sierra.Value) : Except String (PLift (Range p child img s args outs)) := do
  if h : (child.params.map Prod.snd ++ child.rets).any (plainType p · "RangeCheck") then
    match a : args.head?, b : outs.head? with
    | some [x],some [y] =>
      if fits : firstRC img s ≤ x.val ∧ x.val ≤ y.val ∧ y.val ≤ img.size then
        if cells : (List.range (y.val-x.val)).all fun j =>
            img[x.val+j]?.any (fun v => v.val < 2^128) then
          return ⟨by
            intro _
            refine ⟨x,y,a,b,fits.1,fits.2.1,fits.2.2,?_⟩
            intro j lo hi
            have here := List.all_eq_true.mp cells (j-x.val) (List.mem_range.mpr (by omega))
            simpa [Nat.add_sub_of_le lo,Option.any_eq_true] using here⟩
        else throw "out-of-range or missing builtin cell"
      else throw "builtin interval"
    | _, _ => throw "expected leading RangeCheck input and output"
  else return ⟨fun bad => (h bad).elim⟩

/-- Concrete segment before linking it to the complete execution of the caller.
Its replay begins at the real image entry and uses the original RC boundary. -/
structure Replayed (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (r : Report) (caller child : SFunc) (img : Array Felt) (s : Registers)
    (steps callerOffset site : Nat) (args outs : List Sierra.Value) (w : Window) : Prop where
  /-- Both real declarations and the actual fallthrough. -/
  direct : Direct p md site w.row child
  /-- Target, continuation, and AP change checked against this certificate. -/
  layout : Layout p c cert caller child callerOffset site w.row (w.resume.ap - w.before.ap)
  /-- The child is listed at the offset reached by CALL. -/
  listed : (child,some (pcOfCert cert child.entry)) ∈ p.funcs.zip cert.entries
  /-- The complete segment fits before the outer RET. -/
  fits : w.preceding + (w.inner + 2) ≤ steps
  /-- The loaded image contains the complete bytecode, including the continuation. -/
  loaded : Loaded (Automatic.memoryAt img) 1 c.bytecode.toList
  /-- Actual prefix steps, in the same memory. -/
  earlier : AnyPath (Automatic.memoryAt img) w.preceding s w.before
  /-- This is a call made by the original activation. -/
  callerFrame : w.before.fp = s.fp
  /-- The PC of that specific call. -/
  sitePc : w.before.pc = 1 + pcOfCert cert site
  /-- The caller PC and FP are ordinary machine addresses. -/
  small : w.before.pc < 2^64 ∧ w.before.fp < 2^64
  /-- The canonical direct CALL in the image. -/
  code : Loaded (Automatic.memoryAt img) w.before.pc (callInstr (displacement cert site child)).words
  /-- Actual entry step. -/
  call : Step (Automatic.memoryAt img) w.before w.entry
  /-- Exact entry PC. -/
  target : w.entry.pc = 1 + pcOfCert cert child.entry
  /-- All arguments, without a changed frame or manufactured range pointer. -/
  params : (paramCells args.flatten.length).eval (Automatic.memoryAt img) w.entry = some args.flatten
  /-- Every child step and prefix has the checked frame, AP and RC conditions. -/
  path : Automatic.Path (annotOf p c cert md r.envs) (Automatic.memoryAt img)
    w.entry.fp w.inner w.entry w.final
  /-- The physical child return and its certified statement. -/
  atRow : w.final.pc = 1 + pcOfCert cert w.row
  /-- Actual RET instruction. -/
  ret : Loaded (Automatic.memoryAt img) w.final.pc retInstr.words
  /-- Actual restoration step. -/
  back : Step (Automatic.memoryAt img) w.final w.resume
  /-- The child cannot consume the saved frame by moving AP backwards. -/
  forward : w.before.ap+2 ≤ w.resume.ap
  /-- The verifier's exact result on the actual input. -/
  result : Automatic.evaluate p md child args = .ok outs
  /-- Explicit range-check cells, when present. -/
  span : Range p child img s args outs

private def returnAt (p : V1.Sierra) (cert : Cert) (pc i : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.ret _) => pc == 1 + pcOfCert cert i
  | _ => false

/-- Extract a candidate from the actual caller image. This supplies a local
replay only. `verify` also binds it to a complete accepted parent execution. -/
def segment (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (r : Report) (caller child : SFunc) (img : Array Felt) (s : Registers)
    (steps callerOffset site : Nat) (args outs : List Sierra.Value) :
    Except String {w // Replayed p c cert md r caller child img s steps callerOffset site args outs w} := do
  let A := annotOf p c cert md r.envs
  let mem := Automatic.memoryAt img
  let here := fun u : Registers => u.pc == 1 + pcOfCert cert site && u.fp == s.fp
  let some ⟨(k,before),earlier⟩ := seek mem here steps s | throw "unreached caller PC"
  let some ⟨entry,call⟩ := Automatic.hop mem before | throw "invalid CALL"
  let stop := fun u : Registers => Automatic.atReturn A u.pc && u.fp == entry.fp
  let some ⟨(n,_),_⟩ := seek mem stop (steps - k - 1) entry | throw "child did not return"
  let some ⟨final,path⟩ := Automatic.replay A img entry.fp (firstRC img s) n entry
    | throw "child replay failed"
  let [row] := (List.range p.stmts.size).filter (returnAt p cert final.pc)
    | throw "ambiguous child return"
  let some ⟨resume,back⟩ := Automatic.hop mem final | throw "invalid RET"
  let ⟨binding⟩ ← direct p md site row child
  let ⟨layout⟩ ← ProgramProof.verify
    (Layout p c cert caller child callerOffset site row (resume.ap - before.ap)) "call layout"
  let some ⟨e,listed⟩ := Automatic.entryOf p cert child | throw "unlisted child"
  let ⟨expected,eval⟩ ← Automatic.attach (Automatic.evaluate p md child args)
  let ⟨span⟩ ← ranges p child img s args outs
  if h : e = pcOfCert cert child.entry ∧ k + (n + 2) ≤ steps ∧
      Automatic.loadTest mem 1 c.bytecode.toList ∧
      before.fp = s.fp ∧ before.pc = 1 + pcOfCert cert site ∧
      (before.pc < 2^64 ∧ before.fp < 2^64) ∧
      Automatic.loadTest mem before.pc (callInstr (displacement cert site child)).words ∧
      entry.pc = 1 + pcOfCert cert child.entry ∧
      (paramCells args.flatten.length).eval mem entry = some args.flatten ∧
      final.pc = 1 + pcOfCert cert row ∧ Automatic.loadTest mem final.pc retInstr.words ∧
      before.ap+2 ≤ resume.ap ∧ expected = outs then
    let ⟨addr,fits,loaded,frame,pc,small,hc,target,params,atRow,ret,forward,output⟩ := h
    return ⟨⟨k,n,before,entry,row,final,resume⟩,binding,layout,addr ▸ listed,fits,
      Automatic.loaded loaded,earlier,frame,pc,small,Automatic.loaded hc,call,target,params,path,atRow,
      Automatic.loaded ret,back,forward,output ▸ eval,span⟩
  else throw "call location, input, output or step mismatch"

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}
  {caller child : SFunc} {img : Array Felt} {s : Registers}
  {steps callerOffset site : Nat} {args outs : List Sierra.Value} {w : Window}

/-- A deterministic segment starting at the same state must be that very
prefix of the parent, including the parent's liveness at every step. -/
private theorem consume {m : Memory} {P Q : Registers → Prop} {n k : Nat} {a b t : Registers}
    (part : RunS m P k a b) (whole : RunS m Q n a t) (bound : k ≤ n) :
    RunS m Q k a b ∧ RunS m Q (n-k) b t := by
  induction part generalizing n t with
  | done => exact ⟨.done _,whole⟩
  | step _ first _ ih =>
    cases whole with
    | done => omega
    | step live next rest =>
      cases Automatic.uniqueStep first next
      obtain ⟨heard,after⟩ := ih rest (by omega)
      exact ⟨.step live first heard,by simpa using after⟩

/-- The actual parent trace contains this complete call and return, in order.
This includes both parent and child liveness conditions during the call. -/
def Embedded (A : Annot) (img : Array Felt) (steps : Nat) (s t : Registers) (w : Window) : Prop :=
  let m := Automatic.memoryAt img
  let live := A.Live m false 1 s.fp
  ∃ after, steps = w.preceding + (w.inner+2) + after ∧
    RunS m live w.preceding s w.before ∧
    RunS m live (w.inner+2) w.before w.resume ∧
    RunS m live after w.resume t

private theorem Replayed.embedded {t : Registers}
    (h : Replayed p c cert md r caller child img s steps callerOffset site args outs w)
    (path : RunS (Automatic.memoryAt img)
      ((annotOf p c cert md r.envs).Live (Automatic.memoryAt img) false 1 s.fp) steps s t) :
    Embedded (annotOf p c cert md r.envs) img steps s t w := by
  have fits := h.fits
  have inner : AnyPath (Automatic.memoryAt img) (w.inner+2) w.before w.resume :=
    .step trivial h.call (RunS.append (RunS.mono (fun _ _ => trivial) h.path.steps)
      (.step trivial h.back (.done _)))
  obtain ⟨first,remaining⟩ := consume h.earlier path (by omega)
  obtain ⟨middle,tail⟩ := consume inner remaining (by omega)
  exact ⟨_,by omega,first,middle,tail⟩

/-- Machine and semantic consequences of a direct call with this exact
frame. The caller's continuation observes the full flattened result. -/
structure Effect (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report)
    (child : SFunc) (img : Array Felt) (site : Nat) (args outs : List Sierra.Value)
    (w : Window) : Prop where
  /-- CALL stores the old frame pointer. -/
  savedFp : Automatic.memoryAt img w.before.ap = some (Felt.ofNat' w.before.fp)
  /-- CALL stores the exact address of its fallthrough. -/
  savedPc : Automatic.memoryAt img (w.before.ap+1) = some (Felt.ofNat' (w.before.pc+2))
  /-- The callee frame is immediately above both saved pointers. -/
  fp : w.entry.fp = w.before.ap+2
  /-- The argument cells were physically present before CALL. -/
  inputs : (stackRef args.flatten.length).eval (Automatic.memoryAt img) w.before = some args.flatten
  /-- The real nested frame satisfies the full backend assumptions. -/
  run : Automatic.Run p c cert md r child args (Automatic.memoryAt img) 1 w.entry w.final
  /-- The entire nested machine execution, including CALL and RET. -/
  machine : Casm.Run (Automatic.memoryAt img) (w.inner+2) w.before w.resume
  /-- Return to the exact stack of the original activation. -/
  restored : w.resume.fp = w.before.fp ∧ w.resume.ap = w.final.ap
  /-- Both the actual saved address and the next certified Sierra row. -/
  continuation : w.resume.pc = w.before.pc+2 ∧ w.resume.pc = 1 + pcOfCert cert (site+1)
  /-- A tracked entry must report the actual nonnegative AP movement. -/
  measured : revokes p child = false →
    ∃ n, w.resume.ap = w.before.ap + n ∧ cert.stmts[site]?.any (callRow · (some n))
  /-- Even the statically unknown call has a definite measured delta,
  tied to the actual child and its tracking instruction. -/
  changed : revokes p child → revocation p cert child ∧ w.resume.ap = w.before.ap+4 ∧
    cert.stmts[site]?.any (callRow · none)
  /-- Result seen both before RET and by the resumed caller. -/
  outputs : (stackRef outs.flatten.length).eval (Automatic.memoryAt img) w.final = some outs.flatten ∧
    (stackRef outs.flatten.length).eval (Automatic.memoryAt img) w.resume = some outs.flatten
  /-- Sierra safety, existence and uniqueness on exactly these child inputs. -/
  meaning : ∀ H, let V := Refine.Env.ofList (child.params.map Prod.fst) args
    ¬ IllTyped (strictMeaning p md) H child.entry V ∧
    Returns (strictMeaning p md) H child.entry V outs ∧
    ∀ ys, Returns (strictMeaning p md) H child.entry V ys → ys = outs

private theorem Replayed.effect
    (h : Replayed p c cert md r caller child img s steps callerOffset site args outs w)
    (accepted : Automatic.check p c cert md = .ok r)
    (size : 1 + c.bytecode.size < 2^64) :
    Effect p c cert md r child img site args outs w := by
  have valid : (callInstr (displacement cert site child)).valid := by rfl
  obtain ⟨saveFp,savePc,_,ap,fp⟩ := call_step valid h.code h.call
  have run : Automatic.Run p c cert md r child args (Automatic.memoryAt img) 1 w.entry w.final :=
    ⟨⟨_,h.listed,h.target⟩,h.loaded,size,fun _ => rfl,ap.trans fp.symm,h.params,
      h.path.ret,h.path.frame,false,_,h.path.steps,
      fun n u hr => (h.path.safe n u hr).1,fun n u i comp hr => (h.path.safe n u hr).2 i comp⟩
  obtain ⟨pc,restore,keep⟩ := call_ret valid h.code h.call h.small.1 h.small.2 h.path.frame h.ret h.back
  obtain ⟨_,_,_,_,_,_,_,_,_,_,change,next,_⟩ := h.layout
  have out := (Automatic.check_evaluated_sound accepted h.result run).1
  refine ⟨saveFp,savePc,fp,(paramCells_eval fp _).symm.trans h.params,run,
    .step h.call (Automatic.finish h.path.steps h.back),⟨restore,keep⟩,⟨pc,?_⟩,?_,?_,
    ⟨out,(stackRef_eval_ap keep _).trans out⟩,?_⟩
  · rw [pc,h.sitePc,Nat.add_assoc]
    unfold pcOfCert
    rw [next]
    rfl
  · intro tracked
    rw [Change, ite_eq_right (by simp [tracked])] at change
    have bound := h.forward
    exact ⟨w.resume.ap - w.before.ap,by omega,change⟩
  · intro revoke
    rw [Change, ite_eq_left revoke] at change
    obtain ⟨instruction,delta,claim⟩ := change
    have bound := h.forward
    exact ⟨instruction,by omega,claim⟩
  · exact fun H => (Automatic.evaluate_sound h.result H).2.2

/-- A source-policy parent, its actual execution and the exact nested child
trace in the identical image. No independent helper image is substituted. -/
def Checked {I L : Type} (policy : Policy I L) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (md : Meta) (r : Report) (layout : L) (parent : I) (site : Nat) (child : SFunc)
    (args outs : List Sierra.Value) : Prop :=
  let caller := policy.function layout parent
  let image := policy.image c parent
  let count := policy.steps parent
  let start := Automatic.start c (policy.offset parent) (policy.args parent)
  ∃ t w, Automatic.Execution p c cert md caller (policy.args parent) image count
      (policy.result parent) r (policy.offset parent) t ∧
    Replayed p c cert md r caller child image start count (policy.offset parent) site args outs w ∧
    Embedded (annotOf p c cert md r.envs) image count start t w ∧
    Effect p c cert md r child image site args outs w

/-- One checked direct call of an already realized source-policy entry.
The expected input and output groups come from the caller of this API. -/
def verify {I L : Type} (policy : Policy I L) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (md : Meta) (r : Report) (layout : L) (parent : I)
    (ran : policy.Ran p c cert md r layout parent) (site : Nat) (child : SFunc)
    (args outs : List Sierra.Value) :
    Except String (PLift (Checked policy p c cert md r layout parent site child args outs)) := do
  let ⟨w,localRun⟩ ← segment p c cert md r (policy.function layout parent) child
    (policy.image c parent) (Automatic.start c (policy.offset parent) (policy.args parent))
    (policy.steps parent) (policy.offset parent) site args outs
  return ⟨by
    obtain ⟨t,outer⟩ := ran
    exact ⟨t,w,outer,localRun,localRun.embedded outer.stepsToReturn,
      localRun.effect outer.accepted outer.machine.bound⟩⟩

end HairyCairoChecker.Source.DirectCall
