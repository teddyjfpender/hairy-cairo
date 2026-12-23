import HairyCairoChecker.SierraCasm.Linear
import HairyCairoChecker.SierraCasm.RcPlan
import HairyCairoSpec.Refine.Calls

/-! # The soundness kernel

`Glue.lean` is executable code with many moving parts (environment propagation, ap-change
derivation, hint accounting). This file re-checks what soundness needs, from the annotation the
glue computed (the references at each statement, `Report.envs`), with small pure functions whose
acceptance is *proved* to make the annotation valid in the sense of
`HairyCairoSpec.Refine.Annot.Valid`. With `Annot.sound` that gives `check_sound_callFree`: for
a call-free program, acceptance of a `complete` certificate implies that every run of each
function's code refines the local Sierra relation (`docs/spec/05-lean-spec.md` §5.3).

`kernelC` does the same for every program, calls included: it re-checks
`HairyCairoSpec.Refine.Annot.ValidC` (per-statement frame facts, `call rel k` to the callee's
entry, arguments at the stack top, results and surviving references after the call), and with
`Annot.soundC` that gives `check_sound`, i.e. `CheckSound` (REQ-SND-1).

`check` runs both kernels (the call-free one only for call-free programs) whenever the
certificate is `complete`, and rejects (`OBL-SOUND`) if either does. The glue checks still run
first and still give the precise obligation of a rejection; the kernels are what the theorems
are about. Gas amounts (upstream's metadata), the range-check contract and typing remain
hypotheses (see `HairyCairoSpec.Refine.Calls`).
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-! ## The annotation the checker builds -/

/-- First word of statement `i` (the certificate's), and `code_size` after the last. -/
def pcOfCert (cert : Cert) (i : Nat) : Nat := (cert.stmts[i]?.map (·.pc)).getD cert.codeSize

/-- The offset from statement `i` to its first jump target, as `Impl.build` takes it. -/
def jumpOffset (cert : Cert) (i : Nat) (brs : List SBranch) : Int :=
  match brs.findSome? (·.target) with
  | some t => (pcOfCert cert t : Int) - pcOfCert cert i
  | none => 0

/-- The registry implementation of invocation `i`, its arguments and branches. -/
def instAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (i : Nat) :
    Option (Impl × List Nat × List SBranch) :=
  match p.stmts[i]? with
  | some (.invoke lf args brs) =>
    match p.libfuncs.lookup lf with
    | some decl => (p.implFor decl (implCtx md c cert i)).map fun impl => (impl, args, brs)
    | none => none
  | _ => none

/-- The implementation the checker builds from the artifact's layout means what `meaning` says. -/
theorem meaning_of_instAt {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {i : Nat}
    {impl : Impl} {args : List Nat} {brs : List SBranch}
    (h : instAt p c cert md i = some (impl, args, brs)) :
    meaning p md i = some (.invoke impl.sem args (branchTargets i brs)) := by
  unfold instAt at h
  unfold meaning
  split at h
  · rename_i lf args' brs' hs
    rw [hs]
    split at h
    · rename_i decl hd
      simp only [hd]
      have hsem := Sierra.implFor_sem p decl (implCtx_gas md c cert i)
      cases hi : p.implFor decl (implCtx md c cert i) with
      | none => rw [hi] at h; cases h
      | some impl' =>
        rw [hi] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hi] at hsem
        cases hm : p.implFor decl (metaCtx md i) with
        | none => rw [hm] at hsem; cases hsem
        | some impl'' =>
          rw [hm] at hsem
          simp only [Option.map_some, Option.some.injEq] at hsem
          simp [hsem]
    · cases h
  · cases h

/-- The references the glue computed at statement `i`. -/
def envAt (envs : Array (Option Env)) (i : Nat) : Option Env := (envs[i]?).bind id

/-- The code the registry builds for invocation `i` from the annotation. -/
def compAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) (i : Nat) :
    Option Compiled := do
  let (impl, args, brs) ← instAt p c cert md i
  let E ← envAt envs i
  let ins ← Refine.Env.get E args
  impl.build (jumpOffset cert i brs) ins

/-- The annotated program the kernel checks. -/
def annotOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Annot where
  n := p.stmts.size
  stmt := meaning p md
  pcOf := pcOfCert cert
  words := c.bytecode.toList
  env := envAt envs
  comp := compAt p c cert md envs

/-! ## The kernel's checks -/

/-- `Env.Sub`, decided. -/
def subB (E' E : Env) : Bool := E'.all fun (x, r) => Refine.Env.find? E x == some r

/-- `Slice`, decided. -/
def sliceB (ws : Array Int) (a : Nat) (vs : List Int) : Bool :=
  a + vs.length ≤ ws.size && (ws.extract a (a + vs.length)).toList == vs

/-- `Annot.ExitTo`, decided. -/
def exitToB (A : Annot) (i : Nat) (comp : Compiled) (br : BranchImpl) (t : Nat) : Bool :=
  match br.exit with
  | .fallthrough => t == i + 1
  | .jump j k => j < comp.size && (A.pcOf i : Int) + j + k == A.pcOf t &&
      (A.pcOf t < A.pcOf i || A.pcOf i + comp.size ≤ A.pcOf t)

/-- `Annot.BranchOk`, decided. -/
def branchOkB (A : Annot) (i : Nat) (comp : Compiled) (E : Env) (args : List Nat)
    (br : BranchImpl) (t : Nat) (xs : List Nat) : Bool :=
  t < A.n && exitToB A i comp br t && br.outs.length == xs.length &&
    match A.env t with
    | some E' =>
      subB E' (((Refine.Env.drop E args).map (RefExpr.shift br.apChange)).setAll xs br.outs)
    | none => false

/-- A terminal statement cannot declare outputs or a continuation. -/
def returnShape (cert : Cert) (i : Nat) : Bool :=
  cert.stmts[i]?.any fun st => st.impl == "return" && st.branches.isEmpty

/-- Statement `i` keeps its promise and its successor starts where it ends. -/
def stmtOkB (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) (i : Nat) : Bool :=
  let A := annotOf p c cert md envs
  match p.stmts[i]? with
  | none => false
  | some (.ret args) =>
    match A.env i with
    | none => false
    | some E =>
      match Refine.Env.get E args with
      | none => false
      | some rs => rs.flatten == stackRef rs.flatten.length && A.pcOf (i + 1) == A.pcOf i + 1
  | some (.invoke _ _ _) =>
    match instAt p c cert md i, A.env i with
    | some (impl, args, brs), some E =>
      match Refine.Env.get E args with
      | none => false
      | some ins =>
        match impl.build (jumpOffset cert i brs) ins with
        | none => false
        | some comp =>
          impl.helper == none && impl.account.isNone && sliceB c.bytecode (A.pcOf i) (wordsOf comp.code) &&
            comp.branches.length == brs.length &&
            A.pcOf (i + 1) == A.pcOf i + comp.size &&
            (comp.branches.zip (branchTargets i brs)).all fun (br, t, xs) =>
              branchOkB A i comp E args br t xs
    | _, _ => false

/-- Function `f`'s entry: its annotation is within the parameters' references, which are the
documented layout split by the parameter sizes. -/
def entryOkB (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) (f : SFunc)
    (refs : List RefExpr) : Bool :=
  let A := annotOf p c cert md envs
  f.entry < A.n && refs.flatten == paramCells refs.flatten.length &&
    (match p.sizesOf (f.params.map (·.2)) with
     | .ok sizes => refs.map List.length == sizes
     | .error _ => false) &&
    match A.env f.entry with
    | some E => subB E (Refine.Env.ofList (f.params.map (·.1)) refs)
    | none => false

/-- The entry table (`Cert.entries`) agrees with the program: one row per function, each given
row the pc of that function's entry statement; with `required`, every row given. -/
def entriesOkB (p : Sierra) (cert : Cert) (required : Bool) : Bool :=
  p.funcs.length == cert.entries.length &&
    (p.funcs.zip cert.entries).all fun
      | (f, some e) => e == pcOfCert cert f.entry
      | (_, none) => !required

/-- **The kernel.** Every statement, the code's extent, and every function's entry. -/
def kernel (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  (List.range p.stmts.size).all (stmtOkB p c cert md envs) &&
    pcOfCert cert p.stmts.size ≤ c.bytecode.size &&
    p.funcs.length == cert.params.length &&
    (p.funcs.zip cert.params).all fun (f, refs) => entryOkB p c cert md envs f refs

/-! ## The kernel for programs with calls

`Refine.Annot.ValidC` adds, per statement, the frame facts `Frm` (the cell counts of the values
the enclosing function returns, its `ap` change if known, `ap - fp` if known) and the call
obligations. The facts are computed here by unverified code (`frmsOf`); only the checks below
(`stmtOkCB`) are proved, so a wrong computation can make the kernel reject, never accept. -/

/-- The source, layout, references and gas metadata are fixed throughout
frame inference. Only the ap change of a callee can vary between sweeps.
This table proposes frame annotations. The kernel independently verifies
every entry, branch, return and call against its original statement. -/
private inductive FrameStep where
  | ret
  | call (entry : Nat)
  | invoke (edges : List (Nat × Option Nat))

private def frameStepAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (envs : Array (Option Env)) (i : Nat) : FrameStep :=
  match meaning p md i with
  | some (.call entry _ _ _) => .call entry
  | some (.ret _) => .ret
  | some (.invoke _ _ brs) =>
    let fixed : Option (List (Nat × Option Nat)) := do
      let (impl, args, branches) ← instAt p c cert md i
      let E ← envAt envs i
      let ins ← Refine.Env.get E args
      let comp ← impl.build (jumpOffset cert i branches) ins
      pure ((comp.branches.zip brs).map fun row => (row.2.1, apDelta impl.account row.1))
    -- Propose the same zero AP change upstream computes for a standalone
    -- uninhabited parameter match. No return or edge is added to the kernel.
    if brs.isEmpty && p.funcs.any (·.entry == i) &&
        (sourceAt p md i).any (fun pair => emptyMatch pair.1) then .ret
    else .invoke (fixed.getD (brs.map fun (t, _) => (t, none)))
  | none => .invoke []

private def edgesOf (steps : Array FrameStep) (apc : Nat → Option Nat) (i : Nat) :
    List (Nat × Option Nat) :=
  match steps[i]? with
  | some (.call entry) => [(i + 1, (apc entry).map (· + 2))]
  | some (.invoke edges) => edges
  | _ => []

/-- `ap - fp` at each statement reachable from `entry` (`some none`: reachable, offset unknown).
A worklist; every value moves at most twice (unset, known, unknown). -/
def offsetsFrom (n entry : Nat) (edges : Nat → List (Nat × Option Nat)) :
    Std.HashMap Nat (Option Nat) := Id.run do
  let mut st : Std.HashMap Nat (Option Nat) := {}
  if entry < n then st := st.insert entry (some 0)
  let mut work : List Nat := [entry]
  for _ in [0:2 * n + 1] do
    let i :: rest := work | break
    work := rest
    let some o := st[i]? | continue
    for (t, d) in edges i do
      if t < n then
        let new : Option Nat := match o, d with
          | some a, some e => some (a + e)
          | _, _ => none
        match st[t]? with
        | none => st := st.insert t new; work := t :: work
        | some (some old) =>
          if new != some old then
            st := st.insert t none
            work := t :: work
        | _ => pure ()
  pure st

/-- Every function's `ap` change, keyed by its entry statement: callees first; a function that
can reach itself through calls stays unknown. -/
private def funcApChanges (p : Sierra) (steps : Array FrameStep) :
    List (Nat × Option Nat) := Id.run do
  let n := p.stmts.size
  let fuel := p.bodyFuel
  -- Reachable statements and callees do not change between solver passes.
  let bodies := p.funcs.map fun f =>
    let body := p.body f.entry fuel
    let callees := body.filterMap fun i => match steps[i]? with
      | some (FrameStep.call e) => some e
      | _ => none
    let rets := body.filter fun i => match steps[i]? with
      | some FrameStep.ret => true
      | _ => false
    (f.entry, callees, rets)
  let mut known : Std.HashMap Nat (Option Nat) := {}
  for _ in [0:p.funcs.length + 1] do
    let mut changed := false
    for (entry, callees, rets) in bodies do
      if !known.contains entry && callees.all known.contains then
        let apc := fun e => known[e]?.getD none
        let st := offsetsFrom n entry (edgesOf steps apc)
        let d := match rets.map (fun i => st[i]?.getD none) with
          | some a :: rest => if rest.all (· == some a) then some a else none
          | _ => none
        known := known.insert entry d
        changed := true
    -- No unresolved component can become known on an identical sweep.
    if !changed then break
  pure known.toList

/-- The frame facts of every statement (first function to reach it wins). -/
def frmsOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) :
    Array (Option Frm) := Id.run do
  let n := p.stmts.size
  let steps := (Array.range n).map (frameStepAt p c cert md envs)
  let known := funcApChanges p steps
  let apc := fun e => (known.lookup e).getD none
  let mut out : Array (Option Frm) := Array.replicate n none
  for f in p.funcs do
    let R := match p.sizesOf f.rets with
      | .ok s => s
      | .error _ => []
    let st := offsetsFrom n f.entry (edgesOf steps apc)
    let d := apc f.entry
    for (i, o) in st do
      if (out[i]?.bind id).isNone then out := out.set! i (some ⟨R, d, o⟩)
  pure out

/-- The frame facts at statement `i`. -/
def frmAt (frms : Array (Option Frm)) (i : Nat) : Option Frm := (frms[i]?).bind id

/-- The annotated program with frame facts. -/
def annotOfF (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (frms : Array (Option Frm)) : Annot :=
  { annotOf p c cert md envs with frm := frmAt frms }

/-- `OffStep`, decided. -/
def offStepB (o d o' : Option Nat) : Bool :=
  match o' with
  | none => true
  | some b => match o, d with
    | some a, some e => b == a + e
    | _, _ => false

/-- `Annot.FrmStep`, decided. -/
def frmStepB (A : Annot) (i t : Nat) (d : Option Nat) : Bool :=
  match A.frm i, A.frm t with
  | some f, some f' => f'.ret == f.ret && f'.apRet == f.apRet && offStepB f.apOff d f'.apOff
  | _, _ => false

/-- At a coupon call the final actual argument is an empty reference. It must
be consumed like any other argument, but the callee has no formal parameter
for it (see `Env.ofList_coupon`). The stack cells are unchanged. -/
def calleeParams (p : Sierra) (cert : Cert) (i entry : Nat) : List RefExpr :=
  let ps := (((p.funcs.zip cert.params).find? (·.1.entry == entry)).map (·.2)).getD []
  match p.stmts[i]? with
  | some (.invoke lf ..) =>
    if (p.libfuncs.lookup lf).any (·.generic == "coupon_call") then ps ++ [[]] else ps
  | _ => ps

/-- The result references the certificate gives statement `i`'s single branch. -/
def callOuts (cert : Cert) (i : Nat) : List RefExpr :=
  ((cert.stmts[i]?.bind (·.branches.head?)).map (·.refsOut)).getD []

/-- A `return` statement, with frame facts. -/
def retOkB (A : Annot) (c : Casm) (i : Nat) (args : List Nat) : Bool :=
  match A.env i, A.frm i with
  | some E, some f =>
    match Refine.Env.get E args with
    | none => false
    | some rs => rs.flatten == stackRef rs.flatten.length && A.pcOf (i + 1) == A.pcOf i + 1 &&
        sliceB c.bytecode (A.pcOf i) retInstr.words && rs.map List.length == f.ret &&
        (match f.apRet with
         | some d => f.apOff == some d
         | none => true)
  | _, _ => false

/-- A `function_call` statement (`Annot.StmtOkC`'s call case, decided). -/
def callOkB (A : Annot) (c : Casm) (p : Sierra) (cert : Cert) (i entry : Nat) (ps args xs : List Nat) : Bool :=
  match A.env i, A.env entry, A.env (i + 1), A.frm entry with
  | some E, some Ee, some E', some fe =>
    match Refine.Env.get E args with
    | none => false
    | some rs =>
      let k : Int := (A.pcOf entry : Int) - A.pcOf i
      let ps' := calleeParams p cert i entry
      let outs := callOuts cert i
      rs.flatten == stackRef rs.flatten.length && (callInstr k).valid &&
        sliceB c.bytecode (A.pcOf i) (callInstr k).words && decide (entry < A.n) &&
        decide (i + 1 < A.n) &&
        ps'.flatten == paramCells ps'.flatten.length && ps'.map List.length == rs.map List.length &&
        subB Ee (Refine.Env.ofList ps ps') &&
        (fe.apOff == none || fe.apOff == some 0) &&
        frmStepB A i (i + 1) (fe.apRet.map (· + 2)) &&
        outs.flatten == stackRef outs.flatten.length && outs.map List.length == fe.ret &&
        outs.length == xs.length &&
        subB E' (Refine.Env.setAll (Refine.Env.keepAcross fe.apRet (Refine.Env.drop E args)) xs
          outs) &&
        A.pcOf (i + 1) == A.pcOf i + 2
  | _, _, _, _ => false

/-- Branch references after an invocation. A dynamic operation drops
all AP-dependent references surviving from before the invocation. -/
def branchOkCB (A : Annot) (i : Nat) (comp : Compiled) (E : Env) (args : List Nat)
    (br : BranchImpl) (t : Nat) (xs : List Nat) (d : Option Nat) : Bool :=
  t < A.n && exitToB A i comp br t && br.outs.length == xs.length &&
    match A.env t with
    | some E' => subB E' ((Refine.Env.afterInvoke d (Refine.Env.drop E args)).setAll xs br.outs)
    | none => false

/-- A registry invocation, with frame facts. -/
def invokeOkB (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (A : Annot) (i : Nat) : Bool :=
  match instAt p c cert md i, A.env i with
  | some (impl, args, brs), some E =>
    match Refine.Env.get E args with
    | none => false
    | some ins =>
      match impl.build (jumpOffset cert i brs) ins with
      | none => false
      | some comp =>
        impl.helper.all (fun r => r.placed (A.pcOf A.n) (A.pcOf i) A.words) &&
          sliceB c.bytecode (A.pcOf i) (wordsOf comp.code) && comp.branches.length == brs.length &&
          A.pcOf (i + 1) == A.pcOf i + comp.size &&
          (comp.branches.zip (branchTargets i brs)).all fun (br, t, xs) =>
            let d := apDelta impl.account br
            branchOkCB A i comp E args br t xs d && frmStepB A i t d
  | _, _ => false

/-- Statement `i` keeps its promise (`Annot.StmtOkC`) and its successor starts where it ends. -/
def stmtOkCB (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (A : Annot) (i : Nat) : Bool :=
  match meaning p md i with
  | none => false
  | some (.ret args) => returnShape cert i && retOkB A c i args
  | some (.call entry ps args xs) => callOkB A c p cert i entry ps args xs
  | some (.invoke _ _ _) => invokeOkB p c cert md A i

/-- Function `f`'s entry: as `entryOkB`, and its frame facts start at offset 0 (or unknown). -/
def entryOkCB (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (frms : Array (Option Frm)) (f : SFunc) (refs : List RefExpr) : Bool :=
  entryOkB p c cert md envs f refs &&
    match frmAt frms f.entry with
    | some fe => fe.apOff == none || fe.apOff == some 0
    | none => false

/-- **The kernel, calls included.** -/
def kernelC (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  let frms := frmsOf p c cert md envs
  Linear.verify p md envs && Messages.linked p md &&
  (List.range p.stmts.size).all (stmtOkCB p c cert md (annotOfF p c cert md envs frms)) &&
    pcOfCert cert p.stmts.size ≤ c.bytecode.size &&
    p.funcs.length == cert.params.length &&
    (p.funcs.zip cert.params).all fun (f, refs) => entryOkCB p c cert md envs frms f refs

/-- The second, call-free kernel only applies when no statement calls
either a user function or a runner helper. -/
def Sierra.callFree (p : Sierra) (md : Meta) : Bool :=
  (p.stmts.toList.all fun
    | .invoke lf _ _ => (p.libfuncs.lookup lf).all (!·.calls)
    | .ret _ => true) &&
  (List.range p.stmts.size).all fun i =>
    (sourceAt p md i).all (fun (impl, _, _) => impl.helper.isNone && impl.account.isNone)

/-- Required hypotheses from exactly the registry implementation and code
used by the kernel. Calls have their own continuation checks. Exported words
are identified by absence of the local verifier sequence, independent of
any certificate claim. A range obligation depends on the compiled fragment. -/
def obligationsAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (envs : Array (Option Env)) (i : Nat) : List ProofScope :=
  let fixed := match instAt p c cert md i with
    | none => []
    | some (op, _, _) =>
      (if op == .wordWitness && !pairedAt p md i then [ProofScope.external_boxed_guarantee] else []) ++
      (if op.helper.any (·.kind == .runtime) then [ProofScope.runtime_return] else []) ++
      (ProofScope.classify op).toList
  fixed ++ if (compAt p c cert md envs i).any (fun comp => 0 < comp.rcUses.upper)
            then [.range_check] else []

/-- Independent reconstruction from the kernel's annotation. -/
def obligationsFor (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (envs : Array (Option Env)) : ScopeUses :=
  ScopeUses.collect p.stmts.size (obligationsAt p c cert md envs)

/-- The range tag is equivalent to a positive use by the actual code fragment. -/
theorem obligationsAt.range_iff {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}
    {envs : Array (Option Env)} {i : Nat} :
    .range_check ∈ obligationsAt p c cert md envs i ↔
      ∃ comp, compAt p c cert md envs i = some comp ∧ 0 < comp.rcUses.upper := by
  unfold obligationsAt
  cases instAt p c cert md i with
  | none => cases compAt p c cert md envs i <;> simp
  | some triple =>
    obtain ⟨op, args, bs⟩ := triple
    have h := (ProofScope.static_only op).1
    simp only [List.mem_append, Option.mem_toList, h, or_false]
    split <;> split <;> cases compAt p c cert md envs i <;> simp

/-- Every static requirement occurs at its own invocation. -/
theorem obligationsAt.static {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}
    {i : Nat} {op : Impl} {args : List Nat} {bs : List SBranch} {scope : ProofScope}
    (envs : Array (Option Env)) (selected : instAt p c cert md i = some (op, args, bs))
    (classified : ProofScope.classify op = some scope) :
    scope ∈ obligationsAt p c cert md envs i := by
  simp [obligationsAt, selected, classified]

/-! ## The range-check segment -/

/-- The ABI cells of function `f`'s range-check pointer, when its parameters and its return
types each contain exactly one `RangeCheck`, of size one: the parameter cell
`[fp - n - 2 + j]` at entry (`paramCells`), and the slot `q` of the returned pointer `[ap - q]`
at its `return` (`stackRef`). These are the cells the AIR range-check builtin contract
(`RcAir`) speaks about. -/
def rcAbi (p : Sierra) (f : SFunc) : Option (CellRef × Nat) :=
  match RcPlan.summary p f, p.sizesOf (f.params.map (·.2)), p.sizesOf f.rets with
  | some (a, r), .ok ps, .ok rs =>
    if ps[a]? == some 1 && rs[r]? == some 1 then
      some (⟨.fp, ((ps.take a).sum : Int) - (ps.sum : Int) - 2⟩, rs.sum - (rs.take r).sum)
    else none
  | _, _, _ => none

/-- The range-check certificate derived from the kernel's own annotation with frame facts (the
annotation `kernelC` validates). `tail` says whether it may rely on the runner's `ret` right after
the bytecode. Untrusted: `rcSegmentB` checks it. -/
def rcCertOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (tail : Bool) : RcCert :=
  RcPlan.certOf p (annotOfF p c cert md envs (frmsOf p c cert md envs)) tail

/-- A function's entry, as `Annot.rc_of_segment` and `Annot.rc_of_none` need it: it owns
itself, starts at offset 0 (or unknown), and either has no carrier or carries the pointer in
its ABI parameter cell (offset 0) and returns it in its ABI return slot. -/
def rcEntryOkB (p : Sierra) (R : RcCert) (f : SFunc) : Bool :=
  R.owner f.entry == f.entry && (R.off f.entry == none || R.off f.entry == some 0) &&
    match R.car f.entry, rcAbi p f with
    | none, _ => true
    | some (cell, k), some (cell', q) => cell == cell' && k == 0 && R.slot f.entry == some q
    | some _, none => false

/-- **The range-check segment check.** The derived certificate passes the proved check
`rcValidB` on the kernel's annotation and every function's entry is as `rcEntryOkB` says.
Then `check_rc` derives the per-site range-check premise of `check_sound` from the AIR builtin
contract on the ABI cells and, when `tail`, from the runner's `ret` after the bytecode. With
`tail = false` a call of that word fails the check. -/
def rcSegmentB (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (tail : Bool) : Bool :=
  let R := rcCertOf p c cert md envs tail
  rcValidB (annotOfF p c cert md envs (frmsOf p c cert md envs)) R && p.funcs.all (rcEntryOkB p R)

/-- **The checker.** The glue checks, then the entry table, then, for a `complete` certificate,
the soundness kernel with calls and deferred checks (`kernelC`, `check_sound`), and also the
call-free kernel (`kernel`, `check_sound_callFree`) for call-free programs. The range-check segment
verdict never affects acceptance: it is evaluated only when a receipt reads `Report.rcSegment`. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta := {}) : Except String Report := do
  let r ← checkGlue p c cert md
  -- M1-5: every entry the certificate gives is its function's entry statement's pc; a complete
  -- certificate must give all of them, with or without calls (`CheckSound` quantifies over the
  -- table's rows, so a complete certificate without them would make it vacuous).
  unless entriesOkB p cert false do
    throw "OBL-GLUE-ENTRY: the entry table disagrees with the functions' entry statements"
  if cert.complete then
    unless entriesOkB p cert true do
      throw "OBL-GLUE-ENTRY: a complete certificate must give every function's entry_pc"
    unless !(p.callFree md) || kernel p c cert md r.envs do
      throw "OBL-SOUND: the soundness kernel rejects the annotation the glue accepted"
    unless kernelC p c cert md r.envs do
      throw "OBL-SOUND: the soundness kernel (calls) rejects the annotation the glue accepted"
    unless decide (r.uses = obligationsFor p c cert md r.envs) do
      throw "OBL-SOUND: proof obligations disagree with the kernel annotation"
    pure { r with kernel := true, rcSegmentCheck := .mk fun _ => rcSegmentB p c cert md r.envs r.rcTail }
  else pure r

/-! ## The kernel is sound -/

theorem subB_sub {E' E : Env} (h : subB E' E = true) : Refine.Env.Sub E' E := by
  intro x r hr
  have hm := Refine.Env.mem_of_find? hr
  simp only [subB, List.all_eq_true] at h
  have := h _ hm
  simpa using this

theorem sliceB_slice {ws : Array Int} {a : Nat} {vs : List Int} (h : sliceB ws a vs = true) :
    Slice ws.toList a vs := by
  simpa [sliceB, Slice, Array.toList_extract, List.extract_eq_take_drop] using h

theorem exitToB_exitTo {A : Annot} {i : Nat} {comp : Compiled} {br : BranchImpl} {t : Nat}
    (h : exitToB A i comp br t = true) : A.ExitTo i comp br t := by
  unfold exitToB at h; unfold Annot.ExitTo
  split at h <;> simp_all

theorem branchOkCB_ok {A : Annot} {i : Nat} {comp : Compiled} {E : Env} {args : List Nat}
    {br : BranchImpl} {t : Nat} {xs : List Nat} {d : Option Nat}
    (h : branchOkCB A i comp E args br t xs d = true) :
    A.BranchOkC i comp E args br t xs d := by
  unfold branchOkCB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨ht, hex⟩, hlen⟩, henv⟩ := h
  refine ⟨ht, exitToB_exitTo hex, hlen, ?_⟩
  split at henv
  · rename_i E' hE'; exact ⟨E', hE', subB_sub henv⟩
  · cases henv

-- A direct branch keeps all surviving references at its fixed AP shift.
theorem branchOkB_ok {A : Annot} {i : Nat} {comp : Compiled} {E : Env} {args : List Nat}
    {br : BranchImpl} {t : Nat} {xs : List Nat} (h : branchOkB A i comp E args br t xs = true) :
    A.BranchOk i comp E args br t xs :=
  branchOkCB_ok (d := some br.apChange) h

theorem stmtOkB_ok {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)} {i : Nat}
    (h : stmtOkB p c cert md envs i = true) :
    (annotOf p c cert md envs).StmtOk i ∧
      (annotOf p c cert md envs).pcOf (i + 1) =
        (annotOf p c cert md envs).pcOf i + (annotOf p c cert md envs).size i := by
  unfold stmtOkB at h
  dsimp only at h
  split at h
  · cases h
  · -- return
    rename_i args hs
    split at h
    · cases h
    · rename_i E hE
      split at h
      · cases h
      · rename_i rs hrs
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hst : (annotOf p c cert md envs).stmt i = some (.ret args) := by
          simp [annotOf, meaning, hs]
        refine ⟨?_, ?_⟩
        · unfold Annot.StmtOk; rw [hst]; exact ⟨E, rs, hE, hrs, h.1⟩
        · rw [h.2]; simp [Annot.size, hst]
  · -- invocation
    rename_i lf args₀ brs₀ hs
    split at h
    · rename_i impl args brs E hinst hE
      split at h
      · cases h
      · rename_i ins hins
        split at h
        · cases h
        · rename_i comp hcomp
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨hsite, hslice⟩, hlen⟩, hpc⟩, hbrs⟩ := h
          have hst : (annotOf p c cert md envs).stmt i =
              some (.invoke impl.sem args (branchTargets i brs)) := by
            simpa [annotOf] using meaning_of_instAt hinst
          have hc : (annotOf p c cert md envs).comp i = some comp := by
            have hE' : envAt envs i = some E := hE
            simp [annotOf, compAt, hinst, hE', hins, hcomp]
          refine ⟨?_, ?_⟩
          · unfold Annot.StmtOk; rw [hst]
            refine ⟨E, comp, ins, hE, hc, hins, Impl.direct_sound hsite.1 (Option.isNone_iff_eq_none.mp hsite.2) hcomp, sliceB_slice hslice,
              by simp [branchTargets, hlen], ?_⟩
            intro b br t xs hb htx
            apply branchOkB_ok
            have : (br, (t, xs)) ∈ comp.branches.zip (branchTargets i brs) := by
              apply List.mem_of_getElem?
              rw [List.getElem?_zip_eq_some]
              exact ⟨hb, htx⟩
            exact hbrs _ this
          · rw [hpc]; simp [Annot.size, hst, hc]
    · cases h

theorem kernel_valid {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    (h : kernel p c cert md envs = true) : (annotOf p c cert md envs).Valid := by
  simp only [kernel, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hstmts, hwords⟩, -⟩, -⟩ := h
  exact {
    layout := fun i hi => (stmtOkB_ok (hstmts i hi)).2
    inWords := by simpa [annotOf] using hwords
    stmts := fun i hi => (stmtOkB_ok (hstmts i hi)).1 }

/-! ## Entries -/

private theorem check_linked {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (hcomplete : cert.complete = true) :
    (∃ r', checkGlue p c cert md = .ok r' ∧ r.envs = r'.envs ∧ entriesOkB p cert true = true ∧
      ((p.callFree md) = true → kernel p c cert md r'.envs = true) ∧
      kernelC p c cert md r'.envs = true) ∧
    r.uses = obligationsFor p c cert md r.envs ∧ r.rcSegment = rcSegmentB p c cert md r.envs r.rcTail := by
  unfold check at h
  cases hg : checkGlue p c cert md with
  | error e => rw [hg] at h; cases h
  | ok r' =>
    rw [hg] at h
    by_cases he : entriesOkB p cert false = true
    · by_cases he' : entriesOkB p cert true = true
      · by_cases hk : (!(p.callFree md) || kernel p c cert md r'.envs) = true
        · by_cases hkc : kernelC p c cert md r'.envs = true
          · by_cases linked : r'.uses = obligationsFor p c cert md r'.envs
            · simp [hcomplete, he, he', hk, hkc, linked, bind, Except.bind, pure, Except.pure] at h
              subst h
              refine ⟨⟨r', rfl, rfl, he', ?_, hkc⟩, linked, rfl⟩
              intro hf
              simpa [hf] using hk
            · simp [hcomplete, he, he', hk, hkc, linked, bind, Except.bind] at h
          · simp [hcomplete, he, he', hk, hkc, bind, Except.bind] at h
        · simp [hcomplete, he, he', hk, bind, Except.bind] at h
      · simp [hcomplete, he, he', bind, Except.bind] at h
    · simp [he, bind, Except.bind] at h

theorem check_complete {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (hcomplete : cert.complete = true) :
    ∃ r', checkGlue p c cert md = .ok r' ∧ r.envs = r'.envs ∧ entriesOkB p cert true = true ∧
      ((p.callFree md) = true → kernel p c cert md r'.envs = true) ∧
      kernelC p c cert md r'.envs = true :=
  (check_linked h hcomplete).1

/-- The kernel reconstructs the exact list including statement indices.
Dropping, duplicating or moving any occurrence changes the checked equality. -/
theorem check_obligations {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (full : cert.complete = true) :
    r.uses = obligationsFor p c cert md r.envs :=
  (check_linked h full).2.1

/-- A complete acceptance reports the range-check segment check on the kernel's annotation. -/
theorem check_rcSegment {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (full : cert.complete = true) :
    r.rcSegment = rcSegmentB p c cert md r.envs r.rcTail :=
  (check_linked h full).2.2

/-- Read back exactly the original site's obligations, including their order.
No use exists for a statement outside the program. -/
theorem check_obligations_at {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (full : cert.complete = true) (i : Nat) :
    r.uses.forStatement i =
      if i < p.stmts.size then obligationsAt p c cert md r.envs i else [] := by
  rw [check_obligations h full]
  exact ScopeUses.collect_at _ _ _

/-- Equivalence with the range premise of the simulation at each compiled site. -/
theorem check_range_site {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (full : cert.complete = true) (i : Nat) :
    (i, .range_check) ∈ r.uses ↔ i < p.stmts.size ∧
      ∃ comp, compAt p c cert md r.envs i = some comp ∧ 0 < comp.rcUses.upper := by
  rw [check_obligations h full, obligationsFor, ScopeUses.mem_collect,
    obligationsAt.range_iff]

/-- No selected implementation can lose its registered static premise. -/
theorem check_static_site {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {i : Nat} {op : Impl} {args : List Nat} {bs : List SBranch} {scope : ProofScope}
    (h : check p c cert md = .ok r) (full : cert.complete = true)
    (selected : instAt p c cert md i = some (op, args, bs))
    (classified : ProofScope.classify op = some scope) :
    (i, scope) ∈ r.uses := by
  have hi : i < p.stmts.size := by
    by_cases good : i < p.stmts.size
    · exact good
    · simp [instAt, Array.getElem?_eq_none (Nat.le_of_not_lt good)] at selected
  rw [check_obligations h full, obligationsFor, ScopeUses.mem_collect]
  exact ⟨hi, obligationsAt.static r.envs selected classified⟩

theorem check_kernel {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (hcomplete : cert.complete = true) (hfree : (p.callFree md) = true) :
    kernel p c cert md r.envs = true ∧ entriesOkB p cert true = true := by
  obtain ⟨r', -, henv, he, hk, -⟩ := check_complete h hcomplete
  rw [henv]; exact ⟨hk hfree, he⟩

theorem check_kernelC {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (hcomplete : cert.complete = true) :
    kernelC p c cert md r.envs = true ∧ entriesOkB p cert true = true := by
  obtain ⟨r', -, henv, he, -, hk⟩ := check_complete h hcomplete
  rw [henv]; exact ⟨hk, he⟩

/-- A row of a required entry table is its function's entry statement's pc. -/
theorem entry_pc {p : Sierra} {cert : Cert} (h : entriesOkB p cert true = true) {f : SFunc}
    {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries) : e = pcOfCert cert f.entry := by
  simp only [entriesOkB, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hfe
  simpa using this

-- Every function has a corresponding row when the entry table is complete.
private theorem pairedRow {α β : Type} {xs : List α} {ys : List β} {x : α}
    (len : xs.length = ys.length) (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  rw [← List.map_fst_zip (Nat.le_of_eq len)] at hx
  obtain ⟨⟨_, y⟩, paired, rfl⟩ := List.mem_map.mp hx
  exact ⟨y, paired⟩

theorem entry_agree_of {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}
    {envs : Array (Option Env)} (hlen : p.funcs.length = cert.params.length)
    (hentries : ∀ x ∈ p.funcs.zip cert.params, entryOkB p c cert md envs x.1 x.2 = true)
    {f : SFunc} (hf : f ∈ p.funcs) {args : List Refine.Value}
    (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {s₀ : Registers}
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten) :
    f.entry < p.stmts.size ∧ ∃ E, envAt envs f.entry = some E ∧
      Agree mem s₀ E (Refine.Env.ofList (f.params.map (·.1)) args) := by
  obtain ⟨refs, paired⟩ := pairedRow hlen hf
  have he := hentries _ paired
  simp only [entryOkB, annotOf, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨hentry, hcells⟩, hsz⟩, hE⟩ := he
  rw [hsizes] at hsz
  simp only [beq_iff_eq] at hsz
  refine ⟨of_decide_eq_true hentry, ?_⟩
  split at hE
  · rename_i E hE'
    refine ⟨E, hE', ?_⟩
    have hl : refs.flatten.length = args.flatten.length := by
      simp only [List.length_flatten, hsz]
    have hev : evalRefs mem s₀ refs = some args := by
      apply evalRefs_of_flatten hsz
      rw [hcells, hl]; exact hparams
    exact (Agree.setAll (E := []) (V := []) (fun _ _ h => by cases h) hev).sub (subB_sub hE)
  · cases hE

theorem entry_agree {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    (hk : kernel p c cert md envs = true) {f : SFunc} (hf : f ∈ p.funcs) {args : List Refine.Value}
    (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {s₀ : Registers}
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten) :
    f.entry < p.stmts.size ∧ ∃ E, envAt envs f.entry = some E ∧
      Agree mem s₀ E (Refine.Env.ofList (f.params.map (·.1)) args) := by
  simp only [kernel, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨-, hlen⟩, hentries⟩ := hk
  exact entry_agree_of hlen (fun x hx => hentries x hx) hf hsizes hparams

/-! ## The theorems -/

/-- A complete certificate the checker accepts gives every function's entry, with or without
calls: `CheckSound`'s hypothesis on the entry table is satisfiable for every function of it. -/
theorem check_entries {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (hcomplete : cert.complete = true) :
    entriesOkB p cert true = true := by
  exact (check_kernelC h hcomplete).2

/-- Every row of a required entry table is given. -/
theorem entries_given {p : Sierra} {cert : Cert} (h : entriesOkB p cert true = true) {f : SFunc}
    (hf : f ∈ p.funcs) : ∃ e, (f, some e) ∈ p.funcs.zip cert.entries := by
  simp only [entriesOkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨e, paired⟩ := pairedRow hlen hf
  cases e with
  | none => have := hall _ paired; simp at this
  | some e => exact ⟨e, paired⟩

/-- **What `hc-check` must guarantee (REQ-SND-1), stated for every program.**

*The semantics is not the artifact's.* `meaning p md` depends on the Sierra program and on
upstream's metadata `md` only (`meaning_of_instAt`, `Sierra.implFor_sem`): the gas amounts of
`withdraw_gas` and `redeposit_gas` are `md`'s, never a code word or a certificate field. `md` is
an explicit input of `check` and therefore a hypothesis here: the theorem is about the program
*as upstream's gas solver costs it* (`hc-oracle gas-meta`), and says nothing if `md` is not
upstream's. `hc-check` takes `md` only from the verifier (`--meta`): a certificate that names
its own (`inputs.meta`) is rejected (review 3 finding 2). The layout amounts the artifact does supply (`align`, a local's slot, the locals
frame size) change no statement's meaning.

*The entry table is not empty.* `check` requires `entry_pc` for every function of every
`complete` certificate (`check_entries`, `entries_given`), so the quantification over
`(f, some e) ∈ p.funcs.zip cert.entries` covers every function. The table is bound to the
certificate's own pcs only; binding it to a deployed class's entry-point table is open (M1-5).

*Partial correctness only (a stated non-goal, review 3 finding 4).* The statement is about runs
that return. It says nothing about a run that never returns, or that stops on a VM error, and so
nothing about whether the CASM panics or diverges where the Sierra program would return.

*Calls.* `meaning p md` gives all three call forms the semantics of a call of `f` (`PStmt.call`,
`Returns.call`): the callee's whole execution, recursion included.

If the checker accepts a `complete` certificate, then every run of the code from a function's
entry, as the certificate's entry table (`entry_pc`) gives it, with `ap = fp` (as a `call` leaves
them) and the arguments at the documented layout `[fp - n - 2] .. [fp - 3]`, that stays in the
code and ends when a `return` executes in the entry's own frame (`Annot.Live`, `Annot.RetPc`,
`t.fp = s₀.fp`; the callees' `ret`s run in deeper frames), is matched by a Sierra execution of
the function returning exactly the values the run leaves at `[ap - m] .. [ap - 1]`, or by one
that reaches an ill-typed invocation. The execution hypotheses are those of
`HairyCairoSpec.Refine.Annot.soundC`: memory total, code below `2^64`, `ap < 2^64` and the
range-check hypothesis at every state the run visits.

Proved: `check_sound`. (`check_sound_callFree` is the earlier call-free form, over runs that
stop at the first `ret`.) -/
def CheckSoundFor (semantics : Sierra → Meta → Nat → Option PStmt) : Prop :=
  ∀ (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report), check p c cert md = .ok r →
    cert.complete = true →
    ∀ (f : SFunc) (e : Nat), (f, some e) ∈ p.funcs.zip cert.entries → ∀ (args : List Refine.Value),
      p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) →
    ∀ (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat),
      Loaded mem base c.bytecode.toList → base + c.bytecode.size < 2 ^ 64 →
      (∀ a, (mem a).isSome) → s₀.pc = base + e → s₀.ap = s₀.fp →
      RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten →
      ∀ enabled : Bool, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t →
      (annotOf p c cert md r.envs).RetPc base t.pc → t.fp = s₀.fp →
      (∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64) →
      (∀ m u i comp, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
        u.pc = base + pcOfCert cert i → i < p.stmts.size →
        compAt p c cert md r.envs i = some comp → RcHyp mem u comp) →
      (∃ vs, Returns (semantics p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
        (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
      IllTyped (semantics p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args)

/-- Whole-program correctness with all in-frame witness checks discharged. -/
def CheckSound : Prop := CheckSoundFor strictMeaning

/-- The local statement semantics for call-free programs. -/
theorem check_sound_callFree {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true)
    (hfree : (p.callFree md) = true) {f : SFunc} {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries)
    {args : List Refine.Value}
    (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {base : Nat} {s₀ t : Registers} {N : Nat}
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome) (hpc₀ : s₀.pc = base + e)
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten)
    (hrun : RunIn mem ((annotOf p c cert md r.envs).Body base) N s₀ t)
    (hfinal : ∃ k, k < p.stmts.size ∧ (annotOf p c cert md r.envs).IsRet k ∧
      t.pc = base + pcOfCert cert k)
    (hap : ∀ m u, RunIn mem ((annotOf p c cert md r.envs).Body base) m s₀ u → u.ap < 2 ^ 64)
    (hrc : ∀ m u i comp, RunIn mem ((annotOf p c cert md r.envs).Body base) m s₀ u →
      u.pc = base + pcOfCert cert i → i < p.stmts.size →
      compAt p c cert md r.envs i = some comp → RcHyp mem u comp) :
    (∃ vs, Returns (meaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    IllTyped (meaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args) := by
  obtain ⟨hk, hent⟩ := check_kernel hcheck hcomplete hfree
  have hf : f ∈ p.funcs := (List.of_mem_zip hfe).1
  rw [entry_pc hent hfe] at hpc₀
  have hv := kernel_valid hk
  obtain ⟨hentry, E, hE, hag⟩ := entry_agree hk hf hsizes hparams
  have hwords : pcOfCert cert p.stmts.size ≤ c.bytecode.size := by
    simp only [kernel, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.2
  exact Annot.sound hv hload (by simp only [annotOf]; omega) htotal hentry hpc₀ ⟨E, hE, hag⟩
    hrun hfinal hap hrc

/-! ## The kernel with calls is sound -/

theorem offStepB_ok {o d o' : Option Nat} (h : offStepB o d o' = true) : OffStep o d o' := by
  unfold offStepB at h; unfold OffStep
  split at h
  · left; rfl
  · split at h
    · rename_i a e
      simp only [beq_iff_eq] at h
      right; exact ⟨a, e, rfl, rfl, by rw [h]⟩
    · cases h

theorem frmStepB_ok {A : Annot} {i t : Nat} {d : Option Nat} (h : frmStepB A i t d = true) :
    A.FrmStep i t d := by
  unfold frmStepB at h
  split at h
  · rename_i f f' hf hf'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨f, f', hf, hf', h.1.1, h.1.2, offStepB_ok h.2⟩
  · cases h

theorem stmtOkCB_ok {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {frms : Array (Option Frm)} {i : Nat} (h : stmtOkCB p c cert md (annotOfF p c cert md envs frms) i = true) :
    (annotOfF p c cert md envs frms).StmtOkC i ∧
      (annotOfF p c cert md envs frms).pcOf (i + 1) =
        (annotOfF p c cert md envs frms).pcOf i + (annotOfF p c cert md envs frms).size i := by
  have hst : (annotOfF p c cert md envs frms).stmt i = meaning p md i := rfl
  unfold stmtOkCB at h
  split at h
  · cases h
  · -- return
    rename_i args hm
    rw [Bool.and_eq_true] at h
    replace h := h.2
    unfold retOkB at h
    split at h
    · rename_i E f hE hf
      split at h
      · cases h
      · rename_i rs hrs
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hstk, hpc⟩, hsl⟩, hsz⟩, hap⟩ := h
        refine ⟨?_, ?_⟩
        · unfold Annot.StmtOkC; rw [hst, hm]
          refine ⟨E, rs, f, hE, hrs, hstk, sliceB_slice hsl, hf, hsz, ?_⟩
          intro d hd; rw [hd] at hap; simpa using hap
        · rw [hpc]; simp [Annot.size, hst, hm]
    · cases h
  · -- function_call
    rename_i entry ps args xs hm
    unfold callOkB at h
    split at h
    · rename_i E Ee E' fe hE hEe hE' hfe
      split at h
      · cases h
      · rename_i rs hrs
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstk, hcv⟩, hsl⟩, hent⟩, hi1⟩, hps⟩, hpsl⟩, hsub⟩, hfe0⟩, hfs⟩,
          hostk⟩, hosz⟩, holen⟩, hsub'⟩, hpc⟩ := h
        refine ⟨?_, ?_⟩
        · unfold Annot.StmtOkC; rw [hst, hm]
          exact ⟨E, rs, _, calleeParams p cert i entry, fe, callOuts cert i, E', hE, hrs, hstk, hcv,
            sliceB_slice hsl, by omega, hent, hi1, hps, hpsl, ⟨Ee, hEe, subB_sub hsub⟩, hfe, hfe0,
            frmStepB_ok hfs, hostk, hosz, holen, hE', subB_sub hsub'⟩
        · rw [hpc]; simp [Annot.size, hst, hm]
    · cases h
  · -- a registry invocation
    unfold invokeOkB at h
    split at h
    · rename_i impl args brs E hinst hE
      split at h
      · cases h
      · rename_i ins hins
        split at h
        · cases h
        · rename_i comp hcomp
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨hsite, hslice⟩, hlen⟩, hpc⟩, hbrs⟩ := h
          have hst' : (annotOfF p c cert md envs frms).stmt i =
              some (.invoke impl.sem args (branchTargets i brs)) := by
            rw [hst]; exact meaning_of_instAt hinst
          have hc : (annotOfF p c cert md envs frms).comp i = some comp := by
            have hE' : envAt envs i = some E := hE
            simp [annotOfF, annotOf, compAt, hinst, hE', hins, hcomp]
          refine ⟨?_, ?_⟩
          · unfold Annot.StmtOkC; rw [hst']
            refine ⟨E, comp, ins, impl.account, hE, hc, hins, ⟨_, hsite, Impl.build_sound hcomp⟩,
              sliceB_slice hslice,
              by simp [branchTargets, hlen], ?_⟩
            intro b br t xs hb htx
            have hmem : (br, (t, xs)) ∈ comp.branches.zip (branchTargets i brs) := by
              apply List.mem_of_getElem?
              rw [List.getElem?_zip_eq_some]
              exact ⟨hb, htx⟩
            have h2 := hbrs _ hmem
            exact ⟨branchOkCB_ok h2.1, frmStepB_ok h2.2⟩
          · rw [hpc]; simp [Annot.size, hst', hc]
    · cases h

/-- The kernel checks the serialized branch list as well as the executed RET.
A success can never hide branch data on a terminal Sierra statement. -/
theorem check_return_shape {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {i : Nat} {args : List Nat} (ok : check p c cert md = .ok r) (full : cert.complete = true)
    (terminal : p.stmts[i]? = some (.ret args)) :
    ∃ st, cert.stmts[i]? = some st ∧ st.impl = "return" ∧ st.branches = [] := by
  have hk := (check_kernelC ok full).1
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
  have hi : i < p.stmts.size := (Array.getElem?_eq_some_iff.mp terminal).choose
  have h := hk.1.1.1.2 i hi
  have hm : meaning p md i = some (.ret args) := by simp [meaning, terminal]
  simp only [stmtOkCB, hm, Bool.and_eq_true] at h
  have shape := h.1
  unfold returnShape at shape
  cases hs : cert.stmts[i]? with
  | none => simp [hs] at shape
  | some st =>
    refine ⟨st, rfl, ?_⟩
    simpa [hs] using shape

/-- Complete acceptance proves exact binding ownership on every return path.
Partial certificates supply no such fact. -/
theorem check_linear {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (ok : check p c cert md = .ok r) (full : cert.complete = true) :
    Linear.verify p md r.envs := by
  have h := (check_kernelC ok full).1
  simp only [kernelC, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem kernelC_valid {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    (h : kernelC p c cert md envs = true) :
    (annotOfF p c cert md envs (frmsOf p c cert md envs)).ValidC := by
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, hstmts⟩, hwords⟩, -⟩, -⟩ := h
  exact {
    layout := fun i hi => (stmtOkCB_ok (hstmts i hi)).2
    inWords := by simpa [annotOfF, annotOf] using hwords
    stmts := fun i hi => (stmtOkCB_ok (hstmts i hi)).1 }

/-- A function's entry has frame facts, and they start at offset 0 or claim nothing. -/
theorem entry_frame {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {frms : Array (Option Frm)} (hlen : p.funcs.length = cert.params.length)
    (hentries : ∀ x ∈ p.funcs.zip cert.params, entryOkCB p c cert md envs frms x.1 x.2 = true)
    {f : SFunc} (hf : f ∈ p.funcs) :
    ∃ fe, frmAt frms f.entry = some fe ∧ (fe.apOff = none ∨ fe.apOff = some 0) := by
  obtain ⟨_, paired⟩ := pairedRow hlen hf
  have h1 := hentries _ paired
  simp only [entryOkCB, Bool.and_eq_true] at h1
  have h2 := h1.2
  split at h2
  · rename_i fe hfe
    exact ⟨fe, hfe, by simpa using h2⟩
  · cases h2

/-- Local statement semantics for every program, including calls and recursion. -/
theorem check_sound_local : CheckSoundFor meaning := by
  intro p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  obtain ⟨hk, hent⟩ := check_kernelC hcheck hcomplete
  have hf : f ∈ p.funcs := (List.of_mem_zip hfe).1
  rw [entry_pc hent hfe] at hpc₀
  have hv := kernelC_valid hk
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨⟨⟨-, hwords⟩, hlen⟩, hentries⟩ := hk
  obtain ⟨hentry, E, hE, hag⟩ := entry_agree_of (md := md) (c := c) (envs := r.envs) hlen
    (fun x hx => by
      have := hentries x hx
      simp only [entryOkCB, Bool.and_eq_true] at this
      exact this.1) hf hsizes hparams
  obtain ⟨fe, hfe', hoff⟩ := entry_frame hlen hentries hf
  exact Annot.soundC (A := annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)) hv hload
    (by simpa [annotOfF, annotOf] using hbase) htotal hentry hpc₀ hap₀ ⟨E, hE, hag⟩ hfe' hoff hrun
    hfinal htfp hap hrc

/-- The kernel checks the consumer at every in-bounds site. No invocation
exists outside the statement array. -/
theorem kernelC_strengthens {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}
    {envs : Array (Option Env)} (h : kernelC p c cert md envs = true) :
    Strengthens (meaning p md) (strictMeaning p md) := by
  simp only [kernelC, Bool.and_eq_true] at h
  exact Messages.strengthens h.1.1.1.1.2

/-- A successful Sierra execution from the checked result recovers every
canonical word. A recipient invoking an exporting entry directly must
check its returned block. All calls internal to the program discharge
this premise using the receiving BLAKE instruction. -/
theorem check_settles {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {H : RunContext} {i : Nat} {V : Refine.Env Refine.Value} {vs : List Refine.Value}
    (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true)
    (run : Returns (strictMeaning p md) H i V vs)
    (recipient : Messages.tracked p md i = true → Boxed.Checked H vs) :
    Returns (arithmeticMeaning p md) H i V vs := by
  have h := (check_kernelC hcheck hcomplete).1
  simp only [kernelC, Bool.and_eq_true] at h
  exact (Messages.links h.1.1.1.1.2).settle run recipient

/-- Entry into an ordinary caller recovers the full arithmetic
postcondition without any assumption on the returned block. -/
theorem check_caller {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {H : RunContext} {i : Nat} {V : Refine.Env Refine.Value} {vs : List Refine.Value}
    (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true)
    (run : Returns (strictMeaning p md) H i V vs) (ordinary : Messages.tracked p md i = false) :
    Returns (arithmeticMeaning p md) H i V vs :=
  check_settles hcheck hcomplete run (by simp [ordinary])

/-- Whole-program refinement includes immediate deferred checks on both
outcomes. Returned tokens are governed by check_settles on success. -/
theorem check_sound : CheckSound := by
  intro p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  have ok := kernelC_strengthens (check_kernelC hcheck hcomplete).1
  rcases check_sound_local p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N
      hload hbase htotal hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc with
    ⟨vs, h, rest⟩ | bad
  · exact Or.inl ⟨vs, ok.returns h, rest⟩
  · exact Or.inr (ok.illTyped bad)

end HairyCairoChecker.V1
