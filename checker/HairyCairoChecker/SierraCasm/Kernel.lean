import HairyCairoChecker.SierraCasm.Glue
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

/-- Branch targets and results as the semantics takes them. -/
def branchTargets (i : Nat) (brs : List SBranch) : List (Nat × List Nat) :=
  brs.map fun b => (b.target.getD (i + 1), b.results)

/-- **The Sierra meaning of statement `i`.** A return; the relation of the registry
implementation the declaration derives (`Sierra.implFor`, `Impl.sem`); or, for
a call declaration with its single fall-through branch, a call of `f` (its entry statement and
parameter variables, from the program). It depends on the program and on upstream's metadata
`md` only (the gas amounts, `metaCtx`): nothing the compiler under check writes, code or
certificate, can change what a statement means. `none` for anything else. -/
def meaning (p : Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  match p.stmts[i]? with
  | some (.ret args) => some (.ret args)
  | some (.invoke lf args brs) =>
    match p.libfuncs.lookup lf with
    | some decl =>
      match p.implFor decl (metaCtx md i) with
      | some impl => some (.invoke impl.sem args (branchTargets i brs))
      | none =>
        match calleeOf p decl, brs with
        | some f, [⟨none, xs⟩] => some (.call f.entry (f.params.map (·.1)) args xs)
        | _, _ => none
    | none => none
  | none => none

/-- Replace the witness relation only when the source is an inversion. -/
def withInversion (p : Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  match sourceAt p md i with
  | some (.inverse, args, brs) =>
    some (.invoke (fun _ => Sierra.guaranteedInverse) args (branchTargets i brs))
  | _ => meaning p md i

/-- The final Sierra relation includes the arithmetic result at every
producer, even when its local proof requires deferred verifiers. -/
def strictMeaning (p : Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  match deferredAt p md i with
  | some (d, args, brs) =>
    some (.invoke (fun _ => d.strong) args (branchTargets i brs))
  | none => withInversion p md i

theorem meaning_of_sourceAt {p : Sierra} {md : Meta} {i : Nat}
    {impl : Impl} {args : List Nat} {brs : List SBranch}
    (h : sourceAt p md i = some (impl, args, brs)) :
    meaning p md i = some (.invoke impl.sem args (branchTargets i brs)) := by
  unfold sourceAt at h
  obtain ⟨stmt, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases stmt with
  | ret => cases h
  | invoke lf xs bs =>
    obtain ⟨decl, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨imp, hi, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    simp only [meaning, hs, hd, hi]

theorem meaning_of_deferredAt {p : Sierra} {md : Meta} {i : Nat}
    {d : Deferred} {args : List Nat} {brs : List SBranch}
    (h : deferredAt p md i = some (d, args, brs)) :
    meaning p md i = some (.invoke (fun _ => d.weak) args (branchTargets i brs)) := by
  unfold deferredAt at h
  split at h
  all_goals first | cases h; done | rename_i _ _ actual; cases h; exact meaning_of_sourceAt actual

theorem consumerFor_sem (k : TokenKind) :
    (consumerFor k).sem = fun _ => k.verifier := by cases k <;> rfl

theorem chainAt_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {k : TokenKind} {i : Nat} {ts : List Nat}
    (h : chainAt p md mark k i ts = true) : Chain.Checks (meaning p md) k i ts := by
  induction ts generalizing i with
  | nil => exact .done _
  | cons t rest ih =>
    rw [chainAt] at h
    split at h
    case h_2 => cases h
    rename_i impl r arg w src
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, fresh⟩, _⟩, tail⟩ := h
    have actual := meaning_of_sourceAt src
    rw [consumerFor_sem] at actual
    exact .step actual (by simpa [List.all_eq_true] using fresh) (ih tail)

theorem afterDrop_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {k : TokenKind} {i : Nat} {ts : List Nat}
    {ordinary : List Nat} (h : afterDrop p md mark k i ts ordinary = true) : Chain.Plan (meaning p md) k i ts := by
  unfold afterDrop at h
  split at h
  case h_2 => cases h
  rename_i x src
  simp only [Bool.and_eq_true] at h
  exact Or.inr ⟨x, by simpa using h.1.1.1, meaning_of_sourceAt src, chainAt_sound h.2⟩

theorem afterDrops_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {i n : Nat} {xs : List Nat} (h : afterDrops p md mark xs n i = true) :
    Chain.AfterDrops (meaning p md) xs i := by
  induction n generalizing i with
  | zero => exact .now (chainAt_sound h)
  | succ n ih =>
    rw [afterDrops] at h
    split at h
    · rename_i x src
      simp only [Bool.and_eq_true] at h
      exact .drop (by simpa using h.1.1) (meaning_of_sourceAt src) (ih h.2)
    · exact .now (chainAt_sound h)

theorem alignedAt_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {i n count : Nat} {xs : List Nat}
    (h : alignedAt p md mark i xs n count = true) :
    Chain.AlignedProducts (meaning p md) i xs n := by
  unfold alignedAt at h
  split at h
  case h_2 => cases h
  rename_i k source
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, meaning_of_sourceAt source, afterDrops_sound h.2⟩

theorem inversionMarked_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool} {i : Nat}
    (base : deferredAt p md i = none)
    (h : inversionMarked p md mark i = true) :
    StrengthensAt (meaning p md) (strictMeaning p md) i := by
  unfold inversionMarked at h
  split at h
  · rename_i args xs j ys src
    obtain ⟨yes, no⟩ := Bool.and_eq_true _ _ |>.mp h
    apply Chain.strengthen_inverse (args := args) (j := j) (xs := xs) (ys := ys)
      (meaning_of_sourceAt src) (alignedAt_sound yes) (alignedAt_sound no)
    simp only [strictMeaning, base, withInversion, src]
    rfl
  · cases h
  · rename_i other
    refine Or.inl ?_
    simp only [strictMeaning, base, withInversion]

theorem pairedAt_sound {p : Sierra} {md : Meta} {i : Nat}
    (h : pairedAt p md i = true) :
    StrengthensAt (meaning p md) (strictMeaning p md) i := by
  unfold pairedAt pairedMarked at h
  split at h
  · rename_i pair
    exact inversionMarked_sound pair h
  · rename_i d args xs pair
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    apply Chain.strengthen (d := d) (xs := xs) (args := args)
      (meaning_of_deferredAt pair) h.1.2
    · rcases h.2 with direct | ⟨_, drop⟩
      · exact Or.inl (chainAt_sound direct)
      · exact afterDrop_sound drop
    · simp only [strictMeaning, pair]; rfl
  · cases h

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
def sliceB (ws : List Int) (a : Nat) (vs : List Int) : Bool :=
  a + vs.length ≤ ws.length && (ws.drop a).take vs.length == vs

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
          impl.helper == none && impl.account.isNone && sliceB A.words (A.pcOf i) (wordsOf comp.code) &&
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

/-- The edges of statement `i` within its function and the `ap` change along each, when known:
a registry invocation's branches, or a call's fall-through (`2 +` the callee's change). -/
def edgesOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (apc : Nat → Option Nat) (i : Nat) : List (Nat × Option Nat) :=
  match meaning p md i with
  | some (.call entry _ _ _) => [(i + 1, (apc entry).map (· + 2))]
  | some (.invoke _ _ brs) =>
    match instAt p c cert md i, compAt p c cert md envs i with
    | some (impl, _, _), some comp =>
      (comp.branches.zip brs).map fun (br, t, _) => (t, apDelta impl.account br)
    | _, _ => brs.map fun (t, _) => (t, none)
  | _ => []

/-- `ap - fp` at each statement reachable from `entry` (`some none`: reachable, offset unknown).
A worklist; every value moves at most twice (unset, known, unknown). -/
def offsetsFrom (n entry : Nat) (edges : Nat → List (Nat × Option Nat)) :
    Array (Option (Option Nat)) := Id.run do
  let mut st : Array (Option (Option Nat)) := Array.replicate n none
  if entry < n then st := st.set! entry (some (some 0))
  let mut work : List Nat := [entry]
  for _ in [0:4 * n + 4] do
    match work with
    | [] => break
    | i :: rest =>
      work := rest
      let o : Option Nat := match st[i]? with
        | some (some o) => o
        | _ => none
      for (t, d) in edges i do
        if t < n then
          let new : Option Nat := match o, d with
            | some a, some e => some (a + e)
            | _, _ => none
          match st[t]? with
          | some none => st := st.set! t (some new); work := t :: work
          | some (some (some old)) =>
            if new != some old then
              st := st.set! t (some none); work := t :: work
          | _ => pure ()
  pure st

/-- The offset `offsetsFrom` found at `i`. -/
def offAt (st : Array (Option (Option Nat))) (i : Nat) : Option Nat :=
  match st[i]? with
  | some (some o) => o
  | _ => none

/-- Every function's `ap` change, keyed by its entry statement: callees first; a function that
can reach itself through calls stays unknown. -/
def funcApChanges (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) :
    List (Nat × Option Nat) := Id.run do
  let n := p.stmts.size
  let mut known : List (Nat × Option Nat) := []
  for _ in [0:p.funcs.length + 1] do
    for f in p.funcs do
      if (known.lookup f.entry).isNone then
        let body := p.body f.entry
        let callees := body.filterMap fun i => match meaning p md i with
          | some (.call e _ _ _) => some e
          | _ => none
        if callees.all fun e => (known.lookup e).isSome then
          let apc := fun e => (known.lookup e).getD none
          let st := offsetsFrom n f.entry (edgesOf p c cert md envs apc)
          let rets := body.filter fun i => match meaning p md i with
            | some (.ret _) => true
            | _ => false
          let d := match rets.map (offAt st) with
            | some a :: rest => if rest.all (· == some a) then some a else none
            | _ => none
          known := (f.entry, d) :: known
  pure known

/-- The frame facts of every statement (first function to reach it wins). -/
def frmsOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) :
    Array (Option Frm) := Id.run do
  let n := p.stmts.size
  let known := funcApChanges p c cert md envs
  let apc := fun e => (known.lookup e).getD none
  let mut out : Array (Option Frm) := Array.replicate n none
  for f in p.funcs do
    let R := match p.sizesOf f.rets with
      | .ok s => s
      | .error _ => []
    let st := offsetsFrom n f.entry (edgesOf p c cert md envs apc)
    for i in [0:n] do
      if let some (some o) := st[i]? then
        if (out[i]?.bind id).isNone then out := out.set! i (some ⟨R, apc f.entry, o⟩)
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
def retOkB (A : Annot) (i : Nat) (args : List Nat) : Bool :=
  match A.env i, A.frm i with
  | some E, some f =>
    match Refine.Env.get E args with
    | none => false
    | some rs => rs.flatten == stackRef rs.flatten.length && A.pcOf (i + 1) == A.pcOf i + 1 &&
        sliceB A.words (A.pcOf i) retInstr.words && rs.map List.length == f.ret &&
        (match f.apRet with
         | some d => f.apOff == some d
         | none => true)
  | _, _ => false

/-- A `function_call` statement (`Annot.StmtOkC`'s call case, decided). -/
def callOkB (A : Annot) (p : Sierra) (cert : Cert) (i entry : Nat) (ps args xs : List Nat) : Bool :=
  match A.env i, A.env entry, A.env (i + 1), A.frm entry with
  | some E, some Ee, some E', some fe =>
    match Refine.Env.get E args with
    | none => false
    | some rs =>
      let k : Int := (A.pcOf entry : Int) - A.pcOf i
      let ps' := calleeParams p cert i entry
      let outs := callOuts cert i
      rs.flatten == stackRef rs.flatten.length && (callInstr k).valid &&
        sliceB A.words (A.pcOf i) (callInstr k).words && decide (entry < A.n) &&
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
          sliceB A.words (A.pcOf i) (wordsOf comp.code) && comp.branches.length == brs.length &&
          A.pcOf (i + 1) == A.pcOf i + comp.size &&
          (comp.branches.zip (branchTargets i brs)).all fun (br, t, xs) =>
            let d := apDelta impl.account br
            branchOkCB A i comp E args br t xs d && frmStepB A i t d
  | _, _ => false

/-- Statement `i` keeps its promise (`Annot.StmtOkC`) and its successor starts where it ends. -/
def stmtOkCB (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (frms : Array (Option Frm)) (i : Nat) : Bool :=
  let A := annotOfF p c cert md envs frms
  match meaning p md i with
  | none => false
  | some (.ret args) => retOkB A i args
  | some (.call entry ps args xs) => callOkB A p cert i entry ps args xs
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
  (List.range p.stmts.size).all (pairedAt p md) &&
  (List.range p.stmts.size).all (stmtOkCB p c cert md envs frms) &&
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

/-- **The checker.** The glue checks, then the entry table, then, for a `complete` certificate,
the soundness kernel with calls and deferred checks (`kernelC`, `check_sound`), and also the
call-free kernel (`kernel`, `check_sound_callFree`) for call-free programs. -/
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
    pure { r with kernel := true }
  else pure r

/-! ## The kernel is sound -/

theorem subB_sub {E' E : Env} (h : subB E' E = true) : Refine.Env.Sub E' E := by
  intro x r hr
  have hm := Refine.Env.mem_of_find? hr
  simp only [subB, List.all_eq_true] at h
  have := h _ hm
  simpa using this

theorem sliceB_slice {ws : List Int} {a : Nat} {vs : List Int} (h : sliceB ws a vs = true) :
    Slice ws a vs := by
  simp only [sliceB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem exitToB_exitTo {A : Annot} {i : Nat} {comp : Compiled} {br : BranchImpl} {t : Nat}
    (h : exitToB A i comp br t = true) : A.ExitTo i comp br t := by
  unfold exitToB at h; unfold Annot.ExitTo
  split at h <;> simp_all

theorem branchOkB_ok {A : Annot} {i : Nat} {comp : Compiled} {E : Env} {args : List Nat}
    {br : BranchImpl} {t : Nat} {xs : List Nat} (h : branchOkB A i comp E args br t xs = true) :
    A.BranchOk i comp E args br t xs := by
  unfold branchOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨ht, hex⟩, hlen⟩, henv⟩ := h
  refine ⟨ht, exitToB_exitTo hex, hlen, ?_⟩
  split at henv
  · rename_i E' hE'; exact ⟨E', hE', subB_sub henv⟩
  · cases henv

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

theorem check_complete {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (hcomplete : cert.complete = true) :
    ∃ r', checkGlue p c cert md = .ok r' ∧ r.envs = r'.envs ∧ entriesOkB p cert true = true ∧
      ((p.callFree md) = true → kernel p c cert md r'.envs = true) ∧
      kernelC p c cert md r'.envs = true := by
  unfold check at h
  cases hg : checkGlue p c cert md with
  | error e => rw [hg] at h; cases h
  | ok r' =>
    rw [hg] at h
    refine ⟨r', rfl, ?_⟩
    by_cases he : entriesOkB p cert false = true
    · by_cases he' : entriesOkB p cert true = true
      · by_cases hk : (!(p.callFree md) || kernel p c cert md r'.envs) = true
        · by_cases hkc : kernelC p c cert md r'.envs = true
          · simp [hcomplete, he, he', hk, hkc, bind, Except.bind, pure, Except.pure] at h
            subst h
            refine ⟨rfl, he', ?_, hkc⟩
            intro hf; simpa [hf] using hk
          · simp [hcomplete, he, he', hk, hkc, bind, Except.bind] at h
        · simp [hcomplete, he, he', hk, bind, Except.bind] at h
      · simp [hcomplete, he, he', bind, Except.bind] at h
    · simp [he, bind, Except.bind] at h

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

theorem entry_agree_of {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}
    {envs : Array (Option Env)} (hlen : p.funcs.length = cert.params.length)
    (hentries : ∀ x ∈ p.funcs.zip cert.params, entryOkB p c cert md envs x.1 x.2 = true)
    {f : SFunc} (hf : f ∈ p.funcs) {args : List Refine.Value}
    (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {s₀ : Registers}
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten) :
    f.entry < p.stmts.size ∧ ∃ E, envAt envs f.entry = some E ∧
      Agree mem s₀ E (Refine.Env.ofList (f.params.map (·.1)) args) := by
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hf
  have hb' : b < cert.params.length := by omega
  have hmem : (p.funcs[b], cert.params[b]) ∈ p.funcs.zip cert.params := by
    apply List.mem_of_getElem?
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hb'⟩
  have he := hentries _ hmem
  generalize p.funcs[b] = f at he hsizes hparams ⊢
  generalize cert.params[b] = refs at he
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
  unfold check at h
  cases hg : checkGlue p c cert md with
  | error e => rw [hg] at h; cases h
  | ok r' =>
    rw [hg] at h
    by_cases he : entriesOkB p cert false = true
    · by_cases he' : entriesOkB p cert true = true
      · exact he'
      · simp [hcomplete, he, he', bind, Except.bind] at h
    · simp [he, bind, Except.bind] at h

/-- Every row of a required entry table is given. -/
theorem entries_given {p : Sierra} {cert : Cert} (h : entriesOkB p cert true = true) {f : SFunc}
    (hf : f ∈ p.funcs) : ∃ e, (f, some e) ∈ p.funcs.zip cert.entries := by
  simp only [entriesOkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hf
  have hb' : b < cert.entries.length := by omega
  have hmem : (p.funcs[b], cert.entries[b]) ∈ p.funcs.zip cert.entries := by
    apply List.mem_of_getElem?
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hb'⟩
  cases he : cert.entries[b] with
  | none => have := hall _ hmem; rw [he] at this; simp at this
  | some e => exact ⟨e, he ▸ hmem⟩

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

/-- Whole-program correctness with all checked witness relations strengthened. -/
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
    {frms : Array (Option Frm)} {i : Nat} (h : stmtOkCB p c cert md envs frms i = true) :
    (annotOfF p c cert md envs frms).StmtOkC i ∧
      (annotOfF p c cert md envs frms).pcOf (i + 1) =
        (annotOfF p c cert md envs frms).pcOf i + (annotOfF p c cert md envs frms).size i := by
  have hst : (annotOfF p c cert md envs frms).stmt i = meaning p md i := rfl
  unfold stmtOkCB at h
  dsimp only at h
  split at h
  · cases h
  · -- return
    rename_i args hm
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
  obtain ⟨fe, hfe', hoff⟩ : ∃ fe, frmAt (frmsOf p c cert md r.envs) f.entry = some fe ∧
      (fe.apOff = none ∨ fe.apOff = some 0) := by
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hf
    have hb' : b < cert.params.length := by omega
    have hmem : (p.funcs[b], cert.params[b]) ∈ p.funcs.zip cert.params := by
      apply List.mem_of_getElem?
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hb'⟩
    have h1 := hentries _ hmem
    simp only [entryOkCB, Bool.and_eq_true] at h1
    have h2 := h1.2
    split at h2
    · rename_i fe hfe
      exact ⟨fe, hfe, by simpa using h2⟩
    · cases h2
  exact Annot.soundC (A := annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)) hv hload
    (by simpa [annotOfF, annotOf] using hbase) htotal hentry hpc₀ hap₀ ⟨E, hE, hag⟩ hfe' hoff hrun
    hfinal htfp hap hrc

/-- The kernel checks the consumer at every in-bounds site. No invocation
exists outside the statement array. -/
theorem kernelC_strengthens {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}
    {envs : Array (Option Env)} (h : kernelC p c cert md envs = true) :
    Strengthens (meaning p md) (strictMeaning p md) := by
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  intro i
  by_cases hi : i < p.stmts.size
  · exact pairedAt_sound (h.1.1.1.1 i hi)
  · have empty : p.stmts[i]? = none := Array.getElem?_eq_none (by omega)
    exact Or.inl (by simp [strictMeaning, deferredAt, withInversion, sourceAt, empty])

/-- The original whole-program theorem followed by discharge of all deferred
checks. The strengthened semantics applies to both execution outcomes. -/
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
