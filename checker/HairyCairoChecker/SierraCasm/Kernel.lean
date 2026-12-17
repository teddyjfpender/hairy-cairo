import HairyCairoChecker.SierraCasm.Glue
import HairyCairoSpec.Refine.Soundness

/-! # The soundness kernel

`Glue.lean` is executable code with many moving parts (environment propagation, ap-change
derivation, hint accounting). This file re-checks what soundness needs, from the annotation the
glue computed (the references at each statement, `Report.envs`), with small pure functions whose
acceptance is *proved* to make the annotation valid in the sense of
`HairyCairoSpec.Refine.Annot.Valid`. With `Annot.sound` that gives `check_sound_callFree`: for
a call-free program, acceptance of a `complete` certificate implies that every run of each
function's code refines the Sierra function (`docs/spec/05-lean-spec.md` §5.3).

`check` runs the kernel whenever the certificate is `complete` and the program has no
`function_call` statement, and rejects (`OBL-SOUND`) if the kernel does. The glue checks still
run first and still give the precise obligation of a rejection; the kernel is what the theorem
is about.

`CheckSound` states the theorem we owe for every program (REQ-SND-1). It is not proved:
programs with calls need the call/return frame lemmas of `HairyCairoSpec.Refine.Glue` composed
into the simulation, and gas, builtin pointers and typing remain hypotheses (see
`HairyCairoSpec.Refine.Soundness`).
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

/-- **The Sierra meaning of statement `i`.** A return, or the relation of the registry
implementation the declaration derives (`Sierra.implFor`, `Impl.sem`). It depends on the program
and on upstream's metadata `md` only (the gas amounts, `metaCtx`): nothing the compiler under
check writes, code or certificate, can change what a statement means. `none` for anything else,
in particular `function_call`. -/
def meaning (p : Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  match p.stmts[i]? with
  | some (.ret args) => some (.ret args)
  | some (.invoke lf args brs) =>
    match p.libfuncs.lookup lf with
    | some decl =>
      (p.implFor decl (metaCtx md i)).map fun impl => .invoke impl.sem args (branchTargets i brs)
    | none => none
  | none => none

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
          sliceB A.words (A.pcOf i) (wordsOf comp.code) && comp.branches.length == brs.length &&
            A.pcOf (i + 1) == A.pcOf i + comp.size &&
            (comp.branches.zip (branchTargets i brs)).all fun (br, t, xs) =>
              branchOkB A i comp E args br t xs
    | _, _ => false

/-- `[fp - n - 2] .. [fp - 3]`. -/
def paramCells (n : Nat) : RefExpr :=
  (List.range n).map fun (i : Nat) => .deref ⟨.fp, (i : Int) - (n : Int) - 2⟩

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

/-- No statement is a `function_call`. -/
def Sierra.callFree (p : Sierra) : Bool :=
  p.stmts.toList.all fun
    | .invoke lf _ _ => (p.libfuncs.lookup lf).all (·.generic != "function_call")
    | .ret _ => true

/-- **The checker.** The glue checks, then the entry table, then, for a `complete` certificate of
a call-free program, the kernel. -/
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
  if cert.complete && p.callFree then
    if kernel p c cert md r.envs then pure { r with kernel := true }
    else throw "OBL-SOUND: the soundness kernel rejects the annotation the glue accepted"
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
          obtain ⟨⟨⟨hslice, hlen⟩, hpc⟩, hbrs⟩ := h
          have hst : (annotOf p c cert md envs).stmt i =
              some (.invoke impl.sem args (branchTargets i brs)) := by
            simpa [annotOf] using meaning_of_instAt hinst
          have hc : (annotOf p c cert md envs).comp i = some comp := by
            have hE' : envAt envs i = some E := hE
            simp [annotOf, compAt, hinst, hE', hins, hcomp]
          refine ⟨?_, ?_⟩
          · unfold Annot.StmtOk; rw [hst]
            refine ⟨E, comp, ins, hE, hc, hins, Impl.build_sound hcomp, sliceB_slice hslice,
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

theorem evalRefs_of_flatten {mem : Memory} {s : Registers} :
    ∀ {rs : List RefExpr} {vs : List Refine.Value}, rs.map List.length = vs.map List.length →
      RefExpr.eval mem s rs.flatten = some vs.flatten → evalRefs mem s rs = some vs
  | [], [], _, _ => rfl
  | r :: rs, v :: vs, hl, he => by
    simp only [List.map_cons, List.cons.injEq] at hl
    simp only [RefExpr.eval, List.flatten_cons, List.mapM_append, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a, ha, b, hb, hab⟩ := he
    have hal : a.length = v.length := by rw [mapM_length ha, hl.1]
    obtain ⟨rfl, rfl⟩ := List.append_inj hab hal
    exact evalRefs_cons.mpr ⟨a, vs, ha, evalRefs_of_flatten hl.2 hb, rfl⟩

theorem check_kernel {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (hcomplete : cert.complete = true) (hfree : p.callFree = true) :
    kernel p c cert md r.envs = true ∧ entriesOkB p cert true = true := by
  unfold check at h
  cases hg : checkGlue p c cert md with
  | error e => rw [hg] at h; cases h
  | ok r' =>
    rw [hg] at h
    by_cases he : entriesOkB p cert false = true
    · by_cases he' : entriesOkB p cert true = true
      · by_cases hk : kernel p c cert md r'.envs = true
        · exact ⟨by simp [hcomplete, hfree, he, he', hk, bind, Except.bind, pure,
            Except.pure] at h; subst h; exact hk, he'⟩
        · simp [hcomplete, hfree, he, he', hk, bind, Except.bind] at h
      · simp [hcomplete, hfree, he, he', bind, Except.bind] at h
    · simp [he, bind, Except.bind] at h

/-- A row of a required entry table is its function's entry statement's pc. -/
theorem entry_pc {p : Sierra} {cert : Cert} (h : entriesOkB p cert true = true) {f : SFunc}
    {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries) : e = pcOfCert cert f.entry := by
  simp only [entriesOkB, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hfe
  simpa using this

theorem entry_agree {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    (hk : kernel p c cert md envs = true) {f : SFunc} (hf : f ∈ p.funcs) {args : List Refine.Value}
    (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {s₀ : Registers}
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten) :
    f.entry < p.stmts.size ∧ ∃ E, envAt envs f.entry = some E ∧
      Agree mem s₀ E (Refine.Env.ofList (f.params.map (·.1)) args) := by
  simp only [kernel, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨-, hlen⟩, hentries⟩ := hk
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
upstream's. The layout amounts the artifact does supply (`align`, a local's slot, the locals
frame size) change no statement's meaning.

*The entry table is not empty.* `check` requires `entry_pc` for every function of every
`complete` certificate (`check_entries`, `entries_given`), so the quantification over
`(f, some e) ∈ p.funcs.zip cert.entries` covers every function. The table is bound to the
certificate's own pcs only; binding it to a deployed class's entry-point table is open (M1-5).

If the checker accepts a `complete` certificate, then every run of the code from a function's entry, as the
certificate's entry table (`entry_pc`) gives it, with the
arguments at the documented layout `[fp - n - 2] .. [fp - 3]`, that reaches a `return` (before
any `ret` executes) is matched by a Sierra execution of the function returning exactly the
values the run leaves at `[ap - m] .. [ap - 1]`, or by one that reaches an ill-typed invocation.
The execution hypotheses are those of `HairyCairoSpec.Refine.Annot.sound`.

Proved for call-free programs (`check_sound_callFree`). Not proved for programs with calls. -/
def CheckSound : Prop :=
  ∀ (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report), check p c cert md = .ok r →
    cert.complete = true →
    ∀ (f : SFunc) (e : Nat), (f, some e) ∈ p.funcs.zip cert.entries → ∀ (args : List Refine.Value),
      p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) →
    ∀ (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat),
      Loaded mem base c.bytecode.toList → base + c.bytecode.size < 2 ^ 64 →
      (∀ a, (mem a).isSome) → s₀.pc = base + e →
      RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten →
      RunIn mem ((annotOf p c cert md r.envs).Body base) N s₀ t →
      (∃ k, k < p.stmts.size ∧ (annotOf p c cert md r.envs).IsRet k ∧
        t.pc = base + pcOfCert cert k) →
      (∀ m u, RunIn mem ((annotOf p c cert md r.envs).Body base) m s₀ u → u.ap < 2 ^ 64) →
      (∀ m u i comp, RunIn mem ((annotOf p c cert md r.envs).Body base) m s₀ u →
        u.pc = base + pcOfCert cert i → i < p.stmts.size →
        compAt p c cert md r.envs i = some comp → RcHyp mem u comp) →
      (∃ vs, Returns (meaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
        (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
      IllTyped (meaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) args)

/-- **`CheckSound` for call-free programs.** -/
theorem check_sound_callFree {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true)
    (hfree : p.callFree = true) {f : SFunc} {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries)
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
    (∃ vs, Returns (meaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    IllTyped (meaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) args) := by
  obtain ⟨hk, hent⟩ := check_kernel hcheck hcomplete hfree
  have hf : f ∈ p.funcs := (List.of_mem_zip hfe).1
  rw [entry_pc hent hfe] at hpc₀
  have hv := kernel_valid hk
  obtain ⟨hentry, E, hE, hag⟩ := entry_agree hk hf hsizes hparams
  have hwords : pcOfCert cert p.stmts.size ≤ c.bytecode.size := by
    simp only [kernel, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.2
  exact Annot.sound hv hload (by simp only [annotOf]; omega) htotal hentry hpc₀ ⟨E, hE, hag⟩
    hrun hfinal hap hrc

end HairyCairoChecker.V1
