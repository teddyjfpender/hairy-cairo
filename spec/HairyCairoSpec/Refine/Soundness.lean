import HairyCairoSpec.Refine.Env

/-! # Whole-function refinement for call-free code

The per-statement theorems (`Compiled.Implements`) say what one libfunc body does. This module
composes them over a whole run: if every statement of a program is annotated with the reference
of each live variable, every statement's code is a proved implementation placed where the
layout says, every branch lands on the statement it names with references the next annotation
accepts, then **every** VM run from a function's entry that reaches a `return` corresponds to a
Sierra execution of the function that returns the values the run leaves on the stack (or to a
Sierra execution that feeds a libfunc inputs its typing precondition rules out, which a
well-typed Sierra program never does; see below).

The induction is over the length of the VM run, so control flow inside the function may be
arbitrary (forward branches, joins, loops through `jump`). Calls are not covered here: a
`function_call` statement (`PStmt.call`) makes `Annot.StmtOk` false; `Refine/Calls.lean` proves
the version with calls (`Annot.soundC`). Gas accounting goes no further than what each libfunc's
relation states.

Hypotheses of `Annot.sound` that are not discharged here, and why each is a fact about the
execution rather than about the compiler:
* `hload`: the program's words are in memory at `base`, and `base + size < 2^64`;
* `htotal`: memory is total (the AIR's continuous memory; `Compiled.Setting.total`);
* `hap`: every state of the run has `ap < 2^64` (addresses are real addresses);
* `hrc`: every cell a certified statement reads through its range-check pointer holds a value
  below `2^128`. This is the range-check builtin's contract, stated per read. Deriving it from
  the builtin segment's bounds needs the `RangeCheck` values to be tracked as pointers into that
  segment, which is open.

`IllTyped` is the other disjunct of the conclusion: a Sierra execution in which some libfunc's
inputs violate its typing precondition (`LibfuncSem.pre`, for example a `u8` input that is not
below `2^8`). A well-typed Sierra program called with well-typed arguments never reaches one;
proving that (Sierra type soundness for the relations of `Sierra/Libfuncs/`) is open.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-! ## Sierra programs and their big-step semantics -/

/-- A Sierra statement with its meaning: an invocation of a libfunc relation, or a return. -/
inductive PStmt where
  /-- `libfunc(args) { branch_b(results_b) -> target_b }`. -/
  | invoke (sem : ExecSem) (args : List Nat) (branches : List (Nat × List Nat))
  /-- `return(args)`. -/
  | ret (args : List Nat)
  /-- `function_call<f>(args) -> (xs)`: the function whose entry statement is `entry` and whose
  parameters are the variables `params`, then fall through to the next statement with its
  returned values in `xs`. -/
  | call (entry : Nat) (params : List Nat) (args : List Nat) (xs : List Nat)

/-- A Sierra execution from statement `i` in environment `V`, over heap `H`, that returns `vs`.
Every libfunc it invokes gets inputs satisfying its typing precondition, and produces outputs its
relation (at `H`) allows; a branch's results replace any earlier values of the same variables.
The heap is one write-once map for the whole execution (`Sierra.Heap`): what a libfunc reads
from it at an address is what was written there. -/
inductive Returns (P : Nat → Option PStmt) (H : RunContext) : Nat → Env Value → List Value → Prop where
  /-- `return(args)`. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → Returns P H i V vs
  /-- An invocation taking branch `b`, then the rest of the execution. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Returns P H t ((V.drop args).setAll xs outs) vs → Returns P H i V vs
  /-- A call that returns `rets`, then the rest of the caller's execution. The callee starts in
  the environment binding its parameters to the arguments' values. -/
  | call {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals rets : List Value}
      {vs : List Value} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Returns P H entry (Env.ofList ps vals) rets → rets.length = xs.length →
      Returns P H (i + 1) ((V.drop args).setAll xs rets) vs → Returns P H i V vs

/-- A Sierra execution from statement `i` that reaches an invocation whose inputs violate the
libfunc's typing precondition. -/
inductive IllTyped (P : Nat → Option PStmt) (H : RunContext) : Nat → Env Value → Prop where
  /-- This invocation's inputs are ill-typed. -/
  | here {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {vals : List Value} :
      P i = some (.invoke sem args brs) → V.get args = some vals → ¬ (sem H).pre vals →
      IllTyped P H i V
  /-- A well-typed invocation, then an ill-typed one later. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      IllTyped P H t ((V.drop args).setAll xs outs) → IllTyped P H i V
  /-- A call whose callee reaches an ill-typed invocation. -/
  | callIn {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals : List Value} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      IllTyped P H entry (Env.ofList ps vals) → IllTyped P H i V
  /-- A call that returns, then an ill-typed invocation later in the caller. -/
  | callRet {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat}
      {vals rets : List Value} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Returns P H entry (Env.ofList ps vals) rets → rets.length = xs.length →
      IllTyped P H (i + 1) ((V.drop args).setAll xs rets) → IllTyped P H i V

/-! ## Annotated programs -/

/-- What the annotation records about the function a statement belongs to, for calls
(`Refine/Calls.lean`): the cell counts of the values its `return`s leave on the stack, the
function's `ap` change if it is known, and `ap - fp` at the statement if it is known. -/
structure Frm where
  /-- Cells of each returned value. -/
  ret : List Nat
  /-- `ap` at every `return` of the function minus `fp`, if known. -/
  apRet : Option Nat
  /-- `ap - fp` at the start of this statement, if known. -/
  apOff : Option Nat
  deriving DecidableEq, Repr

/-- A Sierra program, its CASM words and the compiler's annotation: per statement, where its code
starts, the reference of every variable the compiler tracks there, and (for an invocation) the
proved implementation it claims. The checker builds one from the three input files. -/
structure Annot where
  /-- Number of statements. -/
  n : Nat
  /-- Statement `i`, with its meaning. -/
  stmt : Nat → Option PStmt
  /-- First word of statement `i`; `pcOf n` is the code size. -/
  pcOf : Nat → Nat
  /-- The program's words. -/
  words : List Int
  /-- References at the start of statement `i`. -/
  env : Nat → Option (Env RefExpr)
  /-- The implementation claimed for invocation `i`. -/
  comp : Nat → Option Compiled
  /-- The frame facts at statement `i` (used only by the whole-program theorem with calls). -/
  frm : Nat → Option Frm := fun _ => none

/-- Words of statement `i`: its implementation's for an invocation, one (`ret`) for a return. -/
def Annot.size (A : Annot) (i : Nat) : Nat :=
  match A.stmt i with
  | some (.ret _) => 1
  | some (.call ..) => 2
  | _ => ((A.comp i).map Compiled.size).getD 0

/-- `vs` sits in `ws` at offset `a`. -/
def Slice (ws : List Int) (a : Nat) (vs : List Int) : Prop :=
  a + vs.length ≤ ws.length ∧ (ws.drop a).take vs.length = vs

/-- How branch `br` of invocation `i` leaves: falling through to `i + 1`, or by a jump inside
the statement to the start of statement `t`, which lies outside the statement. -/
def Annot.ExitTo (A : Annot) (i : Nat) (c : Compiled) (br : BranchImpl) (t : Nat) : Prop :=
  match br.exit with
  | .fallthrough => t = i + 1
  | .jump j k => j < c.size ∧ (A.pcOf i : Int) + j + k = A.pcOf t ∧
      (A.pcOf t < A.pcOf i ∨ A.pcOf i + c.size ≤ A.pcOf t)

/-- What the annotation promises about one branch: where it goes, and that the references it
leaves include (`Env.Sub`) the next statement's annotation. -/
def Annot.BranchOk (A : Annot) (i : Nat) (c : Compiled) (E : Env RefExpr) (args : List Nat)
    (br : BranchImpl) (t : Nat) (xs : List Nat) : Prop :=
  t < A.n ∧ A.ExitTo i c br t ∧ br.outs.length = xs.length ∧
    ∃ E', A.env t = some E' ∧
      E'.Sub (((E.drop args).map (RefExpr.shift br.apChange)).setAll xs br.outs)

/-- What the annotation promises about statement `i`. -/
def Annot.StmtOk (A : Annot) (i : Nat) : Prop :=
  match A.stmt i with
  | none => False
  | some (.call ..) => False
  | some (.ret args) => ∃ E rs, A.env i = some E ∧ E.get args = some rs ∧
      rs.flatten = stackRef rs.flatten.length
  | some (.invoke sem args brs) => ∃ E c ins, A.env i = some E ∧ A.comp i = some c ∧
      E.get args = some ins ∧ (∀ limit, c.ImplementsH (fun H => sem ⟨H, limit⟩) ins) ∧ Slice A.words (A.pcOf i) (wordsOf c.code) ∧
      c.branches.length = brs.length ∧
      ∀ (b : Nat) br t xs, c.branches[b]? = some br → brs[b]? = some (t, xs) →
        A.BranchOk i c E args br t xs

/-- A valid annotation: statements are laid out back to back within the words, and every
statement keeps its promise. -/
structure Annot.Valid (A : Annot) : Prop where
  /-- Statement `i + 1` starts where statement `i` ends. -/
  layout : ∀ i, i < A.n → A.pcOf (i + 1) = A.pcOf i + A.size i
  /-- The code lies within the words. -/
  inWords : A.pcOf A.n ≤ A.words.length
  /-- Every statement keeps its promise. -/
  stmts : ∀ i, i < A.n → A.StmtOk i

/-- Statement `r` is a return. -/
def Annot.IsRet (A : Annot) (r : Nat) : Prop := ∃ args, A.stmt r = some (.ret args)

/-- The function body as the run sees it: the code, minus the `ret` instructions (a run that
reaches one has reached the end of the function). -/
def Annot.Body (A : Annot) (base : Nat) (pc : Nat) : Prop :=
  InRange base (A.pcOf A.n) pc ∧ ∀ r, r < A.n → A.IsRet r → pc ≠ base + A.pcOf r

/-! ## Layout facts -/

/-- Statement positions shared by direct execution and execution with calls. -/
abbrev Annot.Contiguous (A : Annot) : Prop :=
  ∀ i, i < A.n → A.pcOf (i + 1) = A.pcOf i + A.size i

theorem Annot.Contiguous.mono {A : Annot} (layout : A.Contiguous) :
    ∀ {i j : Nat}, i ≤ j → j ≤ A.n → A.pcOf i ≤ A.pcOf j := by
  intro i j hij hj
  induction hij with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [layout j hj]
    exact Nat.le_trans (ih (Nat.le_of_succ_le hj)) (Nat.le_add_right _ _)

theorem Annot.Valid.mono {A : Annot} (hv : A.Valid) :
    ∀ {i j : Nat}, i ≤ j → j ≤ A.n → A.pcOf i ≤ A.pcOf j :=
  Annot.Contiguous.mono hv.layout

theorem Annot.Valid.end_le {A : Annot} (hv : A.Valid) {i : Nat} (hi : i < A.n) :
    A.pcOf i + A.size i ≤ A.pcOf A.n := by
  rw [← hv.layout i hi]; exact hv.mono (by omega) (Nat.le_refl _)

theorem Annot.size_ret {A : Annot} {r : Nat} (h : A.IsRet r) : A.size r = 1 := by
  obtain ⟨args, h⟩ := h; simp [Annot.size, h]

/-- A return's word lies outside every other statement. -/
theorem Annot.Contiguous.ret_outside {A : Annot} (layout : A.Contiguous) {i r : Nat} (hi : i < A.n)
    (hr : r < A.n) (hret : A.IsRet r) (hne : r ≠ i) :
    A.pcOf r < A.pcOf i ∨ A.pcOf i + A.size i ≤ A.pcOf r := by
  rcases Nat.lt_or_gt_of_ne hne with before | after
  · have bound := layout.mono (i := r + 1) (j := i) before (Nat.le_of_lt hi)
    rw [layout r hr, Annot.size_ret hret] at bound
    exact .inl bound
  · rw [← layout i hi]
    exact .inr (layout.mono after (Nat.le_of_lt hr))

theorem Annot.Valid.ret_outside {A : Annot} (hv : A.Valid) {i r : Nat} (hi : i < A.n)
    (hr : r < A.n) (hret : A.IsRet r) (hne : r ≠ i) :
    A.pcOf r < A.pcOf i ∨ A.pcOf i + A.size i ≤ A.pcOf r :=
  Annot.Contiguous.ret_outside hv.layout hi hr hret hne

/-! ## Arithmetic of exits -/

theorem exit_jump_pc {x : Nat} {k : Int} {y : Nat} (hx : x < 2 ^ 65) (hy : y < 2 ^ 65)
    (h : (x : Int) + k = y) : (x + (Felt.ofInt k).val) % PRIME = y := by
  have hP := PRIME_eq
  by_cases hk : 0 ≤ k
  · rw [Felt.val_ofInt_of_nonneg hk (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Felt.val_ofInt_of_neg (by omega) (by omega)]
    have e : x + (PRIME + k).toNat = y + PRIME := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Slices of loaded words are loaded. -/
theorem Loaded.slice {mem : Memory} {base a : Nat} {ws vs : List Int} (h : Loaded mem base ws)
    (hs : Slice ws a vs) : Loaded mem (base + a) vs := by
  intro k hk
  obtain ⟨hlen, heq⟩ := hs
  have := h (a + k) (by omega)
  have e : ws[a + k] = vs[k] := by
    have : vs[k] = ((ws.drop a).take vs.length)[k]'(by simp; omega) := by
      simp only [heq]
    rw [this]; simp
  rw [e, ← Nat.add_assoc] at this
  exact this

/-- All certified branches land at their Sierra targets, outside the
current fragment. This uses the common layout alone, independently of stack frames or VM runs. -/
theorem Annot.Contiguous.exits {A : Annot} (layout : A.Contiguous)
    {i base pc : Nat} {c : Compiled} {brs : List (Nat × List Nat)}
    (hi : i < A.n) (hbase : base + A.pcOf A.n < 2 ^ 64)
    (hpc : pc = base + A.pcOf i) (hsize : A.size i = c.size)
    (hlen : c.branches.length = brs.length)
    (ok : ∀ (b : Nat) br t xs, c.branches[b]? = some br → brs[b]? = some (t, xs) →
      t < A.n ∧ A.ExitTo i c br t) :
    (∀ (b : Nat) br, c.branches[b]? = some br → ∃ t xs, brs[b]? = some (t, xs) ∧
      br.exit.pc pc c.size = base + A.pcOf t) ∧
    (∀ br ∈ c.branches, ¬ InRange pc c.size (br.exit.pc pc c.size)) := by
  have target : ∀ (b : Nat) br, c.branches[b]? = some br → ∃ t xs, brs[b]? = some (t, xs) ∧
      br.exit.pc pc c.size = base + A.pcOf t ∧ ¬ InRange pc c.size (base + A.pcOf t) := by
    intro b br hb
    have lt : b < brs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hb).1
    have ht := List.getElem?_eq_getElem (l := brs) lt
    generalize brs[b]'lt = pair at ht
    obtain ⟨t, xs⟩ := pair
    obtain ⟨bound, exit⟩ := ok b br t xs hb ht
    refine ⟨t, xs, ht, ?_⟩
    simp only [hpc, InRange]
    unfold Annot.ExitTo at exit
    cases e : br.exit with
    | fallthrough =>
      rw [e] at exit
      subst t
      rw [layout i hi, hsize]
      simp [Exit.pc, Nat.add_assoc]
    | jump j k =>
      rw [e] at exit
      obtain ⟨hj, hk, outside⟩ := exit
      have destination := layout.mono (Nat.le_of_lt bound) (Nat.le_refl _)
      have source := layout.mono (i := i + 1) hi (Nat.le_refl _)
      rw [layout i hi, hsize] at source
      refine ⟨exit_jump_pc (by omega) (by omega) ?_, by omega⟩
      push_cast
      omega
  constructor
  · intro b br hb
    obtain ⟨t, xs, ht, eq, _⟩ := target b br hb
    exact ⟨t, xs, ht, eq⟩
  · intro br hb
    obtain ⟨b, lookup⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨_, _, _, dest, out⟩ := target b br lookup
    rwa [dest]

/-- An exit to the same PC must be a fallthrough to the next statement. -/
theorem Annot.ExitTo.fallthrough {A : Annot} {i t : Nat} {br : BranchImpl} {c : Compiled}
    (exit : A.ExitTo i c br t) (same : A.pcOf t = A.pcOf i) : t = i + 1 := by
  unfold Annot.ExitTo at exit
  split at exit
  · exact exit
  · obtain ⟨_, _, _⟩ := exit
    omega

/-! ## The simulation -/

section Sim

variable (A : Annot) (mem : Memory) (base : Nat) (s₀ t : Registers)

/-- The state of the run at the start of statement `i`, in Sierra environment `V`. -/
structure Annot.At (i : Nat) (u : Registers) (V : Env Value) : Prop where
  /-- A statement. -/
  lt : i < A.n
  /-- At its first word. -/
  pc : u.pc = base + A.pcOf i
  /-- In the function's frame. -/
  fp : u.fp = s₀.fp
  /-- The references agree with the Sierra values. -/
  agree : ∃ E, A.env i = some E ∧ Agree mem u E V
  /-- On the run from the entry. -/
  reached : ∃ m, RunIn mem (A.Body base) m s₀ u

/-- What the theorem concludes at statement `i` in environment `V`. -/
def Annot.Concl (i : Nat) (V : Env Value) : Prop :=
  (∃ vs, Returns A.stmt ⟨mem, base + A.words.length⟩ i V vs ∧ (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧
    t.fp = s₀.fp) ∨ IllTyped A.stmt ⟨mem, base + A.words.length⟩ i V

theorem stackRef_flatten_eval {mem : Memory} {t : Registers} {rs : List RefExpr}
    {vs : List Value} (hst : rs.flatten = stackRef rs.flatten.length)
    (he : evalRefs mem t rs = some vs) :
    (stackRef vs.flatten.length).eval mem t = some vs.flatten := by
  have h := eval_flatten he
  have hl : vs.flatten.length = rs.flatten.length := by
    have := mapM_length h; simp only [RefExpr.eval] at h; exact this
  rw [hl, ← hst]; exact h

theorem Annot.sim {A : Annot} (hv : A.Valid) {mem : Memory} {base : Nat} {s₀ t : Registers}
    (hbase : base + A.pcOf A.n < 2 ^ 64) (hload : Loaded mem base A.words)
    (htotal : ∀ a, (mem a).isSome)
    (hfinal : ∃ r, r < A.n ∧ A.IsRet r ∧ t.pc = base + A.pcOf r)
    (hap : ∀ m u, RunIn mem (A.Body base) m s₀ u → u.ap < 2 ^ 64)
    (hrc : ∀ m u i c, RunIn mem (A.Body base) m s₀ u → u.pc = base + A.pcOf i → i < A.n →
      A.comp i = some c → RcHyp mem u c) :
    ∀ (N k i : Nat) (u : Registers) (V : Env Value), A.n - i = k →
      A.At mem base s₀ i u V → RunIn mem (A.Body base) N u t → A.Concl mem base s₀ t i V := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro i u V hk hat hrun
  obtain ⟨hi, hpc, hfp, ⟨E, hE, hag⟩, ⟨m₀, hreach⟩⟩ := hat
  have hok := hv.stmts i hi
  unfold Annot.StmtOk at hok
  split at hok
  · exact hok.elim
  · exact hok.elim
  · -- A return: the run has reached the end of the function.
    rename_i args hst
    obtain ⟨E', rs, hE', hrs, hstack⟩ := hok
    rw [hE] at hE'; cases hE'
    cases hrun with
    | done =>
      obtain ⟨vs, hvs, hev⟩ := hag.get hrs
      exact Or.inl ⟨vs, .ret hst hvs, stackRef_flatten_eval hstack hev, hfp⟩
    | step hin _ _ =>
      exact absurd hpc (hin.2 i hi ⟨args, hst⟩)
  · -- An invocation.
    rename_i sem args brs hst
    obtain ⟨E', c, ins, hE', hc, hins, himpl, hslice, hlen, hbr⟩ := hok
    rw [hE] at hE'; cases hE'
    have hsize : A.size i = c.size := by simp [Annot.size, hst, hc]
    obtain ⟨vals, hvals, hevals⟩ := hag.get hins
    by_cases hpre : (sem ⟨mem, base + A.words.length⟩).pre vals
    case neg => exact Or.inr (.here hst hvals hpre)
    have hend := hv.end_le hi
    rw [hsize] at hend
    obtain ⟨hexit, outside⟩ := Annot.Contiguous.exits hv.layout hi hbase hpc hsize hlen
      (fun b br t xs hb ht => by
        obtain ⟨lt, exit, _⟩ := hbr b br t xs hb ht
        exact ⟨lt, exit⟩)
    -- Split the run at the end of the statement.
    obtain ⟨m, w, hmN, hp, hrest, hwout⟩ := hrun.split (InRange u.pc c.size)
    have hwout' : ¬ InRange u.pc c.size w.pc := by
      rcases hwout with h | ⟨rfl, rfl⟩
      · exact h
      · intro hin
        obtain ⟨r, hr, hret, htr⟩ := hfinal
        have hne : r ≠ i := by
          rintro rfl; obtain ⟨_, h⟩ := hret; rw [hst] at h; cases h
        have := hv.ret_outside hi hr hret hne
        rw [hsize] at this
        simp only [InRange, hpc, htr] at hin
        omega
    have hsetting : c.Setting (sem ⟨mem, base + A.words.length⟩) ins mem u vals := {
      loaded := by rw [hpc]; exact Loaded.slice hload hslice
      pcBound := by rw [hpc]; omega
      apBound := hap m₀ u hreach
      exitsOutside := outside
      inputs := hevals
      typed := hpre
      rc := hrc m₀ u i c hreach hpc hi hc
      total := htotal }
    obtain ⟨b, outs, br, hb, hwpc, hwap, hwfp, -, houts, hrel⟩ :=
      himpl (base + A.words.length) mem u w m vals hsetting (hp.mono fun _ h => h.1) hwout'
    obtain ⟨t', xs, hbrs, hpc'⟩ := hexit b br hb
    obtain ⟨ht', hex, hxs, E', hE', hsub⟩ := hbr b br t' xs hb hbrs
    have hwpc' : w.pc = base + A.pcOf t' := hwpc.trans hpc'
    have hag' : Agree mem w E' ((V.drop args).setAll xs outs) :=
      (((hag.drop args).shift hwap hwfp).setAll houts).sub hsub
    have hlen' : outs.length = xs.length := by rw [evalRefs_length houts, hxs]
    have hat' : A.At mem base s₀ t' w ((V.drop args).setAll xs outs) :=
      ⟨ht', hwpc', by rw [hwfp, hfp], ⟨E', hE', hag'⟩,
        ⟨m₀ + m, hreach.append (hp.mono fun _ h => h.2)⟩⟩
    have hconcl : A.Concl mem base s₀ t t' ((V.drop args).setAll xs outs) := by
      by_cases hm : m = 0
      · subst hm
        -- No step: the statement has no code, so the branch falls through to `i + 1`.
        have hwu : w = u := by cases hp; rfl
        subst hwu
        have ht'i := hex.fallthrough (by omega)
        exact ihk (A.n - t') (by omega) t' w _ rfl hat' (by simpa using hrest)
      · exact ihN (N - m) (by omega) _ t' w _ rfl hat' hrest
    rcases hconcl with ⟨vs, hret, hstk, hfp'⟩ | hill
    · exact Or.inl ⟨vs, .invoke hst hvals hpre hrel hbrs hlen' hret, hstk, hfp'⟩
    · exact Or.inr (.invoke hst hvals hpre hrel hbrs hlen' hill)

end Sim

/-- **Soundness of an annotated call-free function.** Every run of the code from the entry
statement, with the entry's references agreeing with the Sierra arguments, that reaches a
`return` before executing any `ret`, is matched by a Sierra execution from the entry that
returns exactly the values the run leaves at `[ap - n] .. [ap - 1]`, with `fp` back at the
entry's; or by a Sierra execution that reaches an ill-typed invocation. -/
theorem Annot.sound {A : Annot} (hv : A.Valid) {mem : Memory} {base : Nat} {s₀ t : Registers}
    {N entry : Nat} {V₀ : Env Value}
    (hload : Loaded mem base A.words) (hbase : base + A.pcOf A.n < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome)
    (hentry : entry < A.n) (hpc₀ : s₀.pc = base + A.pcOf entry)
    (hagree : ∃ E, A.env entry = some E ∧ Agree mem s₀ E V₀)
    (hrun : RunIn mem (A.Body base) N s₀ t)
    (hfinal : ∃ r, r < A.n ∧ A.IsRet r ∧ t.pc = base + A.pcOf r)
    (hap : ∀ m u, RunIn mem (A.Body base) m s₀ u → u.ap < 2 ^ 64)
    (hrc : ∀ m u i c, RunIn mem (A.Body base) m s₀ u → u.pc = base + A.pcOf i → i < A.n →
      A.comp i = some c → RcHyp mem u c) :
    (∃ vs, Returns A.stmt ⟨mem, base + A.words.length⟩ entry V₀ vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    IllTyped A.stmt ⟨mem, base + A.words.length⟩ entry V₀ :=
  Annot.sim hv hbase hload htotal hfinal hap hrc N _ entry s₀ V₀ rfl
    ⟨hentry, hpc₀, rfl, hagree, ⟨0, .done s₀⟩⟩ hrun

end HairyCairoSpec.Refine
