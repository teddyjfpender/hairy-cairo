import HairyCairoSpec.Refine.Soundness
import HairyCairoSpec.Refine.Glue
import HairyCairoSpec.Refine.Dynamic

/-! # Whole-program refinement with calls

`Annot.sound` (`Refine/Soundness.lean`) composes the per-statement proofs of a call-free function.
This module adds `function_call`: the caller's `call rel k` opens a frame at `fp' = ap + 2`, the
callee runs (possibly calling further, possibly itself), and its `ret` resumes the caller after
the `call` with the caller's `fp` (`Refine/Glue.lean`, `call_step`, `ret_step`).

**Which runs.** A run with calls passes through the callees' `ret` instructions, so "stop at the
first `ret`" (`Annot.Body`) no longer says when the function has returned. The function
returns when a `ret` executes *in its own frame*: `Annot.Live base F` holds at the states of a
run in frame `F` that are in the code and are not a `return` statement with `fp = F`. Frames
are told apart by `fp`: a callee's frame `fp' = ap + 2` lies strictly above its caller's,
because `fp ≤ ap` at every statement (`Annot.AtC.apLe`).

**Recursion.** The induction is over the length of the run. A call's callee run is a strict
part of the caller's run, so the induction hypothesis covers it, whatever function it is.

**What the annotation adds** (`Frm`, per statement): the cell counts of the values the enclosing
function returns, the function's `ap` change if known, and `ap - fp` at the statement if known.
With a known callee `ap` change, references based on `ap` survive a call shifted by `2 + d`
(upstream's `function_call` with a known ap change); otherwise only references that do not
mention `ap` survive (`Env.keepAcross`).

**Hypotheses** are those of `Annot.sound`, stated over the new runs, plus `s₀.ap = s₀.fp` at the
entry (what a `call` leaves).
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The final zero-cell coupon is consumed in the caller. It adds no
callee binding when exactly the formal parameter list has been filled.
This works for both reference environments and value environments. -/
theorem Env.ofList_coupon {α : Type} {xs : List Nat} {vs : List (List α)}
    (h : vs.length = xs.length) : Env.ofList xs (vs ++ [[]]) = Env.ofList xs vs := by
  suffices ∀ e : Env (List α), e.setAll xs (vs ++ [[]]) = e.setAll xs vs from this []
  induction xs generalizing vs with
  | nil => cases vs <;> simp_all [Env.setAll]
  | cons x xs ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      intro e
      exact ih (Nat.succ.inj h) (e.set x v)

/-! ## References across a call -/

/-- Does the cell expression avoid `ap`? -/
def CellExpr.noAp : CellExpr → Bool
  | .deref c | .doubleDeref c _ => c.register == .fp
  | .imm _ => true
  | .binOp _ a b => a.register == .fp && match b with
    | .deref c => c.register == .fp
    | .imm _ => true

/-- Does the reference avoid `ap`? -/
def RefExpr.noAp (r : RefExpr) : Bool := r.all CellExpr.noAp

theorem CellRef.read_fp {mem : Memory} {s t : Registers} (hfp : t.fp = s.fp) {c : CellRef}
    (h : c.register = .fp) : c.read mem t = c.read mem s := by
  rcases c with ⟨r, o⟩
  simp only at h; subst h
  simp [CellRef.read, CellRef.addr, Registers.base, hfp]

theorem CellExpr.eval_noAp {mem : Memory} {s t : Registers} (hfp : t.fp = s.fp) {e : CellExpr}
    (h : e.noAp = true) : e.eval mem t = e.eval mem s := by
  cases e with
  | deref c =>
    simp only [CellExpr.noAp, beq_iff_eq] at h
    simp [CellExpr.eval, CellRef.read_fp hfp h]
  | doubleDeref c k =>
    simp only [CellExpr.noAp, beq_iff_eq] at h
    simp [CellExpr.eval, CellRef.read_fp hfp h]
  | imm v => rfl
  | binOp op a b =>
    simp only [CellExpr.noAp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, hb⟩ := h
    have hb' : b.eval mem t = b.eval mem s := by
      cases b with
      | deref c => simp only [beq_iff_eq] at hb; simp [DerefOrImm.eval, CellRef.read_fp hfp hb]
      | imm v => rfl
    cases op <;> simp [CellExpr.eval, CellRef.read_fp hfp ha, hb']

theorem RefExpr.eval_noAp {mem : Memory} {s t : Registers} (hfp : t.fp = s.fp) {r : RefExpr}
    (h : r.noAp = true) : r.eval mem t = r.eval mem s := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    simp only [RefExpr.noAp, List.all_cons, Bool.and_eq_true] at h
    simp only [RefExpr.eval, List.mapM_cons] at *
    rw [CellExpr.eval_noAp hfp h.1, ih h.2]

/-- The references that survive a call: shifted by `2 + d` if the callee's `ap` change `d` is
known; otherwise those that do not mention `ap`, kept only where they are the variable's
visible reference. -/
def Env.keepAcross (d : Option Nat) (E : Env RefExpr) : Env RefExpr :=
  match d with
  | some d => E.map (RefExpr.shift (d + 2))
  | none => E.filter fun p => p.2.noAp && Env.find? E p.1 == some p.2

theorem Agree.keepAcross {mem : Memory} {s t : Registers} {E : Env RefExpr} {V : Env Value}
    (h : Agree mem s E V) (hfp : t.fp = s.fp) (d : Option Nat)
    (hap : ∀ e, d = some e → t.ap = s.ap + (e + 2)) : Agree mem t (Env.keepAcross d E) V := by
  cases d with
  | some e => exact h.shift (hap e rfl) hfp
  | none =>
    intro x r hr
    have hm := Env.mem_of_find? hr
    simp only [Env.keepAcross, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨-, hna, hfind⟩ := hm
    obtain ⟨v, hv, he⟩ := h x r hfind
    exact ⟨v, hv, by rw [RefExpr.eval_noAp hfp hna, he]⟩

/-- `[fp - n - 2] .. [fp - 3]`: where a function finds its parameters' cells. -/
def paramCells (n : Nat) : RefExpr :=
  (List.range n).map fun (i : Nat) => .deref ⟨.fp, (i : Int) - (n : Int) - 2⟩

/-- The caller's stack top `[ap - n] .. [ap - 1]` is the callee's `[fp - n - 2] .. [fp - 3]`. -/
theorem paramCells_eval {mem : Memory} {s t : Registers} (hfp : t.fp = s.ap + 2) (n : Nat) :
    (paramCells n).eval mem t = (stackRef n).eval mem s := by
  simp only [paramCells, stackRef, RefExpr.eval, List.mapM_map]
  congr 1
  funext i
  simp only [Function.comp, CellExpr.eval]
  rw [read_callee hfp]

theorem stackRef_eval_ap {mem : Memory} {s t : Registers} (hap : t.ap = s.ap) (n : Nat) :
    (stackRef n).eval mem t = (stackRef n).eval mem s := by
  simp only [stackRef, RefExpr.eval, List.mapM_map]
  congr 1
  funext i
  simp only [Function.comp, CellExpr.eval]
  exact read_after_ret hap _

theorem evalRefs_of_flatten {mem : Memory} {s : Registers} :
    ∀ {rs : List RefExpr} {vs : List Value}, rs.map List.length = vs.map List.length →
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

theorem evalRefs_shape {mem : Memory} {s : Registers} :
    ∀ {rs : List RefExpr} {vs : List Value}, evalRefs mem s rs = some vs →
      vs.map List.length = rs.map List.length
  | [], vs, h => by cases h; rfl
  | r :: rs, vs, h => by
    obtain ⟨v, vs', hv, hvs, rfl⟩ := evalRefs_cons.mp h
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨mapM_length hv, evalRefs_shape hvs⟩

theorem flatten_length_of_shape {α β : Type} {xs : List (List α)} {ys : List (List β)}
    (h : xs.map List.length = ys.map List.length) : xs.flatten.length = ys.flatten.length := by
  simp only [List.length_flatten, h]

/-! ## Annotations with calls -/

/-- `ap - fp` moves from `o` to `o'` along an edge that moves `ap` by `d` (when known): the
target forgets the offset, or knows the sum. -/
def OffStep (o : Option Nat) (d : Option Nat) (o' : Option Nat) : Prop :=
  o' = none ∨ ∃ a e, o = some a ∧ d = some e ∧ o' = some (a + e)

/-- An edge from statement `i` to `t` inside one function: same function facts, offset moved
by `d`. -/
def Annot.FrmStep (A : Annot) (i t : Nat) (d : Option Nat) : Prop :=
  ∃ f f', A.frm i = some f ∧ A.frm t = some f' ∧ f'.ret = f.ret ∧ f'.apRet = f.apRet ∧
    OffStep f.apOff d f'.apOff

/-- A fixed AP advance shifts the old references. A dynamic advance
keeps only references independent of AP, with the same shadowing
filter used by an unknown callee. -/
def Env.afterInvoke (d : Option Nat) (E : Env RefExpr) : Env RefExpr :=
  match d with
  | some k => E.map (RefExpr.shift k)
  | none => Env.keepAcross none E

theorem Agree.afterInvoke {mem : Memory} {s t : Registers} {E : Env RefExpr} {V : Env Value}
    (h : Agree mem s E V) (fp : t.fp = s.fp) {d : Option Nat}
    (ap : ∀ k, d = some k → t.ap = s.ap + k) :
    Agree mem t (Env.afterInvoke d E) V := by
  cases d with
  | some k => exact h.shift (ap k rfl) fp
  | none => exact h.keepAcross fp none (fun _ e => by cases e)

/-- The successor is checked against exactly the references that
survive a fixed or dynamic invocation. -/
def Annot.BranchOkC (A : Annot) (i : Nat) (c : Compiled) (E : Env RefExpr) (args : List Nat)
    (br : BranchImpl) (t : Nat) (xs : List Nat) (d : Option Nat) : Prop :=
  t < A.n ∧ A.ExitTo i c br t ∧ br.outs.length = xs.length ∧
    ∃ E', A.env t = some E' ∧
      E'.Sub ((Env.afterInvoke d (E.drop args)).setAll xs br.outs)

/-- What the annotation promises about statement `i`, calls included. -/
def Annot.StmtOkC (A : Annot) (i : Nat) : Prop :=
  match A.stmt i with
  | none => False
  | some (.ret args) => ∃ E rs f, A.env i = some E ∧ E.get args = some rs ∧
      rs.flatten = stackRef rs.flatten.length ∧ Slice A.words (A.pcOf i) retInstr.words ∧
      A.frm i = some f ∧ rs.map List.length = f.ret ∧ ∀ d, f.apRet = some d → f.apOff = some d
  | some (.invoke sem args brs) => ∃ E c ins account, A.env i = some E ∧ A.comp i = some c ∧
      E.get args = some ins ∧
      (∃ helper : Option RetSite, helper.all (fun r => r.placed (A.pcOf A.n) (A.pcOf i) A.words) = true ∧
        c.Certified account helper sem ins) ∧
      Slice A.words (A.pcOf i) (wordsOf c.code) ∧
      c.branches.length = brs.length ∧
      ∀ (b : Nat) br t xs, c.branches[b]? = some br → brs[b]? = some (t, xs) →
        A.BranchOkC i c E args br t xs (apDelta account br) ∧ A.FrmStep i t (apDelta account br)
  | some (.call entry ps args xs) => ∃ E rs k ps' fe outs E',
      A.env i = some E ∧ E.get args = some rs ∧ rs.flatten = stackRef rs.flatten.length ∧
      (callInstr k).valid = true ∧ Slice A.words (A.pcOf i) (callInstr k).words ∧
      (A.pcOf i : Int) + k = A.pcOf entry ∧ entry < A.n ∧ i + 1 < A.n ∧
      ps'.flatten = paramCells ps'.flatten.length ∧ ps'.map List.length = rs.map List.length ∧
      (∃ Ee, A.env entry = some Ee ∧ Ee.Sub (Env.ofList ps ps')) ∧
      A.frm entry = some fe ∧ (fe.apOff = none ∨ fe.apOff = some 0) ∧
      A.FrmStep i (i + 1) (fe.apRet.map (· + 2)) ∧
      outs.flatten = stackRef outs.flatten.length ∧ outs.map List.length = fe.ret ∧
      outs.length = xs.length ∧ A.env (i + 1) = some E' ∧
      E'.Sub ((Env.keepAcross fe.apRet (E.drop args)).setAll xs outs)

/-- A valid annotation of a program with calls. -/
structure Annot.ValidC (A : Annot) : Prop where
  /-- Statement `i + 1` starts where statement `i` ends. -/
  layout : ∀ i, i < A.n → A.pcOf (i + 1) = A.pcOf i + A.size i
  /-- The code lies within the words. -/
  inWords : A.pcOf A.n ≤ A.words.length
  /-- Every statement keeps its promise. -/
  stmts : ∀ i, i < A.n → A.StmtOkC i

theorem Annot.ValidC.mono {A : Annot} (hv : A.ValidC) :
    ∀ {i j : Nat}, i ≤ j → j ≤ A.n → A.pcOf i ≤ A.pcOf j :=
  Annot.Contiguous.mono hv.layout

theorem Annot.ValidC.end_le {A : Annot} (hv : A.ValidC) {i : Nat} (hi : i < A.n) :
    A.pcOf i + A.size i ≤ A.pcOf A.n := by
  rw [← hv.layout i hi]; exact hv.mono (by omega) (Nat.le_refl _)

theorem Annot.ValidC.ret_outside {A : Annot} (hv : A.ValidC) {i r : Nat} (hi : i < A.n)
    (hr : r < A.n) (hret : A.IsRet r) (hne : r ≠ i) :
    A.pcOf r < A.pcOf i ∨ A.pcOf i + A.size i ≤ A.pcOf r :=
  Annot.Contiguous.ret_outside hv.layout hi hr hret hne

/-- `pc` is the word of a `return` statement. -/
def Annot.RetPc (A : Annot) (base pc : Nat) : Prop :=
  ∃ r, r < A.n ∧ A.IsRet r ∧ pc = base + A.pcOf r

/-- A state of a run in frame `F` before the frame's function returns: in the code, and not at
a `return` with `fp = F`. -/
def Annot.Live (A : Annot) (mem : Memory) (enabled : Bool) (base F : Nat) (x : Registers) : Prop :=
  programPc mem enabled base (A.pcOf A.n) (base + A.words.length) x.pc ∧
    ¬ (A.RetPc base x.pc ∧ x.fp = F)

/-! ## Where the invocations of an execution come from -/

/-- The run from `s₀` is after `m` steps in state `u`, at the start of the invocation at statement
`i`, and its arguments are `vals` there. -/
def Annot.Arrives (A : Annot) (mem : Memory) (enabled : Bool) (base : Nat) (s₀ : Registers)
    (i m : Nat) (u : Registers) (vals : List Value) : Prop :=
  RunS mem (A.Live mem enabled base s₀.fp) m s₀ u ∧ i < A.n ∧ u.pc = base + A.pcOf i ∧
    ∃ E sem args brs ins, A.env i = some E ∧ A.stmt i = some (.invoke sem args brs) ∧
      E.get args = some ins ∧ evalRefs mem u ins = some vals

/-- The run from `s₀` arrives at statement `i` with `vals`, and later (after `k` more steps, in
state `w`) at the target of branch `b`, where the outputs of the branch are `outs`. -/
def Annot.Visit (A : Annot) (mem : Memory) (enabled : Bool) (base : Nat) (s₀ : Registers)
    (i b : Nat) (vals outs : List Value) : Prop :=
  ∃ m u k w c br sem args brs t xs, A.Arrives mem enabled base s₀ i m u vals ∧
    RunS mem (A.Live mem enabled base s₀.fp) (m + k) s₀ w ∧ A.comp i = some c ∧
    c.branches[b]? = some br ∧ A.stmt i = some (.invoke sem args brs) ∧ brs[b]? = some (t, xs) ∧
    w.pc = base + A.pcOf t ∧ evalRefs mem w br.outs = some outs

/-- A relation that also says where the run performs the invocation. Inputs the run does not
bring count as well-typed, so an ill-typed invocation is one the run arrives at. -/
def seenSem (arrives : List Value → Prop) (visit : Nat → List Value → List Value → Prop)
    (sem : ExecSem) : ExecSem := fun ctx =>
  { sem ctx with
    pre := fun vals => (sem ctx).pre vals ∨ ¬arrives vals
    rel := fun b vals outs => (sem ctx).rel b vals outs ∧ visit b vals outs }

/-- A statement that also says where the run performs it. -/
def PStmt.seen (arrives : List Value → Prop) (visit : Nat → List Value → List Value → Prop) : PStmt → PStmt
  | .invoke sem args brs => .invoke (seenSem arrives visit sem) args brs
  | st => st

/-- The program of an annotation, in which every invocation says where the run from `s₀` performs it. -/
def Annot.seen (A : Annot) (mem : Memory) (enabled : Bool) (base : Nat) (s₀ : Registers) (i : Nat) :
    Option PStmt :=
  (A.stmt i).map (PStmt.seen (fun vals => ∃ m u, A.Arrives mem enabled base s₀ i m u vals)
    (A.Visit mem enabled base s₀ i))

section Seen

variable {A : Annot} {mem : Memory} {enabled : Bool} {base : Nat} {s₀ : Registers} {i : Nat}

theorem Annot.seen_invoke {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (h : A.seen mem enabled base s₀ i = some (.invoke sem args brs)) :
    ∃ sem', A.stmt i = some (.invoke sem' args brs) ∧
      sem = seenSem (fun vals => ∃ m u, A.Arrives mem enabled base s₀ i m u vals)
        (A.Visit mem enabled base s₀ i) sem' := by
  obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp h
  cases st <;> cases eq
  exact ⟨_, hs, rfl⟩

theorem Annot.seen_ret {args : List Nat} (h : A.seen mem enabled base s₀ i = some (.ret args)) :
    A.stmt i = some (.ret args) := by
  obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp h
  cases st <;> cases eq
  exact hs

theorem Annot.seen_call {entry : Nat} {ps args xs : List Nat}
    (h : A.seen mem enabled base s₀ i = some (.call entry ps args xs)) :
    A.stmt i = some (.call entry ps args xs) := by
  obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp h
  cases st <;> cases eq
  exact hs

private theorem seen_pre {sem : ExecSem} {H : RunContext} {b : Nat} {vals outs : List Value}
    (pre : (seenSem (fun vals => ∃ m u, A.Arrives mem enabled base s₀ i m u vals)
      (A.Visit mem enabled base s₀ i) sem H).pre vals)
    (visit : A.Visit mem enabled base s₀ i b vals outs) : (sem H).pre vals := by
  obtain ⟨m, u, _, _, _, _, _, _, _, _, _, arrives, -⟩ := visit
  exact pre.resolve_right fun no => no ⟨m, u, arrives⟩

/-- An execution that says where its invocations come from is an execution of the program. -/
theorem Returns.unseen {H : RunContext} {V : Env Value} {vs : List Value}
    (h : Returns (A.seen mem enabled base s₀) H i V vs) : Returns A.stmt H i V vs := by
  induction h with
  | ret hp hv => exact .ret (Annot.seen_ret hp) hv
  | invoke hp hv pre rel hb len _ ih =>
    obtain ⟨_, hs, rfl⟩ := Annot.seen_invoke hp
    exact .invoke hs hv (seen_pre pre rel.2) rel.1 hb len ih
  | call hp hv _ len _ l r => exact .call (Annot.seen_call hp) hv l len r

/-- The same for an ill-typed execution. -/
theorem IllTyped.unseen {H : RunContext} {V : Env Value}
    (h : IllTyped (A.seen mem enabled base s₀) H i V) : IllTyped A.stmt H i V := by
  induction h with
  | here hp hv pre =>
    obtain ⟨_, hs, rfl⟩ := Annot.seen_invoke hp
    exact .here hs hv fun ok => pre (.inl ok)
  | invoke hp hv pre rel hb len _ ih =>
    obtain ⟨_, hs, rfl⟩ := Annot.seen_invoke hp
    exact .invoke hs hv (seen_pre pre rel.2) rel.1 hb len ih
  | callIn hp hv _ ih => exact .callIn (Annot.seen_call hp) hv ih
  | callRet hp hv ret len _ ih => exact .callRet (Annot.seen_call hp) hv ret.unseen len ih

/-- **Where an ill-typed execution breaks.** The run arrives at an invocation whose arguments
violate its typing precondition. -/
theorem IllTyped.arrives {H : RunContext} {V : Env Value} (h : IllTyped (A.seen mem enabled base s₀) H i V) :
    ∃ j m u vals sem args brs, A.Arrives mem enabled base s₀ j m u vals ∧
      A.stmt j = some (.invoke sem args brs) ∧ ¬(sem H).pre vals := by
  induction h with
  | here hp hv pre =>
    obtain ⟨_, hs, rfl⟩ := Annot.seen_invoke hp
    have := not_or.mp pre
    obtain ⟨m, u, arrives⟩ := Classical.not_not.mp this.2
    exact ⟨_, m, u, _, _, _, _, arrives, hs, this.1⟩
  | invoke _ _ _ _ _ _ _ ih => exact ih
  | callIn _ _ _ ih => exact ih
  | callRet _ _ _ _ _ ih => exact ih

end Seen

/-! ## The simulation -/

section Sim

variable (A : Annot) (mem : Memory) (enabled : Bool) (base : Nat) (s₀ : Registers)

/-- The run is at the start of statement `i`, in frame `F`, in environment `V`, with frame facts
`f`. -/
structure Annot.AtC (i : Nat) (u : Registers) (V : Env Value) (F : Nat) (f : Frm) : Prop where
  /-- A statement. -/
  lt : i < A.n
  /-- At its first word. -/
  pc : u.pc = base + A.pcOf i
  /-- In frame `F`. -/
  fp : u.fp = F
  /-- `ap` is at or above the frame. -/
  apLe : F ≤ u.ap
  /-- The references agree with the Sierra values. -/
  agree : ∃ E, A.env i = some E ∧ Agree mem u E V
  /-- The frame facts. -/
  frm : A.frm i = some f
  /-- A known offset is the real one. -/
  off : ∀ a, f.apOff = some a → u.ap = F + a
  /-- On the run from the top entry. -/
  reached : ∃ m, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u

/-- What the theorem concludes for a run in frame `F` from statement `i` in environment `V`. The
execution says where the run from `s₀` performs each of its invocations. -/
def Annot.ConclC (t : Registers) (F : Nat) (R : List Nat) (D : Option Nat) (i : Nat) (V : Env Value) : Prop :=
  (∃ vs, Returns (A.seen mem enabled base s₀) ⟨mem, base + A.words.length⟩ i V vs ∧ vs.map List.length = R ∧
    (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = F ∧ F ≤ t.ap ∧
    ∀ d, D = some d → t.ap = F + d) ∨ IllTyped (A.seen mem enabled base s₀) ⟨mem, base + A.words.length⟩ i V

theorem Annot.simC {A : Annot} (hv : A.ValidC) {mem : Memory} {enabled : Bool} {base : Nat} {s₀ : Registers}
    (hbase : base + A.words.length < 2 ^ 64) (hload : Loaded mem base A.words)
    (htotal : ∀ a, (mem a).isSome)
    (hap : ∀ m u, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64)
    (hrc : ∀ m u i c, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.pc = base + A.pcOf i → i < A.n →
      A.comp i = some c → RcHyp mem u c) :
    ∀ (N k i : Nat) (u : Registers) (V : Env Value) (F : Nat) (f : Frm) (t : Registers),
      A.n - i = k →
      A.AtC mem enabled base s₀ i u V F f →
      RunS mem (fun x => A.Live mem enabled base s₀.fp x ∧ A.Live mem enabled base F x) N u t →
      A.RetPc base t.pc → t.fp ≤ F → A.ConclC mem enabled base s₀ t F f.ret f.apRet i V := by
  have codeBound : base + A.pcOf A.n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hv.inWords _) hbase
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro i u V F f t hk hat hrun hfinal htfp
  obtain ⟨hi, hpc, hfp, hapLe, ⟨E, hE, hag⟩, hfrm, hoff, ⟨m₀, hreach⟩⟩ := hat
  have hok := hv.stmts i hi
  unfold Annot.StmtOkC at hok
  split at hok
  · exact hok.elim
  · -- A return: the run is in its own frame at a `return`, so it has stopped.
    rename_i args hst
    obtain ⟨E', rs, f', hE', hrs, hstack, -, hf', hsz, hapr⟩ := hok
    rw [hE] at hE'; cases hE'
    rw [hfrm] at hf'; cases hf'
    cases hrun with
    | done =>
      obtain ⟨vs, hvs, hev⟩ := hag.get hrs
      refine Or.inl ⟨vs, .ret (by rw [Annot.seen, hst]; rfl) hvs, by rw [evalRefs_shape hev, hsz],
        stackRef_flatten_eval hstack hev, hfp, hapLe, fun d hd => hoff d (hapr d hd)⟩
    | step hin _ _ =>
      exact absurd ⟨⟨i, hi, ⟨args, hst⟩, hpc⟩, hfp⟩ hin.2.2
  · -- An invocation.
    rename_i sem args brs hst
    obtain ⟨E', c, ins, account, hE', hc, hins, ⟨helper, place, himpl⟩, hslice, hlen, hbr⟩ := hok
    rw [hE] at hE'; cases hE'
    have hsize : A.size i = c.size := by simp [Annot.size, hst, hc]
    obtain ⟨vals, hvals, hevals⟩ := hag.get hins
    have arrives : A.Arrives mem enabled base s₀ i m₀ u vals :=
      ⟨hreach, hi, hpc, E, sem, args, brs, ins, hE, hst, hins, hevals⟩
    have hseen : A.seen mem enabled base s₀ i = some (.invoke (seenSem
        (fun vals => ∃ m u, A.Arrives mem enabled base s₀ i m u vals) (A.Visit mem enabled base s₀ i) sem)
        args brs) := by rw [Annot.seen, hst]; rfl
    by_cases hpre : (sem ⟨mem, base + A.words.length⟩).pre vals
    case neg => exact Or.inr (.here hseen hvals fun h => h.elim hpre fun no => no ⟨m₀, u, arrives⟩)
    have hend := hv.end_le hi
    rw [hsize] at hend
    obtain ⟨hexit, outside⟩ := Annot.Contiguous.exits hv.layout hi codeBound hpc hsize hlen
      (fun b br t xs hb ht => by
        obtain ⟨lt, exit, _⟩ := (hbr b br t xs hb ht).1
        exact ⟨lt, exit⟩)
    obtain ⟨m, w, hmN, hp, hrest, hwout⟩ := hrun.split (fun x => fragmentPc helper u.pc c.size x.pc)
    have hwout' : ¬ fragmentPc helper u.pc c.size w.pc := by
      rcases hwout with h | ⟨rfl, rfl⟩
      · exact h
      · intro hin
        obtain ⟨r, hr, hret, htr⟩ := hfinal
        have hne : r ≠ i := by
          rintro rfl; obtain ⟨_, h⟩ := hret; rw [hst] at h; cases h
        have := hv.ret_outside hi hr hret hne
        rw [hsize] at this
        rcases hin with inside | ⟨k, eq, outside⟩
        · simp only [InRange, hpc, htr] at inside
          omega
        · have last := hv.end_le hr
          rw [Annot.size_ret hret] at last
          rw [eq] at place
          have atEnd := RetSite.bounds (r := k) (size := A.pcOf A.n)
            (offset := A.pcOf i) (ws := A.words) place
          have := hv.inWords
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
    have hafter : 0 < c.size → ∀ v, Step mem u v → v.ap < 2 ^ 64 := by
      intro nonempty v step
      have live : A.Live mem enabled base s₀.fp u := by
        cases hp with
        | done => exact absurd (Or.inl (show InRange u.pc c.size u.pc from
            ⟨Nat.le_refl _, by omega⟩)) hwout'
        | step h _ _ => exact h.2.1
      exact hap (m₀+1) v (hreach.append (.step live step (.done v)))
    have path := hp.bounded (live := A.Live mem enabled base s₀.fp) (fun _ h => h.2.1)
      (fun k v trail => hap (m₀+k) v (hreach.append trail))
    obtain ⟨b, outs, br, hb, hwpc, advance, hwap, hwfp, houts, hrel⟩ :=
      himpl.transfer (enabled := enabled) place hpc hload hbase (by omega) hsetting
        (by have := hsetting.apBound; omega) hafter
        (path.mono fun _ h => ⟨⟨h.1.1, h.1.2.1.1⟩, h.2⟩) hwout'
    obtain ⟨t', xs, hbrs, hpc'⟩ := hexit b br hb
    obtain ⟨⟨ht', hex, hxs, E', hE', hsub⟩, hfs⟩ := hbr b br t' xs hb hbrs
    obtain ⟨f₁, f', hf₁, hf', hret', hapr', hoffs⟩ := hfs
    rw [hfrm] at hf₁; cases hf₁
    have hwpc' : w.pc = base + A.pcOf t' := hwpc.trans hpc'
    have hag' : Agree mem w E' ((V.drop args).setAll xs outs) :=
      (((hag.drop args).afterInvoke hwfp hwap).setAll houts).sub hsub
    have hlen' : outs.length = xs.length := by rw [evalRefs_length houts, hxs]
    have hat' : A.AtC mem enabled base s₀ t' w ((V.drop args).setAll xs outs) F f' := {
      lt := ht'
      pc := hwpc'
      fp := by rw [hwfp, hfp]
      apLe := by omega
      agree := ⟨E', hE', hag'⟩
      frm := hf'
      off := by
        intro a ha
        rcases hoffs with h | ⟨a₀, e, ha₀, he, h⟩
        · rw [h] at ha; cases ha
        · rw [h] at ha; cases ha
          rw [hwap e he, hoff a₀ ha₀]; omega
      reached := ⟨m₀ + m, hreach.append (hp.mono fun _ h => h.2.1)⟩ }
    have hconcl : A.ConclC mem enabled base s₀ t F f'.ret f'.apRet t' ((V.drop args).setAll xs outs) := by
      by_cases hm : m = 0
      · subst hm
        have hwu : w = u := by cases hp; rfl
        subst hwu
        have ht'i := hex.fallthrough (by omega)
        exact ihk (A.n - t') (by omega) t' w _ F f' t rfl hat' (by simpa using hrest) hfinal htfp
      · exact ihN (N - m) (by omega) _ t' w _ F f' t rfl hat' hrest hfinal htfp
    rw [hret', hapr'] at hconcl
    have visit : A.Visit mem enabled base s₀ i b vals outs :=
      ⟨m₀, u, m, w, c, br, sem, args, brs, t', xs, arrives, hreach.append (hp.mono fun _ h => h.2.1), hc, hb,
        hst, hbrs, hwpc', houts⟩
    rcases hconcl with ⟨vs, hret, hrest'⟩ | hill
    · exact Or.inl ⟨vs, .invoke hseen hvals (.inl hpre) ⟨hrel, visit⟩ hbrs hlen' hret, hrest'⟩
    · exact Or.inr (.invoke hseen hvals (.inl hpre) ⟨hrel, visit⟩ hbrs hlen' hill)
  · -- A call.
    rename_i entry ps args xs hst
    obtain ⟨E', rs, kk, ps', fe, outs, E₁, hE', hrs, hstk, hcv, hslice, hk, hentry, hi1, hps',
      hpsl, ⟨Ee, hEe, hEsub⟩, hfe, hfe0, hfs, hostk, hosz, holen, hE₁, hsub⟩ := hok
    rw [hE] at hE'; cases hE'
    have hsize : A.size i = 2 := by simp [Annot.size, hst]
    have hend := hv.end_le hi
    rw [hsize] at hend
    have hap₀ := hap m₀ u hreach
    obtain ⟨vals, hvals, hevals⟩ := hag.get hrs
    have hseen : A.seen mem enabled base s₀ i = some (.call entry ps args xs) := by rw [Annot.seen, hst]; rfl
    -- The run takes the `call` step.
    cases hrun with
    | done =>
      exfalso
      obtain ⟨r, hr, hret, htr⟩ := hfinal
      have hne : r ≠ i := by
        rintro rfl; obtain ⟨_, h⟩ := hret; rw [hst] at h; cases h
      have := hv.ret_outside hi hr hret hne
      rw [hsize] at this
      omega
    | step hin hstep hrest =>
      rename_i n w₀
      have hl : Loaded mem u.pc (callInstr kk).words := by rw [hpc]; exact Loaded.slice hload hslice
      obtain ⟨hm0, hm1, hw₀pc, hw₀ap, hw₀fp⟩ := call_step hcv hl hstep
      have hmono := hv.mono (i := entry) (j := A.n) (by omega) (Nat.le_refl _)
      have hw₀pc' : w₀.pc = base + A.pcOf entry := by
        rw [hw₀pc, hpc]
        apply exit_jump_pc (by omega) (by omega)
        push_cast; omega
      -- The callee's entry state.
      have hagE : Agree mem w₀ Ee (Env.ofList ps vals) := by
        have hl' : ps'.flatten.length = rs.flatten.length := flatten_length_of_shape hpsl
        have hrl : rs.flatten.length = vals.flatten.length :=
          (flatten_length_of_shape (evalRefs_shape hevals)).symm
        have hev : evalRefs mem w₀ ps' = some vals := by
          apply evalRefs_of_flatten (by rw [hpsl, evalRefs_shape hevals])
          rw [hps', paramCells_eval hw₀fp, hl', ← hstk]
          exact eval_flatten hevals
        exact (Agree.setAll (E := []) (V := []) (fun _ _ h => by cases h) hev).sub hEsub
      have hatE : A.AtC mem enabled base s₀ entry w₀ (Env.ofList ps vals) (u.ap + 2) fe := {
        lt := hentry
        pc := hw₀pc'
        fp := hw₀fp
        apLe := by omega
        agree := ⟨Ee, hEe, hagE⟩
        frm := hfe
        off := by
          intro a ha
          rcases hfe0 with h | h <;> rw [h] at ha <;> cases ha
          omega
        reached := ⟨m₀ + 1, hreach.append (.step hin.1 hstep (.done _))⟩ }
      -- Split the callee's run at its own return.
      obtain ⟨m, w, hmn, hpre, hrest', hw⟩ :=
        hrest.split (fun x => ¬ (A.RetPc base x.pc ∧ x.fp = u.ap + 2))
      have hcallee := ihN m (by omega) (A.n - entry) entry w₀ _ (u.ap + 2) fe w rfl hatE
        (hpre.mono fun x h => ⟨h.2.1, h.2.1.1, h.1⟩)
        (by rcases hw with h | ⟨rfl, -⟩
            · exact (Classical.not_not.mp h).1
            · exact hfinal)
        (by rcases hw with h | ⟨rfl, -⟩
            · exact Nat.le_of_eq (Classical.not_not.mp h).2
            · omega)
      rcases hcallee with ⟨rets, hretsC, hrsz, hrstk, hwfp, hwapLe, hwapD⟩ | hill
      case inr => exact Or.inr (.callIn hseen hvals hill)
      -- The callee returned in its own frame: the next step is its `ret`.
      have hwt : ¬ (w = t) := by
        rintro rfl; omega
      have hwret : A.RetPc base w.pc ∧ w.fp = u.ap + 2 := by
        rcases hw with h | ⟨h, -⟩
        · exact Classical.not_not.mp h
        · exact absurd h hwt
      generalize hq : n - m = q at hrest'
      cases hrest' with
      | done => exact absurd rfl hwt
      | step hin' hstep' hrest'' =>
        rename_i n' v
        obtain ⟨r, hr, ⟨rargs, hrst⟩, hrpc⟩ := hwret.1
        have hrok := hv.stmts r hr
        unfold Annot.StmtOkC at hrok
        rw [hrst] at hrok
        obtain ⟨-, -, -, -, -, -, hrslice, -⟩ := hrok
        have hlr : Loaded mem w.pc retInstr.words := by rw [hrpc]; exact Loaded.slice hload hrslice
        have hlt : ∀ x, x < 2 ^ 64 + 2 → x < PRIME := by intro x hx; rw [PRIME_eq]; omega
        obtain ⟨hvpc, hvfp, hvap⟩ := ret_step hlr hstep' (by omega)
          (by rw [hwret.2]; simpa using hm0) (by rw [hwret.2]; simpa using hm1)
          (hlt _ (by omega)) (hlt (u.pc + 2) (by omega))
        -- Back in the caller, at statement `i + 1`.
        obtain ⟨f₁, f', hf₁, hf', hret', hapr', hoffs⟩ := hfs
        rw [hfrm] at hf₁; cases hf₁
        have hlenR : rets.length = xs.length := by
          have h1 := congrArg List.length hosz
          have h2 := congrArg List.length hrsz
          simp only [List.length_map] at h1 h2
          omega
        have hevo : evalRefs mem v outs = some rets := by
          apply evalRefs_of_flatten (by rw [hosz, hrsz])
          have hol : outs.flatten.length = rets.flatten.length := by
            apply flatten_length_of_shape; rw [hosz, hrsz]
          rw [hostk, hol, stackRef_eval_ap (s := w) (t := v) hvap]
          exact hrstk
        have hvap' : ∀ e, fe.apRet = some e → v.ap = u.ap + (e + 2) := by
          intro e he; rw [hvap, hwapD e he]; omega
        have hag₁ : Agree mem v E₁ ((V.drop args).setAll xs rets) :=
          (((hag.drop args).keepAcross (by rw [hvfp, hfp]) fe.apRet hvap').setAll hevo).sub hsub
        have hat₁ : A.AtC mem enabled base s₀ (i + 1) v ((V.drop args).setAll xs rets) F f' := {
          lt := hi1
          pc := by rw [hvpc, hpc, hv.layout i hi, hsize]; omega
          fp := by rw [hvfp, hfp]
          apLe := by rw [hvap]; omega
          agree := ⟨E₁, hE₁, hag₁⟩
          frm := hf'
          off := by
            intro a ha
            rcases hoffs with h | ⟨a₀, e, ha₀, he, h⟩
            · rw [h] at ha; cases ha
            · rw [h] at ha; cases ha
              obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp he
              rw [hvap, hwapD d hd, hoff a₀ ha₀]; omega
          reached := ⟨m₀ + 1 + m + 1, ((hreach.append (.step hin.1 hstep (.done _))).append
            (hpre.mono fun _ h => h.2.1)).append (.step hin'.1 hstep' (.done _))⟩ }
        have hconcl := ihN n' (by omega) (A.n - (i + 1)) (i + 1) v _ F f' t rfl hat₁ hrest''
          hfinal htfp
        rw [hret', hapr'] at hconcl
        rcases hconcl with ⟨vs, hret, hrest⟩ | hill
        · exact Or.inl ⟨vs, .call hseen hvals hretsC hlenR hret, hrest⟩
        · exact Or.inr (.callRet hseen hvals hretsC hlenR hill)

end Sim

/-- **Soundness of an annotated program with calls, with the origin of each invocation.** The
statement of `Annot.soundC`, for an execution in which each invocation says at which two states of
the run its arguments and its results are read. -/
theorem Annot.soundSeen {A : Annot} (hv : A.ValidC) {mem : Memory} {enabled : Bool} {base : Nat} {s₀ t : Registers}
    {N entry : Nat} {V₀ : Env Value} {f : Frm}
    (hload : Loaded mem base A.words) (hbase : base + A.words.length < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome)
    (hentry : entry < A.n) (hpc₀ : s₀.pc = base + A.pcOf entry) (hap₀ : s₀.ap = s₀.fp)
    (hagree : ∃ E, A.env entry = some E ∧ Agree mem s₀ E V₀)
    (hfrm : A.frm entry = some f) (hoff : f.apOff = none ∨ f.apOff = some 0)
    (hrun : RunS mem (A.Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : A.RetPc base t.pc) (htfp : t.fp = s₀.fp)
    (hap : ∀ m u, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64)
    (hrc : ∀ m u i c, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.pc = base + A.pcOf i → i < A.n →
      A.comp i = some c → RcHyp mem u c) :
    (∃ vs, Returns (A.seen mem enabled base s₀) ⟨mem, base + A.words.length⟩ entry V₀ vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    IllTyped (A.seen mem enabled base s₀) ⟨mem, base + A.words.length⟩ entry V₀ := by
  have h := Annot.simC hv hbase hload htotal hap hrc N _ entry s₀ V₀ s₀.fp f t rfl
    { lt := hentry, pc := hpc₀, fp := rfl, apLe := by omega, agree := hagree, frm := hfrm
      off := by intro a ha; rcases hoff with h | h <;> rw [h] at ha <;> cases ha; omega
      reached := ⟨0, .done s₀⟩ }
    (hrun.mono fun x h => ⟨h, h⟩) hfinal (Nat.le_of_eq htfp)
  rcases h with ⟨vs, hret, -, hstk, hfp, -⟩ | hill
  · exact Or.inl ⟨vs, hret, hstk, hfp⟩
  · exact Or.inr hill

/-- **Soundness of an annotated program with calls.** Every run of the code from a function's
entry statement (with `ap = fp`, as a `call` leaves it), with the entry's references agreeing
with the Sierra arguments, that stays in the code and ends when a `return` executes in the
entry's own frame, is matched by a Sierra execution of the function (callees included) that
returns exactly the values the run leaves at `[ap - n] .. [ap - 1]`; or by a Sierra execution
that reaches an ill-typed invocation. -/
theorem Annot.soundC {A : Annot} (hv : A.ValidC) {mem : Memory} {enabled : Bool} {base : Nat} {s₀ t : Registers}
    {N entry : Nat} {V₀ : Env Value} {f : Frm}
    (hload : Loaded mem base A.words) (hbase : base + A.words.length < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome)
    (hentry : entry < A.n) (hpc₀ : s₀.pc = base + A.pcOf entry) (hap₀ : s₀.ap = s₀.fp)
    (hagree : ∃ E, A.env entry = some E ∧ Agree mem s₀ E V₀)
    (hfrm : A.frm entry = some f) (hoff : f.apOff = none ∨ f.apOff = some 0)
    (hrun : RunS mem (A.Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : A.RetPc base t.pc) (htfp : t.fp = s₀.fp)
    (hap : ∀ m u, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64)
    (hrc : ∀ m u i c, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.pc = base + A.pcOf i → i < A.n →
      A.comp i = some c → RcHyp mem u c) :
    (∃ vs, Returns A.stmt ⟨mem, base + A.words.length⟩ entry V₀ vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    IllTyped A.stmt ⟨mem, base + A.words.length⟩ entry V₀ := by
  rcases Annot.soundSeen hv hload hbase htotal hentry hpc₀ hap₀ hagree hfrm hoff hrun hfinal htfp hap hrc with
    ⟨vs, ret, rest⟩ | bad
  · exact .inl ⟨vs, ret.unseen, rest⟩
  · exact .inr bad.unseen

end HairyCairoSpec.Refine
