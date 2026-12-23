import HairyCairoSpec.Refine.Calls

/-! # The widths of the values an execution produces

A Sierra relation need not say how many cells an output has. The certified code
does: branch `b` leaves its outputs in `branches[b].outs`, and each reference
is a fixed list of cells. `Annot.sized` adds that fact to every relation of an
annotated program. `Annot.ValidC.sized` keeps the annotation valid, so the
backend theorem applies to the sized program without any new premise.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The cells of each output of each branch. -/
def Compiled.widths (c : Compiled) : List (List Nat) := c.branches.map fun br => br.outs.map List.length

/-- The same relation, with outputs of these widths. -/
def sizedSem (w : List (List Nat)) (sem : ExecSem) : ExecSem := fun ctx =>
  { sem ctx with rel := fun b vals outs => (sem ctx).rel b vals outs ∧ w[b]? = some (outs.map List.length) }

/-- The same statement, with outputs of these widths. -/
def PStmt.sized (w : List (List Nat)) : PStmt → PStmt
  | .invoke sem args brs => .invoke (sizedSem w sem) args brs
  | st => st

/-- The widths of a claimed implementation. -/
def widthsOf (c : Option Compiled) : List (List Nat) := (c.map Compiled.widths).getD []

/-- A program whose relations fix the widths of their outputs. -/
def sizedProgram (P : Nat → Option PStmt) (comp : Nat → Option Compiled) (i : Nat) : Option PStmt :=
  (P i).map (PStmt.sized (widthsOf (comp i)))

/-- The annotated program with sized relations. -/
def Annot.sized (A : Annot) : Annot := { A with stmt := sizedProgram A.stmt A.comp }

private theorem evalRefs_widths {mem : Memory} {s : Registers} {rs : List RefExpr} {vs : List Value}
    (h : evalRefs mem s rs = some vs) : vs.map List.length = rs.map List.length := evalRefs_shape h

private theorem width_at {c : Compiled} {b : Nat} {br : BranchImpl} {outs : List Value} {mem : Memory}
    {t : Registers} (hb : c.branches[b]? = some br) (out : evalRefs mem t br.outs = some outs) :
    c.widths[b]? = some (outs.map List.length) := by
  rw [evalRefs_widths out, Compiled.widths, List.getElem?_map, hb]; rfl

private theorem Compiled.Outcome.sized {c : Compiled} {sem : ExecSem} {ctx : RunContext} {mem : Memory}
    {s t : Registers} {n b : Nat} {vals outs : List Value} (h : c.Outcome (sem ctx) mem s t n vals b outs) :
    c.Outcome (sizedSem c.widths sem ctx) mem s t n vals b outs := by
  obtain ⟨br, hb, pc, ap, fp, steps, out, rel⟩ := h
  exact ⟨br, hb, pc, ap, fp, steps, out, rel, width_at hb out⟩

private theorem Compiled.Setting.unsized {c : Compiled} {w : List (List Nat)} {sem : ExecSem} {ctx : RunContext}
    {ins : List RefExpr} {mem : Memory} {s : Registers} {vals : List Value}
    (h : c.Setting (sizedSem w sem ctx) ins mem s vals) : c.Setting (sem ctx) ins mem s vals :=
  ⟨h.loaded, h.pcBound, h.apBound, h.exitsOutside, h.inputs, h.typed, h.rc, h.total⟩

/-- A certified implementation also certifies the widths of its outputs. -/
theorem Compiled.Certified.sized {c : Compiled} {account : Option Accounting} {helper : Option RetSite}
    {sem : ExecSem} {ins : List RefExpr} (h : c.Certified account helper sem ins) :
    c.Certified account helper (sizedSem c.widths sem) ins := by
  cases account with
  | none =>
    match helper with
    | none =>
      intro limit mem s t n vals set run out
      obtain ⟨b, outs, o⟩ := h limit mem s t n vals set.unsized run out
      exact ⟨b, outs, Compiled.Outcome.sized (sem := sem) o⟩
    | some ⟨k, .runtime⟩ =>
      intro mem s t n vals set cells pc fp ap run out
      obtain ⟨b, outs, o⟩ := h mem s t n vals set.unsized cells pc fp ap run out
      exact ⟨b, outs, Compiled.Outcome.sized (sem := sem) o⟩
    | some ⟨k, .constant skip words⟩ =>
      intro limit mem s t n vals set cells pc fp ap run out
      obtain ⟨b, outs, o⟩ := h limit mem s t n vals (Compiled.Setting.unsized (sem := sem) set) cells pc fp ap run out
      exact ⟨b, outs, Compiled.Outcome.sized (sem := sem) o⟩
  | some cost =>
    refine ⟨h.1, fun limit mem s t n vals set pc fp run out => ?_⟩
    obtain ⟨b, outs, br, d, hb, pc, ap, fp, output, rel, cost⟩ := h.2 limit mem s t n vals set.unsized pc fp run out
    exact ⟨b, outs, br, d, hb, pc, ap, fp, output, ⟨rel, width_at hb output⟩, cost⟩

theorem Annot.sized_size (A : Annot) (i : Nat) : A.sized.size i = A.size i := by
  have st : A.sized.stmt i = (A.stmt i).map (PStmt.sized (widthsOf (A.comp i))) := rfl
  have co : A.sized.comp i = A.comp i := rfl
  unfold Annot.size
  rw [st, co]
  cases A.stmt i with
  | none => rfl
  | some st => cases st <;> rfl

theorem Annot.sized_isRet (A : Annot) (i : Nat) : A.sized.IsRet i ↔ A.IsRet i := by
  have st : A.sized.stmt i = (A.stmt i).map (PStmt.sized (widthsOf (A.comp i))) := rfl
  unfold Annot.IsRet
  rw [st]
  cases A.stmt i with
  | none => rfl
  | some st => cases st <;> simp [PStmt.sized]

/-- A valid annotation stays valid when its relations fix the widths. -/
theorem Annot.ValidC.sized {A : Annot} (h : A.ValidC) : A.sized.ValidC where
  layout i hi := by rw [A.sized_size]; exact h.layout i hi
  inWords := h.inWords
  stmts i hi := by
    have ok := h.stmts i hi
    unfold Annot.StmtOkC at ok ⊢
    have st : A.sized.stmt i = (A.stmt i).map (PStmt.sized (widthsOf (A.comp i))) := rfl
    rw [st]
    cases hs : A.stmt i with
    | none => rw [hs] at ok; exact ok
    | some s =>
      rw [hs] at ok
      cases s with
      | ret => exact ok
      | call => exact ok
      | invoke sem args brs =>
        obtain ⟨E, c, ins, account, hE, hc, hins, ⟨helper, place, cert⟩, rest⟩ := ok
        refine ⟨E, c, ins, account, hE, hc, hins, ⟨helper, place, ?_⟩, rest⟩
        have w : widthsOf (A.comp i) = c.widths := by rw [hc]; rfl
        rw [w]; exact cert.sized

/-- The sized program runs in the same states. -/
theorem Annot.sized_live (A : Annot) : A.sized.Live = A.Live := by
  funext mem enabled base F x
  simp only [Annot.Live, Annot.RetPc, A.sized_isRet]
  rfl

theorem Annot.sized_retPc (A : Annot) : A.sized.RetPc = A.RetPc := by
  funext base pc
  simp only [Annot.RetPc, A.sized_isRet]
  rfl

/-- An ill-typed execution of the sized program is one of the program. -/
theorem Returns.unsized {P : Nat → Option PStmt} {comp : Nat → Option Compiled} {H : RunContext} {i : Nat}
    {V : Env Value} {vs : List Value} (h : Returns (sizedProgram P comp) H i V vs) : Returns P H i V vs := by
  induction h with
  | ret hp hv =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .ret hs hv
  | invoke hp hv pre rel hb len _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .invoke hs hv pre rel.1 hb len ih
  | call hp hv _ len _ l r =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .call hs hv l len r

theorem IllTyped.unsized {P : Nat → Option PStmt} {comp : Nat → Option Compiled} {H : RunContext} {i : Nat}
    {V : Env Value} (h : IllTyped (sizedProgram P comp) H i V) : IllTyped P H i V := by
  induction h with
  | here hp hv pre =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .here hs hv pre
  | invoke hp hv pre rel hb len _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .invoke hs hv pre rel.1 hb len ih
  | callIn hp hv _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .callIn hs hv ih
  | callRet hp hv ret len _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .callRet hs hv ret.unsized len ih

end HairyCairoSpec.Refine
