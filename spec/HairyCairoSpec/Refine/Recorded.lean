import HairyCairoSpec.Refine.WriteOnce
import HairyCairoSpec.Refine.Deferred
import HairyCairoSpec.Refine.Sized

/-! # Executions that record what `array_append` stored

The relation of `array_append` (`Sierra.arrayAppend`) relates pointers. It does
not say that the element is now at the old end of the array, although the code
asserts it. `recordSem` adds that fact, and `recordedProgram` adds it to every
append of a program. Nothing else changes, and the original relation stays as
it is:

* `append_recorded`: the code of `array_append` implements the stronger
  relation, in every memory, and `Annot.ValidC.recorded` lifts that to an
  annotated program. No memory contract and no bound on the pointer is
  a premise.
* `Returns.unrecorded`, `IllTyped.unrecorded`: an execution of the recorded
  program is one of the original program. This is the link between the two.
* `Strengthens.recorded`: any strengthening of the original program carries
  over, so the recorded program can stand on the strict meaning too.

`Stored` speaks of machine addresses, which are natural numbers. `Stored.read`
turns it into `Heap.read` at the pointer, given that memory is indexed by field
elements (`FieldMemory`). That holds of the memory of every Cairo execution:
its addresses are field elements.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Refine.WriteOnce

/-- The cells `v` are at an address of the pointer `b`. -/
def Stored (H : Heap) (b : Felt) (v : Value) : Prop :=
  ∃ a, Dictionary.Address b a ∧ H.Cells a v

/-- Addresses are field elements: two naturals that agree in the field name one cell. -/
def FieldMemory (H : Heap) : Prop := ∀ a, H a = H (a % PRIME)

/-- In a memory of field addresses the pointer reads back what was stored. -/
theorem Stored.read {H : Heap} {b : Felt} {v : Value} (h : Stored H b v) (field : FieldMemory H) :
    H.read b v.length = some v := by
  obtain ⟨a, addr, cells⟩ := h
  rw [← cells.readFrom]
  unfold Heap.read
  congr 1
  funext i
  rw [field (b.val + i), field (a + i), addr.1, Nat.mod_add_mod]

/-- The element of an append is stored at the end of its array. -/
def AppendStored (H : Heap) (vals : List Value) : Prop :=
  ∀ a b v, vals = [[a, b], v] → Stored H b v

/-- The same relation, with the stored element. -/
def recordSem (sem : ExecSem) : ExecSem := fun ctx =>
  { sem ctx with rel := fun b vals outs => (sem ctx).rel b vals outs ∧ AppendStored ctx.heap vals }

/-- The same statement, recorded if `append` is set. -/
def PStmt.recorded (append : Bool) : PStmt → PStmt
  | .invoke sem args brs => .invoke (if append then recordSem sem else sem) args brs
  | st => st

/-- The program whose statements in `append` record what they stored. -/
def recordedProgram (append : Nat → Bool) (P : Nat → Option PStmt) (i : Nat) : Option PStmt :=
  (P i).map (PStmt.recorded (append i))

/-- A run through the code of `array_append` stores the element. The run may
start in a larger region, as long as it leaves the code. -/
theorem append_stored {ins : List RefExpr} {c : Compiled} {mem : Memory} {s t : Registers} {n : Nat}
    {vals : List Value} {inside : Nat → Prop} (built : arrayAppendImpl ins = some c)
    (set : c.Setting arrayAppend ins mem s vals) (run : RunIn mem inside n s t) (out : ¬InRange s.pc c.size t.pc) :
    AppendStored mem vals := by
  rintro a e v rfl
  obtain ⟨m, w, -, run, -, stop⟩ := run.split (InRange s.pc c.size)
  have out : ¬InRange s.pc c.size w.pc := by
    rcases stop with h | ⟨rfl, -⟩
    · exact h
    · exact out
  obtain ⟨-, -, -, -, k, p, -, -, -, value, cells, small⟩ := append_found built set (run.mono fun _ h => h.1) out
  rcases small with rfl | small
  · exact ⟨e.val, ⟨(Nat.mod_eq_of_lt e.isLt).symm, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right ..)⟩, trivial⟩
  · exact ⟨p.val + k, ⟨value, Nat.add_lt_add p.isLt small⟩, cells⟩

private theorem Compiled.Setting.unrecorded {c : Compiled} {ctx : RunContext} {ins : List RefExpr}
    {mem : Memory} {s : Registers} {vals : List Value}
    (h : c.Setting (recordSem (fun _ => arrayAppend) ctx) ins mem s vals) : c.Setting arrayAppend ins mem s vals :=
  ⟨h.loaded, h.pcBound, h.apBound, h.exitsOutside, h.inputs, h.typed, h.rc, h.total⟩

/-- **The code of `array_append` stores its element**, in every memory. The
stronger relation is certified in whatever way the original one is. -/
theorem append_recorded {c : Compiled} {account : Option Accounting} {helper : Option RetSite}
    {ins : List RefExpr} (built : arrayAppendImpl ins = some c)
    (h : c.Certified account helper (fun _ => arrayAppend) ins) :
    c.Certified account helper (recordSem fun _ => arrayAppend) ins := by
  cases account with
  | none =>
    match helper with
    | none =>
      intro limit mem s t n vals set run out
      obtain ⟨b, outs, br, hb, pc, ap, fp, steps, output, rel⟩ := h limit mem s t n vals set.unrecorded run out
      exact ⟨b, outs, br, hb, pc, ap, fp, steps, output, rel, append_stored built set.unrecorded run out⟩
    | some ⟨k, .runtime⟩ =>
      intro mem s t n vals set cells pc fp ap run out
      obtain ⟨b, outs, br, hb, pc, ap, fp, steps, output, rel⟩ := h mem s t n vals set.unrecorded cells pc fp ap run out
      exact ⟨b, outs, br, hb, pc, ap, fp, steps, output, rel,
        append_stored built set.unrecorded run fun x => out (.inl x)⟩
    | some ⟨k, .constant skip words⟩ =>
      intro limit mem s t n vals set cells pc fp ap run out
      have set := Compiled.Setting.unrecorded (ctx := ⟨mem, limit⟩) set
      obtain ⟨b, outs, br, hb, pc, ap, fp, steps, output, rel⟩ := h limit mem s t n vals set cells pc fp ap run out
      exact ⟨b, outs, br, hb, pc, ap, fp, steps, output, rel, append_stored built set run fun x => out (.inl x)⟩
  | some cost =>
    refine ⟨h.1, fun limit mem s t n vals set pc fp run out => ?_⟩
    obtain ⟨b, outs, br, d, hb, pc, ap, fp, output, rel, cost⟩ := h.2 limit mem s t n vals set.unrecorded pc fp run out
    exact ⟨b, outs, br, d, hb, pc, ap, fp, output,
      ⟨rel, append_stored built set.unrecorded (run.toRunIn (P := fun _ => True) fun _ _ => trivial) out⟩, cost⟩

/-! ## The link to the original program -/

variable {append : Nat → Bool} {P Q : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}

theorem recorded_pre {b : Bool} {sem : ExecSem} : ((if b then recordSem sem else sem) H).pre = (sem H).pre := by
  cases b <;> rfl

theorem recorded_rel {b : Bool} {sem : ExecSem} {br : Nat} {vals outs : List Value}
    (h : ((if b then recordSem sem else sem) H).rel br vals outs) : (sem H).rel br vals outs := by
  cases b
  · exact h
  · exact h.1

/-- **A recorded execution is an execution of the original program.** -/
theorem Returns.unrecorded {vs : List Value} (h : Returns (recordedProgram append P) H i V vs) :
    Returns P H i V vs := by
  induction h with
  | ret hp hv =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .ret hs hv
  | invoke hp hv pre rel hb len _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .invoke hs hv (recorded_pre ▸ pre) (recorded_rel rel) hb len ih
  | call hp hv _ len _ l r =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .call hs hv l len r

theorem IllTyped.unrecorded (h : IllTyped (recordedProgram append P) H i V) : IllTyped P H i V := by
  induction h with
  | here hp hv pre =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .here hs hv (recorded_pre ▸ pre)
  | invoke hp hv pre rel hb len _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .invoke hs hv (recorded_pre ▸ pre) (recorded_rel rel) hb len ih
  | callIn hp hv _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .callIn hs hv ih
  | callRet hp hv ret len _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp hp
    cases st <;> cases eq
    exact .callRet hs hv ret.unrecorded len ih

/-- A strengthening of the original program is one of the recorded program. -/
theorem Strengthens.recorded (ok : Strengthens P Q) :
    Strengthens (recordedProgram append P) (recordedProgram append Q) := by
  intro i
  rcases ok i with same | ⟨weak, strong, args, brs, hw, hs, pre, proof⟩
  · exact .inl (by unfold recordedProgram; rw [same])
  · refine .inr ⟨_, _, args, brs, by unfold recordedProgram; rw [hw]; rfl, by unfold recordedProgram; rw [hs]; rfl,
      fun H => by rw [recorded_pre, recorded_pre, pre], fun H b vals outs t xs V typed rel target len tail => ?_⟩
    have tail : Continues P H t (V.setAll xs outs) :=
      tail.imp (fun ⟨vs, run⟩ => ⟨vs, run.unrecorded⟩) IllTyped.unrecorded
    have strict := proof H b vals outs t xs V (recorded_pre ▸ typed) (recorded_rel rel) target len tail
    cases h : append i <;> rw [h] at rel
    · exact strict
    · exact ⟨strict, rel.2⟩

/-! ## Annotated programs -/

/-- The annotated program with recorded appends. -/
def Annot.recorded (A : Annot) (append : Nat → Bool) : Annot := { A with stmt := recordedProgram append A.stmt }

/-- The statements in `append` are appends, with the registry's code. -/
def Annot.Appends (A : Annot) (append : Nat → Bool) : Prop :=
  ∀ i, append i = true → ∀ sem args brs, A.stmt i = some (.invoke sem args brs) →
    sem = (fun _ => arrayAppend) ∧ ∀ E c ins, A.env i = some E → A.comp i = some c → E.get args = some ins →
      arrayAppendImpl ins = some c

theorem Annot.recorded_size (A : Annot) (i : Nat) : (A.recorded append).size i = A.size i := by
  have st : (A.recorded append).stmt i = (A.stmt i).map (PStmt.recorded (append i)) := rfl
  have co : (A.recorded append).comp i = A.comp i := rfl
  unfold Annot.size
  rw [st, co]
  cases A.stmt i with
  | none => rfl
  | some st => cases st <;> rfl

theorem Annot.recorded_isRet (A : Annot) (i : Nat) : (A.recorded append).IsRet i ↔ A.IsRet i := by
  have st : (A.recorded append).stmt i = (A.stmt i).map (PStmt.recorded (append i)) := rfl
  unfold Annot.IsRet
  rw [st]
  cases A.stmt i with
  | none => rfl
  | some st => cases st <;> simp [PStmt.recorded]

/-- **A valid annotation stays valid when its appends record what they stored.** -/
theorem Annot.ValidC.recorded {A : Annot} (h : A.ValidC) (appends : A.Appends append) :
    (A.recorded append).ValidC where
  layout i hi := by rw [A.recorded_size]; exact h.layout i hi
  inWords := h.inWords
  stmts i hi := by
    have ok := h.stmts i hi
    unfold Annot.StmtOkC at ok ⊢
    have st : (A.recorded append).stmt i = (A.stmt i).map (PStmt.recorded (append i)) := rfl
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
        cases on : append i with
        | false => exact cert
        | true =>
          obtain ⟨rfl, built⟩ := appends i on sem args brs hs
          exact append_recorded (built E c ins hE hc hins) cert

/-- The recorded program runs in the same states. -/
theorem Annot.recorded_live (A : Annot) : (A.recorded append).Live = A.Live := by
  funext mem enabled base F x
  simp only [Annot.Live, Annot.RetPc, A.recorded_isRet]
  rfl

theorem Annot.recorded_retPc (A : Annot) : (A.recorded append).RetPc = A.RetPc := by
  funext base pc
  simp only [Annot.RetPc, A.recorded_isRet]
  rfl

end HairyCairoSpec.Refine
