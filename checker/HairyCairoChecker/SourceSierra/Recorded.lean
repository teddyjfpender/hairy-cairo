import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoChecker.SierraCasm.Recorded
import HairyCairoChecker.SourceSierra.Table
import HairyCairoSpec.Refine.AllPaths

/-!
# Sierra runs whose appends are in memory

The relation of `array_append` does not say that the element is in memory. The exact words of a
panic need that. `recorded full` adds it to the accepted meaning under the proposition `full`. With
`full := False` nothing is added, and `recorded_runs` shows that every run of the accepted meaning
is a run of it. A claim with `full := True` speaks only about runs that record their appends.
Compiled code gives such a run: `placed_runs` starts from the execution that `check_sound_placed`
proves for each accepted run of the machine. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Sierra
open HairyCairoSpec.Refine (PStmt Returns)

/-- The same relation. `full` adds that the appended element is in memory. -/
def recordSem (full : Prop) (sem : ExecSem) : ExecSem := fun ctx =>
  { sem ctx with rel := fun b vals outs => (sem ctx).rel b vals outs ∧
      (full → ∀ a e v, vals = [[a, e], v] → ctx.heap.read e v.length = some v) }

/-- `recordSem` on a statement. -/
def recordStmt (full : Prop) : PStmt → PStmt
  | .invoke sem args brs => .invoke (recordSem full sem) args brs
  | s => s

/-- Is the statement an append? Read from the declaration. -/
def isAppend (p : V1.Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.arrayAppend, _, _) => true
  | _ => false

/-- **The accepted meaning with recorded appends.** -/
def recorded (full : Prop) (p : V1.Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  (strictMeaning p md i).map fun s => if isAppend p md i then recordStmt full s else s

variable {p : V1.Sierra} {md : Meta} {full : Prop} {i : Nat}

/-- Without the claim about memory it has every run of the accepted meaning. -/
theorem recorded_runs {H : RunContext} {V : Refine.Env Refine.Value} {vs : List Refine.Value}
    (h : Returns (strictMeaning p md) H i V vs) : Returns (recorded False p md) H i V vs := by
  induction h with
  | @ret i _ _ _ a b =>
    exact .ret (by unfold recorded; rw [a]; simp only [Option.map_some]; split <;> rfl) b
  | @invoke i _ sem args brs _ _ _ _ _ _ a b c d e f _ ih =>
    by_cases q : isAppend p md i = true
    · exact .invoke (sem := recordSem False sem)
        (by simp only [recorded, a, Option.map_some, q, ite_true]; rfl) b c ⟨d, nofun⟩ e f ih
    · exact .invoke (sem := sem) (by simp only [recorded, a, Option.map_some, q]; rfl) b c d e f ih
  | @call i _ _ _ _ _ _ _ _ a b _ d _ ih ih' =>
    exact .call (by unfold recorded; rw [a]; simp only [Option.map_some]; split <;> rfl) b ih d ih'

/-- **The checks on an artifact that give its appends in memory.** The end pointer of each append in the
code is a cell without an offset, and each append of the accepted meaning is declared as `array_append`,
since the CASM proof finds them by that name. -/
def appendsPlaced (p : V1.Sierra) (md : Meta) (envs : Array (Option Env)) : Bool :=
  fixedAppends p envs && (List.range p.stmts.size).all fun i => !isAppend p md i || appendsAt p i

/-- **An execution with placed appends is a run of the recorded meaning.** Nothing is assumed about the
memory: the element of each append is in the cells that its end pointer names. -/
theorem placed_runs {envs : Array (Option Env)} (ok : appendsPlaced p md envs = true) {H : RunContext}
    {V : Refine.Env Refine.Value} {vs : List Refine.Value} (h : Returns (placedStrict p md) H i V vs) :
    Returns (recorded True p md) H i V vs := by
  have named : ∀ j, isAppend p md j = true → appendsAt p j = true := by
    intro j on
    have small : j < p.stmts.size := Nat.lt_of_not_le fun out => by
      simp [isAppend, sourceAt, Array.getElem?_eq_none out] at on
    simpa [on] using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 j (List.mem_range.mpr small)
  clear ok
  induction h with
  | @ret i _ _ _ a b =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp a
    cases st <;> cases eq
    exact .ret (by unfold recorded; rw [hs]; simp only [Option.map_some]; split <;> rfl) b
  | @invoke i _ _ _ _ _ _ _ _ _ _ a b c d e f _ ih =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp a
    cases st with
    | ret => cases eq
    | call => cases eq
    | invoke sem args brs =>
      cases eq
      have pre := Refine.recorded_pre ▸ c
      by_cases q : isAppend p md i = true
      · rw [named i q] at d
        refine .invoke (sem := recordSem True sem)
          (by simp only [recorded, hs, Option.map_some, q, ite_true]; rfl) b pre
          ⟨d.1, fun _ x y v same => ?_⟩ e f ih
        exact (d.2 x y v same).readFrom
      · exact .invoke (sem := sem) (by simp only [recorded, hs, Option.map_some, q]; rfl) b pre
          (Refine.recorded_rel d) e f ih
  | @call i _ _ _ _ _ _ _ _ a b _ d _ ih ih' =>
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp a
    cases st <;> cases eq
    exact .call (by unfold recorded; rw [hs]; simp only [Option.map_some]; split <;> rfl) b ih d ih'

/-- A return statement. -/
theorem recorded_ret {xs : List Nat} (h : p.stmts[i]? = some (.ret xs)) :
    recorded full p md i = some (.ret xs) := by
  unfold recorded; rw [strictRet h]; simp only [Option.map_some]; split <;> rfl

/-- A direct call. -/
theorem recorded_call {f : SFunc} {args xs : List Nat} (src : sourceAt p md i = none)
    (call : directCallAt p md i = some (f, args, xs)) :
    recorded full p md i = some (.call f.entry (f.params.map (·.1)) args xs) := by
  unfold recorded; rw [Automatic.direct src call]; simp only [Option.map_some]; split <;> rfl

/-- A library function other than an append. -/
theorem recorded_invoke {op : Impl} {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (op, args, brs)) (hd : deferredAt p md i = none)
    (hi : op ≠ .inverse) (ha : op ≠ .arrayAppend) :
    recorded full p md i = some (.invoke op.sem args (branchTargets i brs)) := by
  have : isAppend p md i = false := by
    unfold isAppend; rw [src]; split
    · next e => cases e; exact absurd rfl ha
    · rfl
  simp only [recorded, Automatic.ordinary src hd hi, Option.map_some, this, Bool.false_eq_true,
    ite_false]

/-- A library function that returns tokens. Its relation holds the arithmetic that their verifiers
enforce. -/
theorem recorded_checked {op : Impl} {sem : LibfuncSem} {args : List Nat} {brs : List SBranch}
    (e : checkedSem op = some sem) (src : sourceAt p md i = some (op, args, brs)) :
    recorded full p md i = some (.invoke (fun _ => sem) args (branchTargets i brs)) := by
  have no : isAppend p md i = false := by
    unfold isAppend; rw [src]
    split
    · next q => cases q; cases e
    · rfl
  have code : strictMeaning p md i = some (.invoke (fun _ => sem) args (branchTargets i brs)) := by
    unfold checkedSem at e; split at e <;> cases e
    · simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, src, Refine.productDeferred]
    · simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, src, Refine.doubleDivDeferred]
    · simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, src, Refine.quadDivDeferred]
    · exact Automatic.inversion src
  simp only [recorded, code, Option.map_some, no, Bool.false_eq_true, ite_false]

/-- The accepted relation of this library function is not known: it returns tokens that no statement of the
same function verifies. -/
def unverified (p : V1.Sierra) (md : Meta) (i : Nat) (op : Impl) : Bool :=
  if (checkedSem op).isSome then !pairedAt p md i else (deferredAt p md i).isSome

/-- **The accepted relation of a library function**, with recorded appends and verified tokens. -/
def relation (full : Prop) (op : Impl) : ExecSem :=
  if op = .arrayAppend then recordSem full op.sem
  else match checkedSem op with
    | some sem => fun _ => sem
    | none => op.sem

/-- An append. -/
theorem recorded_append {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (.arrayAppend, args, brs)) (hd : deferredAt p md i = none) :
    recorded full p md i =
      some (.invoke (recordSem full Impl.arrayAppend.sem) args (branchTargets i brs)) := by
  have : isAppend p md i = true := by unfold isAppend; rw [src]
  simp only [recorded, Automatic.ordinary src hd (by decide), Option.map_some, this, ite_true,
    recordStmt]

/-- A library function whose accepted relation is known. -/
theorem recorded_relation {op : Impl} {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (op, args, brs)) (known : unverified p md i op = false) :
    recorded full p md i = some (.invoke (relation full op) args (branchTargets i brs)) := by
  have free : checkedSem op = none → op ≠ .inverse ∧ deferredAt p md i = none := fun no =>
    ⟨by rintro rfl; exact (nomatch no), by simpa [unverified, no] using known⟩
  unfold relation
  split
  · next q => subst q; exact recorded_append src (free rfl).2
  · next q =>
    split
    · next m => exact recorded_checked m src
    · next m => exact recorded_invoke src (free m).2 (free m).1 q

end HairyCairoChecker.V1.SourceSierra
