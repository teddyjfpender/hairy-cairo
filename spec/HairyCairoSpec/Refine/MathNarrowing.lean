import HairyCairoSpec.Math.Narrowing
import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoSpec.Refine.LocalWitness
import HairyCairoSpec.Refine.Equations

/-! # A checked branch and its range-check columns

Keep the actual memory in the branch proof. The ordinary Sierra relation
fixes the result but omits the range-check values. The stronger relation
below retains both. The constructive part uses the same FP and AP offsets
and the same relative jumps as the two supported executable layouts.
-/

namespace HairyCairoSpec.Refine.MathNarrowing

open Casm Sierra MathUnsigned Math.Narrowing LocalWitness

/-- Endpoint, pointer and operand determine the entire result. -/
abbrev answer (limit uses : Nat) (p x : Felt) := fromField limit p x uses uses

theorem answer_eq (limit uses : Nat) (p x : Felt) :
    answer limit uses p x =
      ⟨branch limit x.val, if x.val < limit then [[p + Felt.ofNat' uses], [x]]
        else [[p + Felt.ofNat' uses]]⟩ := by
  have exactValue : Felt.ofNat' x.val = x := Fin.ext (read_nat x.isLt (Nat.le_refl _))
  by_cases h : x.val < limit <;> simp [answer, fromField, Math.Unsigned.narrow, branch, h, exactValue]

/-- A statement about the actual cells starting at the unadvanced pointer. -/
abbrev Columns := Memory → Felt → Felt → Prop

/-- Memory-sensitive postcondition used for the two straight-line arms. -/
def observed (sem : LibfuncSem) (limit uses : Nat) (cells : Columns) : HeapSem := fun mem =>
  { sem with
    rel := fun b xs ys => ∃ p x, xs = [[p],[x]] ∧
      answer limit uses p x = ⟨b, ys⟩ ∧ cells mem p x }

/-- Every exiting execution in an admissible memory agrees with the
mathematical answer, including control flow, registers, cost and RC cells. -/
def AllExits (c : Compiled) (rs : List RefExpr) (sem : LibfuncSem) (limit uses : Nat)
    (cells : Columns) (p x : Felt) : Prop :=
  ∀ mem s t n, c.Setting sem rs mem s [[p],[x]] →
    RunIn mem (InRange s.pc c.size) n s t → ¬ InRange s.pc c.size t.pc →
    let a := answer limit uses p x
    c.Outcome sem mem s t n [[p],[x]] a.branch a.outputs ∧ cells mem p x

variable {c : Compiled} {rs : List RefExpr} {sem : LibfuncSem} {limit uses : Nat}
    {cells : Columns} {p x : Felt}

theorem all_of_observed (exactSem : Exact sem [[p],[x]] (answer limit uses p x))
    (h : c.ImplementsH (observed sem limit uses cells) rs) :
    AllExits c rs sem limit uses cells p x := by
  intro mem s t n entry run exit
  obtain ⟨b, ys, br, hb, pc, ap, fp, steps, values, q, a, ins, eq, check⟩ :=
    h mem s t n [[p],[x]] ⟨entry.loaded, entry.pcBound, entry.apBound,
      entry.exitsOutside, entry.inputs, entry.typed, entry.rc, entry.total⟩ run exit
  simp only [List.cons.injEq, and_true] at ins
  obtain ⟨rfl, rfl⟩ := ins
  refine ⟨⟨br, ?_, pc, ap, fp, steps, ?_, exactSem.valid⟩, check⟩
  · rw [eq]; exact hb
  · rw [eq]; exact values

/-- A standalone frame. The operand is at FP−3. An entering pointer
is at FP−4, and a pointer carried across a join is at AP−3. -/
def start : Registers := ⟨0, 71, 68⟩

/-- A concrete terminating execution, with exactly the predicted result and checks. -/
def Realized (code : Compiled) (refs : List RefExpr) (meaning : LibfuncSem)
    (dst count : Nat) (checks : Columns) (v : Felt) : Prop :=
  let a := answer dst count pointer v
  ∃ mem t n, code.Setting meaning refs mem start [[pointer],[v]] ∧
    RunIn mem (InRange 0 code.size) n start t ∧ ¬ InRange 0 code.size t.pc ∧
    code.Outcome meaning mem start t n [[pointer],[v]] a.branch a.outputs ∧ checks mem pointer v

/-- Both pointer placements are initialized independently of the CASM hint.
All test and split temporaries begin at the original AP. -/
def frame (code : Compiled) (v : Felt) (temps checks : List Felt) :=
  image code.code ([v, 0, 0, pointer, 0, 0] ++ temps) checks

/-- Assemble the common standalone premises from a concrete immutable
memory, a bounded list of RC cells and a complete CPU trace. -/
theorem realize (temps checks : List Felt)
    (exactSem : Exact sem [[pointer],[x]] (answer limit uses pointer x))
    (all : AllExits c rs sem limit uses cells pointer x)
    (short : (wordsOf c.code).length ≤ 64)
    (outside : ∀ br ∈ c.branches, ¬ InRange 0 c.size (br.exit.pc 0 c.size))
    (inputs : evalRefs (frame c x temps checks) start rs = some [[pointer],[x]])
    (rc : ∃ a, c.rcBase = some (a, 0) ∧ a.read (frame c x temps checks) start = some pointer)
    (range : ∀ v ∈ checks, v.val < 2^128)
    (trace : ∃ t n, RunIn (frame c x temps checks) (InRange 0 c.size) n start t ∧
      ¬ InRange 0 c.size t.pc) : Realized c rs sem limit uses cells x := by
  obtain ⟨t, n, run, exit⟩ := trace
  have entry : c.Setting sem rs (frame c x temps checks) start [[pointer],[x]] := by
    refine ⟨?_, by decide, by decide, outside, inputs, exactSem.typed, ?_, fun _ => rfl⟩
    · intro i hi
      simp [start, frame, image, Nat.lt_of_lt_of_le hi short, List.getElem?_eq_getElem hi]
    · obtain ⟨a, ha, read⟩ := rc
      rintro cell k h q hq
      rw [ha] at h
      cases h
      rw [read] at hq
      cases hq
      intro j _ v hv
      change frame _ _ _ _ (128 + j) = some v at hv
      have hv' : checks[j]?.getD 0 = v := by
        simpa [frame, image, show ¬128 + j < 64 by omega, show ¬128 + j < 128 by omega] using hv
      rw [← hv']
      cases he : checks[j]? with
      | none => decide
      | some z => exact range z (List.mem_of_getElem? he)
  exact ⟨_, t, n, entry, run, exit, all _ _ _ _ entry run exit⟩

-- A proof-only observation. The actual code is identical. Read the
-- selector as the sole result so that Choice.sound exposes its value.
private def watching (a : Choice) : Choice :=
  {a with ok := {a.ok with outs := [[.deref a.flag]]},
          fail := {a.fail with outs := [[.deref a.flag]]}}

private def selected : LibfuncSem where
  branches := 2
  pre _ := True
  rel b _ ys := ∃ f, ys = [[f]] ∧ (f = 0 ↔ b = 1)

private theorem firstTwo {α : Type} {left right value : α} {i : Nat}
    (row : [left,right][i]? = some value) :
    (i = 0 ∧ value = left) ∨ (i = 1 ∧ value = right) := by
  match i with
  | 0 | 1 | _+2 => simp_all [eq_comm]

/-- The selector in the actual entry frame is zero exactly on failure.
The additional read in this proof changes only the output metadata.
The run, all code words and the branch costs are shared with the
original implementation. -/
theorem selector {a : Choice} {c : Compiled} {T : Int} {rc : Option (CellRef × Nat)}
    {uses : Nat} {mem : Memory} {s t : Registers} {sem : LibfuncSem} {rs : List RefExpr}
    {xs ys : List Sierra.Value} {n limit x : Nat}
    (built : a.build T rc uses = some c)
    (distinct : a.success.steps.eval mem s ≠ (a.failure T).steps.eval mem s)
    (entry : c.Setting sem rs mem s xs)
    (run : RunIn mem (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc)
    (actual : c.Outcome sem mem s t n xs (branch limit x) ys) :
    ∃ f, a.flag.read mem s = some f ∧ (f = 0 ↔ limit ≤ x) := by
  unfold Choice.build at built
  split at built
  case isFalse => contradiction
  rename_i valid
  cases built
  let q := watching a
  let watched : Compiled := ⟨q.code T, [q.success,q.failure T],0,none⟩
  have same : q.build T = some watched := by
    unfold Choice.build
    have check : ((q.code T).all Instr.valid && codeSize (q.code T) < 2^32) = true := valid
    rw [ite_eq_left check]
    rfl
  have observes : watched.Implements selected [] := by
    apply Choice.sound (sem := fun _ => selected) same
    intro m u vs _ _ f read
    change a.flag.read m u = some f at read
    constructor
    · intro nz _
      exact ⟨[[f]],by simp [q, watching, evalRefs, RefExpr.eval, CellExpr.eval, read],
        f, rfl, by simp [nz]⟩
    · intro z _
      exact ⟨[[f]],by simp [q, watching, evalRefs, RefExpr.eval, CellExpr.eval, read],
        f, rfl, by simp [z]⟩
  have another : watched.Setting selected [] mem s [] := by
    refine ⟨entry.loaded, entry.pcBound, entry.apBound, ?_, rfl, trivial,
      by simp [watched, RcHyp], entry.total⟩
    intro br member
    simp only [watched, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact entry.exitsOutside a.success (by simp)
    · exact entry.exitsOutside (a.failure T) (by simp)
  obtain ⟨b, outs, br, row, _, ap, fp, cost, values, f, rfl, truth⟩ :=
    observes mem s t n [] another run exit
  have reading : br.outs = ([[.deref a.flag]] : List RefExpr).map (RefExpr.shift br.apChange) := by
    rcases firstTwo row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  rw [reading, evalRefs_shift ap fp] at values
  refine ⟨f, ?_, truth.trans ?_⟩
  · obtain ⟨_, _, hit, _, eq⟩ := inputCell (c := a.flag) rfl values
    simp only [List.cons.injEq, and_true] at eq
    rw [eq.1]
    exact hit
  obtain ⟨out, h, _, _, _, steps, _⟩ := actual
  rcases firstTwo h with ⟨success, rfl⟩ | ⟨failure, rfl⟩ <;>
    rcases firstTwo row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · unfold branch at success
    split at success <;> omega
  · exact False.elim (distinct (steps.symm.trans cost))
  · exact False.elim (distinct (cost.symm.trans steps))
  · unfold branch at failure
    split at failure <;> omega

end HairyCairoSpec.Refine.MathNarrowing
