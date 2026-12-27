import HairyCairoSpec.Refine.CanRun
import HairyCairoSpec.Refine.Choice
import HairyCairoSpec.Refine.Guarded
import HairyCairoSpec.Refine.ThreeWay

/-! # Executions of fragments with branches

The duals of the soundness theorems of `Choice`, `Joined`, `Guarded` and `ThreeWay`: cells in which the
equations of one path hold give an execution of whatever the builder returns. -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

open LocalWitness

theorem Fork.canRun {a : Fork} {mem : Memory} {s : Registers} {size pc d : Nat} {rest : List Instr}
    (holds : a.Holds mem s) (join : apIncs (a.left d) = apIncs (a.right d))
    (next : CanRun mem s size (pc + codeSize (a.code d)) (a.finish d) rest) :
    CanRun mem s size pc d (a.code d ++ rest) := by
  rw [a.size d] at next
  rw [code, List.cons_append, List.append_assoc, List.cons_append]
  rcases holds with ⟨read, zero⟩ | ⟨x, read, nz, one⟩
  · refine .zero read <| .block a.z zero <| .jumpOver rfl ?_
    simp only [Nat.add_assoc, finish, start] at next ⊢
    exact next
  · rw [finish, join] at next
    rw [show a.left d ++ a.skip d :: (a.right d ++ rest) =
      (a.left d ++ [a.skip d]) ++ (a.right d ++ rest) by simp]
    have over : codeSize (a.left d ++ [a.skip d]) = codeSize (a.left d) + 2 := size_append _ _
    refine .skipOver read nz (by rw [over]; omega) <| .block a.nz one ?_
    rw [over]
    simpa only [Nat.add_assoc, start, right] using next

theorem Middle.canRun {a : Middle} {mem : Memory} {s : Registers} {size pc d : Nat}
    {rest : List Instr} (holds : a.Holds mem s) (join : a.joins d = true)
    (next : CanRun mem s size (pc + codeSize (a.code d)) (a.finish d) rest) :
    CanRun mem s size pc d (a.code d ++ rest) := by
  cases a with
  | empty => exact next
  | fork a => exact Fork.canRun holds (eq_of_beq join) next

variable {mem : Memory} {s : Registers} {size : Nat} {uses : RcUses} {rs : List RefExpr}
    {xs : List Sierra.Value}

theorem Choice.canRun {a : Choice} {T : Nat}
    (outside : (decide (size ≤ T) && decide (T < 2 ^ 32)) = true) (start : a.start.Holds mem s)
    (path : (∃ x, a.flag.read mem s = some x ∧ x ≠ 0 ∧ a.ok.checks.Holds mem s) ∨
      (a.flag.read mem s = some 0 ∧ a.fail.checks.Holds mem s)) :
    CanRun mem s size 0 0 (a.code T) := by
  have over : codeSize (a.bad ++ [a.go T]) = codeSize a.bad + 2 := size_append _ _
  refine .block a.start start ?_
  rw [show a.test :: (a.bad ++ a.go T :: a.good) = a.test :: ((a.bad ++ [a.go T]) ++ a.good) by simp,
    show 0 + apIncs (a.start.emit 0) = apIncs a.pre from Nat.zero_add _]
  rcases path with ⟨x, read, nz, ok⟩ | ⟨read, fail⟩
  · exact .skipOver read nz (by rw [over]; omega) <| .last a.ok.checks ok
  · rw [List.append_assoc]
    refine .zero read <| .block a.fail.checks fail <| .leave T ?_ outside
    simp only [j, Nat.zero_add]
    rfl

/-- A fragment that was built has valid code. -/
theorem Choice.valid_of_build {a : Choice} {T : Int} {rc : Option (CellRef × Nat)} {uses : Nat}
    {c : Compiled} (built : a.build T rc uses = some c) : c.code.all Instr.valid = true := by
  unfold build at built
  split at built
  case isFalse => cases built
  rename_i ready
  cases built
  exact (Bool.and_eq_true_iff.mp ready).1

theorem Joined.canRun {a : Joined} (join : apIncs (a.fork.left a.d) = apIncs (a.fork.right a.d))
    (pre : a.pre.Holds mem s) (fork : a.fork.Holds mem s) (post : a.post.Holds mem s) :
    CanRun mem s size 0 0 a.code :=
  .block a.pre pre <| by
    rw [show 0 + apIncs (a.pre.emit 0) = a.d from Nat.zero_add _]
    exact Fork.canRun fork join <| .last a.post post

theorem Joined.construct {a : Joined} {uses : Nat} (cells checks : List Felt)
    (valid : a.code.all Instr.valid = true)
    (join : apIncs (a.fork.left a.d) = apIncs (a.fork.right a.d))
    (range : ∀ v ∈ checks, v.val < 2 ^ 128)
    (inputs : evalRefs (image a.code cells checks) start rs = some xs)
    (pre : a.pre.Holds (image a.code cells checks) start)
    (fork : a.fork.Holds (image a.code cells checks) start)
    (post : a.post.Holds (image a.code cells checks) start)
    (short : decide (a.code.length ≤ 32) = true := by rfl) :
    ∃ c, a.build (some (⟨.fp, 0⟩, 0)) uses = some c ∧ Constructed c rs xs := by
  have small := size_short short
  exact ⟨_, ite_eq_left ⟨valid, by omega, join⟩, CanRun.construct cells checks rfl range
    (Joined.canRun join pre fork post) inputs short valid (by
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact decide_eq_true (Nat.le_add_left ..))⟩

/-- The equations of the path that the flag selects. -/
def Guarded.Path (a : Guarded) (mem : Memory) (s : Registers) : Prop :=
  (∃ x, a.flag.read mem s = some x ∧ x ≠ 0 ∧ a.ok.checks.Holds mem s) ∨
    (a.flag.read mem s = some 0 ∧ a.pre.Holds mem s ∧ a.middle.Holds mem s ∧
      a.fail.checks.Holds mem s ∧ ∃ x, a.guard.read mem s = some x ∧ x ≠ 0)

theorem Guarded.canRun {a : Guarded} {T : Nat} (join : a.middle.joins a.d = true)
    (outside : (decide (size ≤ T) && decide (T < 2 ^ 32)) = true) (path : a.Path mem s) :
    CanRun mem s size 0 0 (a.code T) := by
  have over : codeSize (a.first ++ (a.middle.code a.d ++ (a.last ++ [a.go T, unsafePanicInstr]))) =
      a.j + 2 := by
    simp only [size_append, j]
    change _ + (_ + (_ + 4)) = _
    omega
  rw [code, show a.first ++ (a.middle.code a.d ++ (a.last ++ (a.go T :: unsafePanicInstr :: a.good))) =
    (a.first ++ (a.middle.code a.d ++ (a.last ++ [a.go T, unsafePanicInstr]))) ++ a.good by simp]
  refine .test (by rw [over]; omega) ?_
  rcases path with ⟨x, read, nz, ok⟩ | ⟨read, pre, middle, fail, x, guard, nz⟩
  · exact .inr ⟨x, read, nz, .last a.ok.checks ok⟩
  · refine .inl ⟨read, ?_⟩
    simp only [List.append_assoc]
    refine .block a.pre pre <| Middle.canRun middle join <| .block a.fail.checks fail <|
      .testLeave T guard nz ?_ outside
    simp only [j, Nat.zero_add]
    rfl

/-- Validity only depends on the offsets, so `ap` at the guard may be given as a literal. -/
theorem Guarded.valid_code {a : Guarded} {T : Int} (ap : Nat) (at_ : a.ap = ap)
    (first : a.first.all Instr.valid = true)
    (middle : (a.middle.code a.d ++ a.last).all Instr.valid = true)
    (tests : ((⟨.jnz (.imm 0) a.flag, true⟩ : Instr).valid &&
      (⟨.jnz (.imm 0) (a.guard.shift ap), false⟩ : Instr).valid) = true)
    (ok : a.good.all Instr.valid = true) : (a.code T).all Instr.valid = true := by
  subst at_
  simp only [List.all_append, Bool.and_eq_true] at tests middle
  simp only [Guarded.code, List.all_append, List.all_cons, Bool.and_eq_true]
  exact ⟨tests.1, first, middle.1, middle.2, tests.2, rfl, ok⟩

theorem Guarded.construct {a : Guarded} (cells checks : List Felt)
    (valid : (a.code 1000).all Instr.valid = true)
    (join : a.middle.joins a.d = true) (short : decide ((a.code 1000).length ≤ 32) = true)
    (range : ∀ v ∈ checks, v.val < 2 ^ 128)
    (inputs : evalRefs (image (a.code 1000) cells checks) start rs = some xs)
    (path : a.Path (image (a.code 1000) cells checks) start) :
    ∃ c, a.build 1000 (some (⟨.fp, 0⟩, 0)) uses = some c ∧ Constructed c rs xs := by
  have small := size_short short
  refine ⟨_, ite_eq_left ?_, CanRun.construct cells checks rfl range
    (Guarded.canRun (T := 1000) join (behind small) path) inputs short valid ?_⟩
  · rw [valid, join, Bool.true_and, Bool.and_true]
    exact decide_eq_true (by omega)
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨decide_eq_true (Nat.le_add_left ..), Exit.leaves_jump (T := 1000) small (behind small)⟩

/-- The equations of the path that the two flags select. -/
def ThreeWay.Path (a : ThreeWay) (mem : Memory) (s : Registers) : Prop :=
  a.start.Holds mem s ∧
    ((∃ x, a.first.read mem s = some x ∧ x ≠ 0 ∧ a.ok.checks.Holds mem s) ∨
      (a.first.read mem s = some 0 ∧
        ((a.second.read mem s = some 0 ∧ a.low.checks.Holds mem s) ∨
          (∃ x, a.second.read mem s = some x ∧ x ≠ 0 ∧ a.high.checks.Holds mem s))))

theorem ThreeWay.canRun {a : ThreeWay} {T U : Nat}
    (outside : ∀ X ∈ [T, U], (decide (size ≤ X) && decide (X < 2 ^ 32)) = true)
    (path : a.Path mem s) : CanRun mem s size 0 0 (a.code T U) := by
  have low : codeSize (a.left ++ [go a.j T]) = codeSize a.left + 2 := size_append _ _
  have both : codeSize (a.test₂ :: (a.left ++ go a.j T :: (a.right ++ [go a.k U]))) =
      6 + codeSize a.left + codeSize a.right := by
    rw [codeSize_cons, size_append, codeSize_cons, size_append]
    change 2 + (_ + (2 + (_ + 2))) = _
    omega
  obtain ⟨first, path⟩ := path
  refine .block a.start first ?_
  rw [show a.test :: a.test₂ :: (a.left ++ go a.j T :: (a.right ++ go a.k U :: a.good)) =
    a.test :: ((a.test₂ :: (a.left ++ go a.j T :: (a.right ++ [go a.k U]))) ++ a.good) by simp,
    show 0 + apIncs (a.start.emit 0) = apIncs a.pre from Nat.zero_add _]
  rcases path with ⟨x, read, nz, ok⟩ | ⟨read, path⟩
  · exact .skipOver read nz (by rw [both]; omega) <| .last a.ok.checks ok
  refine .zero read ?_
  rcases path with ⟨read, held⟩ | ⟨x, read, nz, held⟩
  · simp only [List.cons_append, List.append_assoc]
    refine .zero read <| .block a.low.checks held <| .leave T ?_ (outside T (by simp))
    simp only [j, Nat.zero_add]
    rfl
  · rw [show (a.test₂ :: (a.left ++ go a.j T :: (a.right ++ [go a.k U]))) ++ a.good =
      a.test₂ :: ((a.left ++ [go a.j T]) ++ (a.right ++ go a.k U :: a.good)) by simp]
    refine .skipOver read nz (by rw [low]; omega) <| .block a.high.checks held <|
      .leave U ?_ (outside U (by simp))
    have at_ : 0 + codeSize (a.start.emit 0) + 2 + 2 + codeSize (a.left ++ [go a.j T]) +
        codeSize (a.high.checks.emit (apIncs a.pre + 1 + 1)) = a.k := by
      rw [low]
      simp only [j, k, pre, right, d]
      omega
    exact at_ ▸ rfl

/-- Validity only depends on the offsets, so `ap` at the arms may be given as a literal. -/
theorem ThreeWay.valid_code {a : ThreeWay} {T U : Int} (d : Nat) (at_ : a.d = d)
    (pre : a.pre.all Instr.valid = true)
    (tests : (a.test.valid && (⟨.jnz (.imm 0) (a.second.shift d), true⟩ : Instr).valid) = true)
    (arms : (a.low.checks.emit (d + 1) ++ a.high.checks.emit (d + 1)).all Instr.valid = true)
    (ok : (a.ok.checks.emit d).all Instr.valid = true) : (a.code T U).all Instr.valid = true := by
  subst at_
  simp only [List.all_append, Bool.and_eq_true] at tests arms
  simp only [ThreeWay.code, List.all_append, List.all_cons, Bool.and_eq_true]
  exact ⟨pre, tests.1, tests.2, arms.1, rfl, arms.2, rfl, ok⟩

theorem ThreeWay.construct {a : ThreeWay} (valid : (a.code 1000 2000).all Instr.valid = true)
    (short : decide ((a.code 1000 2000).length ≤ 32) = true)
    (path : ∃ cells checks, (∀ v ∈ checks, v.val < 2 ^ 128) ∧
      evalRefs (image (a.code 1000 2000) cells checks) LocalWitness.start rs = some xs ∧
      a.Path (image (a.code 1000 2000) cells checks) LocalWitness.start) :
    ∃ c, a.build 1000 2000 (some (⟨.fp, 0⟩, 0)) uses = some c ∧ Constructed c rs xs := by
  obtain ⟨cells, checks, range, inputs, path⟩ := path
  have small := size_short short
  have targets : ∀ T ∈ [1000, 2000],
      (decide (codeSize (a.code 1000 2000) ≤ T) && decide (T < 2 ^ 32)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    omega
  refine ⟨_, ite_eq_left ?_, CanRun.construct cells checks rfl range
    (ThreeWay.canRun (T := 1000) (U := 2000) targets path) inputs short valid ?_⟩
  · rw [valid, Bool.true_and]
    exact decide_eq_true (by omega)
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨decide_eq_true (Nat.le_add_left ..), Exit.leaves_jump (T := 1000) small (behind small),
      Exit.leaves_jump (T := 2000) small (behind small)⟩

end HairyCairoSpec.Refine
