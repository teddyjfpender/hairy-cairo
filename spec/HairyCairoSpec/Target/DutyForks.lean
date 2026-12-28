import HairyCairoSpec.Refine.Choice
import HairyCairoSpec.Refine.Join
import HairyCairoSpec.Refine.Reserved
import HairyCairoSpec.Refine.ThreeWay
import HairyCairoSpec.Target.DutyChecks

/-! # The local duty of the shared control-flow shapes

HONEST ONLY. The libfuncs with hints are built from a few shapes. For each shape one lemma reduces
`Serves` to equations in the entry frame. The flag of a test is written by the prover, so a proof
picks the arm whose equations and range checks can hold.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

variable {m : Memory} {s : Registers} {K : Nat → Nat → Prop} {c : Compiled} {ins : List RefExpr} {cur : Nat}
  {rc : Option (CellRef × Nat)} {uses : Nat} {pre : List Sierra.Value → Prop} {adv : List Sierra.Value → Nat → Advice}
  {G : List Sierra.Value → Nat → List Sierra.Value → Prop}

/-- What a proof of a duty may use about the memory and the pointer. -/
def Given (m : Memory) (s : Registers) (ins : List RefExpr) (pre : List Sierra.Value → Prop)
    (rc : Option (CellRef × Nat)) (a : Advice) (vals : List Sierra.Value) (cur : Nat) : Prop :=
  evalRefs m s ins = some vals ∧ pre vals ∧ cur < 2 ^ 64 ∧
    (∀ cell k, rc = some (cell, k) → ∃ P : Felt, cell.read m s = some P ∧ P.val + k = cur) ∧ a.Written m s.ap cur

/-! ## Two exits -/

theorem choice_serves {a : Choice} {T : Int} (h : a.build T rc uses = some c)
    (fits : ∀ vals ap, pre vals → vals.map List.length = ins.map List.length → ap < 2 ^ 64 →
      (adv vals ap).Fits c ap)
    (proof : ∀ m s vals cur, Given m s ins pre rc (adv vals s.ap) vals cur →
      a.start.Holds m s ∧ ∃ x, a.flag.read m s = some x ∧
        ((x ≠ 0 ∧ a.ok.checks.Holds m s ∧
            Outs m s rc (adv vals s.ap) cur (G vals) 0 a.ok.outs (a.d + apIncs a.good)) ∨
          (x = 0 ∧ a.fail.checks.Holds m s ∧
            Outs m s rc (adv vals s.ap) cur (G vals) 1 a.fail.outs (a.d + apIncs a.bad)))) :
    Serves c pre ins adv G := by
  refine ⟨fits, fun m s vals cur hev hpre _ _ small ptr w => ?_⟩
  unfold Choice.build at h
  split at h
  case isFalse => cases h
  rename_i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, a.size] at ok
  cases h
  obtain ⟨start, x, hx, arms⟩ := proof m s vals cur ⟨hev, hpre, small, ptr, w⟩
  refine walk_emit (d := 0) (o := 0) start ?_
  rw [Nat.zero_add, Nat.zero_add]
  have go : codeSize [a.go T] = 2 := rfl
  rcases arms with ⟨nz, checks, shows_⟩ | ⟨rfl, checks, shows_⟩
  · show Walk m s _ (a.test :: (a.bad ++ ([a.go T] ++ a.good))) 0 _ _
    rw [← List.append_assoc]
    refine Walk.skipOver hx nz (by rw [size_append]; omega) (by rw [size_append]; omega) (walk_end checks ?_)
    refine shows_.leaves rfl rfl rfl rfl ?_
    simp only [Exit.pc, Choice.success, Compiled.size, a.size, size_append]
    simp only [Choice.good, Choice.d, Choice.pre]
    omega
  · exact Walk.zero hx (walk_emit checks (.inl (shows_.leaves rfl rfl rfl rfl rfl)))

/-! ## Three exits -/

theorem threeway_serves {uses : RcUses} {a : ThreeWay} {T U : Int} (h : a.build T U rc uses = some c)
    (fits : ∀ vals ap, pre vals → vals.map List.length = ins.map List.length → ap < 2 ^ 64 →
      (adv vals ap).Fits c ap)
    (proof : ∀ m s vals cur, Given m s ins pre rc (adv vals s.ap) vals cur →
      a.start.Holds m s ∧ ∃ x, a.first.read m s = some x ∧
        ((x ≠ 0 ∧ a.ok.checks.Holds m s ∧
            Outs m s rc (adv vals s.ap) cur (G vals) 0 a.ok.outs (a.d + apIncs a.good)) ∨
          (x = 0 ∧ ∃ y, a.second.read m s = some y ∧
            ((y = 0 ∧ a.low.checks.Holds m s ∧
                Outs m s rc (adv vals s.ap) cur (G vals) 1 a.low.outs (a.d + 1 + apIncs a.left)) ∨
              (y ≠ 0 ∧ a.high.checks.Holds m s ∧
                Outs m s rc (adv vals s.ap) cur (G vals) 2 a.high.outs (a.d + 1 + apIncs a.right)))))) :
    Serves c pre ins adv G := by
  refine ⟨fits, fun m s vals cur hev hpre _ _ small ptr w => ?_⟩
  unfold ThreeWay.build at h
  split at h
  case isFalse => cases h
  rename_i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, a.size] at ok
  cases h
  obtain ⟨start, x, hx, arms⟩ := proof m s vals cur ⟨hev, hpre, small, ptr, w⟩
  refine walk_emit (d := 0) (o := 0) start ?_
  rw [Nat.zero_add, Nat.zero_add]
  have go : ∀ j T, codeSize [ThreeWay.go j T] = 2 := fun _ _ => rfl
  rcases arms with ⟨nz, checks, shows_⟩ | ⟨rfl, y, hy, arms⟩
  · have skipped : codeSize (a.test₂ :: (a.left ++ [ThreeWay.go a.j T] ++ a.right ++ [ThreeWay.go a.k U])) =
        2 + codeSize a.left + 2 + codeSize a.right + 2 := by
      simp only [codeSize_cons, size_append, go, show a.test₂.size = 2 from rfl]; omega
    rw [show a.test₂ :: (a.left ++ ThreeWay.go a.j T :: (a.right ++ ThreeWay.go a.k U :: a.good)) =
      a.test₂ :: (a.left ++ [ThreeWay.go a.j T] ++ a.right ++ [ThreeWay.go a.k U]) ++ a.good by simp]
    refine Walk.skipOver hx nz (by rw [skipped]; omega) (by omega) (walk_end checks (shows_.leaves rfl rfl rfl rfl ?_))
    simp only [Exit.pc, ThreeWay.success, Compiled.size, a.size, skipped]
    simp only [ThreeWay.good, ThreeWay.d, ThreeWay.pre]
    omega
  refine Walk.zero hx ?_
  rcases arms with ⟨rfl, checks, shows_⟩ | ⟨nz, checks, shows_⟩
  · exact Walk.zero hy (walk_emit checks (.inl (shows_.leaves rfl rfl rfl rfl rfl)))
  · show Walk m s _ (a.test₂ :: (a.left ++ ([ThreeWay.go a.j T] ++ (a.right ++ _)))) 0 _ _
    rw [← List.append_assoc]
    refine Walk.skipOver hy nz (by rw [size_append, go]; omega) (by rw [size_append, go]; omega) (walk_emit checks (.inl ?_))
    refine shows_.leaves rfl rfl rfl rfl ?_
    simp only [Exit.pc, ThreeWay.above, ThreeWay.k, ThreeWay.j, ThreeWay.right, size_append, go]
    congr 2

/-! ## A fork that joins -/

theorem joined_serves {a : Joined} (h : a.build rc uses = some c)
    (fits : ∀ vals ap, pre vals → vals.map List.length = ins.map List.length → ap < 2 ^ 64 →
      (adv vals ap).Fits c ap)
    (proof : ∀ m s vals cur, Given m s ins pre rc (adv vals s.ap) vals cur →
      a.pre.Holds m s ∧ a.fork.Holds m s ∧ a.post.Holds m s ∧
        Outs m s rc (adv vals s.ap) cur (G vals) 0 a.outs (a.fork.finish a.d + apIncs a.last)) :
    Serves c pre ins adv G := by
  refine ⟨fits, fun m s vals cur hev hpre _ _ small ptr w => ?_⟩
  unfold Joined.build at h
  split at h
  case isFalse => cases h
  rename_i ok
  obtain ⟨-, size, join⟩ := ok
  simp only [Joined.code, size_append, Fork.size] at size
  cases h
  obtain ⟨start, fork, post, shows_⟩ := proof m s vals cur ⟨hev, hpre, small, ptr, w⟩
  refine walk_emit (d := 0) (o := 0) start ?_
  rw [Nat.zero_add, Nat.zero_add]
  have skip : codeSize [a.fork.skip a.d] = 2 := rfl
  -- The common continuation.
  have rest : ∀ o, o = codeSize a.first + codeSize (a.fork.code a.d) →
      Walk m s (Leaves ⟨a.code, [a.branch], uses, rc⟩ m s (adv vals s.ap) cur (G vals)) a.last 0 o (a.fork.finish a.d) := by
    rintro _ rfl
    refine walk_end post (shows_.leaves rfl rfl rfl rfl ?_)
    simp only [Exit.pc, Joined.branch, Compiled.size, Joined.code, size_append, Joined.last]
    omega
  rw [Fork.size] at rest
  rw [show a.fork.code a.d ++ a.last =
    a.fork.test a.d :: (a.fork.left a.d ++ a.fork.skip a.d :: (a.fork.right a.d ++ a.last)) by simp [Fork.code]]
  rcases fork with ⟨hx, checks⟩ | ⟨x, hx, nz, checks⟩
  · refine Walk.zero hx (walk_emit checks (Walk.jumpOver (pre := a.fork.right a.d) rfl (by omega) (rest _ ?_)))
    simp only [Fork.left, Joined.first]
    omega
  · show Walk m s _ (a.fork.test a.d :: (a.fork.left a.d ++ ([a.fork.skip a.d] ++ (a.fork.right a.d ++ a.last)))) 0 _ _
    rw [← List.append_assoc]
    refine Walk.skipOver hx nz (by rw [size_append, skip]; omega) (by rw [size_append, skip]; omega) (walk_emit checks ?_)
    rw [Fork.finish, join] at rest
    refine rest _ ?_
    simp only [size_append, skip, Fork.right, Joined.first]
    omega

/-! ## Reserved cells -/

theorem reserved_serves {d : Nat} {body : Checks} {outs : List RefExpr} (h : reserved d body outs rc uses = some c)
    (fits : ∀ vals ap, pre vals → vals.map List.length = ins.map List.length → ap < 2 ^ 64 →
      (adv vals ap).Fits c ap)
    (proof : ∀ m s vals cur, Given m s ins pre rc (adv vals s.ap) vals cur →
      body.Holds m s ∧ Outs m s rc (adv vals s.ap) cur (G vals) 0 outs (d + apIncs (body.emit d))) :
    Serves c pre ins adv G := by
  refine ⟨fits, fun m s vals cur hev hpre _ _ small ptr w => ?_⟩
  simp only [reserved] at h
  split at h
  case isFalse => cases h
  rename_i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  cases h
  obtain ⟨holds, shows_⟩ := proof m s vals cur ⟨hev, hpre, small, ptr, w⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [Int.toNat_natCast, Nat.zero_add d]
  refine walk_end holds (shows_.leaves rfl rfl rfl rfl ?_)
  simp only [Exit.pc, Compiled.size, codeSize_cons]
  rfl

end HairyCairoSpec.Target
