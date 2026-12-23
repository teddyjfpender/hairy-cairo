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

/-- The outputs of branch `b` after `ap` has grown by `d`, read in the entry frame. -/
def Outs (m : Memory) (s : Registers) (rc : Option (CellRef × Nat)) (a : Advice) (cur : Nat)
    (G : Nat → List Sierra.Value → Prop) (b : Nat) (outs : List RefExpr) (d : Nat) : Prop :=
  a.stack.length ≤ d ∧ ∃ ws, evalRefs m s outs = some ws ∧
    (rc.isSome = true → ws.head? = some [Felt.ofNat' (cur + a.checks.length)]) ∧
    (∀ p, a.fresh = some p → ws = [[p, p]]) ∧ G b ws

theorem Outs.leaves {a : Advice} {G : Nat → List Sierra.Value → Prop} {b d pc : Nat} {outs : List RefExpr}
    {br : BranchImpl} (h : Outs m s rc a cur G b outs d) (hrc : c.rcBase = rc) (hb : c.branches[b]? = some br)
    (hd : br.apChange = d) (ho : br.outs = outs.map (RefExpr.shift d)) (hpc : pc = br.exit.pc s.pc c.size) :
    Leaves c m s a cur G pc d := by
  obtain ⟨len, ws, hws, head, fresh, g⟩ := h
  refine ⟨b, br, ws, hb, hpc, hd.symm, len, ?_, by rw [hrc]; exact head, fresh, g⟩
  rw [ho]
  exact (evalRefs_shift (s := s) (t := ⟨pc, s.ap + d, s.fp⟩) rfl rfl outs).trans hws

/-- The outputs of an arm that returns the pointer first and makes no claim. -/
theorem outs_checks {a : Advice} {vals : List Sierra.Value} {b d n : Nat} {r : RefExpr} {rs : List RefExpr}
    {vs : List Sierra.Value} (len : a.stack.length ≤ d) (count : a.checks.length = n)
    (head : r.eval m s = some [Felt.ofNat' (cur + n)]) (rest : evalRefs m s rs = some vs) (fresh : a.fresh = none) :
    Outs m s rc a cur (NoClaim vals) b (r :: rs) d :=
  ⟨len, _, refs_cons.mpr ⟨head, rest⟩, fun _ => by rw [count]; rfl, by simp [fresh], trivial⟩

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
  have flag : ∀ pc, (a.flag.shift (apIncs a.pre)).read m ⟨pc, s.ap + (0 + apIncs a.pre), s.fp⟩ = some x := fun pc =>
    (CellRef.read_shift (s := s) (t := ⟨pc, s.ap + (0 + apIncs a.pre), s.fp⟩) (by simp only [Nat.zero_add]) rfl _).trans hx
  have ap : 0 + apIncs (a.start.emit 0) + incApBy a.inc = a.d := by rw [Nat.zero_add]; rfl
  refine ⟨x, flag _, fun z => ?_, fun nz => .inr ⟨⟨by omega, by omega⟩, ?_⟩⟩
  · rcases arms with ⟨nz, _⟩ | ⟨_, checks, shows_⟩
    · exact absurd z nz
    show Walk m s _ _ 0 _ (0 + apIncs (a.start.emit 0) + incApBy a.inc)
    rw [ap]
    refine walk_emit (d := a.d) checks (.inl (shows_.leaves rfl (br := a.failure T) rfl rfl rfl ?_))
    simp only [Exit.pc, Choice.failure, Choice.j, Choice.bad, Choice.pre, Nat.zero_add]
  · rcases arms with ⟨_, checks, shows_⟩ | ⟨z, _⟩
    case inr => exact absurd z nz
    show Walk m s _ _ _ _ (0 + apIncs (a.start.emit 0) + incApBy a.inc)
    rw [ap, show ((4 + codeSize a.bad : Int)).toNat - 2 = codeSize a.bad + 2 by omega]
    refine Walk.skip (by omega) ?_
    rw [Nat.add_sub_cancel_left]
    refine ⟨by rw [Choice.go, jump_size]; exact Nat.le_refl _, ?_⟩
    have := walk_emit (d := a.d) (rest := []) (K := Leaves ⟨a.code T, [a.success, a.failure T], uses, rc⟩ m s
      (adv vals s.ap) cur (G vals)) (o := 0 + codeSize a.pre + 2 + codeSize a.bad + 2) checks
      (shows_.leaves rfl (br := a.success) rfl rfl rfl (by
        simp only [Exit.pc, Choice.success, Compiled.size, a.size, Choice.good]; omega))
    rw [List.append_nil] at this
    exact this

/-! ## Three exits -/

/-- The run through the instructions of an arm that ends in a jump to an exit. -/
private theorem arm_out {bs : Checks} {rest : List Instr} {o d j : Nat} {T : Int} (holds : bs.Holds m s)
    (out : K ((s.pc + j + (Felt.ofInt (T - j)).val) % PRIME) (d + apIncs (bs.emit d)))
    (hj : j = o + codeSize (bs.emit d)) : Walk m s K (bs.emit d ++ ThreeWay.go j T :: rest) 0 o d := by
  refine walk_emit holds (.inl ?_)
  rw [← hj]
  exact out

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
  have ap : 0 + apIncs (a.start.emit 0) + 1 = a.d := by rw [Nat.zero_add]; rfl
  have flag : ∀ pc, (a.first.shift (apIncs a.pre)).read m ⟨pc, s.ap + (0 + apIncs a.pre), s.fp⟩ = some x := fun pc =>
    (CellRef.read_shift (s := s) (t := ⟨pc, s.ap + (0 + apIncs a.pre), s.fp⟩) (by simp only [Nat.zero_add]) rfl _).trans hx
  have go2 : ∀ j T, (ThreeWay.go j T).size = 2 := fun _ _ => rfl
  refine ⟨x, flag _, fun z => ?_, fun nz => .inr ⟨⟨by omega, by omega⟩, ?_⟩⟩
  · rcases arms with ⟨nz, _⟩ | ⟨_, y, hy, arms⟩
    · exact absurd z nz
    show Walk m s _ _ 0 _ (0 + apIncs (a.start.emit 0) + 1)
    rw [ap]
    have flag₂ : ∀ pc, (a.second.shift a.d).read m ⟨pc, s.ap + a.d, s.fp⟩ = some y := fun pc =>
      (CellRef.read_shift (s := s) (t := ⟨pc, s.ap + a.d, s.fp⟩) rfl rfl _).trans hy
    refine ⟨y, flag₂ _, fun z₂ => ?_, fun nz => .inr ⟨⟨by omega, by omega⟩, ?_⟩⟩
    · rcases arms with ⟨_, checks, shows_⟩ | ⟨nz, _⟩
      case inr => exact absurd z₂ nz
      exact arm_out checks (shows_.leaves rfl (br := a.below T) rfl rfl rfl rfl)
        (by simp only [ThreeWay.j, ThreeWay.left, ThreeWay.pre, Nat.zero_add])
    · rcases arms with ⟨z₂, _⟩ | ⟨_, checks, shows_⟩
      · exact absurd z₂ nz
      rw [show ((4 + codeSize a.left : Int)).toNat - 2 = codeSize a.left + 2 by omega]
      refine Walk.skip (by omega) ?_
      rw [Nat.add_sub_cancel_left]
      refine ⟨by rw [go2]; exact Nat.le_refl _, ?_⟩
      exact arm_out checks (shows_.leaves rfl (br := a.above U) rfl rfl rfl rfl)
        (by simp only [ThreeWay.k, ThreeWay.j, ThreeWay.right, ThreeWay.pre, go2, Nat.zero_add])
  · rcases arms with ⟨_, checks, shows_⟩ | ⟨z, _⟩
    case inr => exact absurd z nz
    show Walk m s _ _ _ _ (0 + apIncs (a.start.emit 0) + 1)
    rw [ap, show ((8 + codeSize a.left + codeSize a.right : Int)).toNat - 2 =
      2 + (codeSize a.left + (2 + (codeSize a.right + 2))) by omega]
    have t2 : a.test₂.size = 2 := rfl
    refine ⟨by rw [t2]; omega, ?_⟩
    rw [t2, Nat.add_sub_cancel_left]
    refine Walk.skip (by omega) ?_
    rw [Nat.add_sub_cancel_left]
    refine ⟨by rw [go2]; omega, ?_⟩
    rw [go2, Nat.add_sub_cancel_left]
    refine Walk.skip (by omega) ?_
    rw [Nat.add_sub_cancel_left]
    refine ⟨by rw [go2]; exact Nat.le_refl _, ?_⟩
    have := walk_emit (d := a.d) (rest := []) (K := Leaves ⟨a.code T U, [a.success, a.below T, a.above U], uses, rc⟩ m s
      (adv vals s.ap) cur (G vals)) (o := 0 + codeSize a.pre + 2 + 2 + codeSize a.left + 2 + codeSize a.right + 2) checks
      (shows_.leaves rfl (br := a.success) rfl rfl rfl (by
        simp only [Exit.pc, ThreeWay.success, Compiled.size, a.size, ThreeWay.good]; omega))
    rw [List.append_nil] at this
    exact this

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
  have d0 : 0 + apIncs (a.pre.emit 0) = a.d := Nat.zero_add _
  have o0 : 0 + codeSize (a.pre.emit 0) = codeSize a.first := Nat.zero_add _
  rw [d0, o0]
  -- The common continuation.
  have rest : Walk m s (Leaves ⟨a.code, [a.branch], uses, rc⟩ m s (adv vals s.ap) cur (G vals)) a.last 0
      (codeSize a.first + codeSize (a.fork.code a.d)) (a.fork.finish a.d) := by
    have := walk_emit (d := a.fork.finish a.d) (rest := []) (K := Leaves ⟨a.code, [a.branch], uses, rc⟩ m s
      (adv vals s.ap) cur (G vals)) (o := codeSize a.first + codeSize (a.fork.code a.d)) post
      (shows_.leaves rfl (br := a.branch) rfl rfl rfl (by
        simp only [Exit.pc, Joined.branch, Compiled.size, Joined.code, size_append, Joined.last]; omega))
    rw [List.append_nil] at this
    exact this
  rw [Fork.size] at rest
  have flag : ∀ {x} pc, a.fork.flag.read m s = some x →
      (a.fork.flag.shift a.d).read m ⟨pc, s.ap + a.d, s.fp⟩ = some x := fun pc h =>
    (CellRef.read_shift (s := s) (t := ⟨pc, s.ap + a.d, s.fp⟩) rfl rfl _).trans h
  have code : a.fork.code a.d ++ a.last =
      a.fork.test a.d :: (a.fork.left a.d ++ (a.fork.skip a.d :: (a.fork.right a.d ++ a.last))) := by
    simp [Fork.code]
  show Walk m s _ (a.fork.code a.d ++ a.last) 0 _ _
  rw [code]
  rcases fork with ⟨hx, checks⟩ | ⟨x, hx, nz, checks⟩
  · refine ⟨0, flag _ hx, fun _ => ?_, fun nz => absurd rfl nz⟩
    refine walk_emit (d := a.fork.start a.d) checks (.inr ⟨⟨by omega, by omega⟩, ?_⟩)
    refine Walk.skip (by omega) ?_
    rw [show ((2 + codeSize (a.fork.right a.d) : Int)).toNat - 2 - codeSize (a.fork.right a.d) = 0 by omega]
    rw [show codeSize a.first + (2 + (codeSize (a.fork.left a.d) + (2 + codeSize (a.fork.right a.d)))) =
      codeSize a.first + 2 + codeSize (a.fork.z.emit (a.fork.start a.d)) + 2 + codeSize (a.fork.right a.d) by
        simp only [Fork.left]; omega] at rest
    exact rest
  · refine ⟨x, flag _ hx, fun z => absurd z nz, fun _ => .inr ⟨⟨by omega, by omega⟩, ?_⟩⟩
    rw [show ((4 + codeSize (a.fork.left a.d) : Int)).toNat - 2 = codeSize (a.fork.left a.d) + 2 by omega]
    refine Walk.skip (by omega) ?_
    rw [Nat.add_sub_cancel_left]
    refine ⟨by rw [Fork.skip, jump_size]; exact Nat.le_refl _, ?_⟩
    refine walk_emit (d := a.fork.start a.d) checks ?_
    rw [show codeSize a.first + (2 + (codeSize (a.fork.left a.d) + (2 + codeSize (a.fork.right a.d)))) =
      codeSize a.first + 2 + codeSize (a.fork.left a.d) + 2 + codeSize (a.fork.nz.emit (a.fork.start a.d)) by
        simp only [Fork.right]; omega] at rest
    rw [Fork.finish, join] at rest
    exact rest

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
  have := walk_emit (d := d) (rest := []) (K := Leaves ⟨reserveInstr d :: body.emit d,
    [⟨.fallthrough, d + apIncs (body.emit d), (reserveInstr d :: body.emit d).length,
      outs.map (RefExpr.shift (d + apIncs (body.emit d)))⟩], uses, rc⟩ m s (adv vals s.ap) cur (G vals)) (o := 0 + 2) holds
    (shows_.leaves rfl rfl rfl rfl (by
      simp only [Exit.pc, Compiled.size, codeSize_cons, show (reserveInstr d).size = 2 from rfl]; omega))
  rw [List.append_nil] at this
  exact this

end HairyCairoSpec.Target
