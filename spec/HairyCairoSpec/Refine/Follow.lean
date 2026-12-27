import HairyCairoSpec.Refine.Paths

/-! # Following the code of a fragment

A proof about a fragment follows its instructions once. `Follow mem s post pc d n code` says that
every path through `code`, the instructions from word `pc` on, leaves the fragment as `post` allows,
when `ap` has moved by `d` in the `n` steps so far. Every cell is named from the entry `s`, so a proof
never mentions the registers in between: it gets the equations of a path and shows what they give.
`Follow.implements` turns such a proof into a refinement for every run and every hint.

The branching shapes (`Choice`, `Decision`, `Fork`, `Guarded`, `Test`, `ThreeWay`) and the proofs for
single library functions all rest on it.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem size_append (a b : List Instr) : codeSize (a ++ b) = codeSize a + codeSize b := by
  simp [codeSize]

/-! ## Cells of an instruction, named from the entry -/

/-- A cell of an instruction where `ap` has moved by `d`, named from the entry. It undoes `shift`. -/
def _root_.HairyCairoSpec.Casm.CellRef.back (d : Nat) (c : CellRef) : CellRef :=
  match c.register with
  | .ap => ⟨.ap, c.offset + d⟩
  | .fp => c

/-- `CellRef.back` for a second operand. -/
def _root_.HairyCairoSpec.Casm.DerefOrImm.back (d : Nat) : DerefOrImm → DerefOrImm
  | .deref c => .deref (c.back d)
  | .imm v => .imm v

/-- `CellRef.back` for the right side of an assertion. -/
def _root_.HairyCairoSpec.Casm.ResOperand.back (d : Nat) : ResOperand → ResOperand
  | .deref c => .deref (c.back d)
  | .imm v => .imm v
  | .doubleDeref c k => .doubleDeref (c.back d) k
  | .binOp op a b => .binOp op (a.back d) (b.back d)

/-- `CellRef.back` for a cell of an output. -/
def CellExpr.back (d : Nat) : CellExpr → CellExpr
  | .deref c => .deref (c.back d)
  | .imm v => .imm v
  | .doubleDeref c k => .doubleDeref (c.back d) k
  | .binOp op a b => .binOp op (a.back d) (b.back d)

theorem CellRef.back_shift (c : CellRef) (d : Nat) : (c.shift d).back d = c := by
  rcases c with ⟨r, i⟩; cases r <;> simp [CellRef.shift, CellRef.back]

theorem CellRef.back_zero (c : CellRef) : c.back 0 = c := by
  rcases c with ⟨r, i⟩; cases r <;> simp [CellRef.back]

theorem CellRef.back_ap (i : Int) (d : Nat) : CellRef.back d ⟨.ap, i⟩ = ⟨.ap, i + d⟩ := rfl

theorem CellRef.back_fp (i : Int) (d : Nat) : CellRef.back d ⟨.fp, i⟩ = ⟨.fp, i⟩ := rfl

section
variable {mem : Memory} {s t : Registers} {d : Nat} (ap : t.ap = s.ap + d) (fp : t.fp = s.fp)
include ap fp

theorem CellRef.read_back (c : CellRef) : (c.back d).read mem s = c.read mem t := by
  rw [← CellRef.read_shift ap fp (c.back d)]
  rcases c with ⟨r, i⟩
  cases r <;> simp [CellRef.shift, CellRef.back]

theorem DerefOrImm.eval_back (c : DerefOrImm) : (c.back d).eval mem s = c.eval mem t := by
  cases c <;> simp only [DerefOrImm.back, DerefOrImm.eval, CellRef.read_back ap fp]

theorem ResOperand.eval_back (c : ResOperand) : (c.back d).eval mem s = c.eval mem t := by
  cases c <;> simp only [ResOperand.back, ResOperand.eval, CellRef.read_back ap fp,
    DerefOrImm.eval_back ap fp]

theorem CellExpr.eval_back (c : CellExpr) : (c.back d).eval mem s = c.eval mem t := by
  cases c with
  | binOp op _ _ =>
    cases op <;> simp only [CellExpr.back, CellExpr.eval, CellRef.read_back ap fp,
      DerefOrImm.eval_back ap fp]
  | _ => simp only [CellExpr.back, CellExpr.eval, CellRef.read_back ap fp]

theorem evalRefs_back (rs : List RefExpr) :
    evalRefs mem s (rs.map (List.map (CellExpr.back d))) = evalRefs mem t rs := by
  have each : ∀ e : CellExpr, (e.back d).eval mem s = e.eval mem t := CellExpr.eval_back ap fp
  simp only [evalRefs, List.mapM_map, Function.comp_def]
  exact congrArg (rs.mapM ·) (funext fun r => by
    simp only [RefExpr.eval, List.mapM_map, Function.comp_def, each])
end

/-- Outputs that were shifted to an exit, named from the entry again. -/
theorem back_shift_refs (d : Nat) (rs : List RefExpr) :
    (rs.map (RefExpr.shift d)).map (List.map (CellExpr.back d)) = rs := by
  have cell : ∀ e : CellExpr, (e.shift d).back d = e := by
    intro e
    cases e with
    | binOp op a b => cases b <;> simp only [CellExpr.shift, DerefOrImm.shift, CellExpr.back,
        DerefOrImm.back, CellRef.back_shift]
    | _ => simp only [CellExpr.shift, CellExpr.back, CellRef.back_shift]
  simp [RefExpr.shift, Function.comp_def, cell]

theorem Check.back_zero (q : Check) : (⟨q.lhs.back 0, q.rhs.back 0, q.inc⟩ : Check) = q := by
  rcases q with ⟨a, r, inc⟩
  cases r with
  | binOp op a b => cases b <;> simp only [ResOperand.back, DerefOrImm.back, CellRef.back_zero]
  | _ => simp only [ResOperand.back, CellRef.back_zero]

/-- Names the cells of a step from the entry, where `ap` has moved by a number. -/
macro "at_entry" h:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [CellRef.back_shift,
  CellRef.back_zero, CellRef.back_ap, CellRef.back_fp, DerefOrImm.back, ResOperand.back, CellExpr.back,
  incApBy, ite_true, ite_false, Bool.false_eq_true, Nat.zero_add, Nat.reduceAdd, Int.reduceAdd,
  Int.cast_ofNat_Int, Int.zero_add, Int.add_zero, Int.reduceNeg, Int.ofNat_eq_natCast] $h)

/-! ## Paths -/

/-- See the head of this file. `post e d n` says that the fragment may leave by `e` after `n` steps
with `ap` moved by `d`. All jumps within a fragment go forward. -/
inductive Follow (mem : Memory) (s : Registers) (post : Exit → Nat → Nat → Prop) :
    Nat → Nat → Nat → List Instr → Prop
  /-- The end of the code. -/
  | fall {pc d n} : post .fallthrough d n → Follow mem s post pc d n []
  /-- An assertion gives its equation. -/
  | assert {a r inc rest pc d n} :
    (Check.Holds mem s ⟨a.back d, r.back d, inc⟩ →
      Follow mem s post (pc + Instr.size ⟨.assertEq a r, inc⟩) (d + incApBy inc) (n + 1) rest) →
    Follow mem s post pc d n (⟨.assertEq a r, inc⟩ :: rest)
  /-- `ap += k`. -/
  | reserve {k : Nat} {rest pc d n} : d + k < 2 ^ 32 →
    Follow mem s post (pc + 2) (d + k) (n + 1) rest →
    Follow mem s post pc d n (⟨.addAp (.imm k), false⟩ :: rest)
  /-- A jump over the instructions `skip`. The distance may be the value of a cell. -/
  | jump {t : DerefOrImm} {inc rest} {pc d n : Nat} {k : Int} (skip : List Instr) {dest : List Instr} :
    rest = skip ++ dest → (t.back d).eval mem s = some (Felt.ofInt k) →
    k = Instr.size ⟨.jump t true, inc⟩ + codeSize skip →
    pc + Instr.size ⟨.jump t true, inc⟩ + codeSize skip < 2 ^ 32 →
    Follow mem s post (pc + Instr.size ⟨.jump t true, inc⟩ + codeSize skip) (d + incApBy inc)
      (n + 1) dest →
    Follow mem s post pc d n (⟨.jump t true, inc⟩ :: rest)
  /-- A jump out of the fragment. -/
  | leave {k inc rest pc d n} : post (.jump pc k) (d + incApBy inc) (n + 1) →
    Follow mem s post pc d n (⟨.jump (.imm k) true, inc⟩ :: rest)
  /-- A test that jumps over the instructions `skip` if the cell is not zero. -/
  | test {a inc rest} {pc d n : Nat} {k : Int} (skip : List Instr) {dest : List Instr} :
    rest = skip ++ dest → k = 2 + codeSize skip → pc + 2 + codeSize skip < 2 ^ 32 →
    ((a.back d).read mem s = some 0 →
      Follow mem s post (pc + 2) (d + incApBy inc) (n + 1) rest) →
    (∀ x, (a.back d).read mem s = some x → x ≠ 0 →
      Follow mem s post (pc + 2 + codeSize skip) (d + incApBy inc) (n + 1) dest) →
    Follow mem s post pc d n (⟨.jnz (.imm k) a, inc⟩ :: rest)
  /-- A test that leaves the fragment if the cell is not zero. -/
  | testLeave {a k inc rest pc d n} :
    ((a.back d).read mem s = some 0 →
      Follow mem s post (pc + 2) (d + incApBy inc) (n + 1) rest) →
    (∀ x, (a.back d).read mem s = some x → x ≠ 0 →
      post (.jump pc k) (d + incApBy inc) (n + 1)) →
    Follow mem s post pc d n (⟨.jnz (.imm k) a, inc⟩ :: rest)

namespace Follow

variable {mem : Memory} {s : Registers} {post : Exit → Nat → Nat → Prop}

/-- The same place, counted in another way. -/
theorem at_ {code : List Instr} {pc pc' d d' n n' : Nat} (h : Follow mem s post pc d n code)
    (pos : pc = pc') (ap : d = d') (len : n = n') : Follow mem s post pc' d' n' code :=
  pos ▸ ap ▸ len ▸ h

/-- A block of assertions gives all its equations. -/
theorem block (qs : Checks) {rest : List Instr} {pc d n : Nat}
    (h : qs.Holds mem s → Follow mem s post (pc + codeSize (qs.emit d)) (d + apIncs (qs.emit d))
      (n + (qs.emit d).length) rest) : Follow mem s post pc d n (qs.emit d ++ rest) := by
  induction qs generalizing pc d n with
  | nil => exact h trivial
  | cons q qs ih =>
    refine .assert fun holds => ih fun more => ?_
    have same : (⟨(q.lhs.shift d).back d, (adjust d q.rhs).back d, q.inc⟩ : Check) = q := by
      rcases q with ⟨a, r, inc⟩
      cases r with
      | binOp op a b => cases b <;> simp only [adjust, ResOperand.back, DerefOrImm.shift,
          DerefOrImm.back, CellRef.back_shift]
      | _ => simp only [adjust, ResOperand.back, CellRef.back_shift]
    have := h ⟨same ▸ holds, more⟩
    simp only [Checks.emit, codeSize_cons, apIncs, List.map_cons, List.sum_cons, List.length_cons]
      at this
    simpa only [Check.emit, Nat.add_assoc, Nat.add_comm 1, apIncs] using this

/-- `block` at the entry. -/
theorem start (qs : Checks) {rest : List Instr}
    (h : qs.Holds mem s → Follow mem s post (codeSize (qs.emit 0)) (apIncs (qs.emit 0))
      (qs.emit 0).length rest) : Follow mem s post 0 0 0 (qs.emit 0 ++ rest) :=
  block qs (by simpa only [Nat.zero_add] using h)

/-- `block` at the end of the code. -/
theorem last (qs : Checks) {pc d n : Nat}
    (h : qs.Holds mem s → post .fallthrough (d + apIncs (qs.emit d)) (n + (qs.emit d).length)) :
    Follow mem s post pc d n (qs.emit d) := by
  simpa only [List.append_nil] using block qs (rest := []) fun holds => .fall (h holds)

/-- `test` on a cell that is named from the entry. -/
theorem fork {a : CellRef} {inc : Bool} {rest : List Instr} {pc d n : Nat} {k : Int}
    (skip : List Instr) {dest : List Instr} (split : rest = skip ++ dest)
    (far : k = 2 + codeSize skip) (small : pc + 2 + codeSize skip < 2 ^ 32)
    (zero : a.read mem s = some 0 → Follow mem s post (pc + 2) (d + incApBy inc) (n + 1) rest)
    (nonzero : ∀ x, a.read mem s = some x → x ≠ 0 →
      Follow mem s post (pc + 2 + codeSize skip) (d + incApBy inc) (n + 1) dest) :
    Follow mem s post pc d n (⟨.jnz (.imm k) (a.shift d), inc⟩ :: rest) :=
  .test skip split far small (by rwa [CellRef.back_shift]) (by rwa [CellRef.back_shift])

/-- `fork` over the next `m` instructions of concrete code, where both conditions compute. -/
theorem skip (m : Nat) {a : CellRef} {inc : Bool} {rest : List Instr} {pc d n : Nat} {k : Int}
    (zero : a.read mem s = some 0 → Follow mem s post (pc + 2) (d + incApBy inc) (n + 1) rest)
    (nonzero : ∀ x, a.read mem s = some x → x ≠ 0 →
      Follow mem s post (pc + 2 + codeSize (rest.take m)) (d + incApBy inc) (n + 1) (rest.drop m))
    (far : k = (2 + codeSize (rest.take m) : Nat) := by rfl)
    (small : decide (pc + 2 + codeSize (rest.take m) < 2 ^ 32) = true := by rfl) :
    Follow mem s post pc d n (⟨.jnz (.imm k) (a.shift d), inc⟩ :: rest) :=
  .fork _ (List.take_append_drop m rest).symm far (of_decide_eq_true small) zero nonzero

/-- An assertion before `ap` has moved. -/
theorem first (q : Check) {rest : List Instr} {pc n : Nat} (h : q.Holds mem s →
      Follow mem s post (pc + Instr.size ⟨.assertEq q.lhs q.rhs, q.inc⟩) (incApBy q.inc) (n + 1) rest) :
    Follow mem s post pc 0 n (⟨.assertEq q.lhs q.rhs, q.inc⟩ :: rest) :=
  .assert fun holds => by
    rw [Nat.zero_add]
    exact h (Check.back_zero q ▸ holds)

/-- `testLeave` before `ap` has moved. -/
theorem firstLeave {a : CellRef} {inc : Bool} {rest : List Instr} {pc n : Nat} {k : Int}
    (zero : a.read mem s = some 0 → Follow mem s post (pc + 2) (incApBy inc) (n + 1) rest)
    (nonzero : ∀ x, a.read mem s = some x → x ≠ 0 → post (.jump pc k) (incApBy inc) (n + 1)) :
    Follow mem s post pc 0 n (⟨.jnz (.imm k) a, inc⟩ :: rest) :=
  .testLeave (by rwa [CellRef.back_zero, Nat.zero_add]) (by rwa [CellRef.back_zero, Nat.zero_add])

/-- `testLeave` on a cell that is named from the entry. -/
theorem forkLeave {a : CellRef} {inc : Bool} {rest : List Instr} {pc d n : Nat} {k : Int}
    (zero : a.read mem s = some 0 → Follow mem s post (pc + 2) (d + incApBy inc) (n + 1) rest)
    (nonzero : ∀ x, a.read mem s = some x → x ≠ 0 →
      post (.jump pc k) (d + incApBy inc) (n + 1)) :
    Follow mem s post pc d n (⟨.jnz (.imm k) (a.shift d), inc⟩ :: rest) :=
  .testLeave (by rwa [CellRef.back_shift]) (by rwa [CellRef.back_shift])

/-- **A proof that follows the code speaks about every run.** -/
theorem run {code : List Instr} {pc d n size : Nat} (h : Follow mem s post pc d n code)
    (pcBound : s.pc < 2 ^ 64) (apBound : s.ap < 2 ^ 64)
    (outside : ∀ e d n, post e d n → ¬ InRange s.pc size (e.pc s.pc size)) {u : Registers}
    (out : ¬ InRange s.pc size u.pc) {m : Nat} :
    ∀ {t : Registers} {k : Nat}, n + k = m → pc + codeSize code = size → code.all Instr.valid = true →
      Loaded mem t.pc (wordsOf code) → t.pc = s.pc + pc → t.ap = s.ap + d → t.fp = s.fp →
      RunIn mem (InRange s.pc size) k t u →
      ∃ e d', post e d' m ∧ u.pc = e.pc s.pc size ∧ u.ap = s.ap + d' ∧ u.fp = s.fp := by
  have first : ∀ {i rest pc k} {t : Registers}, pc + codeSize (i :: rest) = size →
      (i :: rest).all Instr.valid = true → Loaded mem t.pc (wordsOf (i :: rest)) → t.pc = s.pc + pc →
      RunIn mem (InRange s.pc size) k t u →
      ∃ v m, k = m + 1 ∧ i.Sem mem t v ∧ RunIn mem (InRange s.pc size) m v u ∧
        pc + i.size + codeSize rest = size ∧ rest.all Instr.valid = true ∧
        Loaded mem (t.pc + i.size) (wordsOf rest) := by
    intro i rest pc k t len valid load tpc run
    simp only [List.all_cons, Bool.and_eq_true] at valid
    obtain ⟨here, more⟩ := loaded_cons.mp load
    have := i.size_pos
    rw [codeSize_cons] at len
    obtain ⟨v, m, eq, sem, run⟩ := run.stepAt ⟨by omega, by omega⟩ out valid.1 here
    exact ⟨v, m, eq, sem, run, by omega, valid.2, more⟩
  have finish : ∀ {e d n k} {t : Registers}, n + k = m → post e d n → t.pc = e.pc s.pc size →
      t.ap = s.ap + d → t.fp = s.fp → RunIn mem (InRange s.pc size) k t u →
      ∃ e d', post e d' m ∧ u.pc = e.pc s.pc size ∧ u.ap = s.ap + d' ∧ u.fp = s.fp := by
    rintro e d n k t rfl done tpc ap fp run
    obtain ⟨rfl, rfl⟩ := run.stop (tpc ▸ outside e d n done)
    exact ⟨e, d, done, tpc, ap, fp⟩
  -- Landing behind `skip`, after a step of `w` words.
  have land : ∀ {skip dest : List Instr} {pc w}, pc + w + codeSize (skip ++ dest) = size →
      (skip ++ dest).all Instr.valid = true → ∀ {a}, Loaded mem a (wordsOf (skip ++ dest)) →
      pc + w + codeSize skip + codeSize dest = size ∧ dest.all Instr.valid = true ∧
        Loaded mem (a + codeSize skip) (wordsOf dest) := by
    intro skip dest pc w len valid a load
    rw [size_append] at len
    rw [List.all_append, Bool.and_eq_true] at valid
    exact ⟨by omega, valid.2, (loaded_appendCode.mp load).2⟩
  induction h with
  | fall done =>
    intro t k count len _ _ tpc ap fp run
    exact finish count done (by rw [tpc, ← len]; rfl) ap fp run
  | assert _ ih =>
    intro t k count len valid load tpc ap fp run
    obtain ⟨v, m, rfl, ⟨⟨x, hx, hr⟩, vpc, va, vf⟩, run, len, valid, load⟩ :=
      first len valid load tpc run
    exact ih ⟨x, (CellRef.read_back ap fp _).trans hx, (ResOperand.eval_back ap fp _).trans hr⟩
      (by omega) len valid (vpc ▸ load) (by rw [vpc, tpc, Nat.add_assoc])
      (by rw [va, ap, Nat.add_assoc]) (vf.trans fp) run
  | reserve small _ ih =>
    intro t k count len valid load tpc ap fp run
    obtain ⟨v, m, rfl, ⟨_, imm, vpc, va, vf⟩, run, len, valid, load⟩ :=
      first len valid load tpc run
    cases imm
    rw [apAdd_small (by omega) (by omega) (by omega)] at va
    exact ih (by omega) len valid (vpc ▸ load) (by rw [vpc, tpc, Nat.add_assoc]; rfl)
      (by omega) (vf.trans fp) run
  | jump skip split dist far small _ ih =>
    intro t k count len valid load tpc ap fp run
    subst split
    obtain ⟨v, m, rfl, ⟨x, hx, vpc, va, vf⟩, run, len, valid, load⟩ :=
      first len valid load tpc run
    cases ((DerefOrImm.eval_back ap fp _).symm.trans dist).symm.trans hx
    obtain ⟨len, valid, load⟩ := land len valid load
    simp only [jumpTarget, ite_true] at vpc
    rw [relJump_small (by omega) (by omega) (by omega)] at vpc
    exact ih (by omega) len valid
      (by rwa [vpc, far, ← Int.natCast_add, Int.toNat_natCast, ← Nat.add_assoc])
      (by omega) (by rw [va, ap, Nat.add_assoc]) (vf.trans fp) run
  | leave done =>
    intro t k count len valid load tpc ap fp run
    obtain ⟨v, m, rfl, ⟨_, imm, vpc, va, vf⟩, run, -⟩ := first len valid load tpc run
    cases imm
    exact finish (by omega) done (by rw [vpc, tpc]; rfl) (by rw [va, ap, Nat.add_assoc])
      (vf.trans fp) run
  | test skip split far small _ _ ihz ihn =>
    intro t k count len valid load tpc ap fp run
    subst split
    obtain ⟨v, m, rfl, ⟨x, hx, zero, nonzero, va, vf⟩, run, len, valid, load⟩ :=
      first len valid load tpc run
    rw [← CellRef.read_back ap fp] at hx
    by_cases z : x = 0
    · have vpc := zero z
      exact ihz (z ▸ hx) (by omega) len valid (vpc ▸ load)
        (by rw [vpc, tpc, Nat.add_assoc]; rfl) (by rw [va, ap, Nat.add_assoc]) (vf.trans fp) run
    · obtain ⟨_, imm, vpc⟩ := nonzero z
      cases imm
      obtain ⟨len, valid, load⟩ := land len valid load
      rw [relJump_small (by omega) (by omega) (by omega)] at vpc
      have pos : v.pc = t.pc + 2 + codeSize skip := by omega
      exact ihn x hx z (by omega) len valid (pos ▸ load)
        (by omega) (by rw [va, ap, Nat.add_assoc]) (vf.trans fp) run
  | testLeave _ done ih =>
    intro t k count len valid load tpc ap fp run
    obtain ⟨v, m, rfl, ⟨x, hx, zero, nonzero, va, vf⟩, run, len, valid, load⟩ :=
      first len valid load tpc run
    rw [← CellRef.read_back ap fp] at hx
    by_cases z : x = 0
    · have vpc := zero z
      exact ih (z ▸ hx) (by omega) len valid (vpc ▸ load)
        (by rw [vpc, tpc, Nat.add_assoc]; rfl) (by rw [va, ap, Nat.add_assoc]) (vf.trans fp) run
    · obtain ⟨_, imm, vpc⟩ := nonzero z
      cases imm
      exact finish (by omega) (done x hx z) (by rw [vpc, tpc]; rfl)
        (by rw [va, ap, Nat.add_assoc]) (vf.trans fp) run

end Follow

/-! ## Implementations -/

/-- Open the hypothesis that a specialised implementation exists: the shape of its inputs, the cells
that they name, and the side conditions. -/
macro "unfold_impl " f:ident " at " h:ident " with " p:Lean.Parser.Tactic.rcasesPatMed : tactic => `(tactic| (
  unfold $f at $h:ident
  split at $h:ident
  rotate_left
  · cases $h:ident
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq] at $h:ident
  obtain $p := $h:ident))

/-- The ways in which an implementation may leave its code: through a branch with its declared `ap`
change and steps, with outputs that the relation allows. -/
def Compiled.Leaves (c : Compiled) (sem : LibfuncSem) (mem : Memory) (s : Registers)
    (vs : List Value) (e : Exit) (d n : Nat) : Prop :=
  ∃ b br, c.branches[b]? = some br ∧ (∀ pc, br.exit.pc pc c.size = e.pc pc c.size) ∧
    br.apChange = d ∧ br.steps.eval mem s = n ∧ Result mem s sem b vs (br.outs.map (List.map (CellExpr.back d)))

/-- Leaving through a branch whose outputs were named from the entry and then shifted. -/
theorem Compiled.leaves {c : Compiled} {sem : LibfuncSem} {mem : Memory} {s : Registers}
    {vs : List Value} {e : Exit} {d n : Nat} (b : Nat) {steps : StepCount} {outs : List RefExpr}
    (branch : c.branches[b]? = some ⟨e, d, steps, outs.map (RefExpr.shift d)⟩)
    (len : steps.eval mem s = n) (result : Result mem s sem b vs outs) : c.Leaves sem mem s vs e d n :=
  ⟨b, _, branch, fun _ => rfl, rfl, len, by rw [back_shift_refs]; exact result⟩

/-- Leaving through a branch that has not moved `ap`. -/
theorem Compiled.leaves_unmoved {c : Compiled} {sem : LibfuncSem} {mem : Memory} {s : Registers}
    {vs : List Value} {e : Exit} {n : Nat} (b : Nat) {steps : StepCount} {outs : List RefExpr}
    (branch : c.branches[b]? = some ⟨e, 0, steps, outs⟩)
    (len : steps.eval mem s = n) (result : Result mem s sem b vs outs) : c.Leaves sem mem s vs e 0 n :=
  have ⟨ws, hws, rel⟩ := result
  ⟨b, _, branch, fun _ => rfl, rfl, len, ws, (evalRefs_back (t := s) rfl rfl outs).trans hws, rel⟩

/-- Two jumps from different places to the same target are the same way to leave. -/
theorem Compiled.Leaves.from {c : Compiled} {sem : LibfuncSem} {mem : Memory} {s : Registers}
    {vs : List Value} {d n i j : Nat} {T U : Int} (left : c.Leaves sem mem s vs (.jump i T) d n)
    (same : i + T = j + U := by omega) : c.Leaves sem mem s vs (.jump j U) d n :=
  have ⟨b, br, hb, exit, rest⟩ := left
  ⟨b, br, hb, fun pc => (exit pc).trans (by
    simp only [Exit.pc, Felt.val_ofInt, PRIME_eq]
    omega), rest⟩

/-- **A proof that follows the code of an implementation is a refinement**, for one run. -/
theorem Compiled.Setting.follow {c : Compiled} {sem : LibfuncSem} {ins : List RefExpr} {mem : Memory}
    {s t : Registers} {n : Nat} {vs : List Value} (hs : c.Setting sem ins mem s vs)
    (valid : c.code.all Instr.valid = true)
    (h : Follow mem s (c.Leaves sem mem s vs) 0 0 0 c.code)
    (run : RunIn mem (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    ∃ b outs, c.Outcome sem mem s t n vs b outs := by
  obtain ⟨e, d, ⟨b, br, hb, same, rfl, len, ws, hws, rel⟩, pc, ap, fp⟩ := h.run hs.pcBound hs.apBound
    (by rintro _ _ _ ⟨b, br, hb, same, -⟩; rw [← same]
        exact hs.exitsOutside br (List.mem_of_getElem? hb))
    exit (Nat.zero_add _) (Nat.zero_add _) valid hs.loaded rfl rfl rfl run
  exact ⟨b, ws, br, hb, pc.trans (same _).symm, ap, fp, len.symm,
    (evalRefs_back ap fp _).symm.trans hws, rel⟩

/-- **A proof that follows the code of an implementation is a refinement.** -/
theorem Follow.implements {c : Compiled} {sem : HeapSem} {ins : List RefExpr}
    (valid : c.code.all Instr.valid = true)
    (h : ∀ mem s vs, Entry mem s (sem mem) ins vs c.rcBase (c.rcUses.eval mem s) →
      Follow mem s (c.Leaves (sem mem) mem s vs) 0 0 0 c.code) : c.ImplementsH sem ins :=
  fun mem s _ _ vs hs run exit => hs.follow valid (h mem s vs hs.entry) run exit

end HairyCairoSpec.Refine
