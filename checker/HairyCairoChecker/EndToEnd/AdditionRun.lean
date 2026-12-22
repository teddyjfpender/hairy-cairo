import HairyCairoSpec.EndToEnd.Direct
import HairyCairoChecker.Source.CompiledAdd

/-!
# An accepted run of compiled unsigned addition

For the two code shapes of `uN_overflowing_add` this module builds a memory at every legal placement
and runs the code in it. It is the provability half of the claim in `EndToEnd/Addition`.
-/

namespace HairyCairoChecker.EndToEnd.Addition

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.EndToEnd
open HairyCairoChecker.Source

/-- Control flow of the two code shapes. -/
def bounds (wide : Bool) : Bounds :=
  if wide then ⟨23, [16, 22], 5, 6, [(-5, 0)]⟩ else ⟨24, [17, 23], 5, 6, [(-5, 0)]⟩

private def tail (off bit : Int) : List Instr :=
  [⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -5⟩ (.imm 1)), true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, off⟩), true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.imm bit), true⟩, retInstr]

private def program (n : Nat) (wide : Bool) : List Instr :=
  (if wide then u128AddCode ⟨.fp, -5⟩ 0 ⟨.fp, -4⟩ ⟨.fp, -3⟩ 17 ++ [⟨.addAp (.imm 1), false⟩] ++
      tail (-3) 0
    else smallAddCode n ⟨.fp, -5⟩ 0 ⟨.fp, -4⟩ ⟨.fp, -3⟩ 18 ++ tail (-2) 0) ++ tail (-2) 1

private theorem words_eq (n : Nat) (wide : Bool) :
    CompiledAdd.words n wide = wordsOf (program n wide) := rfl

variable {n : Nat} {wide : Bool} {l : Placement} {P x y rc : Felt} {F : List Felt}

/-- The honest memory: a frame of six cells and one checked cell. -/
abbrev memory (n : Nat) (wide : Bool) (l : Placement) (P x y rc : Felt) (F : List Felt) : Memory :=
  image (CompiledAdd.words n wide) l [P, x, y] F [rc]

/-- A placement with three arguments and six free stack cells. -/
abbrev Legal (n : Nat) (wide : Bool) (l : Placement) : Prop :=
  l.Legal (CompiledAdd.words n wide).length 3 6

-- One instruction of the program.
private theorem hop (legal : Legal n wide l) {o d : Nat} {t : Registers} (j : Nat)
    (h : j < (program n wide).length) (valid : (program n wide)[j].valid = true)
    (plain : (program n wide)[j].plain = true) (at_ : o = codeSize ((program n wide).take j))
    (sem : (program n wide)[j].Sem (memory n wide l P x y rc F) ⟨l.base + o, l.fp + d, l.fp⟩ t) :
    Step (memory n wide l P x y rc F) ⟨l.base + o, l.fp + d, l.fp⟩ t := by
  have := legal.above
  subst at_
  refine Instr.step_of_sem valid ?_ plain (fun _ => rfl) (by simp only; omega) sem
  exact Ownership.loaded_at (words_eq n wide ▸ image_code) j h

-- An operand in the frame, counted from the first argument.
private theorem cell (legal : Legal n wide l) (len : F.length = 6) {o d : Nat} {c : CellRef}
    (k : Nat) (h : k < 11)
    (at_ : (match c.register with | .ap => (d : Int) | .fp => 0) + c.offset + 2 + 3 = k) :
    c.read (memory n wide l P x y rc F) ⟨l.base + o, l.fp + d, l.fp⟩ =
      ([P, x, y] ++ [Felt.ofNat' l.saved, Felt.ofNat' l.halt] ++ F)[k]? :=
  image_read (args := [P, x, y]) (room := 6) legal k
    (by simp only [List.length_cons, List.length_nil]; omega) at_

private theorem small : (2 : Nat) ^ 64 < PRIME := by rw [PRIME_eq]; decide

private theorem cursor (legal : Legal n wide l) : (Felt.ofNat' l.cursor).val = l.cursor := by
  have := legal.small
  have := small
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]

-- The checked cell through the pointer argument.
private theorem checked (legal : Legal n wide l) (len : F.length = 6) {o d : Nat} :
    ResOperand.eval (memory n wide l (Felt.ofNat' l.cursor) x y rc F)
      ⟨l.base + o, l.fp + d, l.fp⟩ (.doubleDeref ⟨.fp, -5⟩ 0) = some rc := by
  simp only [ResOperand.eval]
  rw [cell legal len 0 (by decide) rfl]
  simp only [List.cons_append, List.getElem?_cons_zero, Option.bind_some]
  rw [cursor legal, addr_eq (by omega), Option.bind_some]
  exact image_checked (args := [_, x, y]) (room := 6) legal (Nat.le_of_eq len) 0

private theorem jump (legal : Legal n wide l) {o k : Nat} {v : Int} (hv : (Felt.ofInt v).val = k)
    (h : o + k < 64) : (l.base + o + (Felt.ofInt v).val) % PRIME = l.base + (o + k) := by
  have := legal.code
  have := small
  rw [hv, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]

private theorem inside {o d : Nat} (h : o < (bounds wide).size ∧ o ∉ (bounds wide).rets) :
    (bounds wide).Inside l.base l.fp ⟨l.base + o, l.fp + d, l.fp⟩ := by
  refine ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left h.1 _⟩, fun g => h.2 ?_⟩
  have := g.1
  simp only [Nat.add_sub_cancel_left] at this
  exact this

private theorem plus {m : Memory} {s : Registers} {a : CellRef} {b : DerefOrImm} {u v : Felt}
    (h : a.read m s = some u) (g : b.eval m s = some v) :
    ResOperand.eval m s (.binOp .add a b) = some (u + v) := by
  simp only [ResOperand.eval, h, g, Option.bind_some, Option.map_some, Operation.apply]

-- The sum of the operands.
private theorem both (legal : Legal n wide l) (len : F.length = 6) {o d : Nat} :
    ResOperand.eval (memory n wide l P x y rc F) ⟨l.base + o, l.fp + d, l.fp⟩
      (.binOp .add ⟨.fp, -4⟩ (.deref ⟨.fp, -3⟩)) = some (x + y) :=
  plus ((cell legal len 1 (by decide) rfl).trans rfl) ((cell legal len 2 (by decide) rfl).trans rfl)

/-- An index into the program. -/
local macro "lt" : term => `(Nat.le_of_ble_eq_true rfl)

/-- A read of the `k`-th frame cell. -/
local macro "at" k:num : term => `((cell (by assumption) rfl $k (by decide) rfl).trans rfl)

/-- One step to word `o` with `d` cells pushed, by instruction `j`. -/
local macro "go" j:num o:num d:num t:term : tactic =>
  `(tactic| refine RunS.step (inside (by decide)) (t := ⟨_ + $o, _ + $d, _⟩)
      (hop (by assumption) $j lt rfl rfl rfl $t) ?_)

/-- The state before `ret`. -/
abbrev stop (l : Placement) (o : Nat) : Registers := ⟨l.base + o, l.fp + 6, l.fp⟩

/-- The start of a run at the first word. -/
abbrev begin (l : Placement) : Registers := ⟨l.base + 0, l.fp + 0, l.fp⟩

/-- Fewer than 128 bits, without a carry. -/
theorem narrow (legal : Legal n false l) {z : Felt} (sum : x + y = z)
    (range : rc = z + Felt.ofInt (2 ^ 128 - (n : Int))) :
    RunS (memory n false l (Felt.ofNat' l.cursor) x y rc
      [1, rc, z, Felt.ofNat' l.cursor + 1, z, 0]) ((bounds false).Inside l.base l.fp) 7
      (begin l) (stop l 17) := by
  go 0 8 1 ⟨1, at 5, fun h => absurd h (by decide), fun _ => ⟨_, rfl, (jump (k := 8) legal
    (by decide) (by decide)).symm⟩, rfl, rfl⟩
  go 5 9 2 ⟨⟨z, at 7, (both legal rfl).trans (congrArg some sum)⟩, rfl, rfl, rfl⟩
  go 6 11 3 ⟨⟨rc, at 6, (plus (at 7) rfl).trans (congrArg some range.symm)⟩, rfl, rfl, rfl⟩
  go 7 12 3 ⟨⟨rc, at 6, checked legal rfl⟩, rfl, rfl, rfl⟩
  go 8 14 4 ⟨⟨_, at 8, plus (at 0) rfl⟩, rfl, rfl, rfl⟩
  go 9 15 5 ⟨⟨z, at 9, at 7⟩, rfl, rfl, rfl⟩
  go 10 17 6 ⟨⟨0, at 10, rfl⟩, rfl, rfl, rfl⟩
  exact .done _

/-- Fewer than 128 bits, with a carry. -/
theorem narrow_carry (legal : Legal n false l) {z : Felt} (wrap : z + Felt.ofInt n = x + y) :
    RunS (memory n false l (Felt.ofNat' l.cursor) x y z
      [0, x + y, z, Felt.ofNat' l.cursor + 1, z, 1]) ((bounds false).Inside l.base l.fp) 8
      (begin l) (stop l 23) := by
  go 0 2 1 ⟨0, at 5, fun _ => rfl, fun h => absurd rfl h, rfl, rfl⟩
  go 1 3 2 ⟨⟨x + y, at 6, both legal rfl⟩, rfl, rfl, rfl⟩
  go 2 5 3 ⟨⟨x + y, at 6, (plus (at 7) rfl).trans (congrArg some wrap)⟩, rfl, rfl, rfl⟩
  go 3 6 3 ⟨⟨z, at 7, checked legal rfl⟩, rfl, rfl, rfl⟩
  go 4 18 3 ⟨_, rfl, (jump (k := 12) legal (by decide) (by decide)).symm, rfl, rfl⟩
  go 12 20 4 ⟨⟨_, at 8, plus (at 0) rfl⟩, rfl, rfl, rfl⟩
  go 13 21 5 ⟨⟨z, at 9, at 7⟩, rfl, rfl, rfl⟩
  go 14 23 6 ⟨⟨1, at 10, rfl⟩, rfl, rfl, rfl⟩
  exact .done _

/-- 128 bits, without a carry. -/
theorem full (legal : Legal n true l) {z : Felt} (sum : x + y = z) :
    RunS (memory n true l (Felt.ofNat' l.cursor) x y z
      [1, z, 0, Felt.ofNat' l.cursor + 1, z, 0]) ((bounds true).Inside l.base l.fp) 7
      (begin l) (stop l 16) := by
  go 0 1 1 ⟨⟨z, at 6, (both legal rfl).trans (congrArg some sum)⟩, rfl, rfl, rfl⟩
  go 1 8 2 ⟨1, at 5, fun h => absurd h (by decide), fun _ => ⟨_, rfl, (jump (k := 7) legal
    (by decide) (by decide)).symm⟩, rfl, rfl⟩
  go 5 9 2 ⟨⟨z, at 6, checked legal rfl⟩, rfl, rfl, rfl⟩
  go 6 11 3 ⟨_, rfl, rfl, by
    have := legal.stack
    have := legal.small
    have := small
    rw [show (Felt.ofInt 1).val = 1 by decide]
    change l.fp + 3 = (l.fp + 2 + 1) % PRIME
    rw [Nat.mod_eq_of_lt (by omega)], rfl⟩
  go 7 13 4 ⟨⟨_, at 8, plus (at 0) rfl⟩, rfl, rfl, rfl⟩
  go 8 14 5 ⟨⟨z, at 9, at 6⟩, rfl, rfl, rfl⟩
  go 9 16 6 ⟨⟨0, at 10, rfl⟩, rfl, rfl, rfl⟩
  exact .done _

/-- 128 bits, with a carry. -/
theorem full_carry (legal : Legal n true l) {z : Felt} (wrap : z + Felt.ofInt (2 ^ 128) = x + y) :
    RunS (memory n true l (Felt.ofNat' l.cursor) x y z
      [0, x + y, z, Felt.ofNat' l.cursor + 1, z, 1]) ((bounds true).Inside l.base l.fp) 8
      (begin l) (stop l 22) := by
  go 0 1 1 ⟨⟨x + y, at 6, both legal rfl⟩, rfl, rfl, rfl⟩
  go 1 3 2 ⟨0, at 5, fun _ => rfl, fun h => absurd rfl h, rfl, rfl⟩
  go 2 5 3 ⟨⟨x + y, at 6, (plus (at 7) rfl).trans (congrArg some wrap)⟩, rfl, rfl, rfl⟩
  go 3 6 3 ⟨⟨z, at 7, checked legal rfl⟩, rfl, rfl, rfl⟩
  go 4 17 3 ⟨_, rfl, (jump (k := 11) legal (by decide) (by decide)).symm, rfl, rfl⟩
  go 11 19 4 ⟨⟨_, at 8, plus (at 0) rfl⟩, rfl, rfl, rfl⟩
  go 12 20 5 ⟨⟨z, at 9, at 7⟩, rfl, rfl, rfl⟩
  go 13 22 6 ⟨⟨1, at 10, rfl⟩, rfl, rfl, rfl⟩
  exact .done _

private theorem three {m : Memory} {s : Registers} {u v w : Felt}
    (a : CellRef.read m s ⟨.ap, -3⟩ = some u) (b : CellRef.read m s ⟨.ap, -2⟩ = some v)
    (c : CellRef.read m s ⟨.ap, -1⟩ = some w) : (stackRef 3).eval m s = some [u, v, w] := by
  change ([CellExpr.deref ⟨.ap, -3⟩, .deref ⟨.ap, -2⟩, .deref ⟨.ap, -1⟩].mapM
    (CellExpr.eval m s)) = _
  simp only [List.mapM_cons, List.mapM_nil, CellExpr.eval, a, b, c]
  rfl

/-- The cells returned to the caller, by the final `ap` alone. -/
theorem returned {q z b f g h : Felt} (legal : Legal n wide l) (pc fp : Nat) :
    (stackRef 3).eval (memory n wide l P x y rc [f, g, h, q, z, b]) ⟨pc, l.fp + 6, fp⟩ =
      some [q, z, b] := by
  have u : CellRef.read (memory n wide l P x y rc [f, g, h, q, z, b])
      ⟨l.base + 0, l.fp + 6, l.fp⟩ ⟨.ap, -3⟩ = some q := at 8
  have v : CellRef.read (memory n wide l P x y rc [f, g, h, q, z, b])
      ⟨l.base + 0, l.fp + 6, l.fp⟩ ⟨.ap, -2⟩ = some z := at 9
  have w : CellRef.read (memory n wide l P x y rc [f, g, h, q, z, b])
      ⟨l.base + 0, l.fp + 6, l.fp⟩ ⟨.ap, -1⟩ = some b := at 10
  generalize memory n wide l P x y rc [f, g, h, q, z, b] = m at *
  have k := three u v w
  have e := stackRef_eval_ap (mem := m) (s := ⟨l.base + 0, l.fp + 6, l.fp⟩)
    (t := ⟨pc, l.fp + 6, fp⟩) rfl 3
  exact e.trans k

/-- The honest memory keeps the range-check rule. -/
theorem ranged {q z b f g h : Felt} (legal : Legal n wide l) (small : rc.val < 2 ^ 128)
    (next : q = Felt.ofNat' l.cursor + 1) (o : Nat) :
    RangeRule (memory n wide l (Felt.ofNat' l.cursor) x y rc [f, g, h, q, z, b])
      (some (⟨.fp, -5⟩, 3)) ⟨l.base + o, l.fp, l.fp⟩ ⟨l.halt, l.fp + 6, l.saved⟩ := by
  have bound := legal.small
  have big := Addition.small
  have one : (Felt.ofNat' l.cursor + 1).val = l.cursor + 1 := by
    have : (1 : Felt).val = 1 := by decide
    rw [Felt.val_add_of_lt (by rw [cursor legal, this]; omega), cursor legal, this]
  intro c k eq
  cases eq
  refine ⟨Felt.ofNat' l.cursor, (cell (d := 0) legal rfl 0 (by decide) rfl).trans rfl,
    by rw [cursor legal]; omega, fun Q hQ => ?_⟩
  have : Q = q := Option.some.inj (hQ.symm.trans
    ((cell (o := 0) (d := 6) (c := ⟨.ap, -3⟩) legal rfl 8 (by decide) rfl).trans rfl))
  rw [this, next, cursor legal, one]
  refine ⟨Nat.le_succ _, by omega, fun a lo hi v hv => ?_⟩
  have : a = l.cursor + 0 := by omega
  rw [this] at hv
  have hv := (image_checked (args := [_, x, y]) (locals := [f, g, h, _, z, b]) (room := 6) legal
    (Nat.le_refl 6) 0).symm.trans hv
  cases hv
  exact small

end HairyCairoChecker.EndToEnd.Addition
