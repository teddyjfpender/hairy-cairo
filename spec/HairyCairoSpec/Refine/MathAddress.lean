import HairyCairoSpec.Math.Address
import HairyCairoSpec.Refine.MathNarrowing
import HairyCairoSpec.Refine.Libfuncs.Interval
import HairyCairoSpec.Refine.Libfuncs.Locals

/-! # Actual 251-bit checked address conversions

The two nominal types share this physical proof. Each arm uses all
three range-check columns in the stated order. The split may admit
different witnesses. Every admitted witness reconstructs the same input,
forces the same arm and returns the same output cells.
-/

namespace HairyCairoSpec.Refine.MathAddress

open Casm Sierra MathUnsigned Math.Address MathNarrowing
open Math.Narrowing (branch)
open LocalWitness (pointer)

/-- RC at FP−4, field input at FP−3. -/
def refs : List RefExpr := [[.deref ⟨.fp,-4⟩], [.deref ⟨.fp,-3⟩]]

private def choice := wideInterval ⟨.fp,-4⟩ 0 ⟨.fp,-3⟩ limit

/-- The actual assembly, including the second arm's relative displacement. -/
def compiled : Compiled :=
  ⟨choice.code 28, [choice.success, choice.failure 28], 3, some (⟨.fp,-4⟩,0)⟩

set_option maxRecDepth 4096 in
theorem build : wideIntervalImpl limit 28 refs = some compiled := by decide +kernel

/-- Exact RC-cell observations, without imposing an arbitrary canonical split. -/
def columns : Columns := fun mem p x =>
  ∃ a b c, mem p.val = some a ∧ mem (p.val+1) = some b ∧ mem (p.val+2) = some c ∧
    accepts PRIME x.val (branch limit x.val) [a.val,b.val,c.val]

private theorem bias {n : Nat} (bound : n < 2^128) :
    (Felt.ofInt (2^128 - (n : Int))).val = 2^128 - n := by
  have := two_pow_251_lt_PRIME
  rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
  omega

/-- Extract all three values from the actual memory. Recover the ordinary
product before reducing it modulo PRIME. -/
theorem split_read {mem : Memory} {s : Registers} {sem : LibfuncSem} {ins : List RefExpr}
    {vs : List Sierra.Value} {rc a : CellRef} {bound : Nat} {p v : Felt}
    (fit : bound ≤ PRIME) (e : Entry mem s sem ins vs (some (rc,0)) 3)
    (hp : rc.read mem s = some p) (hv : a.read mem s = some v)
    (checks : (splitOne rc 0 a bound).Holds mem s) :
    ∃ hi lo z, mem p.val = some hi ∧ mem (p.val+1) = some lo ∧ mem (p.val+2) = some z ∧
      Split bound v.val hi.val lo.val z.val := by
  obtain ⟨hi, hhi⟩ := read_tmp s 0 e.total
  obtain ⟨lo, hlo⟩ := read_tmp s 1 e.total
  obtain ⟨mul, sum, ra, rb, add, rz, _⟩ := checks
  have hz := read_plus add hlo rfl
  have high := check_bound e hp ra hhi
  have low := check_bound e hp rb hlo
  have shift := check_bound e hp rz hz
  have rem : bound % top < 2^128 :=
    Nat.lt_trans (Nat.mod_lt bound (by decide : 0 < top)) (by decide)
  have ha : hi.val ≤ top := Nat.le_pred_of_lt high
  have hb : lo.val < bound % top := shifted_bound (Nat.le_of_lt rem) low shift
  have exactValue : v = hi * Felt.ofInt (bound / top : Nat) + lo :=
    Option.some.inj (hv.symm.trans (read_plus sum (read_times mul hhi rfl) hlo))
  have small : hi.val * (bound / top) + lo.val < bound := by
    have h := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (bound / top) ha) hb
    rwa [Nat.div_add_mod] at h
  have coeff : bound / top < PRIME := by
    have h := Nat.div_lt_self (Nat.lt_of_le_of_lt (Nat.zero_le _) small) (by decide : 1 < top)
    exact Nat.lt_of_lt_of_le h fit
  refine ⟨hi, lo, _, read_atPtr ra hp hhi, read_atPtr rb hp hlo, read_atPtr rz hp hz,
    ha, hb, ?_, ?_, shift⟩
  · rw [exactValue, Felt.val_add, Felt.val_mul, Felt.ofInt_natCast, Felt.val_ofNat',
      Nat.mod_eq_of_lt coeff, Nat.mod_eq_of_lt (show hi.val * (bound / top) < PRIME by omega),
      Nat.mod_eq_of_lt (by omega)]
  · have prime := two_pow_251_lt_PRIME
    change (lo + Felt.ofInt (2^128 - (bound % top : Nat) : Int)).val = _
    rw [Felt.val_add_of_lt (by rw [bias rem]; omega), bias rem]

private theorem residue {x : Felt} (fit : (x - Felt.ofInt limit).val < PRIME - limit) :
    limit ≤ x.val ∧ (x - Felt.ofInt limit).val = x.val - limit := by
  have prime : limit < PRIME := two_pow_251_lt_PRIME
  have original := x.isLt
  rw [Felt.val_sub, Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt prime] at fit ⊢
  simp only [PRIME_eq] at original prime fit ⊢
  omega

/-- Both zero and nonzero selectors must independently justify the
chosen arm with genuine range-check words. -/
theorem observation :
    compiled.ImplementsH (observed (intoInterval 0 limit 3 3) limit 3 columns) refs := by
  have bridge : choice.build 28 (some (⟨.fp,-4⟩,0)) 3 = some compiled := build
  apply Choice.sound bridge
  intro mem s vs e _ _ _
  obtain ⟨p, vs, hp, h, rfl⟩ := inputCell (c := ⟨.fp,-4⟩) rfl e.inputs
  obtain ⟨x, _, hx, tail, rfl⟩ := inputCell (c := ⟨.fp,-3⟩) rfl h
  cases tail
  have next : (advance ⟨.fp,-4⟩ 0 3).eval mem s = some [p + Felt.ofNat' 3] := by
    rw [eval_advance _ _ hp, show Felt.ofInt (0 : Nat) = 0 by rfl, Fin.add_zero]
  constructor
  · intro _ checks
    obtain ⟨a,b,c,ha,hb,hc,split⟩ := split_read (bound := limit)
      (Nat.le_of_lt two_pow_251_lt_PRIME) e hp hx checks
    have test := bounded split
    refine ⟨[[p + Felt.ofNat' 3],[x]], ?_, p,x,rfl,?_, a,b,c,ha,hb,hc,?_⟩
    · simp [choice, wideInterval, evalRefs, next]
      simp [RefExpr.eval, CellExpr.eval, hx]
    · rw [answer_eq]; simp [branch, test]
    · simp only [accepts, decide_eq_true_eq, branch, test, ↓reduceIte]
      exact ⟨x.isLt, Or.inl ⟨trivial,split⟩⟩
  · intro _ checks
    obtain ⟨a,b,c,ha,hb,hc,split⟩ := split_read (bound := PRIME-limit)
      (Nat.sub_le ..) e hp (read_diff checks.1 hx rfl) checks.2
    obtain ⟨outside, exactValue⟩ := residue (x := x) (bounded split)
    have test := Nat.not_lt_of_le outside
    refine ⟨[[p + Felt.ofNat' 3]], ?_, p,x,rfl,?_, a,b,c,ha,hb,hc,?_⟩
    · simp [choice, wideInterval, evalRefs, next]
    · rw [answer_eq]; simp [branch, test]
    · rw [exactValue] at split
      simp only [accepts, decide_eq_true_eq, branch, test, ↓reduceIte]
      exact ⟨x.isLt, Or.inr ⟨trivial,outside,split⟩⟩

theorem allExits (p x : Felt) :
    AllExits compiled refs (intoInterval 0 limit 3 3) limit 3 columns p x :=
  all_of_observed fromField_exact observation

/-- The actual AP+4 comparison is zero exactly on the rejected interval,
for every untrusted witness satisfying the CPU and mandatory RC checks. -/
theorem flag {p x : Felt} {mem : Memory} {s t : Registers} {n : Nat}
    (entry : compiled.Setting (intoInterval 0 limit 3 3) refs mem s [[p],[x]])
    (run : RunIn mem (InRange s.pc compiled.size) n s t)
    (exit : ¬ InRange s.pc compiled.size t.pc) :
    ∃ f, mem (s.ap+4) = some f ∧ (f = 0 ↔ limit ≤ x.val) := by
  have actual := (allExits p x _ _ _ _ entry run exit).1
  rw [answer_eq] at actual
  have built : choice.build 28 (some (⟨.fp,-4⟩,0)) 3 = some compiled := build
  obtain ⟨f, read, state⟩ := selector built (by decide : 7 ≠ 9) entry run exit actual
  change CellRef.read mem s ⟨.ap,4⟩ = some f at read
  rw [read_ap _ _ _ (by omega), show ((s.ap : Int)+4).toNat = s.ap+4 by omega] at read
  exact ⟨f, read, state⟩

private def factor (bound : Nat) := Felt.ofInt (bound / top : Nat)
private def shift (bound : Nat) := Felt.ofInt (2^128 - (bound % top : Nat) : Int)

private theorem advice {bound : Nat} {v : Felt} (inside : v.val < bound) (small : bound < PRIME)
    (room : 0 < bound / top ∧ bound / top ≤ bound % top) :
    ∃ hi lo : Felt, hi.val < 2^128 ∧ lo.val < 2^128 ∧ (lo + shift bound).val < 2^128 ∧
      hi * factor bound + lo = v := by
  obtain ⟨a,b,c,ha,hb,eq,shifted,valid⟩ := exists_split inside room
  have prime := two_pow_251_lt_PRIME
  have max : top < 2^128 := by decide
  have rem : bound % top < 2^128 := Nat.lt_trans (Nat.mod_lt bound (by decide : 0 < top)) max
  have high : (Felt.ofNat' a).val = a := Nat.mod_eq_of_lt (by omega)
  have low : (Felt.ofNat' b).val = b := Nat.mod_eq_of_lt (by omega)
  refine ⟨Felt.ofNat' a, Felt.ofNat' b, by omega, by omega, ?_, ?_⟩
  · have h : (shift bound).val = 2^128 - bound % top := bias rem
    rw [Felt.val_add_of_lt (by omega)]
    omega
  · have lt : bound / top < PRIME := Nat.lt_of_le_of_lt (Nat.div_le_self ..) small
    have prod : a * (bound / top) < PRIME := by omega
    apply Fin.ext
    unfold factor
    rw [Felt.val_add, Felt.val_mul, high, low, Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt prod, ← eq, Nat.mod_eq_of_lt v.isLt]

private def header (pc : Fin 22) : Felt :=
  Felt.ofInt ((wordsOf compiled.code)[pc.val]'pc.isLt)

private def instr (i : Fin 15) : Instruction := (compiled.code[i.val]'i.isLt).repr.1

private theorem outside : ∀ br ∈ compiled.branches,
    ¬ InRange 0 compiled.size (br.exit.pc 0 compiled.size) := by
  intro br member
  change br ∈ [choice.success, choice.failure 28] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (by decide : ¬ InRange 0 22 22)
  · exact (by decide : ¬ InRange 0 22 28)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- All field elements, including the partial final quotient block, have
one explicit execution of the actual 22-word fragment. -/
theorem realized (x : Felt) :
    Realized compiled refs (intoInterval 0 limit 3 3) limit 3 columns x := by
  have prime : limit < PRIME := two_pow_251_lt_PRIME
  have short : (wordsOf compiled.code).length ≤ 64 := (by decide : 22 ≤ 64)
  have exactSem := fromField_exact (n := limit) (uses := 3) (p := pointer) (x := x)
  have all := allExits pointer x
  by_cases success : x.val < limit
  · obtain ⟨hi,lo,high,low,valid,reconstruct⟩ := advice success prime (by decide)
    let q := factor limit
    let d := shift limit
    refine realize [hi, lo, hi * q, lo + d, 1] [hi, lo, lo + d] exactSem all short outside rfl
      ⟨⟨.fp,-4⟩, rfl, rfl⟩ ?_ ?_
    · simpa [d] using And.intro high (And.intro low valid)
    refine ⟨⟨22,76,68⟩, 7, ?_, (by decide : ¬ InRange 0 22 22)⟩
    change RunIn _ (InRange 0 22) _ _ _
    refine .step (t := ⟨14,72,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 0) (i := instr 0)
        (o := ⟨1, 0, Felt.ofInt 14, none⟩) (dstA := 75) (op0A := 67) (op1A := 1)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨16,73,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 14) (i := instr 9)
        (o := ⟨hi * q, hi, q, some (hi * q)⟩) (dstA := 73) (op0A := 71) (op1A := 15)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨17,74,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 16) (i := instr 10)
        (o := ⟨x, hi * q, lo, some (hi * q + lo)⟩) (dstA := 65) (op0A := 73) (op1A := 72)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some reconstruct) rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨18,75,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 17) (i := instr 11)
        (o := ⟨hi, pointer, hi, some hi⟩) (dstA := 71) (op0A := 64) (op1A := 128)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨19,76,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 18) (i := instr 12)
        (o := ⟨lo, pointer, lo, some lo⟩) (dstA := 72) (op0A := 64) (op1A := 129)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨21,76,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 19) (i := instr 13)
        (o := ⟨lo + d, lo, d, some (lo + d)⟩) (dstA := 74) (op0A := 72) (op1A := 20)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨22,76,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 21) (i := instr 14)
        (o := ⟨lo + d, pointer, lo + d, some (lo + d)⟩) (dstA := 74) (op0A := 64) (op1A := 130)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    exact .done _
  · let v := Felt.ofNat' (x.val - limit)
    let k := Felt.ofInt limit
    have original := x.isLt
    have value : v.val = x.val - limit := Nat.mod_eq_of_lt (by omega)
    have restore : v + k = x := by
      have offset : k.val = limit := by
        unfold k
        rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt prime]
      apply Fin.ext
      rw [Felt.val_add_of_lt (by omega)]
      omega
    obtain ⟨hi,lo,high,low,valid,reconstruct⟩ := advice (v := v) (bound := PRIME-limit)
      (by omega) (by decide) (by decide)
    let q := factor (PRIME-limit)
    let d := shift (PRIME-limit)
    refine realize [hi, lo, hi * q, lo + d, 0, v] [hi, lo, lo + d] exactSem all short outside rfl
      ⟨⟨.fp,-4⟩, rfl, rfl⟩ ?_ ?_
    · simpa [d] using And.intro high (And.intro low valid)
    refine ⟨⟨28,77,68⟩, 9, ?_, (by decide : ¬ InRange 0 22 28)⟩
    change RunIn _ (InRange 0 22) _ _ _
    refine .step (t := ⟨2,72,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 0) (i := instr 0)
        (o := ⟨0, 0, Felt.ofInt 14, none⟩) (dstA := 75) (op0A := 67) (op1A := 1)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨4,73,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 2) (i := instr 1)
        (o := ⟨x, v, k, some (v + k)⟩) (dstA := 65) (op0A := 76) (op1A := 3)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some restore) rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨6,74,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 4) (i := instr 2)
        (o := ⟨hi * q, hi, q, some (hi * q)⟩) (dstA := 73) (op0A := 71) (op1A := 5)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨7,75,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 6) (i := instr 3)
        (o := ⟨v, hi * q, lo, some (hi * q + lo)⟩) (dstA := 76) (op0A := 73) (op1A := 72)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some reconstruct) rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨8,76,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 7) (i := instr 4)
        (o := ⟨hi, pointer, hi, some hi⟩) (dstA := 71) (op0A := 64) (op1A := 128)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨9,77,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 8) (i := instr 5)
        (o := ⟨lo, pointer, lo, some lo⟩) (dstA := 72) (op0A := 64) (op1A := 129)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨11,77,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 9) (i := instr 6)
        (o := ⟨lo + d, lo, d, some (lo + d)⟩) (dstA := 74) (op0A := 72) (op1A := 10)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨12,77,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 11) (i := instr 7)
        (o := ⟨lo + d, pointer, lo + d, some (lo + d)⟩) (dstA := 74) (op0A := 64) (op1A := 130)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨28,77,68⟩) (by decide) ?_ ?_
    · refine Step.mk (w := header 12) (i := instr 8)
        (o := ⟨0, 0, Felt.ofInt 16, some (Felt.ofInt 16)⟩) (dstA := 67) (op0A := 67) (op1A := 13)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    exact .done _

/-- An address from the successful field cast or an admitted raw literal. -/
inductive Placement where
  /-- The original input cell retained by the checked cast. -/
  | parameter
  /-- The exact deferred natural supplied by the producer. -/
  | literal (value : Nat)
  deriving DecidableEq, Repr

/-- The expression must be the one physically supplied by the producer. -/
def Placement.ref : Placement → RefExpr
  | .parameter => [.deref ⟨.fp,-3⟩]
  | .literal n => [.imm n]

/-- A concrete literal has only one possible value. -/
def Admitted (l : Placement) (x : Nat) : Prop :=
  x < limit ∧ match l with
  | .parameter => True
  | .literal n => x = n

instance (l : Placement) (x : Nat) : Decidable (Admitted l x) := by
  cases l <;> unfold Admitted <;> infer_instance

/-- No instruction is emitted or needed to read the address as a field element. -/
def projection (l : Placement) : Compiled :=
  ⟨[],[⟨.fallthrough,0,0,[l.ref]⟩],0,none⟩

/-- All runs of this exact input expression give the sole possible result. -/
def Preserved (l : Placement) (x : Nat) : Prop :=
  let c := projection l
  let xs := [[Felt.ofNat' x]]
  embed x = some x ∧ (Felt.ofNat' x).val = x ∧ Exact passthrough xs ⟨0,xs⟩ ∧
    ∀ mem s t n, c.Setting passthrough [l.ref] mem s xs →
      RunIn mem (InRange s.pc c.size) n s t → ¬ InRange s.pc c.size t.pc →
      n = 0 ∧ t = s ∧ c.Outcome passthrough mem s t n xs 0 xs

/-- The actual expression admits that zero-step run in a concrete frame. -/
def Projected (l : Placement) (x : Nat) : Prop :=
  let c := projection l
  let xs := [[Felt.ofNat' x]]
  ∃ mem, c.Setting passthrough [l.ref] mem start xs ∧
    RunIn mem (InRange 0 c.size) 0 start start ∧ ¬ InRange 0 c.size start.pc ∧
    c.Outcome passthrough mem start start 0 xs 0 xs

theorem preserved {l : Placement} {x : Nat} (inside : Admitted l x) : Preserved l x := by
  have bound : limit < PRIME := two_pow_251_lt_PRIME
  refine ⟨embed_iff.mpr ⟨inside.1,rfl⟩, read_nat inside.1 (Nat.le_of_lt bound),
    ⟨trivial, Nat.zero_lt_one, ⟨rfl,rfl⟩, passthrough_det⟩, ?_⟩
  intro mem s t n setting run _
  have outside : ¬ InRange s.pc (projection l).size s.pc := by
    simp [projection, Compiled.size, InRange, codeSize_nil]
  obtain ⟨rfl, rfl⟩ := run.stop outside
  exact ⟨rfl,rfl,_,rfl,rfl,rfl,rfl,rfl,setting.inputs,rfl,rfl⟩

theorem projected {l : Placement} {x : Nat} (inside : Admitted l x) : Projected l x := by
  let c := projection l
  let mem := frame c (Felt.ofNat' x) [] []
  have entry : c.Setting passthrough [l.ref] mem start [[Felt.ofNat' x]] := by
    refine ⟨by simp [c, projection, Loaded, wordsOf], by decide, by decide,
      by simp [c, projection, InRange, Compiled.size, codeSize_nil, Exit.pc], ?_, trivial,
      by simp [c, projection, RcHyp], fun _ => rfl⟩
    cases l with
    | parameter => rfl
    | literal n =>
      have eq : x = n := inside.2
      subst n
      simp [Placement.ref, evalRefs, RefExpr.eval, CellExpr.eval, Felt.ofInt_natCast]
  have exit : ¬ InRange 0 c.size start.pc := by
    simp [start, c, projection, Compiled.size, InRange, codeSize_nil]
  exact ⟨mem,entry,.done _,exit,((preserved inside).2.2.2 _ _ _ _ entry (.done _) exit).2.2⟩

end HairyCairoSpec.Refine.MathAddress
