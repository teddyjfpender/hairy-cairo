import HairyCairoChecker.Improve.Join
import HairyCairoChecker.Gas.Pointers

/-! # The interpreted operations agree with raw Sierra

`Join.agrees` compares an implementation, its types and an operation of the comparison by name.
The theorems of this file say that the comparison is right: each result that the strict relation of raw
Sierra allows is one that the operation allows, read as contents.

* `Join.agrees_pure`: operations on values, against `Op.accept`.
* `Join.agrees_withdraw`, `Join.agrees_refund`: the counter moves as the wallet does.
* `Join.agrees_function`: hashes, constants, casts, array accesses and the other functions of `Join.outcome`.

`Improve/JoinRun.lean` has the system calls, the squash and the induction over a run. -/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.Gas.Pointers (strictSem)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext)

/-- What one case of `Join.agrees` has to show. -/
def Agrees (i : Impl) (ss : List Shape) (tss : List (List Shape)) (op : Op) : Prop :=
  ∀ (R : RunContext) (F : Trust.AirFns) (b : Nat) (ins outs : List Sierra.Value) (ts : List Shape), tss[b]? = some ts →
    (strictSem i R).pre ins → (strictSem i R).rel b ins outs → AllFit ss ins → AllFit ts outs →
    V1.Provenance.Post i F R.heap b ins outs → op.accept (readings ss ins) b (readings ts outs)

private theorem of_number {s : Shape} (h : Join.number s = true) : ∃ l, s = .word l := by
  cases s <;> simp_all [Join.number]

@[simp] private theorem read_word (l : Option Nat) (c : Felt) : (Shape.word l).read [c] = .word c.val := by
  simp [Shape.read]

@[simp] private theorem read_blank (n : Nat) (v : Sierra.Value) : (Shape.blank n).read v = .token := by
  simp [Shape.read]

@[simp] private theorem read_due (a b c d : Felt) : Shape.due.read [a, b, c, d] = .due a.val b.val c.val d.val := by
  simp [Shape.read]

private theorem add_over {l₁ l₂ l₃ l₄ : Option Nat} :
    Agrees .u128Add [.blank 1, .word l₁, .word l₂] [[.blank 1, .word l₃], [.blank 1, .word l₄]] .addOver := by
  rintro R F b _ _ ts at_ ⟨rc, x, y, rfl, ha, hb⟩ ⟨_, _, _, r, same, rfl, h⟩ - - -
  cases same
  rcases h with ⟨rfl, lt, eq⟩ | ⟨rfl, le, eq⟩ <;> cases at_ <;>
    simp only [Op.accept, Op.run, readings, List.zipWith, read_word, read_blank, wordBound, ha, hb,
      and_self, ite_true, eq]
  · simp [lt, Nat.mod_eq_of_lt lt]
  · rw [ite_eq_right (by omega), show (x.val + y.val) % 2 ^ 128 = x.val + y.val - 2 ^ 128 from by omega]

private theorem sub_over {l₁ l₂ l₃ l₄ : Option Nat} :
    Agrees (.sub (2 ^ 128)) [.blank 1, .word l₁, .word l₂] [[.blank 1, .word l₃], [.blank 1, .word l₄]]
      .subOver := by
  rintro R F b _ _ ts at_ ⟨rc, x, y, rfl, ha, hb⟩ ⟨_, _, _, r, same, rfl, h⟩ - - -
  cases same
  rcases h with ⟨rfl, le, eq⟩ | ⟨rfl, lt, eq⟩ <;> cases at_ <;>
    simp only [Op.accept, Op.run, readings, List.zipWith, read_word, read_blank, wordBound, ha, hb,
      and_self, ite_true, eq]
  · rw [ite_eq_right (by omega), show (2 ^ 128 + x.val - y.val) % 2 ^ 128 = x.val - y.val from by omega]
  · rw [ite_eq_left lt, show (2 ^ 128 + x.val - y.val) % 2 ^ 128 = x.val + 2 ^ 128 - y.val from by omega]

private theorem add_word {w : Nat} {l₁ l₂ l₃ l₄ : Option Nat} :
    Agrees (.smallAdd (2 ^ w)) [.blank 1, .word l₁, .word l₂] [[.blank 1, .word l₃], [.blank 1, .word l₄]]
      (.addWord w) := by
  rintro R F b _ _ ts at_ ⟨rc, x, y, rfl, ha, hb⟩ ⟨_, _, _, r, same, rfl, h⟩ - - -
  cases same
  rcases h with ⟨rfl, lt, eq⟩ | ⟨rfl, le, eq⟩ <;> cases at_ <;>
    simp only [Op.accept, Op.run, readings, List.zipWith, read_word, read_blank, ha, hb,
      and_self, ite_true, eq]
  · simp [lt, Nat.mod_eq_of_lt lt]
  · rw [ite_eq_right (by omega), Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by omega)]

private theorem sub_word {w : Nat} {l₁ l₂ l₃ l₄ : Option Nat} :
    Agrees (.sub (2 ^ w)) [.blank 1, .word l₁, .word l₂] [[.blank 1, .word l₃], [.blank 1, .word l₄]]
      (.subWord w) := by
  rintro R F b _ _ ts at_ ⟨rc, x, y, rfl, ha, hb⟩ ⟨_, _, _, r, same, rfl, h⟩ - - -
  cases same
  rcases h with ⟨rfl, le, eq⟩ | ⟨rfl, lt, eq⟩ <;> cases at_ <;>
    simp only [Op.accept, Op.run, readings, List.zipWith, read_word, read_blank, ha, hb,
      and_self, ite_true, eq]
  · rw [ite_eq_right (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      show 2 ^ w + x.val - y.val - 2 ^ w = x.val - y.val from by omega]
  · rw [ite_eq_left lt, Nat.mod_eq_of_lt (by omega), Nat.add_comm (2 ^ w)]

private theorem felt_add {l₁ l₂ l₃ : Option Nat} :
    Agrees (.feltBinOp .add) [.word l₁, .word l₂] [[.word l₃]] .feltAdd := by
  rintro R F b _ _ ts at_ - ⟨rfl, x, y, rfl, rfl⟩ - - -
  cases at_
  simp [Op.accept, Op.run, readings, Refine.CellOp.fn, Felt.val_add]

private theorem felt_mul {l₁ l₂ l₃ : Option Nat} :
    Agrees (.feltBinOp .mul) [.word l₁, .word l₂] [[.word l₃]] .feltMul := by
  rintro R F b _ _ ts at_ - ⟨rfl, x, y, rfl, rfl⟩ - - -
  cases at_
  simp [Op.accept, Op.run, readings, Refine.CellOp.fn, Felt.val_mul]

private theorem felt_split {l₁ l₂ l₃ l₄ : Option Nat} :
    Agrees .uint128sFromFelt [.blank 1, .word l₁] [[.blank 1, .word l₂], [.blank 1, .word l₃, .word l₄]]
      .feltSplit := by
  rintro R F b _ _ ts at_ - ⟨rc, x, rfl, h⟩ - - -
  have small := x.isLt
  rcases h with ⟨rfl, rfl, lt⟩ | ⟨rfl, hi, lo, rfl, ne, lt, eq⟩ <;> cases at_ <;>
    simp only [Op.accept, Op.run, readings, List.zipWith, read_word, read_blank, wordBound, small, ite_true]
  · simp [lt]
  · have big : ¬ x.val < 2 ^ 128 := by omega
    rw [ite_eq_right big, show x.val / 2 ^ 128 = hi.val from by omega, show x.val % 2 ^ 128 = lo.val from by omega]

private theorem mul_claim {l₁ l₂ l₃ l₄ : Option Nat} :
    Agrees .mulWitness [.word l₁, .word l₂] [[.word l₃, .word l₄, .due]] .mulClaim := by
  rintro R F b _ _ ts at_ ⟨x, y, rfl, ha, hb⟩ ⟨rfl, _, _, hi, lo, same, rfl, -⟩ - - -
  cases same
  cases at_
  exact ⟨x.val, y.val, hi.val, lo.val, by simp [readings], ha, hb, rfl, by simp [readings]⟩

private theorem mul_check {i : Impl} (h : i = .verifyMul ∨ i = .compactMul) :
    Agrees i [.blank 1, .due] [[.blank 1]] .mulCheck := by
  have key : ∀ (b : Nat) (ins outs : List Sierra.Value) (ts : List Shape) (n : Nat),
      [[Shape.blank 1]][b]? = some ts → b = 0 → (∃ rc a c hi lo, ins = [[rc], [a, c, hi, lo]] ∧
        outs = [[rc + Felt.ofNat' n]] ∧ Sierra.MulOK a c hi lo) →
      Op.accept .mulCheck (readings [.blank 1, .due] ins) b (readings ts outs) := by
    rintro b _ _ ts n at_ rfl ⟨rc, a, c, hi, lo, rfl, rfl, -, lt, eq⟩
    cases at_
    simp [Op.accept, Op.run, readings, wordBound, eq, lt]
  rcases h with rfl | rfl <;> rintro R F b ins outs ts at_ - ⟨zero, rel⟩ - - - <;> exact key _ _ _ _ _ at_ zero rel

private theorem div_rem {i : Impl} {l₁ l₂ l₃ l₄ : Option Nat} (h : (match i with
      | .divmod _ | .uint128Divmod | .boundedDiv _ _ | .constantDiv _ _ | .wideDiv _ _ _ _ => true
      | _ => false) = true) :
    Agrees i [.blank 1, .word l₁, .word l₂] [[.blank 1, .word l₃, .word l₄]] .divRem := by
  have key : ∀ (b : Nat) (ins outs : List Sierra.Value) (ts : List Shape) (f : Felt → Felt),
      [[Shape.blank 1, .word l₃, .word l₄]][b]? = some ts → b = 0 →
      (∃ rc x y, ins = [[rc], [x], [y]] ∧ 0 < y.val) →
      (∃ rc x y q r, ins = [[rc], [x], [y]] ∧ outs = [[f rc], [q], [r]] ∧
        q.val = x.val / y.val ∧ r.val = x.val % y.val) →
      Op.accept .divRem (readings [.blank 1, .word l₁, .word l₂] ins) b (readings ts outs) := by
    rintro b _ _ ts f at_ rfl ⟨rc, x, y, rfl, pos⟩ ⟨_, _, _, q, r, same, rfl, hq, hr⟩
    cases same
    cases at_
    simp [Op.accept, Op.run, readings, hq, hr, Nat.ne_of_gt pos]
  cases i <;> simp only [Bool.false_eq_true] at h
  case constantDiv N d =>
    rintro R F b ins outs ts at_ ⟨rc, x, y, rfl, -, eq, pos⟩ ⟨zero, rel⟩ - - -
    exact key _ _ _ _ _ at_ zero ⟨rc, x, y, rfl, by omega⟩ rel
  all_goals
    rintro R F b ins outs ts at_ ⟨rc, x, y, rfl, -, -, pos⟩ ⟨zero, rel⟩ - - -
    exact key _ _ _ _ _ at_ zero ⟨rc, x, y, rfl, pos⟩ rel

/-! ## Moves -/

mutual
private theorem beq_eq : ∀ {s t : Shape}, Shape.beq s t = true → s = t
  | .word _, t, h | .due, t, h | .cells _, t, h | .array _, t, h | .box _, t, h | .system, t, h
  | .gas, t, h | .prices, t, h | .blank _, t, h => by cases t <;> simp_all [Shape.beq]
  | .struct xs, t, h | .enum xs, t, h => by
    cases t <;> simp only [Shape.beq, Bool.false_eq_true] at h
    rw [beqs_eq h]
private theorem beqs_eq : ∀ {xs ys : List Shape}, Shape.beqs xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp_all [Shape.beqs]
  | x :: xs, ys, h => by
    cases ys <;> simp only [Shape.beqs, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [beq_eq h.1, beqs_eq h.2]
end

theorem Shape.eq_of_beq {s t : Shape} (h : (s == t) = true) : s = t := beq_eq h

/-- Types that are read alike give one cell the same contents. -/
theorem alike_read {s t : Shape} (h : Join.alike s t = true) (v : Sierra.Value) : s.read v = t.read v := by
  unfold Join.alike at h
  split at h
  · simp only [Shape.read]
  · rw [beq_eq h]

private theorem keep {i : Impl} {s t : Shape} (h : Join.alike s t = true)
    (impl : i = .storeTemp ∨ i = .rename ∨ i = .passthrough) : Agrees i [s] [[t]] .keep := by
  have key : ∀ (b : Nat) (v : Sierra.Value) (ts : List Shape), [[t]][b]? = some ts → b = 0 →
      Op.accept .keep (readings [s] [v]) b (readings ts [v]) := by
    rintro b v ts at_ rfl
    cases at_
    simp [Op.accept, Op.run, readings, alike_read h v]
  rcases impl with rfl | rfl | rfl
  · rintro R F b _ _ ts at_ - ⟨zero, v, rfl, rfl⟩ - - -; exact key _ _ _ at_ zero
  · rintro R F b _ _ ts at_ - ⟨zero, v, rfl, rfl⟩ - - -; exact key _ _ _ at_ zero
  · rintro R F b ins outs ts at_ - ⟨zero, same⟩ fit - -
    rw [same]
    match ins, fit.1 with
    | [v], _ => exact key _ _ _ at_ zero

private theorem store {n : Nat} {s t : Shape} (h : Join.alike s t = true) :
    Agrees .storeLocal [.blank n, s] [[t]] .store := by
  rintro R F b _ _ ts at_ - ⟨rfl, u, a, rfl, rfl⟩ - - -
  cases at_
  simp [Op.accept, Op.run, readings, alike_read h a]

private theorem dup {s t u : Shape} (h : Join.alike s t = true) (h' : Join.alike s u = true) :
    Agrees .dup [s] [[t, u]] .dup := by
  rintro R F b _ _ ts at_ - ⟨rfl, v, rfl, rfl⟩ - - -
  cases at_
  simp [Op.accept, Op.run, readings, ← alike_read h v, ← alike_read h' v]

private theorem drop {s : Shape} : Agrees .drop [s] [[]] .drop := by
  rintro R F b _ _ ts at_ - ⟨rfl, ⟨v, rfl⟩, rfl⟩ - - -
  cases at_
  simp [Op.accept, Op.run, readings]

private theorem nothing {i : Impl} (h : (match i with
      | .jump | .branchAlign _ | .passthrough | .revokeAp | .finalizeLocals _ => true
      | _ => false) = true) : Agrees i [] [[]] .nothing := by
  intro R F b ins outs ts at_ pre rel fit fits _
  have empty := List.eq_nil_of_length_eq_zero fit.1.symm
  subst empty
  have zero : b = 0 := by cases i <;> simp only [Bool.false_eq_true] at h <;> exact rel.1
  subst zero
  cases at_
  simp [Op.accept, Op.run, readings]

/-! ## Limbs -/

private theorem below {s : Shape} {c : Felt} (h : Join.small s = true) (fit : s.Fits [c]) :
    ∃ l, s = .word l ∧ c.val < 2 ^ 128 := by
  cases s with
  | word l => cases l with
    | none => simp [Join.small] at h
    | some n =>
      obtain ⟨d, same, lt⟩ := by simpa only [Shape.Fits] using fit
      cases same
      simp only [Join.small, decide_eq_true_eq] at h
      exact ⟨_, rfl, by omega⟩
  | _ => simp [Join.small] at h

private theorem small_size {s : Shape} (h : Join.small s = true) : s.size = 1 := by
  cases s <;> simp_all [Join.small, Shape.size]

/-- A pair of typed limbs. -/
private theorem pair {lo hi : Shape} {x y : Felt} (a : Join.small lo = true) (b : Join.small hi = true)
    (fit : (Shape.struct [lo, hi]).Fits [x, y]) :
    x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ (Shape.struct [lo, hi]).read [x, y] = .wide x.val y.val := by
  simp only [Shape.Fits, Shape.FitsAll, small_size a, small_size b, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero] at fit
  obtain ⟨_, rfl, lx⟩ := below a fit.1
  obtain ⟨_, rfl, ly⟩ := below b fit.2.1
  exact ⟨lx, ly, by simp [Shape.read, Shape.readAll, Shape.size, Val.list]⟩

private theorem wide_read {a b : Shape} (ha : Join.number a = true) (hb : Join.number b = true) (x y : Felt) :
    (Shape.struct [a, b]).read [x, y] = .wide x.val y.val := by
  obtain ⟨_, rfl⟩ := of_number ha; obtain ⟨_, rfl⟩ := of_number hb
  simp [Shape.read, Shape.readAll, Shape.size, Val.list]

theorem first {s : Shape} {ss : List Shape} {v : Sierra.Value} {vs : List Sierra.Value}
    (h : AllFit (s :: ss) (v :: vs)) : s.Fits v ∧ AllFit ss vs :=
  ⟨h.2 (s, v) (by simp), by simpa using h.1, fun p mem => h.2 p (by simp [mem])⟩

private theorem split_limbs {lo hi a b : Shape} (hl : Join.small lo = true) (hh : Join.small hi = true)
    (ha : Join.number a = true) (hb : Join.number b = true) :
    Agrees (.structDeconstruct [1, 1]) [.struct [lo, hi]] [[a, b]] .limbs := by
  rintro R F b _ _ ts at_ ⟨v, rfl, len⟩ ⟨rfl, _, same, rfl⟩ fit - -
  cases same
  cases at_
  match v, len with
  | [x, y], _ =>
    obtain ⟨lx, ly, eq⟩ := pair hl hh (first fit).1
    obtain ⟨_, rfl⟩ := of_number ha; obtain ⟨_, rfl⟩ := of_number hb
    simp [Op.accept, Op.run, readings, eq, Sierra.splitBy, Val.limbs, wordBound, lx, ly]

private theorem is_zero {a b : Shape} (ha : Join.small a = true) (hb : Join.number b = true) :
    Agrees .feltIsZero [a] [[], [b]] .isZero := by
  rintro R F n _ _ ts at_ - ⟨x, rfl, h⟩ fit - -
  obtain ⟨_, rfl, lt⟩ := below ha (first fit).1
  obtain ⟨_, rfl⟩ := of_number hb
  have zero : x.val = 0 ↔ x = 0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  rcases h with ⟨rfl, eq, rfl⟩ | ⟨rfl, ne, rfl⟩ <;> cases at_
  · subst eq; simp [Op.accept, Op.run, readings, wordBound]
  · simp [Op.accept, Op.run, readings, wordBound, lt, zero, ne]

private theorem wide_zero {a b c d : Shape} (ha : Join.small a = true) (hb : Join.small b = true)
    (hc : Join.number c = true) (hd : Join.number d = true) :
    Agrees .doubleIsZero [.struct [a, b]] [[], [.struct [c, d]]] .wideZero := by
  rintro R F n _ _ ts at_ ⟨x, y, rfl⟩ h fit - -
  obtain ⟨lx, ly, eq⟩ := pair ha hb (first fit).1
  have out := wide_read hc hd x y
  rcases h with ⟨rfl, same, rfl⟩ | ⟨rfl, ne, rfl⟩ <;> cases at_
  · cases same
    simp [Op.accept, Op.run, readings, eq, Val.limbs, wordBound]
  · have ne : ¬(x.val = 0 ∧ y.val = 0) := fun ⟨a, b⟩ => ne (by rw [show x = 0 from Fin.ext a, show y = 0 from Fin.ext b])
    have pair : ¬(x.val, y.val) = (0, 0) := fun h => ne (Prod.mk.inj h)
    simp only [Op.accept, Op.run, readings, List.zipWith, eq, out, Val.limbs, wordBound, lx, ly, and_self,
      ite_true, Option.map_some, ite_eq_right pair]

private theorem wide_div {a b c d x y z w : Shape} (ha : Join.number a = true) (hb : Join.number b = true)
    (hc : Join.number c = true) (hd : Join.number d = true) (hx : Join.number x = true)
    (hy : Join.number y = true) (hz : Join.number z = true) (hw : Join.number w = true) :
    Agrees .doubleDiv [.blank 1, .struct [a, b], .struct [c, d]]
      [[.blank 1, .struct [x, y], .struct [z, w], .due]] .wideDiv := by
  rintro R F n _ _ ts at_ ⟨p, n0, n1, d0, d1, rfl, bn0, bn1, bd0, bd1, pos⟩
    ⟨rfl, _, _, _, _, _, q0, q1, r0, r1, hi, lo, same, rfl, ok, result⟩ - - -
  cases same
  cases at_
  obtain ⟨bq0, bq1, br0, br1, quotient, remainder⟩ := result
  simp only [Sierra.wideValue] at quotient remainder pos
  refine ⟨.token, n0.val, n1.val, d0.val, d1.val, q0.val, q1.val, r0.val, r1.val, hi.val, lo.val,
    by simp [readings, wide_read ha hb, wide_read hc hd], bn0, bn1, bd0, bd1, bq0, bq1, br0, br1, ?_, rfl,
    by simp [readings, wide_read hx hy, wide_read hz hw], fun _ => ?_⟩
  · have := Nat.mod_lt (n0.val + n1.val * 2 ^ 128) pos
    unfold Opt.Limbs.pack
    omega
  · have := Nat.div_add_mod' (n0.val + n1.val * 2 ^ 128) (d0.val + d1.val * 2 ^ 128)
    rw [← quotient, ← remainder] at this
    unfold Opt.Limbs.pack
    simp only [Nat.mul_comm (2 ^ 128)]
    exact this.symm

private theorem bits {a b x y z : Shape} (ha : Join.small a = true) (hb : Join.small b = true)
    (hx : Join.number x = true) (hy : Join.number y = true) (hz : Join.number z = true) :
    Agrees (.builtin .bitwise) [.blank 1, a, b] [[.blank 1, x, y, z]] .bits := by
  rintro R F n _ _ ts at_ ⟨p, xs, rfl, len⟩ rel fit - post
  match xs, len with
  | [u, v], _ =>
    have record := post .bitwise 0 (by simp [V1.Provenance.needs, V1.Provenance.builtinKind]) p rfl 0
      (by simp [V1.Provenance.step])
    rw [V1.Provenance.add_zero_mul] at record
    obtain ⟨rfl, rfl⟩ := Sierra.bitwise_result record rel
    cases at_
    obtain ⟨_, rfl, lu⟩ := below ha (first (first fit).2).1
    obtain ⟨_, rfl, lv⟩ := below hb (first (first (first fit).2).2).1
    obtain ⟨_, rfl⟩ := of_number hx; obtain ⟨_, rfl⟩ := of_number hy; obtain ⟨_, rfl⟩ := of_number hz
    have big : 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide
    have fits {m : Nat} (h : m < 2 ^ 128) : (Felt.ofNat' m).val = m := by
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h big)]
    simp [Op.accept, Op.run, readings, Sierra.singles, wordBound, lu, lv, fits (Nat.and_lt_two_pow u.val lv),
      fits (Nat.xor_lt_two_pow lu lv), fits (Nat.or_lt_two_pow lu lv)]

/-! ## Constants, structs and enums -/

mutual
theorem fits_size : ∀ {s : Shape} {v : Sierra.Value}, s.Fits v → v.length = s.size
  | .word none, v, h | .due, v, h | .cells _, v, h | .array _, v, h | .box _, v, h | .system, v, h
  | .prices, v, h | .blank _, v, h => by simpa [Shape.Fits, Shape.size] using h
  | .word (some n), v, h | .gas, v, h => by
    simp only [Shape.Fits] at h
    obtain ⟨c, rfl, _⟩ := h
    simp [Shape.size]
  | .struct xs, v, h => by
    simp only [Shape.Fits] at h
    simpa [Shape.size] using fitsAll_size h
  | .enum xs, v, h => by
    simp only [Shape.Fits] at h
    obtain ⟨c, inner, rfl, len, _⟩ := h
    simp [Shape.size, len, Nat.add_comm]
private theorem fitsAll_size : ∀ {xs : List Shape} {v : Sierra.Value}, Shape.FitsAll xs v → v.length = Shape.total xs
  | [], v, h => by simp only [Shape.FitsAll] at h; simp [h, Shape.total]
  | x :: xs, v, h => by
    simp only [Shape.FitsAll] at h
    have a := fits_size h.1
    have b := fitsAll_size h.2
    simp only [List.length_take, List.length_drop] at a b
    simp only [Shape.total]
    omega
end

theorem alike_size {s t : Shape} (h : Join.alike s t = true) : s.size = t.size := by
  unfold Join.alike at h
  split at h
  · simp [Shape.size]
  · rw [beq_eq h]

private theorem alike_cons {s t : Shape} {ss ts : List Shape} (h : Join.allAlike (s :: ss) (t :: ts) = true) :
    Join.alike s t = true ∧ Join.allAlike ss ts = true := by
  simp_all [Join.allAlike]

private theorem read_flatten : ∀ {ss ts : List Shape} {vs : List Sierra.Value}, Join.allAlike ss ts = true →
    AllFit ss vs → Shape.readAll ts vs.flatten = readings ss vs
  | [], [], [], _, _ => by simp [Shape.readAll, readings]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [Join.allAlike] at h
  | [], [], _ :: _, _, fit | _ :: _, _ :: _, [], _, fit => by simp [AllFit] at fit
  | s :: ss, t :: ts, v :: vs, h, fit => by
    obtain ⟨here, rest⟩ := alike_cons h
    obtain ⟨one, more⟩ := first fit
    have len : v.length = t.size := (fits_size one).trans (alike_size here)
    simp only [Shape.readAll, List.flatten_cons, readings, List.zipWith, ← len, List.take_left,
      List.drop_left, alike_read here v]
    exact congrArg _ (read_flatten rest more)

private theorem read_split : ∀ {ms ts : List Shape} (v : Sierra.Value), Join.allAlike ms ts = true →
    readings ts (Sierra.splitBy (ms.map (·.size)) v) = Shape.readAll ms v
  | [], [], _, _ => by simp [Shape.readAll, readings, Sierra.splitBy]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Join.allAlike] at h
  | m :: ms, t :: ts, v, h => by
    obtain ⟨here, rest⟩ := alike_cons h
    simp only [List.map_cons, Sierra.splitBy, readings, List.zipWith, Shape.readAll, alike_read here]
    exact congrArg _ (read_split _ rest)

private theorem members_list : ∀ xs : List Val, (Val.list xs).members xs.length = some xs
  | [] => rfl
  | x :: xs => by simp [Val.list, Val.members, members_list xs]

private theorem readAll_length : ∀ (ms : List Shape) (v : Sierra.Value), (Shape.readAll ms v).length = ms.length
  | [], _ => by simp [Shape.readAll]
  | m :: ms, v => by simp [Shape.readAll, readAll_length ms]

private theorem build {ss ts : List Shape} (h : Join.allAlike ss ts = true) :
    Agrees .structConstruct ss [[.struct ts]] (.build ss.length) := by
  rintro R F b ins _ us at_ - ⟨rfl, rfl⟩ fit - -
  cases at_
  have len : (List.zipWith Shape.read ss ins).length = ss.length := by simp [fit.1]
  simp only [Op.accept, Op.run, Shape.read, read_flatten h fit, readings, List.zipWith]
  exact ite_eq_left len

private theorem split {ms ts : List Shape} (h : Join.allAlike ms ts = true) :
    Agrees (.structDeconstruct (ms.map (·.size))) [.struct ms] [ts] (.split ms.length) := by
  rintro R F b _ _ us at_ - ⟨rfl, v, rfl, rfl⟩ - - -
  cases at_
  have get := members_list (Shape.readAll ms v)
  rw [readAll_length] at get
  simp [Op.accept, Op.run, readings, Shape.read, get]
  exact (read_split v h).symm

private theorem const_ {i : Impl} {t : Shape} {v : Val} (cs : List Int) (h : i = .constCells cs ∨ ∃ c, cs = [c] ∧ i = .const c)
    (same : t.read (cs.map Felt.ofInt) = v) : Agrees i [] [[t]] (.const v) := by
  have key : ∀ (b : Nat) (ts : List Shape), [[t]][b]? = some ts → b = 0 →
      Op.accept (.const v) (readings [] []) b (readings ts [cs.map Felt.ofInt]) := by
    rintro b ts at_ rfl
    cases at_
    simp [Op.accept, Op.run, readings, same]
  rcases h with rfl | ⟨c, rfl, rfl⟩ <;> rintro R F b _ _ ts at_ - ⟨zero, rfl, rfl⟩ - - - <;> exact key _ _ at_ zero

private theorem slot {slot n k : Nat} : Agrees (.allocLocal slot n) [] [[.blank k]] (.const .token) := by
  rintro R F b _ _ ts at_ - ⟨rfl, rfl, v, rfl, -⟩ - - -
  cases at_
  simp [Op.accept, Op.run, readings]

private theorem read_variant : ∀ {vs : List Shape} {k i : Nat} {t : Shape} (v : Sierra.Value), vs[k]? = some t →
    Shape.readVariant vs i k v = .variant i (t.read (v.drop (v.length - t.size)))
  | [], _, _, _, _, h => by simp at h
  | x :: xs, 0, i, t, v, h => by cases h; simp [Shape.readVariant]
  | x :: xs, k + 1, i, t, v, h => by simp only [Shape.readVariant]; exact read_variant v (by simpa using h)

private theorem init {sel : Int} {pad k : Nat} {s t : Shape} {vs : List Shape} (at_ : vs[k]? = some t)
    (h : Join.alike s t = true) (chosen : Shape.chosen vs.length (Felt.ofInt sel) = k) :
    Agrees (.enumInit sel pad) [s] [[.enum vs]] (.init k) := by
  rintro R F b _ _ ts here - ⟨rfl, v, rfl, rfl⟩ fit - -
  cases here
  have len : v.length = t.size := (fits_size (first fit).1).trans (alike_size h)
  simp [Op.accept, Op.run, readings, Shape.read, chosen, read_variant _ at_, len, alike_read h]

private theorem not_ : Agrees .boolNot [.enum [.struct [], .struct []]] [[.enum [.struct [], .struct []]]] .not := by
  rintro R F b _ _ ts at_ - ⟨rfl, x, rfl, rfl⟩ - - -
  cases at_
  have zero : Shape.chosen 2 (0 : Felt) = 0 := by decide
  have one : Shape.chosen 2 (1 : Felt) = 1 := by decide
  cases x <;> simp [Op.accept, Op.run, readings, Shape.read, Sierra.bit, zero, one, Shape.readVariant]

/-- The match on an enum, whichever of the three raw relations it uses: the selector is the one of the
branch, and the result is the end of the payload. -/
theorem match_view {sizes : List Nat} {H : Sierra.Heap} {b : Nat} {ins outs : List Sierra.Value}
    (p : (Sierra.enumMatchV2 false sizes H).pre ins) (h : (Sierra.enumMatchV2 false sizes H).rel b ins outs) :
    ∃ inner, ins = [Shape.selector sizes.length b :: inner] ∧ b < sizes.length ∧
      outs = [inner.drop (inner.length - sizes.getD b 0)] := by
  match sizes with
  | [] => cases h
  | [a] =>
    obtain ⟨rfl, xs, rfl, rfl, rfl⟩ := h
    exact ⟨xs, by simp [Shape.selector]; rfl, by simp, by simp⟩
  | [x, y] =>
    obtain ⟨_, inner, same, len, -⟩ := p
    obtain ⟨_, _, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> cases same <;>
      exact ⟨inner, by simp [Shape.selector]; rfl, by simp, by simp [len]⟩
  | x :: y :: z :: more =>
    obtain ⟨_, inner, same, len, -⟩ := p
    obtain ⟨_, _, rfl, lt, rfl, rfl⟩ := h
    cases same
    exact ⟨inner, by simp [Shape.selector], lt, by rw [len]⟩

private theorem pick {vs : List Shape} {tss : List (List Shape)} {impl : Array Int}
    (selects : ∀ k, k < vs.length → Shape.chosen vs.length (Shape.selector vs.length k) = k)
    (h : ∀ p ∈ vs.zip tss, ∃ t, p.2 = [t] ∧ Join.alike p.1 t = true) :
    Agrees (.enumV2 false (vs.map (·.size)) impl) [.enum vs] tss (.pick vs.length) := by
  rintro R F b ins outs ts at_ pre rel - - -
  obtain ⟨inner, rfl, lt, rfl⟩ := match_view pre rel
  simp only [List.length_map] at lt ⊢
  obtain ⟨t, rfl, same⟩ := h (vs[b], ts) (by
    rw [List.mem_iff_getElem?]; exact ⟨b, by simp [List.getElem?_zip_eq_some, at_, lt]⟩)
  have there : vs[b]? = some vs[b] := List.getElem?_eq_getElem lt
  simp [Op.accept, Op.run, readings, Shape.read, selects b lt, read_variant _ there, lt, alike_read same]

/-- The operations that leave the wallet alone. -/
def Pure : Op → Bool
  | .withdraw | .refund => false
  | _ => true

/-- **Every operation on values that the check accepts agrees with raw Sierra.** What is left of
`Join.agrees` are the two operations on gas. -/
theorem Join.agrees_pure (J : Join) {site : Nat} {i : Impl} {ss : List Shape}
    {tss : List (List Shape)} {op : Op} (h : J.agrees site i ss tss op = true)
    (pure : Pure op = true) : Agrees i ss tss op := by
  cases op <;> simp only [Pure, Bool.false_eq_true] at pure <;> unfold Join.agrees at h <;> dsimp only at h
  case keep => split at h <;> first | exact keep h (by simp) | cases h
  case store => split at h <;> first | exact store h | cases h
  case dup =>
    split at h
    · simp only [Bool.and_eq_true] at h; exact dup h.1.2 h.2
    · cases h
  case drop => split at h <;> first | exact drop | cases h
  case nothing => split at h <;> first | exact nothing rfl | cases h
  case const v =>
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact const_ [_] (.inr ⟨_, rfl, rfl⟩) h.2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact const_ _ (.inl rfl) h.2
    · simp only [beq_iff_eq] at h; subst h; exact slot
    · cases h
  case build n =>
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, same⟩, -⟩ := h
      exact build same
    · cases h
  case split n =>
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, same⟩, -⟩ := h
      exact split same
    · cases h
  case limbs =>
    split at h
    · simp only [Bool.and_eq_true] at h; exact split_limbs h.1.1.1 h.1.1.2 h.1.2 h.2
    · cases h
  case init k =>
    split at h
    · rename_i vs
      simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨⟨t, at_, same⟩, -⟩, -⟩, chosen⟩, -⟩ := h
      exact init at_ same chosen
    · cases h
  case pick n =>
    split at h
    · rename_i vs
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, sel⟩, -⟩, -⟩, all⟩ := h
      refine pick (fun k lt => ?_) fun p mem => ?_
      · simp only [Join.selects, List.all_eq_true, beq_iff_eq] at sel
        exact sel k (List.mem_range.mpr lt)
      · have := all p mem
        split at this
        · rename_i t eq; exact ⟨t, eq, this⟩
        · cases this
    · cases h
  case not => split at h <;> first | exact not_ | cases h
  case mulCheck => split at h <;> first | exact mul_check (by simp) | cases h
  case isZero =>
    split at h
    · simp only [Bool.and_eq_true] at h; exact is_zero h.1 h.2
    · cases h
  case wideZero =>
    split at h
    · simp only [Bool.and_eq_true] at h; exact wide_zero h.1.1.1 h.1.1.2 h.1.2 h.2
    · cases h
  case wideDiv =>
    split at h
    · simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
      obtain ⟨a, b, c, d, x, y, z, w⟩ := h
      exact wide_div a b c d x y z w
    · cases h
  case bits =>
    split at h
    · simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
      exact bits h.1.1 h.1.2 h.2.1 h.2.2.1 h.2.2.2
    · cases h
  case subOver =>
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at h
      obtain ⟨rfl, a, b, c, d⟩ := h
      obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b
      obtain ⟨_, rfl⟩ := of_number c; obtain ⟨_, rfl⟩ := of_number d
      exact sub_over
    · cases h
  case addWord w =>
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at h
      obtain ⟨rfl, a, b, c, d⟩ := h
      obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b
      obtain ⟨_, rfl⟩ := of_number c; obtain ⟨_, rfl⟩ := of_number d
      exact add_word
    · cases h
  case subWord w =>
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at h
      obtain ⟨rfl, a, b, c, d⟩ := h
      obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b
      obtain ⟨_, rfl⟩ := of_number c; obtain ⟨_, rfl⟩ := of_number d
      exact sub_word
    · cases h
  case divRem =>
    split at h
    · simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
      obtain ⟨⟨a, b, c, d⟩, impl⟩ := h
      obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b
      obtain ⟨_, rfl⟩ := of_number c; obtain ⟨_, rfl⟩ := of_number d
      exact div_rem impl
    · cases h
  case feltAdd | feltMul =>
    split at h
    · simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
      obtain ⟨a, b, c⟩ := h
      obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b; obtain ⟨_, rfl⟩ := of_number c
      first | exact felt_add | exact felt_mul
    · cases h
  case addOver | feltSplit | mulClaim =>
    split at h
    · simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
      obtain ⟨a, b, c, d⟩ := h
      obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b
      obtain ⟨_, rfl⟩ := of_number c; obtain ⟨_, rfl⟩ := of_number d
      first | exact add_over | exact felt_split | exact mul_claim
    · cases h

/-! ## Gas -/

private theorem total_eq (H : Sierra.Heap) (table : Felt) : ∀ (counts : List Nat) (n k : Nat),
    n + counts.length ≤ Sierra.Price.slots.length →
    Sierra.Price.total H table k (((Sierra.Price.slots.drop n).zip counts).filter fun x => x.2 != 0) =
      k + ((counts.zipIdx n).map fun x =>
        x.1 * (Sierra.Price.read H table (Sierra.Price.slots.getD x.2 0)).val).sum
  | [], n, k, _ => by simp [Sierra.Price.total]
  | c :: cs, n, k, len => by
    have lt : n < Sierra.Price.slots.length := by simp only [List.length_cons] at len; omega
    have more := total_eq H table cs (n + 1)
      (k + c * (Sierra.Price.read H table (Sierra.Price.slots.getD n 0)).val) (by simp only [List.length_cons] at len; omega)
    have get : Sierra.Price.slots[n] = Sierra.Price.slots.getD n 0 := by simp [List.getD, List.getElem?_eq_getElem lt]
    simp only [Sierra.Price.total] at more ⊢
    rw [List.drop_eq_getElem_cons lt, List.zip_cons_cons, get]
    by_cases zero : c = 0
    · subst zero
      simp only [Nat.zero_mul, Nat.add_zero] at more
      simpa using more
    · simp only [List.filter_cons, bne_iff_ne, ne_eq, zero, not_false_eq_true, ite_true, List.foldl_cons,
        List.zipIdx_cons, List.map_cons, List.sum_cons]
      rw [Nat.mul_comm _ c, more, Nat.add_assoc]

private theorem sum_zero (π : Nat → Nat) : ∀ (us : List Nat) (n : Nat), (us.all (· == 0)) = true →
    ((us.zipIdx n).map fun x => x.1 * π x.2).sum = 0
  | [], _, _ => rfl
  | u :: us, n, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, sum_zero π us (n + 1) h.2]

private theorem sum_small (π : Nat → Nat) : ∀ (us : List Nat) (n : Nat),
    (∀ i, i < n + us.length → π i ≤ Sierra.Price.cap) →
    ((us.zipIdx n).map fun x => x.1 * π x.2).sum ≤ us.sum * Sierra.Price.cap
  | [], _, _ => by simp
  | u :: us, n, h => by
    have here := Nat.mul_le_mul_left u (h n (by simp))
    have rest := sum_small π us (n + 1) (fun i lt => h i (by simp only [List.length_cons]; omega))
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.add_mul]
    omega

/-- The amount in terms of the prices of the comparison. -/
private theorem charge_eq {R : RunContext} {k : Nat} {counts : List Nat}
    (len : counts.length ≤ Sierra.Price.slots.length) :
    R.charge k counts = k + ((counts.zipIdx 0).map fun x => x.1 * Join.pricesOf R x.2).sum :=
  total_eq R.heap R.priceTable counts 0 k (by omega)

/-- The amount that the CASM charges is small if the counts are. -/
theorem charge_small {R : RunContext} {k : Nat} {counts : List Nat}
    (len : counts.length ≤ Sierra.Price.slots.length) (small : k + counts.sum * Sierra.Price.cap < 2 ^ 128)
    (costs : Trust.BuiltinCosts R) : R.charge k counts < 2 ^ 128 := by
  have := sum_small (Join.pricesOf R) counts 0 fun i lt => by
    have mem : Sierra.Price.slots.getD i 0 ∈ Sierra.Price.slots := by
      have lt : i < Sierra.Price.slots.length := by omega
      simp [List.getD, List.getElem?_eq_getElem lt]
    exact Nat.le_of_lt (costs.read mem).2
  rw [charge_eq len]
  omega

/-- **The amount that the CASM charges is the price of the comparison**, and it is small. -/
theorem Join.charge_price (J : Join) {R : RunContext} {site k : Nat} {counts : List Nat}
    (h : J.priced site k counts = true) (costs : Trust.BuiltinCosts R) :
    R.charge k counts = J.pair.new.tariff.price (Join.pricesOf R) site ∧ R.charge k counts < 2 ^ 128 := by
  simp only [Join.priced, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨amount, tokens⟩, len⟩, small⟩ := h
  refine ⟨?_, charge_small len small costs⟩
  rw [charge_eq len, Tariff.price, amount]
  rcases tokens with same | ⟨none, zero⟩
  · rw [same]
  · rw [sum_zero _ _ _ zero, List.isEmpty_iff.mp none]; rfl

/-- With one operand for the prices, it is the table of the runner. Only `get_builtin_costs` makes such
a value, and no entry point gets one (`Join.entrance`). -/
def Tabled (R : RunContext) (ss : List Shape) (ins : List Sierra.Value) : Prop :=
  ∀ p ∈ ss.zip ins, p.1 = .prices → p.2 = [R.priceTable]

/-- **A withdrawal moves the raw counter as `Act.withdraw` moves the wallet.** -/
theorem Join.agrees_withdraw (J : Join) {R : RunContext} {site b : Nat} {i : Impl} {ss ts : List Shape}
    {tss : List (List Shape)} {ins outs : List Sierra.Value} (h : J.agrees site i ss tss .withdraw = true)
    (costs : Trust.BuiltinCosts R) (table : Tabled R ss ins) (at_ : tss[b]? = some ts)
    (rel : (strictSem i R).rel b ins outs) :
    let price := J.pair.new.tariff.price (Join.pricesOf R) site
    readings ts outs = (readings ss ins).take 2 ∧
      (b = 0 ∧ price ≤ gasIn ss ins ∧ gasIn ts outs = gasIn ss ins - price ∨
        b = 1 ∧ gasIn ss ins < price ∧ gasIn ts outs = gasIn ss ins) := by
  have key {n : Nat} {xs : List Sierra.Value} (eq : n = J.pair.new.tariff.price (Join.pricesOf R) site)
      (at_ : [[Shape.blank 1, .gas], [.blank 1, .gas]][b]? = some ts) (rel : (Sierra.withdrawGas n).rel b xs outs) :
      ∃ rc g, xs = [[rc], [g]] ∧ readings ts outs = [.token, .token] ∧
        (b = 0 ∧ J.pair.new.tariff.price (Join.pricesOf R) site ≤ g.val ∧
            gasIn ts outs = g.val - J.pair.new.tariff.price (Join.pricesOf R) site ∨
          b = 1 ∧ g.val < J.pair.new.tariff.price (Join.pricesOf R) site ∧ gasIn ts outs = g.val) := by
    subst eq
    obtain ⟨rc, g, r, rfl, rfl, ⟨rfl, le, eq⟩ | ⟨rfl, lt, same⟩⟩ := rel <;> cases at_ <;>
      refine ⟨rc, g, rfl, by simp [readings, Shape.read], ?_⟩
    · exact .inl ⟨rfl, le, by simp [gasIn, eq]⟩
    · exact .inr ⟨rfl, lt, by simp [gasIn, same]⟩
  unfold Join.agrees at h
  dsimp only at h ⊢
  split at h
  · have price := J.charge_price h costs
    obtain ⟨rc, g, rfl, same, move⟩ := key (by rw [← price.1]; simp [RunContext.charge, Sierra.Price.terms, Sierra.Price.total]) at_ rel
    exact ⟨by rw [same]; simp [readings, Shape.read], by simpa [gasIn] using move⟩
  · have price := J.charge_price h costs
    obtain ⟨rc, g, rfl, same, move⟩ := key price.1 at_ rel
    exact ⟨by rw [same]; simp [readings, Shape.read], by simpa [gasIn] using move⟩
  · have price := J.charge_price h costs
    obtain ⟨rc, g, p, rfl, rel⟩ := rel
    have here : [p] = [R.priceTable] := table (.prices, [p]) (by simp) rfl
    cases here
    obtain ⟨_, _, eq, same, move⟩ := key price.1 at_ rel
    cases eq
    exact ⟨by rw [same]; simp [readings, Shape.read], by simpa [gasIn] using move⟩
  · cases h

/-- **A refund moves the raw counter as `Act.refund` moves the wallet.** The bound on the counter before
it, which is part of its type, rules out a wrap of the field. -/
theorem Join.agrees_refund (J : Join) {R : RunContext} {site b : Nat} {i : Impl} {ss ts : List Shape}
    {tss : List (List Shape)} {ins outs : List Sierra.Value} (h : J.agrees site i ss tss .refund = true)
    (costs : Trust.BuiltinCosts R) (at_ : tss[b]? = some ts) (rel : (strictSem i R).rel b ins outs)
    (fit : AllFit ss ins) :
    b = 0 ∧ readings ts outs = readings ss ins ∧
      gasIn ts outs = gasIn ss ins + J.pair.new.tariff.price (Join.pricesOf R) site := by
  have key {n : Nat} {g : Felt} (eq : n = J.pair.new.tariff.price (Join.pricesOf R) site) (small : n < 2 ^ 128)
      (lt : g.val < 2 ^ 128) : (g + Felt.ofNat' n).val = g.val + J.pair.new.tariff.price (Join.pricesOf R) site := by
    subst eq
    simp only [Felt.val_add, Felt.val_ofNat', PRIME_eq]
    omega
  have bound {g : Felt} (fit : AllFit [.gas] [[g]]) : g.val < 2 ^ 128 := by
    have := (first fit).1
    simpa [Shape.Fits] using this
  unfold Join.agrees at h
  dsimp only at h
  split at h
  · have price := J.charge_price h costs
    obtain ⟨rfl, g, rfl, rfl⟩ := rel
    cases at_
    refine ⟨rfl, by simp [readings, Shape.read], ?_⟩
    have charge : ∀ k, R.charge k [] = k := fun k => by simp [RunContext.charge, Sierra.Price.terms, Sierra.Price.total]
    rw [charge] at price
    simpa [gasIn] using key price.1 price.2 (bound fit)
  · have price := J.charge_price h costs
    obtain ⟨rfl, g, rfl, rfl⟩ := rel
    cases at_
    refine ⟨rfl, by simp [readings, Shape.read], ?_⟩
    simpa [gasIn] using key price.1 price.2 (bound fit)
  · cases h

/-! ## Functions of the operands -/

private theorem back (c : Felt) : Felt.ofNat' c.val = c :=
  Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt c.isLt])

private theorem word_values : ∀ (n : Nat) (ts : List Shape) (xs : Sierra.Value), ts.length = n → xs.length = n →
    (∀ t ∈ ts, Join.number t = true) → readings ts (Sierra.singles xs) = xs.map (.word ·.val)
  | 0, [], [], _, _, _ => rfl
  | n + 1, t :: ts, x :: xs, a, b, h => by
    obtain ⟨_, rfl⟩ := of_number (h t (by simp))
    have rest := word_values n ts xs (by simpa using a) (by simpa using b) fun u mem => h u (by simp [mem])
    simp only [Sierra.singles, readings] at rest ⊢
    simp [rest]

@[simp] private theorem cursor_blank : (Shape.blank 1 == Shape.blank 1) = true := by
  show Shape.beq _ _ = true
  simp [Shape.beq]

@[simp] private theorem cursor_word (l : Option Nat) : (Shape.word l == Shape.blank 1) = false := by
  show Shape.beq _ _ = false
  simp [Shape.beq]

@[simp] private theorem cursor_enum (xs : List Shape) : (Shape.enum xs == Shape.blank 1) = false := by
  show Shape.beq _ _ = false
  simp [Shape.beq]

@[simp] private theorem cursor_array (n : Nat) : (Shape.array n == Shape.blank 1) = false := by
  show Shape.beq _ _ = false
  simp [Shape.beq]

@[simp] private theorem read_array (n : Nat) (a b : Felt) :
    (Shape.array n).read [a, b] = .cons (.word a.val) (.cons (.word b.val) .nil) := by
  simp [Shape.read, Shape.kept, Val.list]

@[simp] private theorem read_box (n : Nat) (v : Sierra.Value) : (Shape.box n).read v = Shape.kept v := by
  simp [Shape.read]

/-- A truth value and its selector. -/
private theorem read_bit (x : Bool) :
    (Shape.enum [.struct [], .struct []]).read [Sierra.bit x] = .variant x.toNat .nil := by
  have zero : Shape.chosen 2 (0 : Felt) = 0 := by decide
  have one : Shape.chosen 2 (1 : Felt) = 1 := by decide
  cases x <;> simp [Shape.read, Sierra.bit, zero, one, Shape.readVariant, Shape.readAll, Val.list]

/-- A cast that keeps the value or fails: `cond` is the test of `Join.outcome`. -/
private theorem cast_case {F : Trust.AirFns} {i : Impl} {l₁ l₂ : Option Nat} {b : Nat} {ts : List Shape} {p q r x : Felt}
    {outs : List Sierra.Value} {cond : Prop} [Decidable cond]
    (at_ : [[Shape.blank 1, .word l₂], [.blank 1]][b]? = some ts)
    (run : Join.outcome F i [.word x.val] = some (if cond then (0, [.word x.val]) else (1, [])))
    (rel : (b = 0 ∧ cond ∧ outs = [[q], [x]]) ∨ (b = 1 ∧ ¬cond ∧ outs = [[r]])) :
    ((Join.outcome F i ((readings [.blank 1, .word l₁] [[p], [x]]).drop 1)).map fun r =>
      (r.1, (readings [.blank 1, .word l₁] [[p], [x]]).take 1 ++ r.2)) = some (b, readings ts outs) := by
  rcases rel with ⟨rfl, yes, rfl⟩ | ⟨rfl, no, rfl⟩ <;> cases at_
  · simp [readings, run, yes]
  · simp [readings, run, no]

/-- **What `Join.outcome` computes is what raw Sierra allows**, if the records of the builtins are right.
`blank 1` is a cursor. -/
theorem outcome_agrees {F : Trust.AirFns} {R : RunContext} {b : Nat} {i : Impl} {ss ts : List Shape}
    {tss : List (List Shape)} {ins outs : List Sierra.Value}
    (h : Join.computes i ss tss = true) (at_ : tss[b]? = some ts) (rel : (strictSem i R).rel b ins outs)
    (fit : AllFit ss ins) (post : V1.Provenance.Post i F R.heap b ins outs) :
    ((Join.outcome F i ((readings ss ins).drop (ss.filter (· == .blank 1)).length)).map fun r =>
      (r.1, (readings ss ins).take (ss.filter (· == .blank 1)).length ++ r.2)) = some (b, readings ts outs) := by
  have record {K : Trust.Kind} (need : V1.Provenance.needs i = [(K, 0)])
      (one : ∀ K b xs ys, V1.Provenance.step i K b xs ys = 1) {p : Felt} {rest : List Sierra.Value}
      (first : ins = [p] :: rest) : K.Instance F R.heap p := by
    have := post K 0 (by simp [need]) p (by simp [first]) 0 (by simp [one])
    rwa [V1.Provenance.add_zero_mul] at this
  unfold Join.computes at h
  split at h <;> first
    | exact (Bool.false_ne_true h).elim
    | (split at h; rotate_left; exact (Bool.false_ne_true h).elim)
  · -- pedersen
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨a, b', c⟩ := h
    obtain ⟨rfl, p, xs, ys, rfl, rfl, kept⟩ := rel
    have right := record (K := .pedersen) (by simp [V1.Provenance.needs, V1.Provenance.builtinKind])
      (fun _ _ _ _ => by simp [V1.Provenance.step]) rfl _ _ kept
    cases at_
    match xs, kept.1 with
    | [x, y], _ =>
      subst right
      have len := kept.2.1
      have out := word_values 1 [_] (F.pedersen [x, y]) rfl len (by simpa using c)
      obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b'
      simp only [readings] at out
      have cells : Sierra.singles [x, y] = [[x], [y]] := rfl
      simp [Join.outcome, readings, back, cells, out]
  · -- hades_permutation
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨a, b', c, r⟩ := h
    obtain ⟨rfl, p, xs, ys, rfl, rfl, kept⟩ := rel
    have right := record (K := .poseidon) (by simp [V1.Provenance.needs, V1.Provenance.builtinKind])
      (fun _ _ _ _ => by simp [V1.Provenance.step]) rfl _ _ kept
    cases at_
    match xs, kept.1 with
    | [x, y, z], _ =>
      subst right
      have out := word_values 3 [_, _, _] (F.poseidon [x, y, z]) rfl kept.2.1 (by simpa using r)
      obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b'; obtain ⟨_, rfl⟩ := of_number c
      simp only [readings] at out
      have cells : Sierra.singles [x, y, z] = [[x], [y], [z]] := rfl
      simp [Join.outcome, readings, back, cells, out]
  · -- storage_base_address_from_felt252
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨rfl, p, x, rfl, rfl⟩ := rel
    cases at_
    simp [Join.outcome, readings]
  · -- constants
    obtain ⟨_, rfl⟩ := of_number h
    obtain ⟨rfl, rfl, rfl⟩ := rel
    cases at_
    simp [Join.outcome, readings]
  · -- sums and differences in the field
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨a, b', c⟩ := h
    obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b'; obtain ⟨_, rfl⟩ := of_number c
    obtain ⟨rfl, x, y, rfl, rfl⟩ := rel
    cases at_
    simp [Join.outcome, readings, back]
  · -- wide products
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨a, b', c⟩ := h
    obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b'; obtain ⟨_, rfl⟩ := of_number c
    obtain ⟨rfl, x, y, z, rfl, rfl, eq⟩ := rel
    cases at_
    simp [Join.outcome, readings, eq]
  · -- bool_to_felt252
    obtain ⟨_, rfl⟩ := of_number h
    obtain ⟨rfl, rfl⟩ := rel
    cases at_
    match outs, fit.1 with
    | [v], _ =>
      have one := (first fit).1
      simp only [Shape.Fits] at one
      obtain ⟨c, inner, rfl, len, variant⟩ := one
      have none : inner = [] := List.eq_nil_of_length_eq_zero (by simpa [Shape.widest, Shape.size, Shape.total] using len)
      subst none
      have two : c = 0 ∨ c = 1 := by
        cases found : (List.range 2).find? (Shape.selector 2 · == c) with
        | none =>
          have : Shape.chosen 2 c = 2 := by simp only [Shape.chosen, found, Option.getD_none]
          simp [this, Shape.FitsVariant] at variant
        | some k =>
          have same := List.find?_some found
          have lt := List.mem_range.mp (List.mem_of_find?_eq_some found)
          simp only [beq_iff_eq] at same
          match k, lt with
          | 0, _ => exact .inl (same.symm.trans (by decide))
          | 1, _ => exact .inr (same.symm.trans (by decide))
      have zero : Shape.chosen 2 (0 : Felt) = 0 := by decide
      have one : Shape.chosen 2 (1 : Felt) = 1 := by decide
      have value : (0 : Felt).val = 0 ∧ (1 : Felt).val = 1 := by decide
      rcases two with rfl | rfl <;>
        simp [Join.outcome, readings, Shape.read, zero, one, Shape.readVariant,
          Shape.readAll, Val.list, value]
  · -- tests against zero
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨x, rfl, ⟨rfl, eq, rfl⟩ | ⟨rfl, ne, rfl⟩⟩ := rel <;> cases at_
    · simp [Join.outcome, readings, eq]
    · simp [Join.outcome, readings, ne]
  · -- operations on truth values
    rename_i op _ _
    obtain ⟨rfl, x, y, rfl, rfl⟩ := rel
    cases at_
    have test : ∀ z : Bool, (z.toNat == 1) = z := by decide
    simp [Join.outcome, readings, read_bit, test]
  · -- equality of numbers
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨x, y, rfl, rfl, ⟨rfl, ne⟩ | ⟨rfl, rfl⟩⟩ := rel <;> cases at_
    · have ne : x.val ≠ y.val := fun h => ne (Fin.ext h)
      simp [Join.outcome, readings, ne]
    · simp [Join.outcome, readings]
  · -- narrow intervals
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨p, x, rfl, rel⟩ := rel
    exact cast_case at_ (by simp [Join.outcome, back])
      (rel.imp (fun ⟨a, b, c⟩ => ⟨a, c, b⟩) fun ⟨a, b, c⟩ => ⟨a, Nat.not_lt.mpr c, b⟩)
  · -- wide intervals
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨p, x, rfl, rel⟩ := rel
    exact cast_case at_ (by simp [Join.outcome, back])
      (rel.imp (fun ⟨a, b, c⟩ => ⟨a, c, b⟩) fun ⟨a, b, c⟩ => ⟨a, Nat.not_lt.mpr c, b⟩)
  · -- casts from a zero-based type
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨p, x, rfl, rel⟩ := rel
    exact cast_case at_ (by simp [Join.outcome])
      (rel.imp id fun ⟨a, b, c⟩ => ⟨a, Nat.not_lt.mpr b, c⟩)
  · -- casts from a positive type
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨p, x, rfl, -, rel⟩ := rel
    exact cast_case at_ (by simp [Join.outcome])
      (rel.imp id fun ⟨a, b, c⟩ => ⟨a, Nat.not_lt.mpr b, c⟩)
  · -- casts to an unsigned type
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨p, x, rfl, rel⟩ := rel
    exact cast_case at_ (by simp [Join.outcome, back])
      (rel.imp (fun ⟨a, b, _, c⟩ => ⟨a, b, c⟩) fun ⟨a, b, c⟩ => ⟨a, Int.not_le.mpr b, c⟩)
  · -- casts with two bounds
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1; obtain ⟨_, rfl⟩ := of_number h.2
    obtain ⟨p, x, rfl, rel⟩ := rel
    exact cast_case (cond := _ ≤ Sierra.asInt x ∧ Sierra.asInt x < _) at_ (by simp [Join.outcome, back])
      (rel.imp (fun ⟨a, b, b', c⟩ => ⟨a, ⟨b, b'⟩, c⟩) fun ⟨a, b, c⟩ => ⟨a, by omega, c⟩)
  · -- casts from the field
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨size, a, b'⟩ := h
    obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b'
    obtain ⟨p, x, rfl, rel⟩ := rel
    simp only [Sierra.represents_iff size] at rel
    exact cast_case at_ (by simp [Join.outcome, back])
      (rel.imp (fun ⟨a, b, c⟩ => ⟨a, c, b⟩) fun ⟨a, b, c⟩ => ⟨a, c, b⟩)
  · -- bounded_int_constrain
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨a, b', c⟩ := h
    obtain ⟨_, rfl⟩ := of_number a; obtain ⟨_, rfl⟩ := of_number b'; obtain ⟨_, rfl⟩ := of_number c
    obtain ⟨p, x, rfl, rfl, ⟨rfl, lt⟩ | ⟨rfl, le⟩⟩ := rel <;> cases at_
    · simp [Join.outcome, readings, back, lt]
    · simp [Join.outcome, readings, back, Int.not_lt.mpr le]
  · -- array_len
    rename_i n _ _ _ _
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, rfl⟩ := of_number h.1
    obtain ⟨j, inv⟩ := Option.isSome_iff_exists.mp h.2
    replace rel : (Sierra.arrayLength n).rel b ins outs := rel
    unfold Sierra.arrayLength at rel
    split at rel
    · obtain ⟨rfl, x, y, rfl, rfl⟩ := rel
      cases at_
      simp [Join.outcome, readings, back, *]
    · obtain ⟨rfl, x, y, q, rfl, rfl, eq⟩ := rel
      cases at_
      have quotient : Felt.div? (y - x) (Felt.ofNat' n) = some q := by
        have some_ : Felt.div? (y - x) (Felt.ofNat' n) = some ((y - x) * j) := by simp [Felt.div?, inv]
        rw [some_, Felt.div?_of_product (y := q) (by rw [eq]; exact some_)]
      simp [Join.outcome, readings, back, *]
  · -- array_get
    obtain ⟨_, rfl⟩ := of_number h
    obtain ⟨p, x, y, k, rfl, ⟨rfl, lt, rfl⟩ | ⟨rfl, lt, rfl⟩⟩ := rel <;> cases at_
    · simp [Join.outcome, readings, back, lt]
    · have no : ¬(y - x - (k * Felt.ofNat' _ + 1)).val < 340282366920938463463374607431768211456 := fun h =>
        Sierra.not_both_small _ _ (Sierra.sub_add_sub_add_one (y - x) _) h lt
      simp [Join.outcome, readings, back, no]

/-- **The functions of the comparison are those of raw Sierra**, if the records of the builtins are right. -/
theorem Join.agrees_function (J : Join) {F : Trust.AirFns} {R : RunContext} {refund : Nat → List Val → Nat}
    {lib b : Nat} {i : Impl} {ss ts : List Shape} {tss : List (List Shape)}
    {ins outs : List Sierra.Value} (impl : J.impl lib 0 = some i)
    (h : Join.computes i ss tss = true) (at_ : tss[b]? = some ts) (rel : (strictSem i R).rel b ins outs)
    (fit : AllFit ss ins) (post : V1.Provenance.Post i F R.heap b ins outs) :
    (J.others F R refund).call lib (ss.filter (· == .blank 1)).length (readings ss ins) =
      some (b, readings ts outs) := by
  simp only [Others.call, Join.others, Join.apply, impl, Option.bind_eq_bind, Option.bind_some]
  exact outcome_agrees h at_ rel fit post

end HairyCairoChecker.Improve
