import HairyCairoSpec.Refine.Chain
import HairyCairoSpec.Refine.Field
import HairyCairoSpec.Refine.Flow
import HairyCairoSpec.Refine.Libfuncs.Guarantee
import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Sierra.Libfuncs.DoubleDiv

/-! # Checking 256-bit division

Four range checks bound the quotient and remainder. A lexicographic
comparison proves the remainder smaller than the divisor. There is a
single deferred product. In the high digit exactly one cross term can
be nonzero, and one of its factors fits in 64 bits, so it is exact.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace WideDiv

theorem divmod {x d q r : Nat} (lt : r < d) (eq : x = q * d + r) :
    q = x / d ∧ r = x % d := by
  rw [eq, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  exact ⟨rfl, rfl⟩

theorem idempotent {c : Felt} (hc : c = c * c) : c.val < 2 := by
  rcases CairoPrime.idempotent hc with h | h <;> rw [h] <;> decide

/-- Lexicographic comparison by one of two checked differences. -/
theorem remainder {d e r s : Felt}
    (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128)
    (hr : r.val < 2 ^ 128) (hs : s.val < 2 ^ 128)
    (check : (e - s = 0 ∧ (d - r - Felt.ofInt 1).val < 2 ^ 128) ∨
      (e - s ≠ 0 ∧ (e - s).val < 2 ^ 128)) :
    wideValue r s < wideValue d e := by
  unfold wideValue
  rcases check with ⟨eq, low⟩ | ⟨ne, high⟩
  · have eq' : (e - s).val = 0 := congrArg Fin.val eq
    rw [Felt.val_sub] at eq'
    rw [Felt.val_sub, Felt.val_sub, show (Felt.ofInt 1).val = 1 by decide] at low
    simp only [PRIME_eq] at low eq'
    omega
  · have ne' : (e - s).val ≠ 0 := fun h => ne (Fin.ext h)
    rw [Felt.val_sub] at ne' high
    simp only [PRIME_eq] at ne' high
    omega

/-- The lowest carry is a bit. The natural equation follows without any
assumption about the hinted carry. -/
theorem lower {x lo r c : Felt} (hx : x.val < 2 ^ 128) (hl : lo.val < 2 ^ 128)
    (hr : r.val < 2 ^ 128) (hc : c.val < 2)
    (eq : lo + r - x = c * Felt.ofInt (2 ^ 128)) :
    lo.val + r.val = c.val * 2 ^ 128 + x.val := by
  have p := two_pow_251_lt_PRIME
  have h := CairoPrime.sub_add (lo + r) x
  rw [eq] at h
  have v := congrArg Fin.val h.symm
  rw [Felt.val_add, Felt.val_add, exact_scale128 (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at v
  exact v

/-- Each test of a hint comparing two factors merely picks their order.
Neither branch requires the comparison itself to be true. -/
def Order (x y u v : Felt) : Prop := (u = y ∧ v = x) ∨ (u = x ∧ v = y)

theorem orderProduct {x y u v : Felt} (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (order : Order x y u v) (fix : (u + Felt.ofInt (2 ^ 128 - 2 ^ 64)).val < 2 ^ 128) :
    (u * v).val = x.val * y.val ∧ (u * v).val < 2 ^ 192 := by
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Nat.mul_comm]
    exact exact_product (shifted_bound (limit := 2 ^ 64) (by decide) hy fix) hx
  · exact exact_product (shifted_bound (limit := 2 ^ 64) (by decide) hx fix) hy

/-- The top two quotient limbs and divisor determine the surviving
cross product. Either arm forces the coefficient above it to be zero. -/
def Choice (q t d e u v : Felt) : Prop :=
  (t = 0 ∧ Order q e u v) ∨ (e = 0 ∧ Order t d u v)

theorem cross {q t d e u v : Felt} (hq : q.val < 2 ^ 128) (ht : t.val < 2 ^ 128)
    (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128)
    (pick : Choice q t d e u v) (fix : (u + Felt.ofInt (2 ^ 128 - 2 ^ 64)).val < 2 ^ 128) :
    (u * v).val = q.val * e.val + t.val * d.val ∧ (u * v).val < 2 ^ 192 ∧
      t.val * e.val = 0 := by
  rcases pick with ⟨rfl, order⟩ | ⟨rfl, order⟩
  · obtain ⟨eq, bound⟩ := orderProduct hq he order fix
    simp [eq] at bound ⊢
    exact bound
  · obtain ⟨eq, bound⟩ := orderProduct ht hd order fix
    simp [eq] at bound ⊢
    exact bound

/-- Combine the low carry and the exact cross product only after the
consumer establishes both candidate limbs of the low product. -/
theorem double {x y d e q t r s c hi lo u v : Felt}
    (hx : x.val < 2 ^ 128)
    (hq : q.val < 2 ^ 128) (ht : t.val < 2 ^ 128)
    (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128)
    (hr : r.val < 2 ^ 128) (hs : s.val < 2 ^ 128)
    (lt : wideValue r s < wideValue d e)
    (low : lo + r - x = c * Felt.ofInt (2 ^ 128)) (hc : c = c * c)
    (pick : Choice q t d e u v) (fix : (u + Felt.ofInt (2 ^ 128 - 2 ^ 64)).val < 2 ^ 128)
    (high : y = c + hi + s + u * v)
    (ok : MulOK q d hi lo) : DoubleDivResult x y d e q t r s := by
  have cb := idempotent hc
  obtain ⟨hh, hl, product⟩ := ok
  have low' := lower hx hl hr cb low
  have p := two_pow_251_lt_PRIME
  obtain ⟨term, bound, none⟩ := cross hq ht hd he pick fix
  have high' := congrArg Fin.val high
  rw [Felt.val_add, Felt.val_add, Felt.val_add] at high'
  simp only [PRIME_eq] at high'
  have y' : y.val = c.val + hi.val + s.val + (u * v).val := by omega
  refine ⟨hq, ht, hr, hs, divmod lt ?_⟩
  unfold wideValue
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc q.val,
    Nat.mul_right_comm t.val _ d.val, ← Nat.mul_assoc _ e.val,
    Nat.mul_right_comm t.val _ e.val, none]
  omega

end WideDiv

theorem valid_product {q d hi lo : Felt} (ok : TokenKind.product.Valid [q, d, hi, lo]) :
    MulOK q d hi lo := by
  obtain ⟨_, _, _, _, eq, h⟩ := ok
  cases eq
  exact h

/-- The multiplication consumer must verify the low quotient and
divisor limbs before quotient or remainder can be used. -/
def doubleDivDeferred : Deferred where
  kind := .product
  offset := 3
  count := 1
  back := true
  discard := true
  weak := doubleDivWitness
  strong := guaranteedDoubleDiv
  pre := rfl
  prove := by
    rintro b ins outs typed ⟨rfl, p, x, y, d, e, q, t, r, s, hi, lo, rfl, rfl, hq, result⟩
    obtain ⟨_, _, _, _, _, eq, _, _, hd, _⟩ := typed
    cases eq
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro tok mem
      simp only [List.drop_succ_cons, List.drop_zero, List.mem_singleton] at mem
      exact ⟨q, d, hi, lo, mem, hq, hd⟩
    · intro valid
      have ok := valid_product (valid [q, d, hi, lo] (by simp))
      exact ⟨rfl, p, x, y, d, e, q, t, r, s, hi, lo, rfl, rfl, ok, result ok⟩


namespace WideDiv

/-- Compare two pairs of limbs. When the high limbs agree, subtract
one from the low-limb difference before range-checking it. -/
def compare (rc : CellRef) (j : Nat) (d r : CellRef)
    (delta u start finish : Nat) (align : Bool) : Flow :=
  let left := Flow.checks (start + incApBy align) [
    diff (tmp u) d (.deref r) align,
    diff (tmp (u+1)) (tmp u) (.imm 1) false,
    atPtr (tmp (u+1)) rc j]
  let pad := if align then Flow.reserve (start+1) 1 else Flow.checks start []
  Flow.fork (tmp delta) start align
    (left.seq (.jump finish (if align then 3 else 1)))
    (pad.seq (.checks finish [atPtr (tmp delta) rc j]))

variable {mem : Memory} {s : Registers}

theorem compare_sound {rc cd cr : CellRef} {k n j delta u start finish : Nat}
    {align : Bool} {p d e r t : Felt} {vs : List Value} {sem : LibfuncSem}
    {ins : List RefExpr}
    (entry : Entry mem s sem ins vs (some (rc, k)) n) (hp : rc.read mem s = some p)
    (lt : j < k + n) (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128)
    (hr : r.val < 2 ^ 128) (ht : t.val < 2 ^ 128)
    (rd : cd.read mem s = some d) (rr : cr.read mem s = some r)
    (diff : (tmp delta).read mem s = some (e - t))
    (fork : (compare rc j cd cr delta u start finish align).Holds mem s) :
    wideValue r t < wideValue d e := by
  apply remainder hd he hr ht
  rcases fork with ⟨zero, ⟨sub, pred, rc', -⟩, -⟩ | ⟨_, top, ne, _, rc', -⟩
  · exact Or.inl ⟨Option.some.inj (diff.symm.trans zero),
      check_bound entry hp rc' (read_diff pred (read_diff sub rd rr) rfl) lt⟩
  · cases top.symm.trans diff
    exact Or.inr ⟨ne, check_bound entry hp rc' diff lt⟩

/-- Write the two operands in a hint-selected order. -/
def copies (d u : Nat) (a b : CellRef) (first second : Bool) : Flow :=
  .checks d [⟨tmp u, .deref a, first⟩, ⟨tmp (u+1), .deref b, second⟩]

/-- The nested conditionals choosing the upper cross product. Both leaves
of the first arm jump past the second arm to the common continuation. -/
def select (start u : Nat) (extra : Bool) (q t d e : CellRef) : Flow :=
  let left := Flow.fork (tmp (u+2)) (start+1) true
    ((copies (start+2) u e q true extra).seq (.jump (u+3) 14))
    ((copies (start+2) u q e true extra).seq (.jump (u+3) 10))
  let right := Flow.fork (tmp (u+2)) (start+2) true
    ((copies (start+3) u d t extra false).seq (.jump (u+3) 2))
    (copies (start+3) u t d extra false)
  Flow.fork t start true left ((Flow.checks (start+1) [⟨e, .imm 0, true⟩]).seq right)

theorem copied {a b : CellRef} {x y : Felt} {inc : Bool}
    (eq : Check.Holds mem s ⟨a, .deref b, inc⟩)
    (ha : a.read mem s = some x) (hb : b.read mem s = some y) : x = y := by
  simpa [Check.Holds, ResOperand.eval, ha, hb, eq_comm] using eq

theorem select_sound {start index : Nat} {extra : Bool}
    {cq ct cd ce : CellRef} {q t d e u v : Felt}
    (hq : cq.read mem s = some q) (ht : ct.read mem s = some t)
    (hd : cd.read mem s = some d) (he : ce.read mem s = some e)
    (hu : (tmp index).read mem s = some u) (hv : (tmp (index+1)).read mem s = some v)
    (fork : (select start index extra cq ct cd ce).Holds mem s) :
    Choice q t d e u v := by
  rcases fork with ⟨zero, left⟩ | ⟨_, _, _, ⟨z, -⟩, right⟩
  · refine Or.inl ⟨Option.some.inj (ht.symm.trans zero), ?_⟩
    rcases left with ⟨_, ⟨a, b, -⟩, -⟩ | ⟨_, _, _, ⟨a, b, -⟩, -⟩
    · exact Or.inl ⟨copied a hu he, copied b hv hq⟩
    · exact Or.inr ⟨copied a hu hq, copied b hv he⟩
  · refine Or.inr ⟨Option.some.inj (he.symm.trans (read_imm z)), ?_⟩
    rcases right with ⟨_, ⟨a, b, -⟩, -⟩ | ⟨_, _, _, a, b, -⟩
    · exact Or.inl ⟨copied a hu hd, copied b hv ht⟩
    · exact Or.inr ⟨copied a hu ht, copied b hv hd⟩

end WideDiv


/-- The exact control flow emitted by int/unsigned256.rs in Cairo 2.19.6. -/
def doubleDivCode (rc : CellRef) (k : Nat) (x y d e : CellRef) : Flow :=
  let pre := Flow.checks 0 [
    atPtr (tmp 0) rc k true, atPtr (tmp 1) rc (k+1) true,
    atPtr (tmp 2) rc (k+2) true, atPtr (tmp 3) rc (k+3) true,
    diff (tmp 4) e (.deref (tmp 3))]
  let cmp := WideDiv.compare rc (k+4) d (tmp 2) 4 5 5 7 true
  let low := Flow.checks 7 [
    plus (tmp 9) (tmp 7) (.deref (tmp 2)), diff (tmp 10) (tmp 9) (.deref x),
    times (tmp 10) (tmp 11) (.imm (2 ^ 128)), times (tmp 11) (tmp 11) (.deref (tmp 11))]
  let select := WideDiv.select 11 12 true (tmp 0) (tmp 1) d e
  let high := Flow.checks 15 [
    plus (tmp 15) (tmp 12) (.imm (2 ^ 128 - 2 ^ 64)), atPtr (tmp 15) rc (k+5),
    times (tmp 16) (tmp 12) (.deref (tmp 13)), plus (tmp 17) (tmp 11) (.deref (tmp 8)),
    plus (tmp 18) (tmp 17) (.deref (tmp 3)), plus y (tmp 18) (.deref (tmp 16)) false]
  pre.seq (cmp.seq (low.seq (select.seq high)))

/-- The final four-cell token contains quotient low, divisor low,
the high candidate product, and its low candidate. -/
def doubleDivImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref x, .deref y], [.deref d, .deref e]] => do
    let (rc, k) ← r.asBuffer
    (doubleDivCode rc k x y d e).build [
      advance rc k 6, [.deref (tmp 0), .deref (tmp 1)], [.deref (tmp 2), .deref (tmp 3)],
      [.deref (tmp 0), .deref d, .deref (tmp 8), .deref (tmp 7)]] (some (rc, k)) 6
  | _ => none

set_option maxHeartbeats 600000 in
theorem doubleDivImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : doubleDivImpl ins = some c) : c.Implements doubleDivWitness ins := by
  unfold doubleDivImpl at h
  split at h
  case h_2 => cases h
  rename_i r cx cy cd ce
  obtain ⟨⟨rc, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  apply Flow.sound (sem := fun _ => doubleDivWitness) h
  intro mem frame vs entry checks
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hr entry.inputs
  obtain ⟨x, y, _, hx, hy, h₂, rfl⟩ :=
    inputPair (r := [.deref cx, .deref cy]) (a := cx) (b := cy) rfl tail
  obtain ⟨d, e, _, hd, he, done, rfl⟩ :=
    inputPair (r := [.deref cd, .deref ce]) (a := cd) (b := ce) rfl h₂
  cases done
  obtain ⟨_, _, _, _, _, eq, X, _, D, E, -⟩ := entry.typed
  cases eq
  obtain ⟨q, hq⟩ := read_tmp frame 0 entry.total
  obtain ⟨t, ht⟩ := read_tmp frame 1 entry.total
  obtain ⟨r, hrem⟩ := read_tmp frame 2 entry.total
  obtain ⟨s, hs⟩ := read_tmp frame 3 entry.total
  obtain ⟨lo, hl⟩ := read_tmp frame 7 entry.total
  obtain ⟨hi, hh⟩ := read_tmp frame 8 entry.total
  obtain ⟨carry, hc⟩ := read_tmp frame 11 entry.total
  obtain ⟨u, hu⟩ := read_tmp frame 12 entry.total
  obtain ⟨v, hv⟩ := read_tmp frame 13 entry.total
  obtain ⟨⟨rq, rt, rr, rs, delta, -⟩, cmp, ⟨a, b, m, sq, -⟩, pick,
    fix, rf, prod, add, add', top, -⟩ := checks
  have Q := check_bound entry hp rq hq
  have T := check_bound entry hp rt ht
  have R := check_bound entry hp rr hrem
  have S := check_bound entry hp rs hs
  have lt := WideDiv.compare_sound entry hp (by omega) D E R S hd hrem (read_diff delta he hs) cmp
  have low := Option.some.inj ((read_diff b (read_plus a hl hrem) hx).symm.trans
    (read_times m hc rfl))
  have bit := Option.some.inj (hc.symm.trans (read_times sq hc hc))
  have chosen := WideDiv.select_sound hq ht hd he hu hv pick
  have small := check_bound entry hp rf (read_plus fix hu rfl)
  have high := Option.some.inj (hy.symm.trans
    (read_plus top (read_plus add' (read_plus add hc hh) hs) (read_times prod hu hv)))
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 6], [q, t], [r, s], [q, d, hi, lo]],
    ?_, rfl, p + Felt.ofInt k, x, y, d, e, q, t, r, s, hi, lo, rfl, rfl, Q,
    WideDiv.double X Q T D E R S lt low bit chosen small high⟩
  simp [evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, hq, ht, hrem, hs, hd, hh, hl]

end HairyCairoSpec.Refine
