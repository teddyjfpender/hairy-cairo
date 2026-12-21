import HairyCairoSpec.Source.Core.Int

/-! # Source side of the generic signed laws

Each law is a resolved declaration shape, parametrized by the signed width
and, for the conversion, by the literal fallback. A declaration is covered
when its resolved body *equals* the shape (so names, layout and comments are
free, and a changed literal, comparison, method or width is not). For every
width, the theorems below prove that the integer-core evaluation of the shape
is the `SignedOps` meaning, including the exact range consumption:

* `pair .i128`: full-width comparison (`IntCmp`) with checked add and sub
  (`IntAddSub`), equal to `Pair.score` and `Pair.used`;
* `pair w` for `w ≠ .i128`: comparison, checked add and sub and, where the
  width has one, the wide product (`WideMul`), equal to `Pair.score`;
* `conv w k`: `try_into` (`TryInto`) followed by `into` (`Into`) or the
  literal `k`, equal to `choose w x k` and `consumption`.

The machine side of each law is in the checker (`SignedPair`, `SignedConv`).
-/

namespace HairyCairoSpec.Source.Core.Int

open HairyCairoSpec.Source.SignedOps HairyCairoSpec.Math.Signed

namespace Law

private def fl (n : Int) : Expr := .lit .felt n
private def pick (c : Expr) (y n : Int) : Expr := .cond c (fl y) (fl n)

/-- `cmp(a: i128, b: i128) -> felt252` of the full-width shape. -/
def pairFull : Expr :=
  .bind 0 (pick (.cmp .lt (.var 1) (.var 0)) 1 0) <|
  .bind 0 (pick (.cmp .le (.var 2) (.var 1)) 10 0) <|
  .bind 0 (pick (.cmp .eq (.var 3) (.var 2)) 100 0) <|
  .bind 0 (pick (.cmp .ne (.var 4) (.var 3)) 1000 0) <|
  .bind 2 (.ovf false (.var 5) (.var 4)) <|
  .bind 2 (.ovf true (.var 7) (.var 6)) <|
  .bind 0 (.add (pick (.var 2) 10000 0) (pick (.var 0) 20000 0)) <|
  .add (.add (.add (.add (.add (.add (.var 8) (.var 7)) (.var 6)) (.var 5)) (.var 0))
    (.into (.var 4))) (.into (.var 2))

/-- The narrow shape, with the wide product exactly when the width has one. -/
def pairSmall (wide : Bool) : Expr :=
  .bind 2 (.ovf false (.var 1) (.var 0)) <|
  .bind 2 (.ovf true (.var 3) (.var 2)) <|
  .bind 0 (pick (.cmp .lt (.var 5) (.var 4)) 1 0) <|
  .bind 0 (pick (.cmp .eq (.var 6) (.var 5)) 1 0) <|
  if wide then
    .bind 0 (.wide (.var 7) (.var 6)) <|
    .bind 0 (.add (pick (.var 5) 1 0) (pick (.var 3) 2 0)) <|
    .add (.add (.add (.add (.add (.into (.var 7)) (.into (.var 5))) (.var 3)) (.var 2))
      (.into (.var 1))) (.var 0)
  else
    .bind 0 (.add (pick (.var 4) 1 0) (pick (.var 2) 2 0)) <|
    .add (.add (.add (.add (.into (.var 6)) (.into (.var 4))) (.var 2)) (.var 1)) (.var 0)

/-- The comparison and arithmetic shape at a width. -/
def pair (w : Width) : Expr := if w = .i128 then pairFull else pairSmall w.wide

/-- `conv(x: felt252) -> felt252`: `try_into` then `into`, else the literal. -/
def conv (w : Width) (k : Int) : Expr :=
  .bind 0 (.tryInto (.i w) (.var 0)) (.opt (.var 0) (.into (.var 0)) (fl k))

end Law

section Steps

variable {fs : List Fn} {env : List Val}

private theorem e_var {i : Nat} {v : Val} (h : env[i]? = some v) :
    eval fs env (.var i) = some (v, 0) := by
  simp [eval, h]

private theorem e_felt (n : Int) : eval fs env (.lit .felt n) = some (.felt (Felt.ofInt n), 0) := rfl

private theorem e_pick {c : Expr} {b : Bool} {k : Nat} (h : eval fs env c = some (.bool b, k))
    (y n : Int) : eval fs env (Law.pick c y n) =
      some (.felt (if b then Felt.ofInt y else Felt.ofInt n), k) := by
  unfold Law.pick
  rw [eval, h]
  cases b <;> rfl

private theorem e_cmp {op : Cmp} {i j : Nat} {w : Width} {a b : Int}
    (hi : env[i]? = some (.int (.i w) a)) (hj : env[j]? = some (.int (.i w) b)) :
    eval fs env (.cmp op (.var i) (.var j)) = some (.bool (op.test a b), op.cost) := by
  rw [eval, e_var hi, e_var hj]
  simp

private theorem e_ovf (sub : Bool) {i j : Nat} {w : Width} {a b : Int}
    (hi : env[i]? = some (.int (.i w) a)) (hj : env[j]? = some (.int (.i w) b)) :
    eval fs env (.ovf sub (.var i) (.var j)) =
      some (.tuple [.int (.i w) (overflowing sub w.half a b).2,
        .bool ((overflowing sub w.half a b).1 != .eq)], advance w (overflowing sub w.half a b).1) := by
  rw [eval, e_var hi, e_var hj]
  simp [Word.overflowing]

private theorem e_wide {i j : Nat} {w v : Width} {a b : Int} (d : w.double = some v)
    (hi : env[i]? = some (.int (.i w) a)) (hj : env[j]? = some (.int (.i w) b)) :
    eval fs env (.wide (.var i) (.var j)) = some (.int (.i v) (product a b), 0) := by
  rw [eval, e_var hi, e_var hj]
  simp [Word.double, d]

private theorem e_into {i : Nat} {w : Width} {a : Int} (hi : env[i]? = some (.int (.i w) a)) :
    eval fs env (.into (.var i)) = some (.felt (Felt.ofInt a), 0) := by
  rw [eval, e_var hi]
  rfl

private theorem e_add {x y : Expr} {a b : Felt} {k l : Nat} (hx : eval fs env x = some (.felt a, k))
    (hy : eval fs env y = some (.felt b, l)) :
    eval fs env (.add x y) = some (.felt (a + b), k + l) := by
  rw [eval, hx, hy]
  rfl

private theorem e_bind0 {x body : Expr} {v : Val} {k : Nat} (hx : eval fs env x = some (v, k)) :
    eval fs env (.bind 0 x body) = (eval fs (v :: env) body).map fun r => (r.1, k + r.2) := by
  rw [eval, hx]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases eval fs (v :: env) body <;> rfl

private theorem e_bind2 {x body : Expr} {v₁ v₂ : Val} {k : Nat}
    (hx : eval fs env x = some (.tuple [v₁, v₂], k)) :
    eval fs env (.bind 2 x body) = (eval fs (v₂ :: v₁ :: env) body).map fun r => (r.1, k + r.2) := by
  rw [eval, hx]
  simp only [Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, ite_true,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  cases eval fs (v₂ :: v₁ :: env) body <;> rfl

private theorem e_try {i : Nat} {w : Width} {a : Felt} (hi : env[i]? = some (.felt a)) :
    eval fs env (.tryInto (.i w) (.var i)) =
      some (.opt ((converted w a).map (.int (.i w))), consumption w (fits w a)) := by
  rw [eval, e_var hi]
  simp [Word.convert]

end Steps

private theorem ofInt_lit : Felt.ofInt 2 = 2 ∧ Felt.ofInt 10 = 10 ∧ Felt.ofInt 100 = 100 ∧
    Felt.ofInt 1000 = 1000 ∧ Felt.ofInt 10000 = 10000 ∧ Felt.ofInt 20000 = 20000 :=
  ⟨Felt.ofInt_natCast 2, Felt.ofInt_natCast 10, Felt.ofInt_natCast 100, Felt.ofInt_natCast 1000,
    Felt.ofInt_natCast 10000, Felt.ofInt_natCast 20000⟩

private theorem ofInt_one : Felt.ofInt 1 = 1 := by
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, Felt.ofInt_natCast]
  rfl

private theorem ofInt_zero : Felt.ofInt 0 = 0 := by
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, Felt.ofInt_natCast]
  rfl

/-- The comparison and arithmetic shape computes the source score and consumes
exactly `Pair.used` range cells, at every width. -/
theorem Law.pair_eval (fs : List Fn) (w : Width) (u : Pair w) :
    eval fs [.int (.i w) u.b, .int (.i w) u.a] (Law.pair w) = some (.felt u.score, u.used) := by
  unfold Law.pair
  by_cases full : w = .i128
  · subst full
    simp only [ite_true, Law.pairFull]
    rw [e_bind0 (e_pick (e_cmp (op := .lt) rfl rfl) 1 0)]
    rw [e_bind0 (e_pick (e_cmp (op := .le) rfl rfl) 10 0)]
    rw [e_bind0 (e_pick (e_cmp (op := .eq) rfl rfl) 100 0)]
    rw [e_bind0 (e_pick (e_cmp (op := .ne) rfl rfl) 1000 0)]
    rw [e_bind2 (e_ovf false rfl rfl)]
    rw [e_bind2 (e_ovf true rfl rfl)]
    rw [e_bind0 (e_add (e_pick (e_var rfl) 10000 0) (e_pick (e_var rfl) 20000 0))]
    rw [e_add (e_add (e_add (e_add (e_add (e_add (e_var rfl) (e_var rfl)) (e_var rfl)) (e_var rfl))
      (e_var rfl)) (e_into rfl)) (e_into rfl)]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Val.felt.injEq]
    refine ⟨?_, ?_⟩
    · unfold Pair.score Pair.wrap
      simp only [ite_true, Cmp.test, decide_eq_true_eq, bne_iff_ne, ne_eq, ofInt_lit.2.1, ofInt_lit.2.2.1,
        ofInt_lit.2.2.2.1, ofInt_lit.2.2.2.2.1, ofInt_lit.2.2.2.2.2, ofInt_one,
        ofInt_zero]
    · unfold Pair.used Pair.wrap
      simp [Cmp.cost]
      omega
  · simp only [full, ite_false]
    have lits := ofInt_lit
    cases wide : w.wide
    · simp only [Law.pairSmall, Bool.false_eq_true, ite_false]
      rw [e_bind2 (e_ovf false rfl rfl)]
      rw [e_bind2 (e_ovf true rfl rfl)]
      rw [e_bind0 (e_pick (e_cmp (op := .lt) rfl rfl) 1 0)]
      rw [e_bind0 (e_pick (e_cmp (op := .eq) rfl rfl) 1 0)]
      rw [e_bind0 (e_add (e_pick (e_var rfl) 1 0) (e_pick (e_var rfl) 2 0))]
      rw [e_add (e_add (e_add (e_add (e_into rfl) (e_into rfl)) (e_var rfl)) (e_var rfl)) (e_var rfl)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Val.felt.injEq]
      refine ⟨?_, ?_⟩
      · unfold Pair.score Pair.wrap
        simp only [full, wide, ite_false, Bool.false_eq_true, Cmp.test, decide_eq_true_eq, bne_iff_ne,
          ne_eq, lits.1, ofInt_one, ofInt_zero]
      · unfold Pair.used Pair.wrap
        simp [Cmp.cost, full]
        omega
    · obtain ⟨v, d⟩ : ∃ v, w.double = some v := by
        cases w <;> simp_all [Width.wide, Width.double]
      simp only [Law.pairSmall, ite_true]
      rw [e_bind2 (e_ovf false rfl rfl)]
      rw [e_bind2 (e_ovf true rfl rfl)]
      rw [e_bind0 (e_pick (e_cmp (op := .lt) rfl rfl) 1 0)]
      rw [e_bind0 (e_pick (e_cmp (op := .eq) rfl rfl) 1 0)]
      rw [e_bind0 (e_wide d rfl rfl)]
      rw [e_bind0 (e_add (e_pick (e_var rfl) 1 0) (e_pick (e_var rfl) 2 0))]
      rw [e_add (e_add (e_add (e_add (e_add (e_into rfl) (e_into rfl)) (e_var rfl)) (e_var rfl))
        (e_into rfl)) (e_var rfl)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Val.felt.injEq]
      refine ⟨?_, ?_⟩
      · unfold Pair.score Pair.wrap
        simp only [full, wide, ite_false, ite_true, Cmp.test, decide_eq_true_eq, bne_iff_ne,
          ne_eq, lits.1, ofInt_one, ofInt_zero]
      · unfold Pair.used Pair.wrap
        simp [Cmp.cost, full]
        omega

/-- The conversion shape computes the checked conversion with its literal
fallback and consumes exactly `consumption` range cells, at every width. -/
theorem Law.conv_eval (fs : List Fn) (w : Width) (k : Int) (x : Felt) :
    eval fs [.felt x] (Law.conv w k) =
      some (.felt (choose w x (Felt.ofInt k)), consumption w (fits w x)) := by
  unfold Law.conv
  rw [e_bind0 (e_try rfl)]
  unfold choose
  cases h : converted w x with
  | none => rfl
  | some n => rfl

end HairyCairoSpec.Source.Core.Int
