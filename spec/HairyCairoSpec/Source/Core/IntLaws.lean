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
  literal `k`, equal to `choose w x k` and `consumption`;
* `sums cs`: for each `(w, k)` of the list `cs`, `try_into` at width `w`; then
  the sum, from zero, of each converted value or its literal `k`, equal to
  `total` and `spent`. Length, widths, order and literals are free.

The machine side of each law is in the checker (`SignedPair`, `SignedConv`,
`SignedSums`).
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

/-- The accumulation, with `n` options bound outside the running sum. After `j`
steps the next option is always variable `n`. -/
def sumTail (n : Nat) : List Int → Expr
  | [] => .var 0
  | k :: ks => .bind 0 (.opt (.var n) (.add (.var 1) (.into (.var 0))) (.add (.var 0) (fl k)))
      (sumTail n ks)

/-- Every `try_into` reads the parameter, below the `i` options already bound. -/
def sumHead (tail : Expr) : Nat → List Width → Expr
  | _, [] => tail
  | i, w :: ws => .bind 0 (.tryInto (.i w) (.var i)) (sumHead tail (i + 1) ws)

/-- `sums(x: felt252) -> felt252`: all conversions, then the updates of a
mutable sum that starts at zero. -/
def sums (cs : List (Width × Int)) : Expr :=
  sumHead (.bind 0 (fl 0) (sumTail cs.length (cs.map Prod.snd))) 0 (cs.map Prod.fst)

end Law

/-- The sum, from left to right, of the converted values or fallback literals. -/
def total (x : Felt) (cs : List (Width × Int)) : Felt :=
  cs.foldl (fun r c => r + choose c.1 x (Felt.ofInt c.2)) 0

/-- Range cells consumed by all conversions. -/
def spent (x : Felt) (cs : List (Width × Int)) : Nat :=
  (cs.map fun c => consumption c.1 (fits c.1 x)).sum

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

/-- The value of one conversion. -/
private def option (x : Felt) (w : Width) : Val := .opt ((converted w x).map (.int (.i w)))

private theorem sumHead_eval (fs : List Fn) (tail : Expr) (x : Felt) :
    ∀ (ws : List Width) (pre : List Val), eval fs (pre ++ [.felt x]) (Law.sumHead tail pre.length ws) =
      (eval fs ((ws.map (option x)).reverse ++ pre ++ [.felt x]) tail).map
        fun r => (r.1, (ws.map fun w => consumption w (fits w x)).sum + r.2)
  | [], pre => by simp [Law.sumHead]
  | w :: ws, pre => by
    have step := sumHead_eval fs tail x ws (option x w :: pre)
    rw [List.length_cons, List.cons_append] at step
    rw [Law.sumHead, e_bind0 (e_try (a := x) (by simp))]
    simp only [option] at step ⊢
    rw [step]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.sum_cons, Option.map_map, Function.comp_def, Nat.add_assoc]
    rfl

private theorem sumTail_eval (fs : List Fn) (x : Felt) (n : Nat) :
    ∀ (cs : List (Width × Int)) (r : Felt) (rs env : List Val), rs.length + cs.length = n →
      eval fs (.felt r :: rs ++ ((cs.map fun c => option x c.1).reverse ++ env))
        (Law.sumTail n (cs.map Prod.snd)) =
      some (.felt (cs.foldl (fun r c => r + choose c.1 x (Felt.ofInt c.2)) r), 0)
  | [], r, rs, env, _ => by simp [Law.sumTail, eval]
  | (w, k) :: cs, r, rs, env, h => by
    have found : (Val.felt r :: rs ++ ((((w, k) :: cs).map fun c => option x c.1).reverse ++ env))[n]? =
        some (option x w) := by
      rw [List.length_cons] at h
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_reverse (by simp; omega)]
      simp only [List.length_map, List.length_cons]
      rw [show cs.length + 1 - 1 - (n - (rs.length + 1)) = 0 by omega]
      rfl
    have one : eval fs (.felt r :: rs ++ ((((w, k) :: cs).map fun c => option x c.1).reverse ++ env))
        (.opt (.var n) (.add (.var 1) (.into (.var 0))) (.add (.var 0) (.lit .felt k))) =
        some (.felt (r + choose w x (Felt.ofInt k)), 0) := by
      rw [eval, e_var found]
      unfold option choose
      cases converted w x with
      | none => rfl
      | some m => rfl
    have rest := sumTail_eval fs x n cs (r + choose w x (Felt.ofInt k)) (.felt r :: rs)
      (option x w :: env) (by simp only [List.length_cons] at h ⊢; omega)
    change eval fs _ (.bind 0 (.opt (.var n) (.add (.var 1) (.into (.var 0)))
      (.add (.var 0) (.lit .felt k))) (Law.sumTail n (cs.map Prod.snd))) = _
    rw [e_bind0 one]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] at rest ⊢
    rw [rest]
    simp

/-- The conversion sum computes `total` and consumes exactly `spent` range
cells, for every list of widths and literals. -/
theorem Law.sums_eval (fs : List Fn) (cs : List (Width × Int)) (x : Felt) :
    eval fs [.felt x] (Law.sums cs) = some (.felt (total x cs), spent x cs) := by
  have h := sumHead_eval fs (.bind 0 (.lit .felt 0) (Law.sumTail cs.length (cs.map Prod.snd))) x
    (cs.map Prod.fst) []
  have t := sumTail_eval fs x cs.length cs 0 [] [.felt x] (by simp)
  simp only [List.nil_append, List.length_nil, List.append_nil] at h
  unfold Law.sums Law.fl
  rw [h, e_bind0 (e_felt 0), ofInt_zero]
  simp only [List.cons_append, List.nil_append] at t
  simp only [List.map_map, Function.comp_def]
  rw [t]
  simp [total, spent]

end HairyCairoSpec.Source.Core.Int
