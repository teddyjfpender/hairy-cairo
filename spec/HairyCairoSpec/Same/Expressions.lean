import HairyCairoSpec.Same.Functions

/-!
# Values as expressions

The checker writes the value of each variable as an expression over atoms, the values that nothing
is known about. Expressions are kept simple by the laws of `Fun`, so two programs that compute the same
value in different ways often have the same expression. `known` lists what the branches that were
taken say about expressions.
-/

namespace HairyCairoSpec.Same

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Improve (Val)

/-- What computes a value. -/
inductive Head where
  /-- The branch that a function takes. -/
  | index (f : Fn)
  /-- Result `j` of a function. -/
  | result (f : Fn) (j : Nat)
  /-- 1 for equal values and 0 for others. -/
  | same
  /-- 0 for 1, and 1 for all others. -/
  | flip
  /-- 1 if the first number is less than the second one, and 0 if not. -/
  | less
deriving DecidableEq, Repr

/-- The value of an application. -/
def Head.run (o : Others) : Head → List Val → Val
  | .index f, vs => .word (f.run o vs).1
  | .result f j, vs => ((f.run o vs).2[j]?).getD .nil
  | .same, [x, y] => .word (if x = y then 1 else 0)
  | .same, _ => .nil
  | .less, [x, y] => .word (if smaller x y then 1 else 0)
  | .less, _ => .nil
  | .flip, [.word 1] => .word 0
  | .flip, _ => .word 1

/-- An expression, or a list of operands. -/
inductive Ex where
  /-- Any value. -/
  | atom (c : Nat)
  /-- A constant. -/
  | lit (v : Val)
  /-- No operands. -/
  | nil
  /-- An operand and the others. -/
  | cons (x xs : Ex)
  /-- An application to a list of operands. -/
  | app (h : Head) (xs : Ex)
deriving Repr, Inhabited

/-- Equality. Shared parts are compared by address first. -/
def Ex.decEq : (a b : Ex) → Decidable (a = b)
  | .atom c, .atom d => if h : c = d then .isTrue (h ▸ rfl) else .isFalse (by simp [h])
  | .lit v, .lit w => if h : v = w then .isTrue (h ▸ rfl) else .isFalse (by simp [h])
  | .nil, .nil => .isTrue rfl
  | .cons x xs, .cons y ys =>
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ => decEq x y with
    | .isTrue h => match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs ys fun _ => decEq xs ys with
      | .isTrue g => .isTrue (h ▸ g ▸ rfl)
      | .isFalse g => .isFalse (by simp [g])
    | .isFalse h => .isFalse (by simp [h])
  | .app f xs, .app g ys =>
    if h : f = g then match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs ys fun _ => decEq xs ys with
      | .isTrue g => .isTrue (h ▸ g ▸ rfl)
      | .isFalse g => .isFalse (by simp [g])
    else .isFalse (by simp [h])
  | .atom _, .lit _ | .atom _, .nil | .atom _, .cons .. | .atom _, .app .. | .lit _, .atom _
  | .lit _, .nil | .lit _, .cons .. | .lit _, .app .. | .nil, .atom _ | .nil, .lit _
  | .nil, .cons .. | .nil, .app .. | .cons .., .atom _ | .cons .., .lit _ | .cons .., .nil
  | .cons .., .app .. | .app .., .atom _ | .app .., .lit _ | .app .., .nil | .app .., .cons .. =>
    .isFalse nofun

instance : DecidableEq Ex := fun a b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => a.decEq b

/-- The value of an expression, and the values of a list of operands. -/
def Ex.eval (o : Others) (φ : Nat → Val) : Ex → Val × List Val
  | .atom c => (φ c, [])
  | .lit v => (v, [])
  | .nil => (.nil, [])
  | .cons x xs => (.nil, (x.eval o φ).1 :: (xs.eval o φ).2)
  | .app h xs => (h.run o (xs.eval o φ).2, [])

/-- The value of an expression. -/
def Ex.val (o : Others) (φ : Nat → Val) (e : Ex) : Val := (e.eval o φ).1

/-- A list of operands. -/
def Ex.list : List Ex → Ex
  | [] => .nil
  | x :: xs => .cons x (.list xs)

/-- The operands. -/
def Ex.args : Ex → List Ex
  | .cons x xs => x :: xs.args
  | _ => []

variable {o : Others} {φ ψ : Nat → Val}

@[simp] theorem Ex.val_atom {c : Nat} : (Ex.atom c).val o φ = φ c := rfl
@[simp] theorem Ex.val_lit {v : Val} : (Ex.lit v).val o φ = v := rfl

theorem Ex.eval_list : ∀ es : List Ex, ((Ex.list es).eval o φ).2 = es.map (·.val o φ)
  | [] => rfl
  | e :: es => by simp only [list, eval, eval_list es, List.map_cons, val]

@[simp] theorem Ex.val_app {h : Head} {es : List Ex} :
    (Ex.app h (.list es)).val o φ = h.run o (es.map (·.val o φ)) := by
  simp only [val, eval, eval_list]

/-! ## Results without the data of a panic -/

/-- The value without the data of a panic. The last result of an entry point is a panic if it has variant 1. -/
def hushed : Val → Val
  | .variant 1 _ => .variant 1 .nil
  | v => v

/-- The same for an expression. -/
def Ex.hush : Ex → Ex
  | .app (.result (.fn (.init 1 1)) 0) (.cons _ .nil) | .lit (.variant 1 _) => .lit (.variant 1 .nil)
  | e => e

/-- Apply `f` to the last one. -/
def lastly {α : Type} (f : α → α) : List α → List α
  | [] => []
  | [x] => [f x]
  | x :: y :: xs => x :: lastly f (y :: xs)

theorem Ex.hush_val (e : Ex) : hushed (e.hush.val o φ) = hushed (e.val o φ) := by
  unfold hush; split
  · rfl
  · rfl
  · rfl

theorem hush_vals : ∀ es : List Ex,
    lastly hushed ((lastly Ex.hush es).map (·.val o φ)) = lastly hushed (es.map (·.val o φ))
  | [] => rfl
  | [e] => by simp only [lastly, List.map_cons, List.map_nil, e.hush_val]
  | [x, y] => by simp only [lastly, List.map_cons, List.map_nil, y.hush_val]
  | x :: y :: z :: es => by
    have := hush_vals (y :: z :: es)
    simp only [lastly, List.map_cons] at this ⊢
    rw [this]

/-- It is an application of `h` to these operands. -/
def Ex.uses (h : Head) (e : Ex) : Option (List Ex) :=
  match e with
  | .app h' xs => if h' = h ∧ .list xs.args = xs then some xs.args else none
  | _ => none

theorem Ex.uses_sound {h : Head} {e : Ex} {es : List Ex} (u : e.uses h = some es) :
    e.val o φ = h.run o (es.map (·.val o φ)) := by
  unfold uses at u
  split at u
  · split at u
    · rename_i c
      cases u
      obtain ⟨rfl, c⟩ := c
      rw [← val_app, c]
    · cases u
  · cases u

/-! ## Laws -/

/-- All of them are constants. -/
def Ex.constants : List Ex → Option (List Val)
  | [] => some []
  | .lit v :: es => (constants es).map (v :: ·)
  | _ => none

theorem Ex.constants_sound : ∀ {es : List Ex} {vs : List Val}, Ex.constants es = some vs →
    es.map (·.val o φ) = vs
  | [], _, h => by cases h; rfl
  | e :: es, vs, h => by
    unfold constants at h
    split at h
    · contradiction
    · rename_i eq
      cases eq
      obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [constants_sound hw]
    · cases h

/-- 0 for 1, and 1 for all others. -/
def Ex.flip : Ex → Ex
  | .lit (.word 1) => .lit (.word 0)
  | .lit _ => .lit (.word 1)
  | e => .app .flip (.list [e])

theorem Ex.flip_val (e : Ex) : e.flip.val o φ = Head.flip.run o [e.val o φ] := by
  unfold flip; split
  · rfl
  · rename_i no
    simp only [val_lit]
    unfold Head.run
    split <;> simp_all
  · simp

/-- One number for two. -/
def mix (a b : UInt64) : UInt64 :=
  let x := ((a + 0x9e3779b97f4a7c15) ^^^ b) * 0xbf58476d1ce4e5b9
  x ^^^ (x >>> 29)

/-- Any order, to give the operands of a symmetric operation one form. -/
def Ex.code : Ex → UInt64
  | .atom c => mix 1 (.ofNat c)
  | .lit v => mix 2 (value v)
  | .nil => 3
  | .cons x y => mix 4 (mix x.code y.code)
  | .app h x => mix (head h) x.code
where
  value : Val → UInt64
    | .word n => mix 5 (.ofNat n)
    | .cons x y => mix 6 (mix (value x) (value y))
    | .variant i x => mix 7 (mix (.ofNat i) (value x))
    | .nil => 8
    | _ => 9
  head : Head → UInt64
    | .index (.lib i _) => mix 10 (.ofNat i)
    | .result (.lib i _) j => mix 11 (mix (.ofNat i) (.ofNat j))
    | .result (.fn _) j => mix 12 (.ofNat j)
    | .index _ => 13
    | .result (.sole i _) j => mix 17 (mix (.ofNat i) (.ofNat j))
    | .same => 14
    | .flip => 15
    | .less => 16

/-- The operands in one order. -/
def Ex.sorted (h : Head) (x y : Ex) : Ex :=
  if y.code < x.code then .app h (.list [y, x]) else .app h (.list [x, y])

theorem Ex.sorted_val {h : Head} (sym : ∀ v w, h.run o [v, w] = h.run o [w, v]) (x y : Ex) :
    (Ex.sorted h x y).val o φ = h.run o [x.val o φ, y.val o φ] := by
  unfold sorted; split
  · rw [val_app]; exact sym _ _
  · exact val_app

/-- Whether two values are equal. A difference is zero only for equal numbers. -/
def Ex.same (x y : Ex) : Ex :=
  if x = y then .lit (.word 1) else
    match x, y with
    | .lit _, .lit _ => .lit (.word 0)
    | x, y => match (if y = .lit (.word 0) then x.uses (.result (.fn .sub) 0) else none) with
      | some [a, b] => sorted .same a b
      | _ => sorted .same x y

theorem minus_zero {x y : Val} : minus x y = .word 0 ↔ x = y := by
  unfold minus
  split
  · simp_all
  · rename_i ne
    split
    · rename_i h; subst h; simp [ne]
    · split
      · rename_i a b _
        split
        · rename_i lt
          have : a ≠ b := fun e => ne (by rw [e])
          simp only [HairyCairoSpec.Improve.Val.word.injEq, this, iff_false]
          intro z
          have := Nat.dvd_of_mod_eq_zero z
          obtain ⟨k, hk⟩ := this
          have pos : 0 < PRIME := by decide
          match k with
          | 0 => omega
          | 1 => omega
          | k + 2 => rw [Nat.mul_add] at hk; omega
        · simp [ne]
      · simp [ne]

theorem Head.same_comm (v w : Val) : Head.same.run o [v, w] = Head.same.run o [w, v] := by
  simp only [run, eq_comm]

theorem Ex.same_val (x y : Ex) : (x.same y).val o φ = Head.same.run o [x.val o φ, y.val o φ] := by
  unfold same
  split
  · rename_i h; subst h; simp [Head.run]
  · rename_i ne
    split
    · rename_i v w
      have : v ≠ w := fun e => ne (by rw [e])
      simp [Head.run, this]
    · split
      · rename_i a b h
        split at h
        · rename_i z
          rw [sorted_val Head.same_comm, uses_sound h, z]
          simp [Head.run, Fn.run, Fun.raw, fitted, Fun.widths, minus_zero]
        · cases h
      · exact sorted_val Head.same_comm x y

/-- Whether a number is less than another one. Comparisons with zero have one form. -/
def Ex.less (x y : Ex) : Ex :=
  if x = y then .lit (.word 0) else
    match x, y with
    | .lit v, .lit w => .lit (.word (if smaller v w then 1 else 0))
    | _, .lit (.word 0) => .lit (.word 0)
    | x, .lit (.word 1) => x.same (.lit (.word 0))
    | .lit (.word 0), y => (y.same (.lit (.word 0))).flip
    | x, y => .app .less (.list [x, y])

theorem Ex.less_val (x y : Ex) : (x.less y).val o φ = Head.less.run o [x.val o φ, y.val o φ] := by
  unfold less
  split
  · rename_i h; subst h; simp [Head.run, smaller_self]
  · split
    · rename_i v w _
      simp only [Head.run, val_lit]
      by_cases z : smaller v w = true <;> simp only [z, ite_true]
    · simp [Head.run, smaller_zero]
    · rw [same_val]
      simp only [Head.run, val_lit, smaller_one]
      by_cases z : x.val o φ = .word 0 <;> simp [z]
    · rw [flip_val, same_val]
      simp only [Head.run, val_lit, zero_smaller]
      by_cases z : y.val o φ = .word 0 <;> simp [z]
    · simp

/-- The sum of two field elements. -/
def Ex.plus (x y : Ex) : Ex :=
  if x = .lit (.word 0) then y else if y = .lit (.word 0) then x else
    match x, y with
    | .lit v, .lit w => .lit (Same.plus v w)
    | x, y => .sorted (.result (.fn .add) 0) x y

/-- The difference of two field elements. -/
def Ex.minus (x y : Ex) : Ex :=
  if x = y then .lit (.word 0) else if y = .lit (.word 0) then x else
    match x, y with
    | .lit v, .lit w => .lit (Same.minus v w)
    | x, y => .app (.result (.fn .sub) 0) (.list [x, y])

theorem run_add (v w : Val) : (Head.result (.fn .add) 0).run o [v, w] = plus v w := by
  simp [Head.run, Fn.run, Fun.raw, fitted, Fun.widths]

theorem run_sub (v w : Val) : (Head.result (.fn .sub) 0).run o [v, w] = minus v w := by
  simp [Head.run, Fn.run, Fun.raw, fitted, Fun.widths]

theorem plus_comm (v w : Val) : plus v w = plus w v := by
  unfold plus; split <;> (try split) <;> simp_all [Nat.add_comm]

theorem zero_plus (v : Val) : plus (.word 0) v = v := by simp [plus]

theorem minus_nothing (v : Val) : minus v (.word 0) = v := by
  unfold minus; by_cases z : v = .word 0 <;> simp [z]

theorem Ex.plus_val (x y : Ex) : (x.plus y).val o φ = Same.plus (x.val o φ) (y.val o φ) := by
  unfold plus
  split
  · rename_i z; subst z; simp [zero_plus]
  · split
    · rename_i z; subst z; rw [plus_comm]; simp [zero_plus]
    · split
      · rfl
      · rw [sorted_val fun v w => by rw [run_add, run_add, plus_comm], run_add]

theorem Ex.minus_val (x y : Ex) : (x.minus y).val o φ = Same.minus (x.val o φ) (y.val o φ) := by
  unfold minus
  split
  · rename_i z; subst z; simp [Same.minus]
  · split
    · rename_i z; subst z; simp [minus_nothing]
    · split
      · rfl
      · rw [val_app]; exact run_sub _ _

/-- One more element at the end of an array. -/
def Ex.snoc (x y : Ex) : Ex :=
  match x, y with
  | .lit v, .lit w => .lit (Same.snoc v w)
  | _, _ => .app (.result (.fn .append) 0) (.list [x, y])

theorem run_append (v w : Val) : (Head.result (.fn .append) 0).run o [v, w] = Same.snoc v w := rfl

theorem Ex.snoc_val (x y : Ex) : (x.snoc y).val o φ = Same.snoc (x.val o φ) (y.val o φ) := by
  unfold snoc
  split
  · rfl
  · rw [val_app]; exact run_append _ _

/-- The other elements of an array and its first one, if it has a first one for certain. -/
def Ex.popped : Ex → Option (Ex × Ex)
  | .lit (.cons a xs) => some (.lit xs, .lit a)
  | .app (.result (.fn .append) 0) (.cons x (.cons y .nil)) => match x.popped with
    | some (r, a) => some (r.snoc y, a)
    | none => if x = .lit .nil then some (.lit .nil, y) else none
  | _ => none

theorem Ex.popped_sound {e r a : Ex} (h : e.popped = some (r, a)) :
    e.val o φ = .cons (a.val o φ) (r.val o φ) := by
  fun_induction popped e generalizing r a with
  | case1 v vs => cases h; rfl
  | case2 x y r' a' hx ih =>
    cases h
    show Same.snoc (x.val o φ) (y.val o φ) = _
    rw [ih hx, snoc_val]; rfl
  | case3 y hx ih => cases h; rfl
  | case4 x y hx z ih => cases h
  | case5 e _ _ => cases h

/-- The number of elements of an array. -/
def Ex.long : Ex → Ex
  | .lit v => .lit (.word (count v % PRIME))
  | .app (.result (.fn .append) 0) (.cons x (.cons _ .nil)) => x.long.plus (.lit (.word 1))
  | e => .app (.result (.fn .length) 0) (.list [e])

theorem plus_one (a : Nat) (ha : a < PRIME) : plus (.word a) (.word 1) = .word ((a + 1) % PRIME) := by
  cases a with
  | zero => rfl
  | succ a => simp [plus]

theorem Ex.long_val (e : Ex) : e.long.val o φ = .word (count (e.val o φ) % PRIME) := by
  induction e using Ex.long.induct with
  | case1 v => rfl
  | case2 x y ih =>
    rw [long, plus_val, ih]
    show _ = Val.word (count (Same.snoc (x.val o φ) (y.val o φ)) % PRIME)
    rw [count_snoc]
    rw [val_lit, plus_one _ (Nat.mod_lt _ (by decide)), Nat.mod_add_mod]
  | case3 e _ _ => unfold long; split <;> first | rfl | simp_all

/-- The expression for the branch of a known function, if a law gives one. -/
def Fun.branch : Fun → List Ex → Option Ex
  | .equal, [x, y] => some (x.same y)
  | .isZero, [x] => some (x.same (.lit (.word 0))).flip
  | .wideZero, [x] => some (x.same (.lit (.wide 0 0))).flip
  | .trim v, [x] => some (x.same (.lit v)).flip
  | .trimLast n, [x] => some ((x.plus (.lit (.word 1))).less (.lit (.word n)))
  | .below n, [x] | .constrain n, [x] => some (x.less (.lit (.word n))).flip
  | .overSub _, [x, y] => some (x.less y)
  | .overAdd n, [x, y] => some ((x.plus y).less (.lit (.word n))).flip
  | .pick n, [x] => match x with
    | .app (.result (.fn (.init m i)) 0) (.cons _ .nil) => if m = n ∧ i < n + 1 then some (.lit (.word i)) else none
    | .app (.result (.fn .not) 0) (.cons y .nil) =>
      if n = 1 then some (Ex.app (.index (.fn (.pick 1))) (.list [y])).flip else none
    | _ => none
  | .front _, [x] => x.popped.map fun _ => .lit (.word 0)
  | .halves, [x] => some (x.less (.lit (.word (2 ^ 128)))).flip
  | _, _ => none

/-- The expression for result `j` of a known function, if a law gives one. -/
def Fun.value : Fun → List Ex → Nat → Option Ex
  | .keep, [x], 0 | .second, [_, x], 0 | .copy, [x], 0 | .copy, [x], 1 => some x
  | .const v, _, 0 => some (.lit v)
  | .split (n + 1), [x], j => if j < n + 1 then match x.uses (.result (.fn (.build (n + 1))) 0) with
      | some es => if es.length = n + 1 then es[j]? else none
      | none => none
    else none
  | .build (n + 1), es, 0 => match es with
    | .app (.result (.fn (.split m)) 0) (.cons x .nil) :: _ =>
      if m = n + 1 ∧ es = (List.range (n + 1)).map fun j => .app (.result (.fn (.split (n + 1))) j) (.list [x])
      then some x else none
    | _ => none
  | .pick n, [x], 0 => match x with
    | .app (.result (.fn (.init m i)) 0) (.cons y .nil) => if m = n ∧ i < n + 1 then some y else none
    | .app (.result (.fn .not) 0) (.cons y .nil) =>
      if n = 1 then some (.app (.result (.fn (.pick 1)) 0) (.list [y])) else none
    | _ => none
  | .not, [x], 0 => match x with
    | .app (.result (.fn (.init 1 i)) 0) (.cons y .nil) =>
      if i < 2 then some (.app (.result (.fn (.init 1 (1 - i))) 0) (.list [y])) else none
    | .app (.result (.fn .not) 0) (.cons y .nil) => some y
    | _ => none
  | .add, [x, y], 0 => some (x.plus y)
  | .mul, [x, y], 0 => if x = .lit (.word 1) then some y else if y = .lit (.word 1) then some x else
      some (.sorted (.result (.fn .mul) 0) x y)
  | .sub, [x, y], 0 => some (x.minus y)
  | .constrain _, [x], 0 => some x
  | .length, [x], 0 => some x.long
  | .which, [x], 0 => some (((Fun.pick 1).branch [x]).getD (.app (.index (.fn (.pick 1))) (.list [x])))
  | .front _, [x], 0 => x.popped.map (·.1)
  | .front _, [x], 1 => x.popped.map (·.2)
  | _, _, _ => none

/-- An application in its simplest known form. -/
def Ex.make (h : Head) (es : List Ex) : Ex :=
  let plain := Ex.app h (.list es)
  match h with
  | .same => match es with
    | [x, y] => x.same y
    | _ => plain
  | .flip => match es with
    | [x] => x.flip
    | _ => plain
  | .less => match es with
    | [x, y] => x.less y
    | _ => plain
  | .index f => if f.widths.length = 1 then .lit (.word 0) else match f with
    | .lib .. => plain
    | .sole .. => .lit (.word 0)
    | .fn g => match Ex.constants es with
      | some vs => .lit (.word (fitted g.widths (g.raw vs)).1)
      | none => (g.branch es).getD plain
  | .result f j => match f with
    | .lib .. | .sole .. => plain
    | .fn g => match Ex.constants es with
      | some vs => .lit (((fitted g.widths (g.raw vs)).2[j]?).getD .nil)
      | none => (g.value es j).getD plain

/-! ## The laws are right -/

theorem Ex.val_one {h : Head} {y : Ex} : (Ex.app h (.cons y .nil)).val o φ = h.run o [y.val o φ] := rfl

theorem run_build (n : Nat) (vs : List Val) :
    (Fn.fn (.build (n + 1))).run o vs = (0, [join n vs]) := by
  simp [Fn.run, Fun.raw, fitted, Fun.widths]

theorem run_split (n : Nat) (x : Val) : (Fn.fn (.split (n + 1))).run o [x] = (0, apart n x) := by
  simp [Fn.run, Fun.raw, fitted, Fun.widths, apart_length]

theorem run_init (n i : Nat) (x : Val) : (Fn.fn (.init n i)).run o [x] = (0, [closed n i x]) := by
  simp [Fn.run, Fun.raw, fitted, Fun.widths]

theorem run_pick (n : Nat) (x : Val) :
    (Fn.fn (.pick n)).run o [x] = ((opened n x).1, [(opened n x).2]) := by
  have := opened_lt n x
  simp [Fn.run, Fun.raw, fitted, Fun.widths, this]

theorem run_not (x : Val) : (Fn.fn .not).run o [x] =
    (0, [closed 1 (1 - (opened 1 x).1) (opened 1 x).2]) := by
  simp [Fn.run, Fun.raw, fitted, Fun.widths]

theorem run_single {f : Fn} (h : f.widths.length = 1) (vs : List Val) : (f.run o vs).1 = 0 := by
  have fits := Fn.run_fits o (f := f) (by intro e; simp [e] at h) vs
  have := (List.getElem?_eq_some_iff.mp fits).1
  omega

theorem Fun.branch_sound {f : Fun} {es : List Ex} {e : Ex} (h : f.branch es = some e) :
    e.val o φ = (Head.index (.fn f)).run o (es.map (·.val o φ)) := by
  unfold branch at h
  split at h
  · rename_i x y
    cases h
    rw [Ex.same_val]
    by_cases z : x.val o φ = y.val o φ <;> simp [z, Head.run, Fn.run, raw, fitted, widths]
  · rename_i x
    cases h
    rw [Ex.flip_val, Ex.same_val]
    by_cases z : x.val o φ = .word 0 <;> simp [z, Head.run, Fn.run, raw, fitted, widths]
  · rename_i x
    cases h
    rw [Ex.flip_val, Ex.same_val]
    by_cases z : x.val o φ = .wide 0 0 <;> simp [z, Head.run, Fn.run, raw, fitted, widths]
  · rename_i v x
    cases h
    rw [Ex.flip_val, Ex.same_val]
    by_cases z : x.val o φ = v <;> simp [z, Head.run, Fn.run, raw, fitted, widths]
  · rename_i n x
    cases h
    rw [Ex.less_val, Ex.plus_val]
    by_cases z : smaller (plus (x.val o φ) (.word 1)) (.word n) = true <;>
      simp [z, Head.run, Fn.run, raw, fitted, widths]
  · rename_i n x
    cases h
    rw [Ex.flip_val, Ex.less_val]
    by_cases z : smaller (x.val o φ) (.word n) = true <;> simp [z, Head.run, Fn.run, raw, fitted, widths]
  · rename_i n x
    cases h
    rw [Ex.flip_val, Ex.less_val]
    by_cases z : smaller (x.val o φ) (.word n) = true <;> simp [z, Head.run, Fn.run, raw, fitted, widths]
  · rename_i n x y
    cases h
    rw [Ex.less_val]
    by_cases z : smaller (x.val o φ) (y.val o φ) = true <;> simp [z, Head.run, Fn.run, raw, fitted, widths]
  · rename_i n x y
    cases h
    rw [Ex.flip_val, Ex.less_val, Ex.plus_val]
    by_cases z : smaller (plus (x.val o φ) (y.val o φ)) (.word n) = true <;>
      simp [z, Head.run, Fn.run, raw, fitted, widths]
  · split at h
    · split at h
      · rename_i c
        obtain ⟨rfl, lt⟩ := c
        cases h
        simp only [List.map_cons, List.map_nil, Ex.val_one, Head.run, run_init, run_pick]
        simp [opened_closed lt]
      · cases h
    · split at h
      · rename_i c
        subst c
        cases h
        rw [Ex.flip_val]
        simp only [List.map_cons, List.map_nil, Ex.val_one, Head.run, run_not, run_pick, Ex.val_app]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        rename_i y
        have lt := opened_lt 1 (y.val o φ)
        rw [opened_closed (by omega)]
        generalize (opened 1 (y.val o φ)).1 = i at lt
        match i, lt with
        | 0, _ | 1, _ => rfl
      · cases h
    · cases h
  · rename_i back x
    cases hp : x.popped with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h; cases h
      simp only [List.map_cons, List.map_nil, Ex.popped_sound hp]
      cases back <;> rfl
  · rename_i x
    cases h
    rw [Ex.flip_val, Ex.less_val]
    by_cases z : smaller (x.val o φ) (.word (2 ^ 128)) = true
    · simp [z, Head.run, Fn.run, raw, fitted, widths]
    · simp only [Bool.not_eq_true] at z
      cases hv : x.val o φ <;> rw [hv] at z <;> simp [hv, z, Head.run, Fn.run, raw, fitted, widths]
  · cases h

theorem Fun.value_sound {f : Fun} {es : List Ex} {j : Nat} {e : Ex} (h : f.value es j = some e) :
    e.val o φ = (Head.result (.fn f) j).run o (es.map (·.val o φ)) := by
  unfold value at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · -- split
    split at h
    · split at h
      · rename_i es' u
        split at h
        · rename_i len
          simp only [List.map_cons, List.map_nil, Ex.uses_sound u, Head.run, run_build, run_split]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          rw [apart_join (by simpa using len), List.getElem?_map, h]; rfl
        · cases h
      · cases h
    · cases h
  · -- build
    rename_i n
    split at h
    · split at h
      · rename_i x _ c
        obtain ⟨rfl, c⟩ := c
        cases h
        rw [c]
        simp only [Head.run, run_build, List.map_map]
        have : (List.range (n + 1)).map ((·.val o φ) ∘ fun j =>
            Ex.app (.result (.fn (.split (n + 1))) j) (.list [e])) = apart n (e.val o φ) := by
          refine List.ext_getElem? fun j => ?_
          simp only [List.getElem?_map, Function.comp_def, Ex.val_app, List.map_cons, List.map_nil, Head.run, run_split]
          by_cases lt : j < n + 1
          · rw [List.getElem?_range lt, List.getElem?_eq_getElem (by rw [apart_length]; exact lt)]
            simp [List.getElem?_eq_getElem (show j < (apart n (e.val o φ)).length by rw [apart_length]; exact lt)]
          · rw [List.getElem?_eq_none (by simpa using lt), List.getElem?_eq_none (by rw [apart_length]; omega)]; rfl
        rw [this, join_apart]; rfl
      · cases h
    · cases h
  · -- pick
    split at h
    · split at h
      · rename_i c
        obtain ⟨rfl, lt⟩ := c
        cases h
        simp only [List.map_cons, List.map_nil, Ex.val_one, Head.run, run_init, run_pick]
        simp [opened_closed lt]
      · cases h
    · split at h
      · rename_i y _ c
        subst c
        cases h
        have lt := opened_lt 1 (y.val o φ)
        simp only [List.map_cons, List.map_nil, Ex.val_one, Head.run, run_not, run_pick, Ex.val_app]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        rw [opened_closed (by omega)]
      · cases h
    · cases h
  · -- not
    split at h
    · split at h
      · rename_i i y _ lt
        cases h
        simp only [List.map_cons, List.map_nil, Ex.val_one, Head.run, run_init, run_not, Ex.val_app]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        rw [opened_closed (by omega)]
      · cases h
    · rename_i y _
      cases h
      have lt := opened_lt 1 (e.val o φ)
      simp only [List.map_cons, List.map_nil, Ex.val_one, Head.run, run_not]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [opened_closed (by omega)]
      simp only [show 1 - (1 - (opened 1 (e.val o φ)).1) = (opened 1 (e.val o φ)).1 by omega, closed_opened]
    · cases h
  · cases h; exact (Ex.plus_val _ _).trans (run_add _ _).symm
  · -- mul
    have sym (v w : Val) : times v w = times w v := by
      unfold times; split <;> (try split) <;> simp_all [Nat.mul_comm]
    have run (v w : Val) : (Head.result (.fn .mul) 0).run o [v, w] = times v w := by
      simp [Head.run, Fn.run, raw, fitted, widths]
    split at h
    · rename_i z; cases h; subst z; simp [run, times]
    · split at h
      · rename_i z; cases h; subst z; rw [List.map_cons, List.map_cons, List.map_nil, run, sym]; simp [times]
      · cases h; exact Ex.sorted_val (fun v w => by rw [run, run, sym]) _ _
  · cases h; exact (Ex.minus_val _ _).trans (run_sub _ _).symm
  · rename_i n x
    cases h
    by_cases z : smaller (e.val o φ) (.word n) = true <;> simp [z, Head.run, Fn.run, raw, fitted, widths]
  · cases h; exact Ex.long_val _
  · rename_i x
    cases h
    have right : (Head.index (.fn (.pick 1))).run o [x.val o φ] = (Head.result (.fn .which) 0).run o [x.val o φ] := by
      simp only [Head.run, run_pick]
      simp [Fn.run, raw, fitted, widths]
    refine Eq.trans ?_ right
    cases b : (Fun.pick 1).branch [x] with
    | none => exact Ex.val_one
    | some r => exact Fun.branch_sound b
  · rename_i back x
    cases hp : x.popped with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h; cases h
      simp only [List.map_cons, List.map_nil, Ex.popped_sound hp]
      cases back <;> rfl
  · rename_i back x
    cases hp : x.popped with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h; cases h
      simp only [List.map_cons, List.map_nil, Ex.popped_sound hp]
      cases back <;> rfl
  · cases h

/-- **Simplification keeps the value.** -/
theorem Ex.make_val (h : Head) (es : List Ex) :
    (Ex.make h es).val o φ = h.run o (es.map (·.val o φ)) := by
  unfold make
  split
  · split
    · exact same_val _ _
    · exact val_app
  · split
    · exact flip_val _
    · exact val_app
  · split
    · exact less_val _ _
    · exact val_app
  · rename_i f
    split
    · rename_i one; simp [Head.run, run_single one]
    · split
      · exact val_app
      · simp [Head.run, Fn.run_sole]
      · split
        · rename_i hc; rw [constants_sound hc]; rfl
        · rename_i g _ _ _
          cases hb : g.branch es with
          | none => exact val_app
          | some e => exact Fun.branch_sound hb
  · split
    · exact val_app
    · exact val_app
    · split
      · rename_i hc; rw [constants_sound hc]; rfl
      · rename_i j _ g _ _
        cases hb : g.value es j with
        | none => exact val_app
        | some e => exact Fun.value_sound hb

/-! ## Other atoms -/

/-- Put expressions for the atoms, in an expression and in a list of operands. -/
def Ex.sub (f : Nat → Ex) : Ex → Ex × List Ex
  | .atom c => (f c, [])
  | .lit v => (.lit v, [])
  | .nil => (.nil, [])
  | .cons x xs => (.nil, (x.sub f).1 :: (xs.sub f).2)
  | .app h xs => (.make h (xs.sub f).2, [])

theorem Ex.sub_eval {f : Nat → Ex} (h : ∀ c, ψ c = (f c).val o φ) : ∀ e : Ex,
    (e.sub f).1.val o φ = (e.eval o ψ).1 ∧ (e.sub f).2.map (·.val o φ) = (e.eval o ψ).2
  | .atom c => ⟨(h c).symm, rfl⟩
  | .lit _ | .nil => ⟨rfl, rfl⟩
  | .cons x xs => ⟨rfl, by simp only [sub, eval, List.map_cons, (sub_eval h x).1, (sub_eval h xs).2]⟩
  | .app g xs => ⟨by simp only [sub, eval, make_val, (sub_eval h xs).2], rfl⟩

/-- An expression has the same value with other atoms, if `ψ` says what they stand for. -/
theorem Ex.sub_val {f : Nat → Ex} (h : ∀ c, ψ c = (f c).val o φ) (e : Ex) :
    (e.sub f).1.val o φ = e.val o ψ := (sub_eval h e).1

/-- One more than the largest atom. -/
def Ex.top : Ex → Nat
  | .atom c => c + 1
  | .cons x xs => max x.top xs.top
  | .app _ xs => xs.top
  | _ => 0

theorem Ex.eval_congr : ∀ {e : Ex}, (∀ c < e.top, ψ c = φ c) → e.eval o ψ = e.eval o φ
  | .atom c, h => by simp only [eval, h c (Nat.lt_succ_self c)]
  | .lit _, _ | .nil, _ => rfl
  | .cons x xs, h => by
    simp only [eval, eval_congr (e := x) fun c lt => h c (Nat.lt_of_lt_of_le lt (Nat.le_max_left ..)),
      eval_congr (e := xs) fun c lt => h c (Nat.lt_of_lt_of_le lt (Nat.le_max_right ..))]
  | .app _ xs, h => by simp only [eval, eval_congr (e := xs) h]

theorem Ex.val_congr {e : Ex} {n : Nat} (le : e.top ≤ n) (h : ∀ c < n, ψ c = φ c) :
    e.val o ψ = e.val o φ := by
  rw [val, val, eval_congr fun c lt => h c (Nat.lt_of_lt_of_le lt le)]

/-! ## What is known -/

/-- Expressions whose value is this number. -/
abbrev Known := List (Ex × Nat)

/-- All of it is right. -/
def Known.Hold (o : Others) (φ : Nat → Val) (ks : Known) : Prop :=
  ∀ x ∈ ks, x.1.val o φ = .word x.2

/-- The number, if it is known. -/
def Known.decide (ks : Known) (e : Ex) : Option Nat :=
  match e with
  | .lit (.word b) => some b
  | e => match ks.lookup e with
    | some b => some b
    | none => match e.uses .flip with
      | some [x] => (ks.lookup x).map fun b => if b = 1 then 0 else 1
      | _ => none

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {xs : List (α × β)}, xs.lookup a = some b → (a, b) ∈ xs
  | (x, y) :: xs, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_mem h)

theorem Known.decide_sound {ks : Known} (h : ks.Hold o φ) {e : Ex} {b : Nat}
    (d : ks.decide e = some b) : e.val o φ = .word b := by
  unfold decide at d
  split at d
  · cases d; rfl
  · split at d
    · rename_i l; cases d; exact h _ (lookup_mem l)
    · split at d
      · rename_i u
        obtain ⟨c, l, rfl⟩ := Option.map_eq_some_iff.mp d
        rw [Ex.uses_sound u, List.map_cons, List.map_nil, h _ (lookup_mem l)]
        simp only [Head.run]
        split <;> simp_all
      · cases d

/-- Its value is 0 or 1: a comparison, or the branch of a function with two branches. -/
def Ex.bit : Ex → Bool
  | .app .same (.cons _ (.cons _ .nil)) | .app .less (.cons _ (.cons _ .nil)) => true
  | .app (.index f) _ => f.widths.length = 2
  | _ => false

theorem Ex.bit_sound {e : Ex} (h : e.bit = true) : e.val o φ = .word 0 ∨ e.val o φ = .word 1 := by
  unfold bit at h
  split at h
  · rename_i x y
    change Head.same.run o [x.val o φ, y.val o φ] = _ ∨ Head.same.run o [x.val o φ, y.val o φ] = _
    simp only [Head.run]; split <;> simp
  · rename_i x y
    change Head.less.run o [x.val o φ, y.val o φ] = _ ∨ Head.less.run o [x.val o φ, y.val o φ] = _
    simp only [Head.run]; split <;> simp
  · rename_i f xs
    have two : f.widths.length = 2 := of_decide_eq_true h
    change (Head.index f).run o (xs.eval o φ).2 = _ ∨ (Head.index f).run o (xs.eval o φ).2 = _
    have fits := Fn.run_fits o (f := f) (by intro z; rw [z] at two; cases two) (xs.eval o φ).2
    have lt := (List.getElem?_eq_some_iff.mp fits).1
    simp only [Head.run, Val.word.injEq]
    omega
  · cases h

/-- What a branch says. A flipped comparison says it about the comparison. -/
def learned (e : Ex) (b : Nat) : Ex × Nat :=
  match e.uses .flip with
  | some [x] => if b < 2 ∧ x.bit then (x, 1 - b) else (e, b)
  | _ => (e, b)

theorem learned_sound {e : Ex} {b : Nat} (h : e.val o φ = .word b) :
    (learned e b).1.val o φ = .word (learned e b).2 := by
  unfold learned
  split
  · rename_i x u
    split
    · rename_i c
      rw [Ex.uses_sound u] at h
      simp only [List.map_cons, List.map_nil] at h
      rcases Ex.bit_sound (o := o) (φ := φ) c.2 with z | z <;> rw [z] at h ⊢ <;> cases h <;> rfl
    · exact h
  · exact h

/-- They have the same value, for all that is known. -/
def Known.equal (ks : Known) (a b : Ex) : Bool :=
  a = b ∨ ks.decide (a.same b) = some 1 ∨ ((ks.decide a).isSome ∧ ks.decide a = ks.decide b)

theorem Known.equal_sound {ks : Known} (h : ks.Hold o φ) {a b : Ex} (e : ks.equal a b = true) :
    a.val o φ = b.val o φ := by
  simp only [equal, decide_eq_true_eq] at e
  rcases e with rfl | d | ⟨s, d⟩
  · rfl
  · have d := decide_sound h d
    rw [Ex.same_val] at d
    simp only [Head.run] at d
    split at d
    · assumption
    · cases d
  · obtain ⟨n, s⟩ := Option.isSome_iff_exists.mp s
    exact (decide_sound h s).trans (decide_sound h (d ▸ s)).symm

/-- A simpler expression that is right because of what is known. A variant that is built from the value
inside a known variant of the same index is the whole variant, and a known branch says what an
operation with an overflow returns. -/
def Known.close (ks : Known) (e : Ex) : Ex :=
  match e with
  | .app (.result (.fn (.init n i)) 0) (.cons (.app (.result (.fn (.pick m)) 0) (.cons x .nil)) .nil) =>
    if n = m ∧ ks.decide (.make (.index (.fn (.pick n))) [x]) = some i then x else e
  | .app (.result (.fn (.overSub n)) 0) (.cons x (.cons y .nil)) =>
    match ks.decide (x.less y) with
    | some 0 => x.minus y
    | some 1 => (x.minus y).plus (.lit (.word n))
    | _ => e
  | .app (.result (.fn (.overAdd n)) 0) (.cons x (.cons y .nil)) =>
    match ks.decide ((x.plus y).less (.lit (.word n))) with
    | some 1 => x.plus y
    | some 0 => (x.plus y).minus (.lit (.word n))
    | _ => e
  | .app (.result (.fn (.below n)) 0) (.cons x .nil) =>
    if ks.decide (x.less (.lit (.word n))) = some 1 then x else e
  | .app (.result (.fn (.trimLast n)) 0) (.cons x .nil) =>
    if ks.decide ((x.plus (.lit (.word 1))).less (.lit (.word n))) = some 1 then x else e
  | .app (.result (.fn .halves) 0) (.cons x .nil) =>
    if ks.decide (x.less (.lit (.word (2 ^ 128)))) = some 1 then x else e
  | .app (.result (.fn (.trim v)) 0) (.cons x .nil) =>
    if ks.decide (x.same (.lit v)) = some 0 then x else e
  | .app (.result (.fn .isZero) 0) (.cons x .nil) => if ks.decide (x.same (.lit (.word 0))) = some 0 then x else e
  | .app (.result (.fn .wideZero) 0) (.cons x .nil) => if ks.decide (x.same (.lit (.wide 0 0))) = some 0 then x else e
  | e => e

theorem Known.close_sound {ks : Known} (h : ks.Hold o φ) (e : Ex) :
    (ks.close e).val o φ = e.val o φ := by
  unfold close
  split
  · rename_i n i m x
    split
    · rename_i c
      obtain ⟨rfl, d⟩ := c
      have d := decide_sound h d
      rw [Ex.make_val] at d
      simp only [List.map_cons, List.map_nil, Head.run, run_pick, Val.word.injEq] at d
      rw [Ex.val_one, Ex.val_one]
      simp only [Head.run, run_init, run_pick, List.getElem?_cons_zero, Option.getD_some]
      rw [← d, closed_opened]
    · rfl
  · rename_i n x y
    have value : (Ex.app (.result (.fn (.overSub n)) 0) (.cons x (.cons y .nil))).val o φ =
        if smaller (x.val o φ) (y.val o φ) then plus (minus (x.val o φ) (y.val o φ)) (.word n)
        else minus (x.val o φ) (y.val o φ) := by
      show (Head.result (.fn (.overSub n)) 0).run o [x.val o φ, y.val o φ] = _
      by_cases z : smaller (x.val o φ) (y.val o φ) = true <;>
        simp [z, Head.run, Fn.run, Fun.raw, fitted, Fun.widths]
    split
    · rename_i d
      have d := decide_sound h d
      rw [Ex.less_val] at d
      rw [value, Ex.minus_val]
      by_cases z : smaller (x.val o φ) (y.val o φ) = true
      · simp [Head.run, z] at d
      · simp [z]
    · rename_i d
      have d := decide_sound h d
      rw [Ex.less_val] at d
      rw [value, Ex.plus_val, Ex.minus_val]
      by_cases z : smaller (x.val o φ) (y.val o φ) = true
      · simp [z]
      · simp [Head.run, z] at d
    · rfl
  · rename_i n x y
    have value : (Ex.app (.result (.fn (.overAdd n)) 0) (.cons x (.cons y .nil))).val o φ =
        if smaller (plus (x.val o φ) (y.val o φ)) (.word n) then plus (x.val o φ) (y.val o φ)
        else minus (plus (x.val o φ) (y.val o φ)) (.word n) := by
      show (Head.result (.fn (.overAdd n)) 0).run o [x.val o φ, y.val o φ] = _
      by_cases z : smaller (plus (x.val o φ) (y.val o φ)) (.word n) = true <;>
        simp [z, Head.run, Fn.run, Fun.raw, fitted, Fun.widths]
    split
    · rename_i d
      have d := decide_sound h d
      rw [Ex.less_val, Ex.plus_val] at d
      rw [value, Ex.plus_val]
      by_cases z : smaller (plus (x.val o φ) (y.val o φ)) (.word n) = true
      · simp [z]
      · simp [Head.run, z] at d
    · rename_i d
      have d := decide_sound h d
      rw [Ex.less_val, Ex.plus_val] at d
      rw [value, Ex.minus_val, Ex.plus_val]
      by_cases z : smaller (plus (x.val o φ) (y.val o φ)) (.word n) = true
      · simp [Head.run, z] at d
      · simp [z]
    · rfl
  · rename_i n x
    split
    · rename_i d
      have d := decide_sound h d
      rw [Ex.less_val] at d
      show _ = (Head.result (.fn (.below n)) 0).run o [x.val o φ]
      by_cases z : smaller (x.val o φ) (.word n) = true
      · simp [z, Head.run, Fn.run, Fun.raw, fitted, Fun.widths]
      · simp [Head.run, z] at d
    · rfl
  · rename_i n x
    split
    · rename_i d
      have d := decide_sound h d
      rw [Ex.less_val, Ex.plus_val] at d
      show _ = (Head.result (.fn (.trimLast n)) 0).run o [x.val o φ]
      by_cases z : smaller (plus (x.val o φ) (.word 1)) (.word n) = true
      · simp [z, Head.run, Fn.run, Fun.raw, fitted, Fun.widths]
      · simp [Head.run, z] at d
    · rfl
  · rename_i x
    split
    · rename_i d
      have d := decide_sound h d
      rw [Ex.less_val] at d
      show _ = (Head.result (.fn .halves) 0).run o [x.val o φ]
      by_cases z : smaller (x.val o φ) (.word (2 ^ 128)) = true
      · simp [z, Head.run, Fn.run, Fun.raw, fitted, Fun.widths]
      · simp [Head.run, z] at d
    · rfl
  · rename_i v x
    split
    · rename_i d
      have d := decide_sound h d
      rw [Ex.same_val] at d
      show _ = (Head.result (.fn (.trim v)) 0).run o [x.val o φ]
      by_cases z : x.val o φ = v
      · simp [Head.run, z] at d
      · simp [z, Head.run, Fn.run, Fun.raw, fitted, Fun.widths]
    · rfl
  · rename_i x
    split
    · rename_i d
      have d := decide_sound h d
      rw [Ex.same_val] at d
      show _ = (Head.result (.fn .isZero) 0).run o [x.val o φ]
      by_cases z : x.val o φ = .word 0
      · simp [Head.run, z] at d
      · simp [z, Head.run, Fn.run, Fun.raw, fitted, Fun.widths]
    · rfl
  · rename_i x
    split
    · rename_i d
      have d := decide_sound h d
      rw [Ex.same_val] at d
      show _ = (Head.result (.fn .wideZero) 0).run o [x.val o φ]
      by_cases z : x.val o φ = .wide 0 0
      · simp [Head.run, z] at d
      · simp [z, Head.run, Fn.run, Fun.raw, fitted, Fun.widths]
    · rfl
  · rfl

/-- The constant that a fact says `e` is equal to. -/
def constantOf (e : Ex) : Ex × Nat → Option Val
  | (.app .same (.cons (.lit v) (.cons y .nil)), 1) => if y = e then some v else none
  | (.app .same (.cons y (.cons (.lit v) .nil)), 1) => if y = e then some v else none
  | _ => none

theorem constantOf_sound {e : Ex} {f : Ex × Nat} {v : Val} (h : f.1.val o φ = .word f.2)
    (c : constantOf e f = some v) : e.val o φ = v := by
  have both {x y : Ex} (h : Head.same.run o [x.val o φ, y.val o φ] = .word 1) : x.val o φ = y.val o φ := by
    simp only [Head.run] at h
    split at h
    · assumption
    · cases h
  unfold constantOf at c
  split at c
  · split at c
    · rename_i eq; cases c; subst eq; exact (both h).symm
    · cases c
  · split at c
    · rename_i eq; cases c; subst eq; exact both h
    · cases c
  · cases c

/-- A constant that has the value of `e`, if one is known. -/
def Known.settled (ks : Known) (e : Ex) : Ex :=
  match ks.decide e with
  | some b => .lit (.word b)
  | none => match ks.findSome? (constantOf e) with
    | some v => .lit v
    | none => e

theorem Known.settled_sound {ks : Known} (h : ks.Hold o φ) (e : Ex) :
    (ks.settled e).val o φ = e.val o φ := by
  unfold settled
  split
  · rename_i d; exact (decide_sound h d).symm
  · split
    · rename_i f
      obtain ⟨x, m, c⟩ := List.exists_of_findSome?_eq_some f
      exact (constantOf_sound (h x m) c).symm
    · rfl

end HairyCairoSpec.Same
