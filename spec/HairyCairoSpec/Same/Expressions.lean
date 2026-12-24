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
deriving DecidableEq, Repr

/-- The value of an application. -/
def Head.run (o : Others) : Head → List Val → Val
  | .index f, vs => .word (f.run o vs).1
  | .result f j, vs => ((f.run o vs).2[j]?).getD .nil
  | .same, [x, y] => .word (if x = y then 1 else 0)
  | .same, _ => .nil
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

/-- Any order, to give the operands of a symmetric operation one form. -/
def Ex.code : Ex → UInt64
  | .atom c => mixHash 1 (hash c)
  | .lit v => mixHash 2 (value v)
  | .nil => 3
  | .cons x y => mixHash 4 (mixHash x.code y.code)
  | .app h x => mixHash (head h) x.code
where
  value : Val → UInt64
    | .word n => mixHash 5 (hash n)
    | .cons x y => mixHash 6 (mixHash (value x) (value y))
    | .variant i x => mixHash 7 (mixHash (hash i) (value x))
    | .nil => 8
    | _ => 9
  head : Head → UInt64
    | .index (.lib i _) => mixHash 10 (hash i)
    | .result (.lib i _) j => mixHash 11 (hash (i, j))
    | .result (.fn _) j => mixHash 12 (hash j)
    | .index _ => 13
    | .same => 14
    | .flip => 15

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

/-- The expression for the branch of a known function, if a law gives one. -/
def Fun.branch : Fun → List Ex → Option Ex
  | .equal, [x, y] => some (x.same y)
  | .isZero, [x] => some (x.same (.lit (.word 0))).flip
  | .wideZero, [x] => some (x.same (.lit (.wide 0 0))).flip
  | .pick n, [x] => match x with
    | .app (.result (.fn (.init m i)) 0) (.cons _ .nil) => if m = n ∧ i < n + 1 then some (.lit (.word i)) else none
    | .app (.result (.fn .not) 0) (.cons y .nil) =>
      if n = 1 then some (Ex.app (.index (.fn (.pick 1))) (.list [y])).flip else none
    | _ => none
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
  | .add, [x, y], 0 => if x = .lit (.word 0) then some y else if y = .lit (.word 0) then some x else
      some (.sorted (.result (.fn .add) 0) x y)
  | .mul, [x, y], 0 => if x = .lit (.word 1) then some y else if y = .lit (.word 1) then some x else
      some (.sorted (.result (.fn .mul) 0) x y)
  | .sub, [x, y], 0 => if x = y then some (.lit (.word 0)) else if y = .lit (.word 0) then some x else none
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
  | .index f => if f.widths.length = 1 then .lit (.word 0) else match f with
    | .lib .. => plain
    | .fn g => match Ex.constants es with
      | some vs => .lit (.word (fitted g.widths (g.raw vs)).1)
      | none => (g.branch es).getD plain
  | .result f j => match f with
    | .lib .. => plain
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
  · -- add
    have sym (v w : Val) : plus v w = plus w v := by
      unfold plus; split <;> (try split) <;> simp_all [Nat.add_comm]
    have run (v w : Val) : (Head.result (.fn .add) 0).run o [v, w] = plus v w := by
      simp [Head.run, Fn.run, raw, fitted, widths]
    split at h
    · rename_i z; cases h; subst z; simp [run, plus]
    · split at h
      · rename_i z; cases h; subst z; rw [List.map_cons, List.map_cons, List.map_nil, run, sym]; simp [plus]
      · cases h; exact Ex.sorted_val (fun v w => by rw [run, run, sym]) _ _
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
  · -- sub
    have run (v w : Val) : (Head.result (.fn .sub) 0).run o [v, w] = minus v w := by
      simp [Head.run, Fn.run, raw, fitted, widths]
    split at h
    · rename_i z; cases h; subst z; simp [run, minus]
    · split at h
      · rename_i z; cases h; subst z
        rw [List.map_cons, List.map_cons, List.map_nil, run]
        show _ = minus _ (.word 0)
        unfold minus
        by_cases z : e.val o φ = .word 0 <;> simp [z]
      · cases h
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
  · rename_i f
    split
    · rename_i one; simp [Head.run, run_single one]
    · split
      · exact val_app
      · split
        · rename_i hc; rw [constants_sound hc]; rfl
        · rename_i g _ _ _
          cases hb : g.branch es with
          | none => exact val_app
          | some e => exact Fun.branch_sound hb
  · split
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

/-- What a branch says. A flipped comparison says it about the comparison. -/
def learned (e : Ex) (b : Nat) : Ex × Nat :=
  match e.uses .flip with
  | some [.app .same xs] => if b < 2 ∧ xs = .list xs.args ∧ xs.args.length = 2 then (.app .same xs, 1 - b) else (e, b)
  | _ => (e, b)

theorem learned_sound {e : Ex} {b : Nat} (h : e.val o φ = .word b) :
    (learned e b).1.val o φ = .word (learned e b).2 := by
  unfold learned
  split
  · rename_i xs u
    split
    · rename_i c
      obtain ⟨lt, eq, len⟩ := c
      rw [Ex.uses_sound u] at h
      simp only [List.map_cons, List.map_nil] at h
      match hx : xs.args, len with
      | [x, y], _ =>
        rw [eq, hx, Ex.val_app] at h ⊢
        simp only [List.map_cons, List.map_nil, Head.run] at h ⊢
        by_cases z : x.val o φ = y.val o φ
        · simp only [z, ite_true] at h ⊢
          cases h; rfl
        · simp only [z, ite_false] at h ⊢
          cases h; rfl
    · exact h
  · exact h

/-- They have the same value, for all that is known. -/
def Known.equal (ks : Known) (a b : Ex) : Bool := a = b ∨ ks.decide (a.same b) = some 1

theorem Known.equal_sound {ks : Known} (h : ks.Hold o φ) {a b : Ex} (e : ks.equal a b = true) :
    a.val o φ = b.val o φ := by
  simp only [equal, decide_eq_true_eq] at e
  rcases e with rfl | d
  · rfl
  · have d := decide_sound h d
    rw [Ex.same_val] at d
    simp only [Head.run] at d
    split at d
    · assumption
    · cases d

/-- A variant that is built from the value inside a known variant of the same index is the whole
variant. -/
def Known.close (ks : Known) (e : Ex) : Ex :=
  match e with
  | .app (.result (.fn (.init n i)) 0) (.cons (.app (.result (.fn (.pick m)) 0) (.cons x .nil)) .nil) =>
    if n = m ∧ ks.decide (.make (.index (.fn (.pick n))) [x]) = some i then x else e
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
  · rfl

end HairyCairoSpec.Same
