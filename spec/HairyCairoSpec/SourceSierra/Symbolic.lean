import HairyCairoSpec.SourceSierra.Search
import HairyCairoSpec.SourceSierra.Machine

/-!
# Symbolic source states

A symbolic value is a Cairo value whose numbers are terms. Tags are always known, because the
validator treats each variant as a path of its own. `den` gives the value in a world, and `subst`
and `terms` move a state from one set of variables to another. A symbolic configuration denotes a
configuration of the source machine. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Cairo

/-- A symbolic value. -/
inductive SV where
  /-- The residue of a term. -/
  | felt (t : Term)
  /-- An integer. -/
  | int (ty : IntTy) (t : Term)
  /-- A tuple or a struct. -/
  | tup (vs : List SV)
  /-- A variant. -/
  | enm (k : Nat) (v : SV)
  /-- An array with a known length. -/
  | arr (vs : List SV)

namespace SV

mutual
/-- The value in a world. -/
def den (w : World) : SV → Val
  | .felt t => .felt (Felt.ofInt (t.eval w))
  | .int ty t => .int ty (t.eval w)
  | .tup vs => .tup (dens w vs)
  | .enm k v => .enm k (v.den w)
  | .arr vs => .arr (dens w vs)
/-- `den` for each value. -/
def dens (w : World) : List SV → List Val
  | [] => []
  | v :: vs => v.den w :: dens w vs
end

/-- The shape of a value whose meaning has a type, and what typing says about its parts. -/
def Form (w : World) : Ty → SV → Prop
  | .felt, v => ∃ a, v = .felt a
  | .int t, v => ∃ a, v = .int t a ∧ t.has (a.eval w) = true
  | .tup ts, v => ∃ vs, v = .tup vs ∧ Ty.hasAll ts (dens w vs) = true
  | .enm _, v => ∃ k x, v = .enm k x
  | .arr _, v => ∃ vs, v = .arr vs
  | .nonzero t, v => Form w t v

/-- `Form` for each operand. -/
def Forms (w : World) : List Ty → List SV → Prop
  | [], vs => vs = []
  | t :: ts, vs => ∃ v us, vs = v :: us ∧ Form w t v ∧ Forms w ts us

theorem form_of {w : World} : ∀ {t : Ty} {v : SV}, t.has (v.den w) = true → Form w t v
  | .nonzero t, v, h => form_of (t := t) (by simp only [Ty.has, Bool.and_eq_true] at h; exact h.1)
  | .felt, v, h | .int _, v, h | .tup _, v, h | .enm _, v, h | .arr _, v, h => by
    cases v <;> simp only [den, Ty.has, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    all_goals first
      | exact ⟨_, rfl⟩
      | exact ⟨_, _, rfl⟩
      | exact ⟨_, rfl, h⟩
      | (obtain ⟨rfl, h⟩ := h; exact ⟨_, rfl, h⟩)

theorem forms_of {w : World} : ∀ {ts : List Ty} {vs : List SV}, Ty.hasAll ts (dens w vs) = true →
    Forms w ts vs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [dens, Ty.hasAll] at h
  | t :: ts, v :: vs, h => by
    simp only [dens, Ty.hasAll, Bool.and_eq_true] at h
    exact ⟨v, vs, rfl, form_of h.1, forms_of h.2⟩

/-- Writes operands in the shape that `Forms` gives them. -/
syntax "operand_forms " ident : tactic
macro_rules
  | `(tactic| operand_forms $h) => `(tactic| first
    | subst $h
    | (obtain ⟨_, _, e, x, r⟩ := $h
       subst e
       first
       | (obtain ⟨_, e, _⟩ := x; subst e)
       | (obtain ⟨_, _, e⟩ := x; subst e)
       | (obtain ⟨_, e⟩ := x; subst e)
       | skip
       operand_forms r))

mutual
/-- Replaces the variables. -/
def subst (g : Nat → Term) : SV → SV
  | .felt t => .felt (t.subst g)
  | .int ty t => .int ty (t.subst g)
  | .tup vs => .tup (substs g vs)
  | .enm k v => .enm k (v.subst g)
  | .arr vs => .arr (substs g vs)
/-- `subst` for each value. -/
def substs (g : Nat → Term) : List SV → List SV
  | [] => []
  | v :: vs => v.subst g :: substs g vs
end

mutual
/-- All variables are below `n`. -/
def within (n : Nat) : SV → Bool
  | .felt t | .int _ t => t.below n
  | .tup vs | .arr vs => withins n vs
  | .enm _ v => v.within n
/-- `within` for each value. -/
def withins (n : Nat) : List SV → Bool
  | [] => true
  | v :: vs => v.within n && withins n vs
end

/-- `()`. -/
abbrev unit : SV := .tup []
/-- A known `bool`. -/
abbrev bool (b : Bool) : SV := .enm (if b then 1 else 0) .unit

theorem dens_eq (w : World) : ∀ vs : List SV, dens w vs = vs.map (den w)
  | [] => rfl
  | v :: vs => by rw [dens, dens_eq w vs, List.map_cons]

mutual
theorem den_subst {w : World} {g : Nat → Term} : ∀ v : SV,
    (v.subst g).den w = v.den fun i => (g i).eval w
  | .felt t | .int _ t => by simp only [subst, den, Term.eval_subst]
  | .tup vs | .arr vs => by simp only [subst, den, dens_substs vs]
  | .enm k v => by simp only [subst, den, den_subst v]
theorem dens_substs {w : World} {g : Nat → Term} : ∀ vs : List SV,
    dens w (substs g vs) = dens (fun i => (g i).eval w) vs
  | [] => rfl
  | v :: vs => by simp only [substs, dens, den_subst v, dens_substs vs]
end

mutual
theorem den_congr {n : Nat} {w w' : World} (h : ∀ i < n, w i = w' i) : ∀ {v : SV},
    v.within n = true → v.den w = v.den w'
  | .felt t, b | .int _ t, b => by simp only [den, Term.eval_congr h b]
  | .tup vs, b | .arr vs, b => by simp only [den, dens_congr h (vs := vs) b]
  | .enm k v, b => by simp only [den, den_congr h (v := v) b]
theorem dens_congr {n : Nat} {w w' : World} (h : ∀ i < n, w i = w' i) : ∀ {vs : List SV},
    withins n vs = true → dens w vs = dens w' vs
  | [], _ => rfl
  | v :: vs, b => by
    simp only [withins, Bool.and_eq_true] at b
    simp only [dens, den_congr h b.1, dens_congr h b.2]
end

/-! ### Fields -/

/-- The field at a path. -/
def get : SV → List Nat → Option SV
  | v, [] => some v
  | .tup vs, k :: ks => vs[k]?.bind (·.get ks)
  | _, _ :: _ => none

/-- Replaces the field at a path. -/
def set : SV → List Nat → SV → Option SV
  | _, [], x => some x
  | .tup vs, k :: ks, x => do
      let v ← vs[k]?
      let v' ← v.set ks x
      some (.tup (vs.set k v'))
  | _, _ :: _, _ => none

theorem dens_get {w : World} {vs : List SV} {k : Nat} {v : SV} (h : vs[k]? = some v) :
    (dens w vs)[k]? = some (v.den w) := by rw [dens_eq, List.getElem?_map, h]; rfl

theorem get_den {w : World} : ∀ {ks : List Nat} {v x : SV}, v.get ks = some x →
    (v.den w).get ks = some (x.den w)
  | [], v, x, h => by
    have : v = x := by cases v <;> simpa [get] using h
    subst this; cases v <;> rfl
  | k :: ks, v, x, h => by
    cases v <;> simp only [get, reduceCtorEq] at h
    case tup vs =>
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [den, Val.get, dens_get hu, Option.bind_some, get_den h]

theorem set_den {w : World} {x : SV} : ∀ {ks : List Nat} {v y : SV}, v.set ks x = some y →
    (v.den w).set ks (x.den w) = some (y.den w)
  | [], v, y, h => by
    have : x = y := by cases v <;> simpa [set] using h
    subst this; cases v <;> rfl
  | k :: ks, v, y, h => by
    cases v <;> simp only [set, reduceCtorEq] at h
    case tup vs =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, u', hu', rfl⟩ := h
      simp only [den, Val.set, dens_get hu, Option.bind_eq_bind, Option.bind_some, set_den hu']
      simp only [dens_eq, List.map_set]

/-! ### Typing -/

/-- The facts show that the value is not the zero of its type. Two limbs are not both zero if their
sum is positive. -/
def notZero (fs : List Fact) : SV → Bool
  | .felt t | .int _ t => apart fs t
  | .tup [.int _ a, .int _ b] => atLeast fs (.sub (.add a b) (.num 1))
  | _ => false

theorem notZero_sound {w : World} {fs : List Fact} (h : Holds w fs) {v : SV}
    (ok : notZero fs v = true) : (v.den w).zero = false := by
  unfold notZero at ok; split at ok
  · simpa [den, Val.zero] using apart_sound h ok
  · next t => simpa [den, Val.zero] using fun e : t.eval w = 0 => apart_sound h ok (by rw [e]; rfl)
  · next a _ b =>
    have := atLeast_sound h ok
    simp only [Term.eval] at this
    simp only [den, dens, Val.zero, Val.zeros, Bool.and_true, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    omega
  · cases ok

mutual
/-- The facts show that the value has the type. -/
def has (fs : List Fact) : Ty → SV → Bool
  | .felt, .felt _ => true
  | .int t, .int s z => decide (t = s) && atLeast fs (.sub z (.num t.lo)) &&
      atLeast fs (.sub (.num t.hi) z)
  | .nonzero t, v => has fs t v && notZero fs v
  | .tup ts, .tup vs => hasAll fs ts vs
  | .enm ts, .enm k v => hasAt fs ts k v
  | .arr t, .arr vs => vs.all fun v => has fs t v
  | _, _ => false
/-- `has` for lists of equal length. -/
def hasAll (fs : List Fact) : List Ty → List SV → Bool
  | [], [] => true
  | t :: ts, v :: vs => has fs t v && hasAll fs ts vs
  | _, _ => false
/-- `has` at an index. -/
def hasAt (fs : List Fact) : List Ty → Nat → SV → Bool
  | t :: _, 0, v => has fs t v
  | _ :: ts, k + 1, v => hasAt fs ts k v
  | [], _, _ => false
end

theorem int_has {w : World} {fs : List Fact} (h : Holds w fs) {t : IntTy} {z : Term}
    (lo : atLeast fs (.sub z (.num t.lo)) = true) (hi : atLeast fs (.sub (.num t.hi) z) = true) :
    t.has (z.eval w) = true := by
  have a := atLeast_sound h lo
  have b := atLeast_sound h hi
  simp only [Term.eval] at a b
  exact IntTy.has_iff.mpr (by omega)

mutual
theorem has_sound {w : World} {fs : List Fact} (h : Holds w fs) : ∀ {t : Ty} {v : SV},
    has fs t v = true → t.has (v.den w) = true
  | .felt, .felt _, _ => rfl
  | .int t, .int s z, a => by
    simp only [has, Bool.and_eq_true, decide_eq_true_eq] at a
    obtain ⟨⟨rfl, lo⟩, hi⟩ := a
    simp only [den, Ty.has, int_has h lo hi, decide_true, Bool.and_self]
  | .nonzero t, v, a => by
    simp only [has, Bool.and_eq_true] at a
    exact Ty.has_nonzero.mpr ⟨has_sound h a.1, notZero_sound h a.2⟩
  | .tup ts, .tup vs, a => by
    simp only [has] at a; simpa only [den, Ty.has] using hasAll_sound h a
  | .enm ts, .enm k v, a => by
    simp only [has] at a; simpa only [den, Ty.has] using hasAt_sound h a
  | .arr t, .arr vs, a => by
    simp only [has, List.all_eq_true] at a
    simp only [den, Ty.has, dens_eq, List.all_map, List.all_eq_true, Function.comp]
    exact fun v m => has_sound h (a v m)
  | .felt, .int .., a | .felt, .tup _, a | .felt, .enm .., a | .felt, .arr _, a
  | .int _, .felt _, a | .int _, .tup _, a | .int _, .enm .., a | .int _, .arr _, a
  | .tup _, .felt _, a | .tup _, .int .., a | .tup _, .enm .., a | .tup _, .arr _, a
  | .enm _, .felt _, a | .enm _, .int .., a | .enm _, .tup _, a | .enm _, .arr _, a
  | .arr _, .felt _, a | .arr _, .int .., a | .arr _, .tup _, a | .arr _, .enm .., a => by
    simp [has] at a
theorem hasAll_sound {w : World} {fs : List Fact} (h : Holds w fs) :
    ∀ {ts : List Ty} {vs : List SV}, hasAll fs ts vs = true → Ty.hasAll ts (dens w vs) = true
  | [], [], _ => rfl
  | t :: ts, v :: vs, a => by
    simp only [hasAll, Bool.and_eq_true] at a
    simp only [dens, Ty.hasAll, has_sound h a.1, hasAll_sound h a.2, Bool.and_self]
  | [], _ :: _, a | _ :: _, [], a => by simp [hasAll] at a
theorem hasAt_sound {w : World} {fs : List Fact} (h : Holds w fs) :
    ∀ {ts : List Ty} {k : Nat} {v : SV}, hasAt fs ts k v = true → Ty.hasAt ts k (v.den w) = true
  | t :: _, 0, v, a => by simp only [hasAt] at a; exact has_sound h a
  | _ :: ts, k + 1, v, a => by simp only [hasAt] at a; exact hasAt_sound h (ts := ts) a
  | [], _, _, a => by simp [hasAt] at a
end

/-! ### Equality -/

mutual
/-- The facts show that the values are equal. -/
def agree (fs : List Fact) : SV → SV → Bool
  | .felt a, .felt b => vanishes fs (.sub a b)
  | .int s a, .int t b => decide (s = t) && (Term.same a b ||
      (atLeast fs (.sub a b) && atLeast fs (.sub b a)))
  | .tup as, .tup bs | .arr as, .arr bs => agrees fs as bs
  | .enm k a, .enm l b => decide (k = l) && agree fs a b
  | _, _ => false
/-- `agree` for lists. -/
def agrees (fs : List Fact) : List SV → List SV → Bool
  | [], [] => true
  | a :: as, b :: bs => agree fs a b && agrees fs as bs
  | _, _ => false
end

mutual
theorem agree_sound {w : World} {fs : List Fact} (h : Holds w fs) : ∀ {a b : SV},
    agree fs a b = true → a.den w = b.den w
  | .felt a, .felt b, e => by
    simp only [agree] at e
    have := vanishes_sound h e
    simp only [Term.eval] at this
    simp only [den, ofInt_eq_iff.mpr this]
  | .int s a, .int t b, e => by
    simp only [agree, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, e | ⟨x, y⟩⟩ := e
    · simp only [den, Term.same_sound e w]
    · have x := atLeast_sound h x
      have y := atLeast_sound h y
      simp only [Term.eval] at x y
      simp only [den, show a.eval w = b.eval w by omega]
  | .tup as, .tup bs, e | .arr as, .arr bs, e => by
    simp only [agree] at e; simp only [den, agrees_sound h e]
  | .enm k a, .enm l b, e => by
    simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at e
    simp only [den, e.1, agree_sound h e.2]
  | .felt _, .int .., e | .felt _, .tup _, e | .felt _, .enm .., e | .felt _, .arr _, e
  | .int .., .felt _, e | .int .., .tup _, e | .int .., .enm .., e | .int .., .arr _, e
  | .tup _, .felt _, e | .tup _, .int .., e | .tup _, .enm .., e | .tup _, .arr _, e
  | .enm .., .felt _, e | .enm .., .int .., e | .enm .., .tup _, e | .enm .., .arr _, e
  | .arr _, .felt _, e | .arr _, .int .., e | .arr _, .tup _, e | .arr _, .enm .., e => by
    simp [agree] at e
theorem agrees_sound {w : World} {fs : List Fact} (h : Holds w fs) : ∀ {as bs : List SV},
    agrees fs as bs = true → dens w as = dens w bs
  | [], [], _ => rfl
  | a :: as, b :: bs, e => by
    simp only [agrees, Bool.and_eq_true] at e
    simp only [dens, agree_sound h e.1, agrees_sound h e.2]
  | [], _ :: _, e | _ :: _, [], e => by simp [agrees] at e
end

end SV

/-! ## Operands -/

/-- A symbolic operand. -/
inductive SOpd where
  /-- A value. -/
  | val (v : SV)
  /-- A place that is not read yet. -/
  | place (p : Place)
  /-- A tuple. -/
  | tup (os : List SOpd)

namespace SOpd

mutual
/-- The operand in a world. -/
def den (w : World) : SOpd → Opd
  | .val v => .val (v.den w)
  | .place p => .place p
  | .tup os => .tup (dens w os)
/-- `den` for each operand. -/
def dens (w : World) : List SOpd → List Opd
  | [] => []
  | o :: os => o.den w :: dens w os
end

mutual
/-- Replaces the variables. -/
def subst (g : Nat → Term) : SOpd → SOpd
  | .val v => .val (v.subst g)
  | .place p => .place p
  | .tup os => .tup (substs g os)
/-- `subst` for each operand. -/
def substs (g : Nat → Term) : List SOpd → List SOpd
  | [] => []
  | o :: os => o.subst g :: substs g os
end

mutual
/-- All variables are below `n`. -/
def within (n : Nat) : SOpd → Bool
  | .val v => v.within n
  | .place _ => true
  | .tup os => withins n os
/-- `within` for each operand. -/
def withins (n : Nat) : List SOpd → Bool
  | [] => true
  | o :: os => o.within n && withins n os
end

mutual
theorem den_subst {w : World} {g : Nat → Term} : ∀ o : SOpd,
    (o.subst g).den w = o.den fun i => (g i).eval w
  | .val v => by simp only [subst, den, SV.den_subst]
  | .place p => rfl
  | .tup os => by simp only [subst, den, dens_substs os]
theorem dens_substs {w : World} {g : Nat → Term} : ∀ os : List SOpd,
    dens w (substs g os) = dens (fun i => (g i).eval w) os
  | [] => rfl
  | o :: os => by simp only [substs, dens, den_subst o, dens_substs os]
end

mutual
theorem den_congr {n : Nat} {w w' : World} (h : ∀ i < n, w i = w' i) : ∀ {o : SOpd},
    o.within n = true → o.den w = o.den w'
  | .val v, b => by simp only [den, SV.den_congr h (v := v) b]
  | .place _, _ => rfl
  | .tup os, b => by simp only [den, dens_congr h (os := os) b]
theorem dens_congr {n : Nat} {w w' : World} (h : ∀ i < n, w i = w' i) : ∀ {os : List SOpd},
    withins n os = true → dens w os = dens w' os
  | [], _ => rfl
  | o :: os, b => by
    simp only [withins, Bool.and_eq_true] at b
    simp only [dens, den_congr h b.1, dens_congr h b.2]
end

theorem dens_append {w : World} : ∀ {as bs : List SOpd},
    dens w (as ++ bs) = dens w as ++ dens w bs
  | [], _ => rfl
  | a :: as, bs => by simp only [List.cons_append, dens, dens_append (as := as)]

/-- Reads a place. -/
def readPlace (env : List SV) (p : Place) : Option SV := env[p.slot]?.bind (·.get p.path)

theorem readPlace_sound {w : World} {env : List SV} {p : Place} {v : SV}
    (h : readPlace env p = some v) : p.read (SV.dens w env) = some (v.den w) := by
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Place.read, SV.dens_get hu, Option.bind_some, SV.get_den h]

/-- Reads several places. -/
def readPlaces (env : List SV) : List Place → Option (List SV)
  | [] => some []
  | p :: ps => do some ((← readPlace env p) :: (← readPlaces env ps))

theorem readPlaces_sound {w : World} {env : List SV} : ∀ {ps : List Place} {vs : List SV},
    readPlaces env ps = some vs → Place.readAll (SV.dens w env) ps = some (SV.dens w vs)
  | [], vs, h => by cases h; rfl
  | p :: ps, vs, h => by
    simp only [readPlaces, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, as, has, rfl⟩ := h
    simp only [Place.readAll, readPlace_sound ha, readPlaces_sound has, Option.bind_eq_bind,
      Option.bind_some, SV.dens]

mutual
/-- Reads the places, now. -/
def force (env : List SV) : SOpd → Option SV
  | .val v => some v
  | .place p => readPlace env p
  | .tup os => (forceAll env os).map .tup
/-- `force` for each operand. -/
def forceAll (env : List SV) : List SOpd → Option (List SV)
  | [] => some []
  | o :: os => do some ((← o.force env) :: (← forceAll env os))
end

mutual
theorem force_sound {w : World} {env : List SV} : ∀ {o : SOpd} {v : SV}, o.force env = some v →
    (o.den w).force (SV.dens w env) = some (v.den w)
  | .val _, _, h => by simp only [force, Option.some.injEq] at h; subst h; rfl
  | .place p, _, h => by
    simp only [force] at h; simpa only [den, Opd.force] using readPlace_sound h
  | .tup os, _, h => by
    simp only [force, Option.map_eq_some_iff] at h
    obtain ⟨vs, h, rfl⟩ := h
    simp only [den, Opd.force, forceAll_sound h, Option.map_some, SV.den]
theorem forceAll_sound {w : World} {env : List SV} : ∀ {os : List SOpd} {vs : List SV},
    forceAll env os = some vs → Opd.forceAll (SV.dens w env) (dens w os) = some (SV.dens w vs)
  | [], _, h => by simp only [forceAll, Option.some.injEq] at h; subst h; rfl
  | o :: os, _, h => by
    simp only [forceAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, as, has, rfl⟩ := h
    simp only [dens, Opd.forceAll, force_sound ha, forceAll_sound has, Option.bind_eq_bind,
      Option.bind_some, SV.dens]
end

mutual
/-- Reads the places that leave scope. -/
def close (env : List SV) (base : Nat) : SOpd → Option SOpd
  | .val v => some (.val v)
  | .place p => if p.slot < base then some (.place p) else (readPlace env p).map .val
  | .tup os => (closeAll env base os).map .tup
/-- `close` for each operand. -/
def closeAll (env : List SV) (base : Nat) : List SOpd → Option (List SOpd)
  | [] => some []
  | o :: os => do some ((← o.close env base) :: (← closeAll env base os))
end

mutual
theorem close_sound {w : World} {env : List SV} {base : Nat} : ∀ {o p : SOpd},
    o.close env base = some p → (o.den w).close (SV.dens w env) base = some (p.den w)
  | .val _, _, h => by simp only [close, Option.some.injEq] at h; subst h; rfl
  | .place p, _, h => by
    simp only [close] at h
    simp only [den, Opd.close]
    split at h
    · next q => cases h; simp only [q, ite_true, den]
    · next q =>
      obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [q, ite_false, readPlace_sound found, Option.map_some, den]
  | .tup os, _, h => by
    simp only [close, Option.map_eq_some_iff] at h
    obtain ⟨vs, h, rfl⟩ := h
    simp only [den, Opd.close, closeAll_sound h, Option.map_some]
theorem closeAll_sound {w : World} {env : List SV} {base : Nat} : ∀ {os ps : List SOpd},
    closeAll env base os = some ps →
      Opd.closeAll (SV.dens w env) base (dens w os) = some (dens w ps)
  | [], _, h => by simp only [closeAll, Option.some.injEq] at h; subst h; rfl
  | o :: os, _, h => by
    simp only [closeAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, as, has, rfl⟩ := h
    simp only [dens, Opd.closeAll, close_sound ha, closeAll_sound has, Option.bind_eq_bind,
      Option.bind_some]
end

end SOpd

end HairyCairoSpec.SourceSierra
