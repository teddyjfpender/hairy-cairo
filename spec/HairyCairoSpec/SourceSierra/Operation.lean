import HairyCairoSpec.SourceSierra.Symbolic

/-!
# Corelib operations on symbolic values

`apply` runs one operation of the reference semantics on symbolic values. It gives the value, the
exact panic data, a fact that must be decided first, or a refusal. `apply_sound` compares it with
`Prim.eval`, so the table here cannot disagree with the specification. Division takes the quotient
and remainder that Sierra computed as a hint and checks them. Signed division, bitwise operations
and products that wrap are refused. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Cairo

/-! ## Tests -/

/-- The answer to a test on a path. -/
inductive Test where
  /-- It holds. -/
  | yes
  /-- It fails. -/
  | no
  /-- It is open. Deciding this fact makes progress. -/
  | ask (f : Fact)

/-- What an answer says about a proposition. -/
def Test.Holds (p : Prop) : Test → Prop
  | .yes => p
  | .no => ¬ p
  | .ask _ => True

/-- `0 ≤ t`. -/
def sign (fs : List Fact) (t : Term) : Test :=
  if atLeast fs t then .yes else if atLeast fs (.sub (.neg t) (.num 1)) then .no
  else .ask (.nonneg t)

/-- `a = b` for integers. -/
def equal (fs : List Fact) (a b : Term) : Test :=
  if Term.same a b then .yes
  else if apart fs (.sub a b) then .no
  else match sign fs (.sub a b) with
    | .yes => match sign fs (.sub b a) with
      | .yes => .yes
      | .no => .no
      | .ask f => .ask f
    | .no => .no
    | .ask f => .ask f

/-- The residue is zero. -/
def isZero (fs : List Fact) (t : Term) : Test :=
  if vanishes fs t then .yes else if apart fs t then .no else .ask (.same t)

/-- Both answers to a question are facts. -/
def Fact.neg : Fact → Fact
  | .nonneg t => .nonneg (.sub (.neg t) (.num 1))
  | .same t => .differ t
  | .differ t => .same t

theorem Fact.holds_or (f : Fact) (w : World) : f.holds w ∨ f.neg.holds w := by
  cases f with
  | nonneg t => simp only [neg, holds, Term.eval]; omega
  | same t | differ t => simp only [neg, holds]; exact (Classical.em _).imp id (by simp)

mutual
/-- Equality of two values. -/
def equalValues (fs : List Fact) : SV → SV → Option Test
  | .felt a, .felt b => some (isZero fs (.sub a b))
  | .int s a, .int t b => if s = t then some (equal fs a b) else none
  | .tup as, .tup bs => equalAll fs as bs
  | .enm k a, .enm l b => if k = l then equalValues fs a b else some .no
  | _, _ => none
/-- `equalValues` for each member. The first difference decides. -/
def equalAll (fs : List Fact) : List SV → List SV → Option Test
  | [], [] => some .yes
  | a :: as, b :: bs => match equalValues fs a b with
    | some .yes => equalAll fs as bs
    | r => r
  | _, _ => none
end

variable {w : World} {fs : List Fact} (h : Holds w fs)

include h

theorem sign_sound (t : Term) : (sign fs t).Holds (0 ≤ t.eval w) := by
  unfold sign; split
  · next q => exact atLeast_sound h q
  · split
    · next q =>
      have := atLeast_sound h q
      simp only [Term.eval] at this
      simp only [Test.Holds]; omega
    · trivial

theorem equal_sound (a b : Term) : (equal fs a b).Holds (a.eval w = b.eval w) := by
  unfold equal; split
  · next q => exact Term.same_sound q w
  split
  · next q => exact fun e => apart_sound h q (by simp only [Term.eval, e, Int.sub_self]; rfl)
  have x := sign_sound h (.sub a b)
  have y := sign_sound h (.sub b a)
  simp only [Term.eval] at x y
  split
  · next q =>
    rw [q] at x
    split <;> next q' => rw [q'] at y; simp only [Test.Holds] at *; try omega
  · next q => rw [q] at x; simp only [Test.Holds] at *; omega
  · trivial

theorem isZero_sound (t : Term) : (isZero fs t).Holds (Felt.ofInt (t.eval w) = 0) := by
  unfold isZero; split
  · next q => exact vanishes_sound h q
  split
  · next q => exact apart_sound h q
  · trivial

omit h

mutual
theorem equalValues_sound (h : Holds w fs) : ∀ {a b : SV} {r : Test}, equalValues fs a b = some r →
    r.Holds (a.den w = b.den w)
  | .felt a, .felt b, r, e => by
    simp only [equalValues, Option.some.injEq] at e
    subst e
    have := isZero_sound h (.sub a b)
    simp only [Term.eval, ← ofInt_eq_iff] at this
    simpa only [SV.den, Val.felt.injEq] using this
  | .int s a, .int t b, r, e => by
    simp only [equalValues, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simpa only [SV.den, Val.int.injEq, true_and] using equal_sound h a b
  | .tup as, .tup bs, r, e => by
    simp only [equalValues] at e
    simpa only [SV.den, Val.tup.injEq] using equalAll_sound h e
  | .enm k a, .enm l b, r, e => by
    simp only [equalValues] at e
    split at e
    · next q => subst q; simpa only [SV.den, Val.enm.injEq, true_and] using equalValues_sound h e
    · next q =>
      cases e
      simp only [Test.Holds, SV.den, Val.enm.injEq, q, false_and, not_false_eq_true]
  | .felt _, .int .., _, e | .felt _, .tup _, _, e | .felt _, .enm .., _, e | .felt _, .arr _, _, e
  | .int .., .felt _, _, e | .int .., .tup _, _, e | .int .., .enm .., _, e | .int .., .arr _, _, e
  | .tup _, .felt _, _, e | .tup _, .int .., _, e | .tup _, .enm .., _, e | .tup _, .arr _, _, e
  | .enm .., .felt _, _, e | .enm .., .int .., _, e | .enm .., .tup _, _, e
  | .enm .., .arr _, _, e
  | .arr _, .felt _, _, e | .arr _, .int .., _, e | .arr _, .tup _, _, e | .arr _, .enm .., _, e
  | .arr _, .arr _, _, e => by simp [equalValues] at e
theorem equalAll_sound (h : Holds w fs) : ∀ {as bs : List SV} {r : Test},
    equalAll fs as bs = some r →
    r.Holds (SV.dens w as = SV.dens w bs)
  | [], [], r, e => by cases e; rfl
  | a :: as, b :: bs, r, e => by
    simp only [equalAll] at e
    split at e
    · next q =>
      have x := equalValues_sound h q
      simp only [Test.Holds] at x
      simpa only [SV.dens, x, List.cons.injEq, true_and] using equalAll_sound h e
    · next =>
      have x := equalValues_sound h e
      cases r with
      | yes => exact absurd e ‹_›
      | no => exact fun c => x (List.cons.inj c).1
      | ask => trivial
  | [], _ :: _, _, e | _ :: _, [], _, e => by simp [equalAll] at e
end

/-! ## Replies -/

/-- The result of an operation. -/
inductive SReply where
  /-- A value. -/
  | value (v : SV)
  /-- A panic with exactly this data. -/
  | panic (d : List Term)
  /-- This fact must be decided first. -/
  | ask (f : Fact)
  /-- Not supported, with the reason. -/
  | refuse (why : String)

/-- The felts that terms stand for. -/
def words (w : World) (d : List Term) : List Felt := d.map fun t => Felt.ofInt (t.eval w)

/-- The symbolic reply describes the reply of the specification. -/
def SReply.Of (w : World) : SReply → Reply → Prop
  | .value v, r => r = .value (v.den w)
  | .panic d, r => r = .panic (words w d)
  | .ask _, _ | .refuse _, _ => True

/-- The text of a panic, as a term. -/
def message (s : String) : Term := .num ((short s).val : Nat)

theorem message_eval (s : String) : words w [message s] = [short s] := by
  simp only [words, message, List.map_cons, List.map_nil, Term.eval]
  congr 1
  exact Fin.ext (by
    rw [Felt.val_ofInt_of_nonneg (Int.natCast_nonneg _) (by exact_mod_cast (short s).isLt)]
    exact Int.toNat_natCast _)

/-- Continues after a test. -/
def Test.pick (t : Test) (yes no : SReply) : SReply :=
  match t with | .yes => yes | .no => no | .ask f => .ask f

theorem Test.pick_of {p : Prop} {t : Test} {a b : SReply} {r : Reply} (ht : t.Holds p)
    (yes : p → a.Of w r) (no : ¬ p → b.Of w r) : (t.pick a b).Of w r := by
  cases t with
  | yes => exact yes ht
  | no => exact no ht
  | ask => trivial

/-- The term of a ring operation. -/
def arTerm : Ar → Term → Term → Term
  | .add => .add | .sub => .sub | .mul => .mul

theorem arTerm_eval (o : Ar) (a b : Term) :
    (arTerm o a b).eval w = o.eval (a.eval w) (b.eval w) := by
  cases o <;> rfl

theorem arTerm_felt (o : Ar) (a b : Term) : Felt.ofInt ((arTerm o a b).eval w) =
    o.evalFelt (Felt.ofInt (a.eval w)) (Felt.ofInt (b.eval w)) := by
  cases o
  · exact ofInt_add _ _
  · exact ofInt_sub _ _
  · exact ofInt_mul _ _

/-! ## Ranges -/

/-- Is `r` a value of the type? The third branch is above the range. -/
def ranged (fs : List Fact) (t : IntTy) (r : Term) (inside under above : SReply) : SReply :=
  (sign fs (.sub r (.num t.lo))).pick ((sign fs (.sub (.num t.hi) r)).pick inside above) under

theorem ranged_of (h : Holds w fs) {t : IntTy} {r : Term} {a b c : SReply} {x : Reply}
    (inside : t.has (r.eval w) = true → a.Of w x) (under : r.eval w < t.lo → b.Of w x)
    (above : t.hi < r.eval w → c.Of w x) : (ranged fs t r a b c).Of w x := by
  refine Test.pick_of (sign_sound h _) (fun lo => Test.pick_of (sign_sound h _) (fun hi => ?_)
    fun hi => ?_) fun lo => ?_ <;> simp only [Term.eval] at *
  · exact inside (IntTy.has_iff.mpr (by omega))
  · exact above (by omega)
  · exact under (by omega)

theorem has_false {t : IntTy} {z : Int} (h : z < t.lo ∨ t.hi < z) : t.has z = false := by
  cases e : t.has z with
  | false => rfl
  | true => have := IntTy.has_iff.mp e; omega

/-- `+`, `-` and `*` with the exact message. -/
def checkedReply (fs : List Fact) (o : Ar) (t : IntTy) (r : Term) : SReply :=
  ranged fs t r (.value (.int t r)) (.panic [message (o.message t (t.lo - 1))])
    (.panic [message (o.message t (t.hi + 1))])

theorem checkedReply_of (h : Holds w fs) (o : Ar) (t : IntTy) (r : Term) :
    (checkedReply fs o t r).Of w (checked t (r.eval w) (o.message t (r.eval w))) := by
  have side : ∀ z z' : Int, (z < t.lo ↔ z' < t.lo) → o.message t z = o.message t z' := by
    intro z z' e; simp only [Ar.message, e]
  have := t.lo_le_zero
  have := t.zero_le_hi
  refine ranged_of h (fun q => ?_) (fun q => ?_) fun q => ?_ <;>
    simp only [SReply.Of, checked, message_eval]
  · simp only [q, ite_true, SV.den]
  · rw [has_false (.inl q), side _ (t.lo - 1) (by omega)]; rfl
  · rw [has_false (.inr q), side _ (t.hi + 1) (by omega)]; rfl

/-- The wrapped result, if it is at most one turn away. -/
def wrapped (fs : List Fact) (t : IntTy) (r : Term) (out : Term → Bool → SV) : SReply :=
  let turn : Term := .num (2 ^ t.width.bits : Nat)
  let shown := fun (x : Term) (b : Bool) =>
    if SV.has fs (.int t) (.int t x) then .value (out x b) else .refuse "a result wraps twice"
  ranged fs t r (.value (out r false)) (shown (.add r turn) true) (shown (.sub r turn) true)

theorem wrap_eq {t : IntTy} {r x k : Int} (h : t.has x = true)
    (e : r = x + ((2 ^ t.width.bits : Nat) : Int) * k) : t.wrap r = x := by
  have size : t.hi = t.lo + ((2 ^ t.width.bits : Nat) : Int) - 1 := by
    obtain ⟨s, w⟩ := t; cases s <;> cases w <;> decide
  have h := IntTy.has_iff.mp h
  rw [IntTy.wrap, e, show x + ((2 ^ t.width.bits : Nat) : Int) * k - t.lo =
    x - t.lo + ((2 ^ t.width.bits : Nat) : Int) * k by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem wrapped_of (h : Holds w fs) {t : IntTy} {r : Term} {out : Term → Bool → SV}
    {x : Int → Bool → Val} (same : ∀ y b, (out y b).den w = x (y.eval w) b) :
    (wrapped fs t r out).Of w (.value (x (t.wrap (r.eval w)) (!t.has (r.eval w)))) := by
  have inner : ∀ (y : Term) (k : Int),
      r.eval w = y.eval w + ((2 ^ t.width.bits : Nat) : Int) * k → t.has (r.eval w) = false →
      (if SV.has fs (.int t) (.int t y) then SReply.value (out y true)
        else .refuse "a result wraps twice").Of w
        (.value (x (t.wrap (r.eval w)) (!t.has (r.eval w)))) := by
    intro y k e no
    split
    · next q =>
      have q := SV.has_sound h q
      simp only [SV.den, Ty.has, decide_true, Bool.true_and] at q
      simp only [SReply.Of, same, wrap_eq q e, no, Bool.not_false]
    · trivial
  refine ranged_of h (fun q => ?_) (fun q => ?_) fun q => ?_
  · have e : t.wrap (r.eval w) = r.eval w := wrap_eq (k := 0) q (by simp)
    simp only [SReply.Of, same, e, q, Bool.not_true]
  · exact inner _ (-1) (by simp only [Term.eval]; omega) (has_false (.inl q))
  · exact inner _ 1 (by simp only [Term.eval]; omega) (has_false (.inr q))

/-! ## Division -/

/-- A division that Sierra computed: divisor, quotient and remainder. Untrusted. -/
structure Division where
  /-- The divisor. -/
  by_ : Term
  /-- The quotient. -/
  quot : Term
  /-- The remainder. -/
  rem : Term

/-- The constant that a term is. -/
def constant? (t : Term) : Option Int :=
  match t.toPoly with | .num k => some k | _ => none

/-- Is this the quotient and the remainder of `a` by `b` in the type? -/
def divides (fs : List Fact) (t : IntTy) (a b : Term) (d : Division) : Bool :=
  let r := Lean.Grind.CommRing.Expr.add (.mul d.quot b) d.rem
  atLeast fs a && atLeast fs d.rem && atLeast fs (.sub (.sub b d.rem) (.num 1)) &&
    (Term.same a r || (atLeast fs (.sub a r) && atLeast fs (.sub r a))) &&
    SV.has fs (.int t) (.int t d.quot)

/-- Looks for a division among the hints, and divides constants. -/
def findDivision (fs : List Fact) (hints : List Division) (t : IntTy) (a b : Term) :
    Option Division :=
  let known := match constant? a, constant? b with
    | some x, some y => [⟨b, .num (x.tdiv y), .num (x.tmod y)⟩]
    | _, _ => []
  (known ++ hints).find? (divides fs t a b)

theorem divides_sound (h : Holds w fs) {t : IntTy} {a b : Term} {d : Division}
    (ok : divides fs t a b d = true) : (a.eval w).tdiv (b.eval w) = d.quot.eval w ∧
      (a.eval w).tmod (b.eval w) = d.rem.eval w ∧ t.has (d.quot.eval w) = true := by
  simp only [divides, Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨a0, r0⟩, rb⟩, e⟩, q⟩ := ok
  have a0 := atLeast_sound h a0
  have r0 := atLeast_sound h r0
  have rb := atLeast_sound h rb
  have q := SV.has_sound h q
  simp only [SV.den, Ty.has, decide_true, Bool.true_and] at q
  have e : a.eval w = d.quot.eval w * b.eval w + d.rem.eval w := by
    rcases e with e | ⟨x, y⟩
    · exact Term.same_sound e w
    · have x := atLeast_sound h x
      have y := atLeast_sound h y
      simp only [Term.eval] at x y; omega
  simp only [Term.eval] at rb
  obtain ⟨x, y⟩ := quotient e r0 (by omega) a0
  exact ⟨x, y, q⟩

/-- Two divisions with the same dividend and the same divisor. -/
def sameDivision (fs : List Fact) (d e : Division) : Bool :=
  let small := fun (x : Division) =>
    atLeast fs x.rem && atLeast fs (.sub (.sub x.by_ x.rem) (.num 1))
  let gap : Term := .sub (.add (.mul d.quot d.by_) d.rem) (.add (.mul e.quot e.by_) e.rem)
  Term.same d.by_ e.by_ && small d && small e && atLeast fs gap && atLeast fs (.neg gap)

/-- Equal integers, as facts. -/
def equalFacts (a b : Term) : List Fact := [.nonneg (.sub a b), .nonneg (.sub b a)]

/-- **A division has one result**: what follows when Sierra divides the same numbers again. -/
def uniteDivisions (fs : List Fact) (new old : List Division) : List Fact :=
  new.flatMap fun d => match old.find? (sameDivision fs d) with
    | some e => equalFacts d.quot e.quot ++ equalFacts d.rem e.rem
    | none => []

theorem uniteDivisions_sound (h : Holds w fs) (new old : List Division) :
    Holds w (uniteDivisions fs new old) := by
  intro f m
  obtain ⟨d, _, m⟩ := List.mem_flatMap.mp m
  split at m
  case h_2 => cases m
  next e found =>
  have ok := List.find?_some found
  simp only [sameDivision, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨b, r, rb⟩, s, sb⟩, x⟩, y⟩ := ok
  have b := Term.same_sound b w
  have r := atLeast_sound h r
  have rb := atLeast_sound h rb
  have s := atLeast_sound h s
  have sb := atLeast_sound h sb
  have x := atLeast_sound h x
  have y := atLeast_sound h y
  simp only [Term.eval, ← b] at rb sb x y
  have p : 0 < d.by_.eval w := by omega
  have u := (Int.ediv_emod_unique p).mpr
    ⟨show d.rem.eval w + d.by_.eval w * d.quot.eval w =
        d.quot.eval w * d.by_.eval w + d.rem.eval w by rw [Int.mul_comm, Int.add_comm], r, by omega⟩
  have v := (Int.ediv_emod_unique p).mpr
    ⟨show e.rem.eval w + d.by_.eval w * e.quot.eval w =
        d.quot.eval w * d.by_.eval w + d.rem.eval w by rw [Int.mul_comm]; omega, s, by omega⟩
  have q := u.1.symm.trans v.1
  have t := u.2.symm.trans v.2
  simp only [equalFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with (rfl | rfl) | rfl | rfl <;> simp only [Fact.holds, Term.eval] <;> omega

/-- Division by a divisor that is not zero. -/
def dividedReply (fs : List Fact) (hints : List Division) (t : IntTy) (a b : Term)
    (out : Term → Term → SV) : SReply :=
  match findDivision fs hints t a b with
  | some d => .value (out d.quot d.rem)
  | none => .refuse "no quotient is known"

theorem dividedReply_of (h : Holds w fs) {hints : List Division} {t : IntTy} {a b : Term}
    {out : Term → Term → SV} {x : Int → Int → Val}
    (same : ∀ q r, (out q r).den w = x (q.eval w) (r.eval w)) :
    (dividedReply fs hints t a b out).Of w (divided t (a.eval w) (b.eval w) x) := by
  unfold dividedReply; split
  · next d e =>
    obtain ⟨q, r, i⟩ := divides_sound h (List.find?_some e)
    simp only [SReply.Of, divided, q, r, i, ite_true, same]
  · trivial

/-! ## The table -/

/-- The felts of an array. -/
def feltTerms : List SV → Option (List Term)
  | [] => some []
  | .felt t :: vs => (feltTerms vs).map (t :: ·)
  | _ :: _ => none

theorem feltTerms_sound : ∀ {vs : List SV} {d : List Term}, feltTerms vs = some d →
    feltList (SV.dens w vs) = some (words w d)
  | [], _, e => by cases e; rfl
  | v :: vs, d, e => by
    cases v <;> simp only [feltTerms, reduceCtorEq, Option.map_eq_some_iff] at e
    obtain ⟨d, e, rfl⟩ := e
    simp only [SV.dens, SV.den, feltList, feltTerms_sound e, Option.map_some, words, List.map_cons]

/-- `Option::Some`. -/
abbrev SV.some_ (v : SV) : SV := .enm 0 v
/-- `Option::None`. -/
abbrev SV.none_ : SV := .enm 1 .unit

/-- The meaning on symbolic operands of the signature. -/
def SV.row (fs : List Fact) (hints : List Division) : Prim → List SV → SReply
  | .ar o t, [.int _ a, .int _ b] => checkedReply fs o t (arTerm o a b)
  | .div t, [.int _ a, .int _ b] => (equal fs b (.num 0)).pick (.panic [message "Division by 0"])
      (dividedReply fs hints t a b fun q _ => .int t q)
  | .rem t, [.int _ a, .int _ b] => (equal fs b (.num 0)).pick (.panic [message "Division by 0"])
      (dividedReply fs hints t a b fun _ r => .int t r)
  | .divRem t, [.int _ a, .int _ b] =>
      dividedReply fs hints t a b fun q r => .tup [.int t q, .int t r]
  | .overflowing o t, [.int _ a, .int _ b] =>
      wrapped fs t (arTerm o a b) fun r b => .tup [.int t r, .bool b]
  | .wrapping o t, [.int _ a, .int _ b] => wrapped fs t (arTerm o a b) fun r _ => .int t r
  | .wideMul t, [.int _ a, .int _ b] => match t.double with
      | some w => .value (.int w (.mul a b))
      | none => .refuse "no wider type"
  | .cmp .lt _, [.int _ a, .int _ b] =>
      (sign fs (.sub (.sub b a) (.num 1))).pick (.value (.bool true)) (.value (.bool false))
  | .cmp .le _, [.int _ a, .int _ b] =>
      (sign fs (.sub b a)).pick (.value (.bool true)) (.value (.bool false))
  | .cmp .gt _, [.int _ a, .int _ b] =>
      (sign fs (.sub (.sub a b) (.num 1))).pick (.value (.bool true)) (.value (.bool false))
  | .cmp .ge _, [.int _ a, .int _ b] =>
      (sign fs (.sub a b)).pick (.value (.bool true)) (.value (.bool false))
  | .feltAr o, [.felt a, .felt b] => .value (.felt (arTerm o a b))
  | .feltNeg, [.felt a] => .value (.felt (.sub (.num 0) a))
  | .eq _, [a, b] => match equalValues fs a b with
      | some t => t.pick (.value (.bool true)) (.value (.bool false))
      | none => .refuse "this equality"
  | .not, [.enm k _] => .value (.bool (k == 0))
  | .boolOp o, [.enm k _, .enm l _] => .value (.bool (o.eval (k == 1) (l == 1)))
  | .into _ b, [.int _ x] => .value (.int b x)
  | .tryInto _ b, [.int _ x] => ranged fs b x (.value (.some_ (.int b x))) (.value .none_)
      (.value .none_)
  | .toFelt _, [.int _ x] => .value (.felt x)
  | .boolToFelt, [.enm k _] => .value (.felt (.num (if k = 0 then 0 else 1)))
  | .ofFelt t, [.felt x] =>
      if t.signed then .refuse "a signed integer from a felt"
      else if canonical fs x then
        ranged fs t x (.value (.some_ (.int t x))) (.refuse "a negative residue") (.value .none_)
      else .refuse "a felt without a range"
  | .toNonZero t, [.int _ x] =>
      (equal fs x (.num 0)).pick (.value .none_) (.value (.some_ (.int t x)))
  | .ofNonZero _, [v] => .value v
  | .expect _, [.enm 0 v, .felt _] => .value v
  | .expect _, [.enm _ _, .felt e] => .panic [e]
  | .unwrapOr _, [.enm 0 v, _] => .value v
  | .unwrapOr _, [.enm _ _, d] => .value d
  | .assert, [.enm k _, .felt e] => if k = 0 then .panic [e] else .value .unit
  | .variant _ k, [v] => .value (.enm k v)
  | .proj _ k, [.tup vs] => match vs[k]? with | some v => .value v | none => .refuse "no such field"
  | .desnap _, [v] => .value v
  | .array _ _, vs => .value (.arr vs)
  | .append _, [v, .arr vs] => .value (.arr (vs ++ [v]))
  | .panic, [.arr vs] => match feltTerms vs with | some d => .panic d | none => .refuse "panic data"
  | _, _ => .refuse "this operation"

/-- One operation. The operands must have the types of the signature. -/
def SV.apply (fs : List Fact) (hints : List Division) (p : Prim) (vs : List SV) : SReply :=
  match p.sig with
  | some (ts, _) => if SV.hasAll fs ts vs then SV.row fs hints p vs else .refuse "operand types"
  | none => .refuse "no signature"

theorem bool_den (b : Bool) : (SV.bool b).den w = .bool b := rfl

theorem ofFelt_unsigned {t : IntTy} (u : t.signed = false) {x : Felt} :
    t.ofFelt x = if t.has x.val then some (x.val : Int) else none := by
  unfold IntTy.ofFelt
  split
  · rfl
  · have : t.has ((x.val : Int) - PRIME) = false := by
      refine has_false (.inl ?_)
      simp only [IntTy.lo, u, Bool.false_eq_true, ite_false]
      have := x.isLt; omega
    simp only [this, Bool.false_eq_true, ite_false]

/-- The rows agree with the specification. The proof is long because it has one short case for each
operation. -/
theorem SV.row_of (h : Holds w fs) (hints : List Division) (p : Prim) (vs : List SV) :
    (SV.row fs hints p vs).Of w (p.row (SV.dens w vs)) := by
  unfold SV.row
  split <;> simp only [dens, den, Prim.row]
  case h_1 o t _ a _ b =>
    have := checkedReply_of h o t (arTerm o a b); rwa [arTerm_eval] at this
  case h_2 | h_3 =>
    refine Test.pick_of (equal_sound h _ _) (fun e => ?_) fun e => ?_ <;>
      simp only [Term.eval] at e
    · simp only [SReply.Of, message_eval, dividedChecked, e, ite_true]
    · simp only [dividedChecked, e, ite_false]
      exact dividedReply_of h fun _ _ => rfl
  case h_4 => exact dividedReply_of h fun _ _ => rfl
  case h_5 o t _ a _ b =>
    have := wrapped_of h (t := t) (r := arTerm o a b)
      (out := fun r b => .tup [.int t r, .bool b]) (x := fun r b => .tup [.int t r, .bool b])
      fun _ _ => rfl
    rwa [arTerm_eval] at this
  case h_6 o t _ a _ b =>
    have := wrapped_of h (t := t) (r := arTerm o a b)
      (out := fun r _ => .int t r) (x := fun r _ => .int t r) fun _ _ => rfl
    rwa [arTerm_eval] at this
  case h_7 => split <;> simp only [SReply.Of, den, Term.eval, *]
  case h_8 | h_9 | h_10 | h_11 =>
    refine Test.pick_of (sign_sound h _) (fun e => ?_) fun e => ?_ <;>
      simp only [Term.eval] at e <;>
      simp only [SReply.Of, bool_den, Cmp.eval, Reply.value.injEq] <;>
      congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  case h_12 => simp only [SReply.Of, den, arTerm_felt]
  case h_13 => simp only [SReply.Of, den, Term.eval, ofInt_sub]; rfl
  case h_14 a b =>
    split
    · next e =>
      refine Test.pick_of (equalValues_sound h e) (fun e => ?_) fun e => ?_ <;>
        simp only [SReply.Of, bool_den, e, decide_true, decide_false]
    · trivial
  case h_18 =>
    refine ranged_of h (fun q => ?_) (fun q => ?_) fun q => ?_
    · simp only [SReply.Of, q, ite_true, den]
    · simp only [SReply.Of, has_false (.inl q), Bool.false_eq_true, ite_false]; rfl
    · simp only [SReply.Of, has_false (.inr q), Bool.false_eq_true, ite_false]; rfl
  case h_20 k _ => simp only [SReply.Of, den, Term.eval]; split <;> rfl
  case h_21 t x =>
    split
    · trivial
    split
    · next u c =>
      obtain ⟨pos, val⟩ := canonical_sound h c
      rw [ofFelt_unsigned (by simpa using u), val]
      refine ranged_of h (fun q => ?_) (fun _ => trivial) fun q => ?_
      · simp only [SReply.Of, q, ite_true, den, Option.map_some]
      · simp only [SReply.Of, has_false (.inr q), Bool.false_eq_true, ite_false]; rfl
    · trivial
  case h_22 =>
    refine Test.pick_of (equal_sound h _ _) (fun e => ?_) fun e => ?_ <;>
      simp only [Term.eval] at e <;> simp only [SReply.Of, e, ite_true, ite_false] <;> rfl
  case h_28 => split <;> rfl
  case h_30 =>
    split
    · next e => simp only [SV.dens_get e]; rfl
    · trivial
  case h_33 => simp only [SReply.Of, den, dens_eq, List.map_append, List.map_cons, List.map_nil]
  case h_34 =>
    split
    · next e => simp only [feltTerms_sound e]; rfl
    · trivial
  all_goals first | rfl | trivial

theorem SV.apply_of (h : Holds w fs) (hints : List Division) (p : Prim) (vs : List SV) :
    (SV.apply fs hints p vs).Of w (p.eval (SV.dens w vs)) := by
  unfold SV.apply Prim.eval
  cases p.sig with
  | none => trivial
  | some s =>
    simp only
    split
    · next q => rw [SV.hasAll_sound h q]; exact SV.row_of h hints p vs
    · trivial

/-! ## Controls -/

private def x : Term := .var 0
private def y : Term := .var 1
private def word : List Fact :=
  [.nonneg x, .nonneg (.sub (.num (2 ^ 32 - 1)) x), .nonneg y, .nonneg (.sub (.num (2 ^ 32 - 1)) y)]

/-- A difference is open. With the comparison it is a value, and against it exactly a panic. -/
example : (SV.apply word [] (.ar .sub u32) [.int u32 x, .int u32 y] matches .ask _) = true ∧
    (SV.apply (.nonneg (.sub x y) :: word) [] (.ar .sub u32) [.int u32 x, .int u32 y] matches
      .value (.int _ _)) = true ∧
    (SV.apply (.nonneg (.sub (.sub y x) (.num 1)) :: word) [] (.ar .sub u32)
      [.int u32 x, .int u32 y] matches .panic [_]) = true := by decide +kernel

/-- A quotient without a hint is refused, and so is an operand of the wrong type. -/
example : (SV.apply word [] (.div u32) [.int u32 x, .int u32 (.num 7)] matches .refuse _) = true ∧
    (SV.apply word [] (.ar .add u32) [.int u32 x, .felt y] matches .refuse _) = true := by
  decide +kernel

end HairyCairoSpec.SourceSierra
