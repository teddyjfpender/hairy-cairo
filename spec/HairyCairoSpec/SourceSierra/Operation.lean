import HairyCairoSpec.SourceSierra.Symbolic

/-!
# Corelib operations on symbolic values

`apply` runs one operation of the reference semantics on symbolic values. It gives the value, the
exact panic data, a fact that must be decided first, or a refusal. `apply_sound` compares it with
`Prim.eval`, so the table here cannot disagree with the specification. Division and wrapped products
take the quotient and remainder that Sierra computed as a hint and check them. Bitwise operations
are refused. See docs/spec/24-source-to-sierra.md.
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

/-- Is the value the zero of its type? -/
def zeroTest (fs : List Fact) (v : SV) : Option Test :=
  if SV.notZero fs v then some .no else match v with
    | .felt t => some (isZero fs t)
    | .int _ t => some (equal fs t (.num 0))
    | .tup [.int _ a, .int _ b] => some (match equal fs a (.num 0) with
      | .yes => equal fs b (.num 0)
      | r => r)
    | _ => none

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

theorem zeroTest_sound {v : SV} {r : Test} (e : zeroTest fs v = some r) :
    r.Holds ((v.den w).zero = true) := by
  unfold zeroTest at e; split at e
  · next no => cases e; simp only [Test.Holds, SV.notZero_sound h no, Bool.false_eq_true, not_false_eq_true]
  split at e <;> cases e
  · next t _ => simpa only [SV.den, Val.zero, decide_eq_true_eq] using isZero_sound h t
  · next t _ =>
    simpa only [SV.den, Val.zero, decide_eq_true_eq, Term.eval] using equal_sound h t (.num 0)
  · next a _ b _ =>
    have x := equal_sound h a (.num 0)
    have y := equal_sound h b (.num 0)
    simp only [Term.eval] at x y
    simp only [SV.den, SV.dens, Val.zero, Val.zeros, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    split
    · next q =>
      rw [q] at x
      simp only [Test.Holds] at x
      simpa only [x, true_and] using y
    · next r q _ =>
      revert x
      generalize equal fs a (.num 0) = r at *
      cases r with
      | yes => exact absurd rfl ‹_›
      | no => exact fun x c => x c.1
      | ask => exact fun _ => trivial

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

/-- The value of a constant. -/
def constant? (t : Term) : Option Int :=
  match t.toPoly with | .num k => some k | _ => none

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

/-! ## Division -/

/-- A division that Sierra computed: divisor, quotient and remainder. Untrusted. -/
structure Division where
  /-- The divisor. -/
  by_ : Term
  /-- The quotient. -/
  quot : Term
  /-- The remainder. -/
  rem : Term
  /-- The dividend. -/
  whole : Term

/-- Two terms are shown to be the same integer. -/
def equals (fs : List Fact) (a b : Term) : Bool :=
  Term.same a b || (atLeast fs (.sub a b) && atLeast fs (.sub b a))

theorem equals_sound (h : Holds w fs) {a b : Term} (ok : equals fs a b = true) :
    a.eval w = b.eval w := by
  simp only [equals, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with e | ⟨x, y⟩
  · exact Term.same_sound e w
  · have x := atLeast_sound h x
    have y := atLeast_sound h y
    simp only [Term.eval] at x y; omega

/-! ## Wrapping -/

/-- The integers of the type start at `lo` and there are `2 ^ bits` of them. -/
theorem IntTy.size (t : IntTy) : t.hi = t.lo + ((2 ^ t.width.bits : Nat) : Int) - 1 := by
  obtain ⟨s, w⟩ := t; cases s <;> cases w <;> decide

theorem wrap_eq {t : IntTy} {r x k : Int} (h : t.has x = true)
    (e : r = x + ((2 ^ t.width.bits : Nat) : Int) * k) : t.wrap r = x := by
  have size := IntTy.size t
  have h := IntTy.has_iff.mp h
  rw [IntTy.wrap, e, show x + ((2 ^ t.width.bits : Nat) : Int) * k - t.lo =
    x - t.lo + ((2 ^ t.width.bits : Nat) : Int) * k by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- A value `x` of the type and a number `k` of turns with `r = x + 2 ^ bits * k`. The candidates
are no turn, one turn either way, and the divisions of Sierra. -/
def unwind (fs : List Fact) (hints : List Division) (t : IntTy) (r : Term) : Option (Term × Term) :=
  let turn : Term := .num (2 ^ t.width.bits : Nat)
  let near : List (Term × Term) := [(r, .num 0), (.add r turn, .num (-1)), (.sub r turn, .num 1)]
  (near ++ hints.map fun d => (d.rem, d.quot)).find? fun x =>
      SV.has fs (.int t) (.int t x.1) && equals fs r (.add x.1 (.mul turn x.2))

theorem unwind_sound (h : Holds w fs) {hints : List Division} {t : IntTy} {r : Term}
    {x : Term × Term} (ok : unwind fs hints t r = some x) : t.wrap (r.eval w) = x.1.eval w := by
  have ok := List.find?_some ok
  simp only [Bool.and_eq_true] at ok
  have q := SV.has_sound h ok.1
  simp only [SV.den, Ty.has, decide_true, Bool.true_and] at q
  exact wrap_eq q (equals_sound h ok.2)

/-- The wrapped result. The flag does not matter. -/
def wrappedReply (fs : List Fact) (hints : List Division) (t : IntTy) (r : Term) : SReply :=
  match unwind fs hints t r with
  | some x => .value (.int t x.1)
  | none => let no := .refuse "a result wraps more than once"; ranged fs t r no no no

theorem wrappedReply_of (h : Holds w fs) {hints : List Division} {t : IntTy} {r : Term} :
    (wrappedReply fs hints t r).Of w (.value (.int t (t.wrap (r.eval w)))) := by
  unfold wrappedReply; split
  · next x e => simp only [SReply.Of, unwind_sound h e, SV.den]
  · exact ranged_of h (fun _ => trivial) (fun _ => trivial) fun _ => trivial

/-- The wrapped result, and whether it differs from the exact one. -/
def overflowingReply (fs : List Fact) (hints : List Division) (t : IntTy) (r : Term) : SReply :=
  let out := match unwind fs hints t r with
    | some x => .value (.tup [.int t x.1, .bool true])
    | none => .refuse "a result wraps more than once"
  ranged fs t r (.value (.tup [.int t r, .bool false])) out out

theorem overflowingReply_of (h : Holds w fs) {hints : List Division} {t : IntTy} {r : Term} :
    (overflowingReply fs hints t r).Of w
      (.value (.tup [.int t (t.wrap (r.eval w)), .bool (!t.has (r.eval w))])) := by
  have outer : t.has (r.eval w) = false →
      (match unwind fs hints t r with
        | some x => SReply.value (.tup [.int t x.1, .bool true])
        | none => .refuse "a result wraps more than once").Of w
      (.value (.tup [.int t (t.wrap (r.eval w)), .bool (!t.has (r.eval w))])) := by
    intro no
    split
    · next x e => simp only [SReply.Of, unwind_sound h e, no, Bool.not_false]; rfl
    · trivial
  refine ranged_of h (fun q => ?_) (fun q => outer (has_false (.inl q)))
    fun q => outer (has_false (.inr q))
  have e : t.wrap (r.eval w) = r.eval w := wrap_eq (k := 0) q (by simp)
  simp only [SReply.Of, e, q, Bool.not_true]; rfl

/-- Are these the quotient and the remainder of `a` by `b`, rounded to zero? The remainder has the
sign of `a` and is smaller than `b` in size. -/
def divides (fs : List Fact) (a b : Term) (x : Term × Term) : Bool :=
  let less := fun (b : Term) =>
    atLeast fs (.sub (.sub b x.2) (.num 1)) && atLeast fs (.sub (.add b x.2) (.num 1))
  ((atLeast fs a && atLeast fs x.2) || (atLeast fs (.neg a) && atLeast fs (.neg x.2))) &&
    (less b || less (.neg b)) && equals fs a (.add (.mul x.1 b) x.2)

/-- Looks for quotient and remainder among the hints with every sign, and divides constants. The hints
come first: if Sierra also divides the constants, its results are variables and not these numbers. -/
def findDivision (fs : List Fact) (hints : List Division) (a b : Term) : Option (Term × Term) :=
  let known : List (Term × Term) := match constant? a, constant? b with
    | some x, some y => [(.num (x.tdiv y), .num (x.tmod y))]
    | _, _ => []
  let signs := fun (d : Division) => ([(d.quot, d.rem), (.neg d.quot, .neg d.rem),
    (.neg d.quot, d.rem), (d.quot, .neg d.rem)] : List (Term × Term))
  (hints.flatMap signs ++ known).find? (divides fs a b)

/-- `quotient` for all signs. -/
theorem signed_quotient {a b q r : Int} (e : a = q * b + r)
    (s : (0 ≤ a ∧ 0 ≤ r) ∨ (a ≤ 0 ∧ r ≤ 0))
    (m : (r < b ∧ -r < b) ∨ (r < -b ∧ -r < -b)) : a.tdiv b = q ∧ a.tmod b = r := by
  have key : ∀ {a b q r : Int}, a = q * b + r → 0 ≤ a → 0 ≤ r →
      ((r < b ∧ -r < b) ∨ (r < -b ∧ -r < -b)) → a.tdiv b = q ∧ a.tmod b = r := by
    intro a b q r e a0 r0 m
    rcases m with m | m
    · exact quotient e r0 m.1 a0
    · have := quotient (a := a) (b := -b) (q := -q) (r := r)
        (by rw [Int.neg_mul_neg]; exact e) r0 m.1 a0
      rw [Int.tdiv_neg, Int.tmod_neg] at this
      exact ⟨by omega, this.2⟩
  rcases s with ⟨a0, r0⟩ | ⟨a0, r0⟩
  · exact key e a0 r0 m
  · have := key (a := -a) (b := b) (q := -q) (r := -r) (by rw [Int.neg_mul]; omega)
      (by omega) (by omega) (by omega)
    rw [Int.neg_tdiv, Int.neg_tmod] at this
    exact ⟨by omega, by omega⟩

theorem divides_sound (h : Holds w fs) {a b : Term} {x : Term × Term}
    (ok : divides fs a b x = true) : (a.eval w).tdiv (b.eval w) = x.1.eval w ∧
      (a.eval w).tmod (b.eval w) = x.2.eval w := by
  simp only [divides, Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨⟨s, m⟩, e⟩ := ok
  refine signed_quotient (equals_sound h e) (s.imp (fun s => ?_) fun s => ?_)
    (m.imp (fun m => ?_) fun m => ?_)
  · exact ⟨atLeast_sound h s.1, atLeast_sound h s.2⟩
  all_goals first | have p := atLeast_sound h s.1 | have p := atLeast_sound h m.1
  all_goals first | have q := atLeast_sound h s.2 | have q := atLeast_sound h m.2
  all_goals simp only [Term.eval] at p q ⊢; omega

/-- The remainders that equal their dividend, because the quotient is zero. -/
def remainders (fs : List Fact) (hints : List Division) : List (Nat × Term) :=
  hints.filterMap fun d => match d.rem with
    | .var i => if equals fs (.var i) d.whole then some (i, d.whole) else none
    | _ => none

/-- Replaces variables. -/
def expand (defs : List (Nat × Term)) : Term → Term
  | .var i => (defs.lookup i).getD (.var i)
  | .add a b => .add (expand defs a) (expand defs b)
  | .sub a b => .sub (expand defs a) (expand defs b)
  | .mul a b => .mul (expand defs a) (expand defs b)
  | .neg a => .neg (expand defs a)
  | t => t

theorem expand_eval {defs : List (Nat × Term)}
    (h : ∀ x ∈ defs, w x.1 = x.2.eval w) : ∀ t : Term, (expand defs t).eval w = t.eval w
  | .var i => by
    simp only [expand]
    cases e : defs.lookup i with
    | none => rfl
    | some x =>
      obtain ⟨a, b, rfl, _⟩ := List.lookup_eq_some_iff.mp e
      exact (h (i, x) (by simp)).symm
  | .add a b | .sub a b | .mul a b => by
    simp only [expand, Term.eval, expand_eval h a, expand_eval h b]
  | .neg a => by simp only [expand, Term.eval, expand_eval h a]
  | .num _ | .natCast _ | .intCast _ | .pow _ _ => rfl

theorem remainders_sound (h : Holds w fs) (hints : List Division) :
    ∀ x ∈ remainders fs hints, w x.1 = x.2.eval w := by
  intro x m
  obtain ⟨d, _, e⟩ := List.mem_filterMap.mp m
  split at e
  · split at e
    · next ok => cases e; exact equals_sound h ok
    · cases e
  · cases e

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

/-- Division by a divisor that is not zero. Only the least signed integer by `-1` leaves the type.
-/
def dividedReply (fs : List Fact) (hints : List Division) (t : IntTy) (a b : Term)
    (out : Term → Term → SV) : SReply :=
  match findDivision fs hints a b with
  | some x =>
    let no := .panic [message "attempt to divide with overflow"]
    ranged fs t x.1 (.value (out x.1 x.2)) no no
  | none => .refuse "no quotient is known"

theorem dividedReply_of (h : Holds w fs) {hints : List Division} {t : IntTy} {a b : Term}
    {out : Term → Term → SV} {x : Int → Int → Val}
    (same : ∀ q r, (out q r).den w = x (q.eval w) (r.eval w)) :
    (dividedReply fs hints t a b out).Of w (divided t (a.eval w) (b.eval w) x) := by
  unfold dividedReply; split
  · next d e =>
    obtain ⟨q, r⟩ := divides_sound h (List.find?_some e)
    simp only [divided, q, r]
    refine ranged_of h (fun i => ?_) (fun i => ?_) fun i => ?_
    · simp only [SReply.Of, i, ite_true, same]
    · simp only [SReply.Of, has_false (.inl i), Bool.false_eq_true, ite_false, message_eval]
    · simp only [SReply.Of, has_false (.inr i), Bool.false_eq_true, ite_false, message_eval]
  · trivial

/-! ## Division in the field -/

/-- Terms that may be the quotient in the field: those that Sierra computed, and the one of two
constants. Untrusted. -/
def quotients (hints : List Division) (a b : Term) : List Term :=
  let known := match constant? a, constant? b with
    | some x, some y => (Felt.div? (Felt.ofInt x) (Felt.ofInt y)).toList.map fun q => .num (q.val : Nat)
    | _, _ => []
  hints.map (·.quot) ++ known

/-- `felt252_div`. The divisor is not zero, so an accepted quotient is the only one. -/
def quotientReply (fs : List Fact) (hints : List Division) (a b : Term) : SReply :=
  if apart fs b then
    match (quotients hints a b).find? fun q => sameResidue fs (.sub (.mul q b) a) with
    | some q => .value (.felt q)
    | none => .refuse "no quotient is known"
  else .refuse "a divisor that may be zero"

theorem quotientReply_of (h : Holds w fs) (hints : List Division) (a b : Term) :
    (quotientReply fs hints a b).Of w
      (Cairo.quotient (Felt.ofInt (a.eval w)) (Felt.ofInt (b.eval w))) := by
  unfold quotientReply Cairo.quotient; split
  · next no =>
    split
    · next q e =>
      have found := List.find?_some e
      have e := sameResidue_sound h found
      simp only [Term.eval] at e
      have e := ofInt_eq_iff.mpr e
      rw [ofInt_mul] at e
      rw [(Refine.CairoPrime.div_iff (apart_sound h no)).mp e]
      rfl
    · trivial
  · trivial

/-! ## Felts that hold an integer -/

/-- Integers that can have the residue of `x`: itself, one prime away, and those that a fact of the
path names. Untrusted. -/
def representatives (fs : List Fact) (x : Term) : List Term :=
  [x, .add x primeTerm, .sub x primeTerm] ++ fs.filterMap fun
    | .same (.sub _ c) => some c
    | _ => none

/-- `c` is the integer from `lo` on, below one turn of the prime, that has the residue of `x`. -/
def stands (fs : List Fact) (lo : Int) (x c : Term) : Bool :=
  sameResidue fs (.sub x c) && atLeast fs (.sub c (.num lo)) &&
    atLeast fs (.sub (.num (lo + PRIME - 1)) c)

theorem stands_sound (h : Holds w fs) {lo : Int} {x c : Term} (ok : stands fs lo x c = true) :
    Felt.ofInt (x.eval w) = Felt.ofInt (c.eval w) ∧ lo ≤ c.eval w ∧ c.eval w < lo + PRIME := by
  simp only [stands, Bool.and_eq_true] at ok
  have a := sameResidue_sound h ok.1.1
  have b := atLeast_sound h ok.1.2
  have d := atLeast_sound h ok.2
  simp only [Term.eval] at a b d
  exact ⟨ofInt_eq_iff.mpr a, by omega, by omega⟩

/-- **The conversion from a felt reads that integer.** -/
theorem ofFelt_stands {t : IntTy} {c : Int} (lo : t.lo ≤ c) (hi : c < t.lo + PRIME) :
    t.ofFelt (Felt.ofInt c) = if t.has c then some c else none := by
  have size := IntTy.size t
  have small : ((2 ^ t.width.bits : Nat) : Int) < PRIME := by
    rw [PRIME_eq]; obtain ⟨s, w⟩ := t; cases s <;> cases w <;> decide
  have l0 := t.lo_le_zero
  have h0 := t.zero_le_hi
  unfold IntTy.ofFelt
  by_cases p : 0 ≤ c
  · have v : ((Felt.ofInt c).val : Int) = c := by
      rw [val_int, Int.emod_eq_of_lt p (by omega)]
    rw [v]
    cases e : t.has c with
    | true => rfl
    | false => rw [has_false (t := t) (z := c - PRIME) (.inl (by omega))]; rfl
  · have v : ((Felt.ofInt c).val : Int) = c + PRIME := by
      rw [val_int, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [v, has_false (t := t) (z := c + PRIME) (.inr (by omega)), Int.add_sub_cancel]
    rfl

/-- `try_into` from `felt252`. -/
def ofFeltReply (fs : List Fact) (t : IntTy) (x : Term) : SReply :=
  match (representatives fs x).find? (stands fs t.lo x) with
  | some c => ranged fs t c (.value (.enm 0 (.int t c))) (.value (.enm 1 .unit))
      (.value (.enm 1 .unit))
  | none => .refuse "a felt without a range"

theorem ofFeltReply_of (h : Holds w fs) (t : IntTy) (x : Term) : (ofFeltReply fs t x).Of w
    (.value (Val.option ((t.ofFelt (Felt.ofInt (x.eval w))).map (.int t)))) := by
  unfold ofFeltReply; split
  · next c e =>
    obtain ⟨same, lo, hi⟩ := stands_sound h (List.find?_some e)
    rw [same, ofFelt_stands lo hi]
    refine ranged_of h (fun q => ?_) (fun q => ?_) fun q => ?_
    · simp only [SReply.Of, q, ite_true, SV.den, Option.map_some]
    · simp only [SReply.Of, has_false (.inl q), Bool.false_eq_true, ite_false]; rfl
    · simp only [SReply.Of, has_false (.inr q), Bool.false_eq_true, ite_false]; rfl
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
  | .neg t, [.int _ a] =>
      let no := .panic [message (t.name ++ "_neg Underflow")]
      ranged fs t (.neg a) (.value (.int t (.neg a))) no no
  | .overflowing o t, [.int _ a, .int _ b] =>
      overflowingReply fs hints t (arTerm o a b)
  | .wrapping o t, [.int _ a, .int _ b] => wrappedReply fs hints t (arTerm o a b)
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
  | .feltDiv, [.felt a, .felt b] => quotientReply fs hints a b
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
  | .ofFelt t, [.felt x] => ofFeltReply fs t x
  | .toNonZero _, [v] => match zeroTest fs v with
      | some t => t.pick (.value .none_) (.value (.some_ v))
      | none => .refuse "this test for zero"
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
  case h_5 t _ a =>
    refine ranged_of h (fun q => ?_) (fun q => ?_) fun q => ?_ <;> simp only [Term.eval] at q
    · simp only [SReply.Of, checked, q, ite_true, den, Term.eval]
    · simp only [SReply.Of, checked, has_false (.inl q), message_eval]; rfl
    · simp only [SReply.Of, checked, has_false (.inr q), message_eval]; rfl
  case h_6 o t _ a _ b =>
    have := overflowingReply_of h (hints := hints) (t := t) (r := arTerm o a b)
    rwa [arTerm_eval] at this
  case h_7 o t _ a _ b =>
    have := wrappedReply_of h (hints := hints) (t := t) (r := arTerm o a b)
    rwa [arTerm_eval] at this
  case h_8 => split <;> simp only [SReply.Of, den, Term.eval, *]
  case h_9 | h_10 | h_11 | h_12 =>
    refine Test.pick_of (sign_sound h _) (fun e => ?_) fun e => ?_ <;>
      simp only [Term.eval] at e <;>
      simp only [SReply.Of, bool_den, Cmp.eval, Reply.value.injEq] <;>
      congr 1 <;> first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  case h_13 => simp only [SReply.Of, den, arTerm_felt]
  case h_14 a b => exact quotientReply_of h hints a b
  case h_15 => simp only [SReply.Of, den, Term.eval, ofInt_sub]; rfl
  case h_16 a b =>
    split
    · next e =>
      refine Test.pick_of (equalValues_sound h e) (fun e => ?_) fun e => ?_ <;>
        simp only [SReply.Of, bool_den, e, decide_true, decide_false]
    · trivial
  case h_20 =>
    refine ranged_of h (fun q => ?_) (fun q => ?_) fun q => ?_
    · simp only [SReply.Of, q, ite_true, den]
    · simp only [SReply.Of, has_false (.inl q), Bool.false_eq_true, ite_false]; rfl
    · simp only [SReply.Of, has_false (.inr q), Bool.false_eq_true, ite_false]; rfl
  case h_22 k _ => simp only [SReply.Of, den, Term.eval]; split <;> rfl
  case h_23 t x => exact ofFeltReply_of h t x
  case h_24 =>
    split
    · next e =>
      refine Test.pick_of (zeroTest_sound h e) (fun e => ?_) fun e => ?_ <;>
        simp only [SReply.Of, e] <;> rfl
    · trivial
  case h_30 => split <;> rfl
  case h_32 =>
    split
    · next e => simp only [SV.dens_get e]; rfl
    · trivial
  case h_35 => simp only [SReply.Of, den, dens_eq, List.map_append, List.map_cons, List.map_nil]
  case h_36 =>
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

private def i8 : IntTy := ⟨true, .w8⟩
private def byte : List Fact :=
  [.nonneg (.add x (.num 128)), .nonneg (.sub (.num (-1)) x), .nonneg y,
    .nonneg (.sub (.num 1) y), .nonneg (.sub (.neg x) (.add (.mul (.var 2) (.num 2)) y)),
    .nonneg (.sub (.add (.mul (.var 2) (.num 2)) y) (.neg x))]

/-- Division rounds to zero: Sierra divides `-x` by 2, and the quotient of `x` is the negative one.
The rounded-down quotient of a constant is refused. Negation of the least value is open. -/
example : (SV.apply byte [⟨.num 2, .var 2, y, .neg x⟩] (.div i8)
      [.int i8 x, .int i8 (.num 2)] matches .value (.int _ (.neg (.var 2)))) = true ∧
    divides [] (.num (-7)) (.num 2) (.num (-3), .num (-1)) = true ∧
    divides [] (.num (-7)) (.num 2) (.num (-4), .num 1) = false ∧
    (SV.apply [] [] (.div i8) [.int i8 (.num (-128)), .int i8 (.num (-1))] matches
      .panic _) = true ∧
    (SV.apply byte [] (.neg i8) [.int i8 x] matches .ask _) = true := by decide +kernel

/-- `9 / 4` is the variable that Sierra computed if it divides too, and the number 2 if it does not. -/
example : (findDivision [.nonneg y, .nonneg (.sub (.num 3) y),
        .nonneg (.sub (.num 9) (.add (.mul (.var 2) (.num 4)) y)),
        .nonneg (.sub (.add (.mul (.var 2) (.num 4)) y) (.num 9))] [⟨.num 4, .var 2, y, .num 9⟩]
      (.num 9) (.num 4) matches some (.var 2, _)) = true ∧
    (findDivision [] [] (.num 9) (.num 4) matches some (.num 2, .num 1)) = true := by decide +kernel

/-- A felt gives an integer only with a fact that names it. A fact about another range is refused.
-/
example : (SV.apply [.same (.sub x y), .nonneg y, .nonneg (.sub (.num 255) y)] [] (.ofFelt u32)
      [.felt x] matches .value (.enm 0 (.int _ (.var 1)))) = true ∧
    (SV.apply [.same (.sub x y), .nonneg y] [] (.ofFelt u32) [.felt x] matches .refuse _) = true ∧
    (SV.apply [.same (.sub x y), .nonneg y, .nonneg (.sub (.num 255) y)] [] (.ofFelt i8)
      [.felt x] matches .ask _) = true := by decide +kernel

/-- A quotient without a hint is refused, and so is an operand of the wrong type. -/
example : (SV.apply word [] (.div u32) [.int u32 x, .int u32 (.num 7)] matches .refuse _) = true ∧
    (SV.apply word [] (.ar .add u32) [.int u32 x, .felt y] matches .refuse _) = true := by
  decide +kernel

end HairyCairoSpec.SourceSierra
