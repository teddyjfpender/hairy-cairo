import HairyCairoSpec.SourceSierra.Reply

/-!
# Wide numbers on symbolic values

A `u256` has two limbs and a `u512` has four. The specification computes with the whole number and splits
the result. Sierra computes limb by limb, with products, carries and divisions. `split` looks for the limbs
of a term: it moves multiples of `2 ^ 128` up, replaces a product by the two limbs that Sierra computed for
it, and carries. The search is untrusted. `split_sound` holds because the limbs of a number are unique: they
only need to be in range and to stand for the number, up to a multiple of the size.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Cairo

variable {w : World} {fs : List Fact}

/-! ## Limbs -/

/-- `2 ^ 128`. -/
abbrev turnTerm : Term := .num limbSize

/-- The number that symbolic limbs stand for. -/
def wholeTerm : List SV → Term
  | .int _ x :: vs => .add x (.mul turnTerm (wholeTerm vs))
  | _ => .num 0

theorem wholeTerm_eval : ∀ vs : List SV, (wholeTerm vs).eval w = whole (SV.dens w vs)
  | [] => rfl
  | .int _ x :: vs => by simp only [wholeTerm, Term.eval, SV.dens, SV.den, whole, wholeTerm_eval vs]
  | .felt _ :: _ | .tup _ :: _ | .enm .. :: _ | .arr _ :: _ => rfl

namespace Search

/-- `a + k * b`. -/
def Row.plus (a : Row) (k : Int) (b : Row) : Row :=
  let kept := a.coeffs.filterMap fun (m, c) =>
    let d := c + k * b.at m
    if d = 0 then none else some (m, d)
  let more := b.coeffs.filterMap fun (m, c) =>
    if k * c = 0 ∨ a.coeffs.any (·.1 == m) then none else some (m, k * c)
  ⟨kept ++ more, a.const + k * b.const⟩

/-- Every coefficient through a function. -/
def Row.map (f : Int → Int) (a : Row) : Row :=
  ⟨(a.coeffs.map fun (m, c) => (m, f c)).filter (·.2 ≠ 0), f a.const⟩

/-- The row as a term. -/
def Row.term (a : Row) : Term :=
  a.coeffs.foldr (fun (m, c) t => .add (.mul (.num c) (ofMon m)) t) (.num a.const)

/-- How often a row contains another one. -/
def Row.contains (a b : Row) : Int :=
  match b.coeffs with
  | [] => 0
  | (m, c) :: _ =>
    let f := (a.at m).tdiv c
    if b.coeffs.all fun (m, c) => a.at m = f * c then f else 0

/-- A split of a term. -/
structure Cut where
  /-- The limbs. -/
  parts : List Term
  /-- What is left above them, as a multiple of `2 ^ 128` for each limb. -/
  top : Term
  /-- The divisions by `2 ^ 128` that it used, each with its factor. -/
  used : List (Int × Division) := []

/-- One limb: the lower part, the part that goes up, and the divisions that were used. -/
def limb (turns : List (Division × Row × Row × Row)) (r : Row) :
    Row × Row × List (Int × Division) :=
  turns.foldl (init := (r.map (·.tmod limbSize), r.map (·.tdiv limbSize), []))
    fun (low, up, used) (d, whole, quot, rem) =>
      let f := low.contains whole
      if f = 0 then (low, up, used)
      else ((low.plus (-f) whole).plus f rem, up.plus f quot, (f, d) :: used)

/-- The carry `k` for which `low - 2 ^ 128 * k` is a limb, or a fact to decide first. The search starts at
`k` and goes one step at a time. -/
def carry (fs : List Fact) (low : Row) : Nat → Int → Except (Option Fact) Int
  | 0, _ => .error none
  | n + 1, k => match sign fs (low.plus (-k * limbSize) ⟨[], 1⟩).term with
    | .ask f => .error (some f)
    | .no => carry fs low n (k - 1)
    | .yes => match sign fs ((low.map (- ·)).plus ((k + 1) * limbSize - 1) ⟨[], 1⟩).term with
      | .ask f => .error (some f)
      | .no => carry fs low n (k + 1)
      | .yes => .ok k

/-- Splits a row into `n` limbs. Without a carry that the facts decide, it gives a fact to decide. -/
def carve (fs : List Fact) (turns : List (Division × Row × Row × Row)) :
    Nat → Int → Row → Except (Option Fact) Cut
  | 0, _, r => .ok ⟨[], r.term, []⟩
  | n + 1, scale, r =>
    let (low, up, used) := limb turns r
    match carry fs low 8 0 with
    | .ok k => match carve fs turns n (scale * limbSize) (up.plus k ⟨[], 1⟩) with
      | .ok c => .ok { c with
          parts := (low.plus (-k * limbSize) ⟨[], 1⟩).term :: c.parts
          used := used.map (fun x => (x.1 * scale, x.2)) ++ c.used }
      | .error f => .error f
    | .error f => .error f

/-- The certificate for `0 ≤ sum of (whole - quot * by_ - rem)` with these factors: the bounds that came
with each division. -/
def turnCert (fs : List Fact) (used : List (Int × Division)) : Cert :=
  { prods := used.filterMap fun (k, d) =>
      let back : Term := .add (.mul d.quot d.by_) d.rem
      let gap : Term := if 0 < k then .sub d.whole back else .sub back d.whole
      let goal := gap.toPoly
      (fs.findIdx? fun | .nonneg t => t.toPoly == goal | _ => false).map fun i => (k.natAbs, [i]) }

end Search

/-- Two terms are shown to be the same integer, first with these certificates. -/
def settled (fs : List Fact) (c d : Cert) (a b : Term) : Bool :=
  (proves fs (.sub a b) c && proves fs (.sub b a) d) || equals fs a b

theorem settled_sound (h : Holds w fs) {c d : Cert} {a b : Term} (ok : settled fs c d a b = true) :
    a.eval w = b.eval w := by
  simp only [settled, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with ⟨x, y⟩ | e
  · have x := proves_sound h x
    have y := proves_sound h y
    simp only [Term.eval] at x y; omega
  · exact equals_sound h e

/-- Limbs as symbolic values. -/
def parts (ts : List Term) : List SV := ts.map (.int u128)

/-! ### One form for products

If a quotient is zero, the remainder is the dividend. Sierra can know this earlier or later than the source, and
then one side has a variable where the other one has a product or nothing. `resolved` writes both in one form. -/

/-- The quotients that are zero, and the remainders that equal their dividend for this reason. The first test
only saves time. -/
def flat (fs : List Fact) (hints : List Division) : List (Nat × Term) :=
  hints.flatMap fun d =>
    if (Search.bound fs (.neg d.quot) (deep := false)).isSome && equals fs d.quot (.num 0) then
      (match d.rem with
        | .var i => if equals fs (.var i) d.whole then [(i, d.whole)] else []
        | _ => []) ++
      (match d.quot with | .var i => [(i, .num 0)] | _ => [])
    else []

theorem flat_sound (h : Holds w fs) (hints : List Division) :
    ∀ x ∈ flat fs hints, w x.1 = x.2.eval w := by
  intro x m
  obtain ⟨d, _, m⟩ := List.mem_flatMap.mp m
  split at m
  case isFalse => cases m
  next zero =>
  rcases List.mem_append.mp m with m | m <;> split at m
  · split at m
    · next ok => cases List.mem_singleton.mp m; exact equals_sound h ok
    · cases m
  · cases m
  · next e =>
    cases List.mem_singleton.mp m
    have := equals_sound h ((Bool.and_eq_true _ _).mp zero).2
    rwa [e] at this
  · cases m

/-- These equations, each one without the variables of the older ones. -/
def resolved (fs : List Fact) (hints : List Division) : List (Nat × Term) :=
  (flat fs hints).foldr (fun x known => (x.1, expand known x.2) :: known) []

theorem resolved_sound (h : Holds w fs) (hints : List Division) :
    ∀ x ∈ resolved fs hints, w x.1 = x.2.eval w := by
  have key : ∀ xs : List (Nat × Term), (∀ x ∈ xs, w x.1 = x.2.eval w) →
      ∀ x ∈ xs.foldr (fun x known => (x.1, expand known x.2) :: known) [], w x.1 = x.2.eval w := by
    intro xs
    induction xs with
    | nil => intro _ x m; cases m
    | cons y ys ih =>
      intro ok x m
      have rest := ih fun x m => ok x (List.mem_cons_of_mem _ m)
      rcases List.mem_cons.mp m with rfl | m
      · rw [expand_eval rest]; exact ok y List.mem_cons_self
      · exact rest x m
  exact key _ (flat_sound h hints)

/-- The fact about a term that is written in another way. -/
def Fact.map (f : Term → Term) : Fact → Fact
  | .nonneg t => .nonneg (f t)
  | .same t => .same (f t)
  | .differ t => .differ (f t)

/-- The division with all its terms written in another way. -/
def Division.map (f : Term → Term) (d : Division) : Division := ⟨f d.by_, f d.quot, f d.rem, f d.whole⟩

/-- The facts in the form of these equations. -/
def written (known : List (Nat × Term)) (fs : List Fact) : List Fact :=
  if known.isEmpty then fs else fs.map (Fact.map (expand known))

theorem written_sound {known : List (Nat × Term)} (eqs : ∀ x ∈ known, w x.1 = x.2.eval w)
    (h : Holds w fs) : Holds w (written known fs) := by
  unfold written; split
  · exact h
  · intro x m
    obtain ⟨y, given, rfl⟩ := List.mem_map.mp m
    have := h y given
    cases y <;> simpa only [Fact.map, Fact.holds, expand_eval eqs] using this

/-- The limbs of `r`, and a term for what is above them. `none` as the error means that no limbs were
found. The products are compared in the form of `known`, and the limbs keep the variables of Sierra. -/
def splitIn (known : List (Nat × Term)) (fs : List Fact) (hints : List Division) (n : Nat) (r : Term) :
    Except (Option Fact) (List Term × Term) :=
  let form := expand known
  let turns := hints.reverse.filterMap fun d =>
    if d.by_.toPoly == turnTerm.toPoly then
      some (d.map form, Search.row (form d.whole).toPoly, Search.row (form d.quot).toPoly,
        Search.row d.rem.toPoly)
    else none
  let facts := written known fs
  match Search.carve fs turns n 1 (Search.row (form r).toPoly) with
  | .error f => .error f
  | .ok c =>
    let back : Term := .add (wholeTerm (parts c.parts)) (.mul (.num (limbSize ^ n)) c.top)
    if SV.hasAll fs (.replicate n (.int u128)) (parts c.parts) &&
        settled facts (Search.turnCert facts c.used)
          (Search.turnCert facts (c.used.map fun x => (-x.1, x.2))) (form r) (form back) then
      .ok (c.parts, c.top)
    else .error none

private theorem splitIn_sound (h : Holds w fs) {known : List (Nat × Term)}
    (eqs : ∀ x ∈ known, w x.1 = x.2.eval w) {hints : List Division} {n : Nat} {r : Term}
    {c : List Term × Term} (ok : splitIn known fs hints n r = .ok c) :
    limbs n (r.eval w) = SV.dens w (parts c.1) ∧ 0 ≤ whole (SV.dens w (parts c.1)) ∧
      whole (SV.dens w (parts c.1)) < limbSize ^ n ∧
      r.eval w = whole (SV.dens w (parts c.1)) + limbSize ^ n * c.2.eval w := by
  have same := expand_eval eqs
  unfold splitIn at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  case isFalse => cases ok
  next q =>
  cases ok
  simp only [Bool.and_eq_true] at q
  have typed := SV.hasAll_sound h q.1
  have e := settled_sound (written_sound eqs h) q.2
  simp only [same, Term.eval, wholeTerm_eval] at e
  obtain ⟨a, b, u⟩ := whole_typed typed
  exact ⟨by rw [e, limbs_shift, u], a, b, e⟩

/-- `splitIn` as the terms are, and if that finds nothing, in one form. -/
def split (fs : List Fact) (hints : List Division) (n : Nat) (r : Term) :
    Except (Option Fact) (List Term × Term) :=
  match splitIn [] fs hints n r with
  | .ok c => .ok c
  | .error f => match resolved fs hints with
    | [] => .error f
    | known => splitIn known fs hints n r

/-- **The limbs are those of the number**, and the rest is above them. -/
theorem split_sound (h : Holds w fs) {hints : List Division} {n : Nat} {r : Term}
    {c : List Term × Term} (ok : split fs hints n r = .ok c) :
    limbs n (r.eval w) = SV.dens w (parts c.1) ∧ 0 ≤ whole (SV.dens w (parts c.1)) ∧
      whole (SV.dens w (parts c.1)) < limbSize ^ n ∧
      r.eval w = whole (SV.dens w (parts c.1)) + limbSize ^ n * c.2.eval w := by
  unfold split at ok
  split at ok
  · next e => cases ok; exact splitIn_sound h (fun _ m => (List.not_mem_nil m).elim) e
  · split at ok
    · cases ok
    · exact splitIn_sound h (resolved_sound h hints) ok

/-- An operation whose result is split. -/
def cut (fs : List Fact) (hints : List Division) (n : Nat) (r : Term)
    (use : SV → Term → SReply) : SReply :=
  match split fs hints n r with
  | .ok c => use (.tup (parts c.1)) c.2
  | .error (some f) => .ask f
  | .error none => .refuse "a result without known limbs"

theorem cut_of (h : Holds w fs) {hints : List Division} {n : Nat} {r : Term}
    {use : SV → Term → SReply} {x : Reply}
    (of : ∀ (v : SV) (top : Term) (z : Int), v.den w = .wide n (r.eval w) → 0 ≤ z → z < limbSize ^ n →
      r.eval w = z + limbSize ^ n * top.eval w → (use v top).Of w x) :
    (cut fs hints n r use).Of w x := by
  unfold cut; split
  · next c e =>
    obtain ⟨same, a, b, e⟩ := split_sound h e
    exact of _ _ _ (by rw [SV.den, ← same]) a b e
  · trivial
  · trivial

/-! ## The rows -/

/-- The value alone. -/
def limbReply (fs : List Fact) (hints : List Division) (n : Nat) (r : Term) : SReply :=
  cut fs hints n r fun v _ => .value v

theorem limbReply_of (h : Holds w fs) {hints : List Division} {n : Nat} {r : Term} :
    (limbReply fs hints n r).Of w (.value (.wide n (r.eval w))) :=
  cut_of h fun v _ _ e _ _ _ => by simp only [SReply.Of, e]

/-- Is the number in range? It is if nothing is left above its limbs. -/
theorem top_zero {n : Nat} {r z t : Int} (a : 0 ≤ z) (b : z < limbSize ^ n)
    (e : r = z + limbSize ^ n * t) : t = 0 ↔ 0 ≤ r ∧ r < limbSize ^ n := by
  have pos : (0 : Int) < limbSize ^ n := Int.pow_pos (by decide)
  generalize limbSize ^ n = m at *
  constructor
  · rintro rfl; omega
  · rintro ⟨x, y⟩
    subst e
    rcases Int.lt_trichotomy t 0 with q | q | q
    · have := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (Int.le_of_lt pos); omega
    · exact q
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (Int.le_of_lt pos); omega

/-- The term whose sign decides an order test. -/
def cmpTerm : Cmp → Term → Term → Term
  | .lt, a, b => .sub (.sub b a) (.num 1)
  | .le, a, b => .sub b a
  | .gt, a, b => .sub (.sub a b) (.num 1)
  | .ge, a, b => .sub a b

theorem cmpTerm_eval (c : Cmp) (a b : Term) :
    c.eval (a.eval w) (b.eval w) = decide (0 ≤ (cmpTerm c a b).eval w) := by
  cases c <;> simp only [Cmp.eval, cmpTerm, Term.eval] <;> congr 1 <;>
    exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- An order test. -/
def cmpReply (fs : List Fact) (c : Cmp) (a b : Term) : SReply :=
  (sign fs (cmpTerm c a b)).pick (.value (.bool true)) (.value (.bool false))

theorem cmpReply_of (h : Holds w fs) (c : Cmp) (a b : Term) :
    (cmpReply fs c a b).Of w (.value (.bool (c.eval (a.eval w) (b.eval w)))) := by
  rw [cmpTerm_eval]
  refine Test.pick_of (sign_sound h _) (fun e => ?_) fun e => ?_ <;>
    simp only [SReply.Of, e, decide_true, decide_false] <;> rfl

/-- `findDivision` with the equations written in. It takes the divisions by the same number, up to its sign,
or the others. -/
def findIn (fs : List Fact) (hints : List Division) (a b : Term) (known : List (Nat × Term))
    (alike : Bool) : Option (Term × Term) :=
  let form := expand known
  let same := fun d : Division => Term.same d.by_ (form b) || Term.same d.by_ (.neg (form b))
  findDivision (written known fs) ((hints.map (Division.map form)).filter (same · == alike)) (form a) (form b)

theorem findIn_sound (h : Holds w fs) {hints : List Division} {a b : Term} {known : List (Nat × Term)}
    (eqs : ∀ x ∈ known, w x.1 = x.2.eval w) {alike : Bool} {x : Term × Term}
    (e : findIn fs hints a b known alike = some x) :
    (a.eval w).tdiv (b.eval w) = x.1.eval w ∧ (a.eval w).tmod (b.eval w) = x.2.eval w := by
  have := divides_sound (written_sound eqs h) (List.find?_some e)
  rwa [expand_eval eqs, expand_eval eqs] at this

/-- The quotient and the remainder of a source division: from a division by the same number, as the terms are
and then in one form, and only then from the others. The order saves time. -/
def findQuotient (fs : List Fact) (hints : List Division) (a b : Term) : Option (Term × Term) :=
  match findIn fs hints a b [] true with
  | some x => some x
  | none =>
    let known := resolved fs hints
    match findIn fs hints a b known true with
    | some x => some x
    | none => match findIn fs hints a b [] false with
      | some x => some x
      | none => findIn fs hints a b known false

theorem findQuotient_sound (h : Holds w fs) {hints : List Division} {a b : Term} {x : Term × Term}
    (e : findQuotient fs hints a b = some x) :
    (a.eval w).tdiv (b.eval w) = x.1.eval w ∧ (a.eval w).tmod (b.eval w) = x.2.eval w := by
  have none_ : ∀ x ∈ ([] : List (Nat × Term)), w x.1 = x.2.eval w := nofun
  have eqs := resolved_sound h hints
  unfold findQuotient at e
  split at e
  · next q => cases e; exact findIn_sound h none_ q
  · dsimp only at e
    split at e
    · next q => cases e; exact findIn_sound h eqs q
    · split at e
      · next q => cases e; exact findIn_sound h none_ q
      · exact findIn_sound h eqs e

/-- A division, with the limbs of quotient and remainder. -/
def splitDivision (fs : List Fact) (hints : List Division) (n : Nat) (a b : Term)
    (use : SV → SV → SReply) : SReply :=
  match findQuotient fs hints a b with
  | some x => cut fs hints n x.1 fun q _ => cut fs hints 2 x.2 fun r _ => use q r
  | none => .refuse "no quotient is known"

theorem splitDivision_of (h : Holds w fs) {hints : List Division} {n : Nat} {a b : Term}
    {use : SV → SV → SReply} {x : Reply}
    (of : ∀ q r : SV, q.den w = .wide n ((a.eval w).tdiv (b.eval w)) →
      r.den w = .wide 2 ((a.eval w).tmod (b.eval w)) → (use q r).Of w x) :
    (splitDivision fs hints n a b use).Of w x := by
  unfold splitDivision; split
  · next d e =>
    obtain ⟨eq, er⟩ := findQuotient_sound h e
    exact cut_of h fun q _ _ hq _ _ _ => cut_of h fun r _ _ hr _ _ _ =>
      of q r (by rw [hq, eq]) (by rw [hr, er])
  · trivial

/-- The square root among the numbers that Sierra computed, or the root of a constant. -/
def findRoot (fs : List Fact) (hints : List Division) (x : Term) : Option Term :=
  let known := (constant? x).toList.map fun z => (.num (root 128 z.toNat : Nat) : Term)
  (hints.map (·.quot) ++ known).find? fun r => atLeast fs r && atLeast fs (.sub x (.mul r r)) &&
    atLeast fs (.sub (.sub (.mul (.add r (.num 1)) (.add r (.num 1))) (.num 1)) x)

theorem findRoot_sound (h : Holds w fs) {hints : List Division} {x r : Term}
    (e : findRoot fs hints x = some r) {k : Nat} (small : (x.eval w).toNat < 4 ^ k) :
    ((root k (x.eval w).toNat : Nat) : Int) = r.eval w := by
  have ok := List.find?_some e
  simp only [Bool.and_eq_true] at ok
  have a := atLeast_sound h ok.1.1
  have b := atLeast_sound h ok.1.2
  have c := atLeast_sound h ok.2
  simp only [Term.eval] at b c
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le a
  rw [hm] at b c ⊢
  have x0 : 0 ≤ x.eval w := by have := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg m); omega
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le x0
  rw [hy] at b c small ⊢
  rw [Int.toNat_natCast] at small ⊢
  have lo : m * m ≤ y := by have : ((m * m : Nat) : Int) = m * m := Int.natCast_mul m m; omega
  have hi : y < (m + 1) * (m + 1) := by
    have : (((m + 1) * (m + 1) : Nat) : Int) = (m + 1) * (m + 1) := by push_cast; rfl
    omega
  rw [root_unique small lo hi]

/-! ### Inverses -/

/-- What Sierra found about the inverse of `a` modulo `n`: the inverse, or that there is none. The hints of
an inverse `r` are the product `r * a` and its division by `n`. The hints of a common divisor `g` are the
divisions of `n` and of `a` by `g`. -/
def findInverse (fs : List Fact) (hints : List Division) (a n : Term) : Option (Option Term) :=
  let known := hints.findSome? fun d =>
    if Term.same d.by_ a && atLeast fs (.sub d.quot (.num 1)) && atLeast fs (.sub (.sub n d.quot) (.num 1)) then
      (hints.find? fun e => Term.same e.by_ n && equals fs (.mul d.quot a) (.add (.mul e.quot n) (.num 1))).map
        fun _ => d.quot
    else none
  match known with
  | some r => some (some r)
  | none =>
    if equals fs n (.num 1) then some none else
    let shared := hints.any fun d => Term.same d.whole n && atLeast fs (.sub d.by_ (.num 2)) &&
      equals fs n (.mul d.by_ d.quot) &&
      hints.any fun e => Term.same e.by_ d.by_ && equals fs a (.mul e.by_ e.quot)
    if shared then some none else none

/-- The inverse as an integer. -/
def inverseInt (a n : Int) : Option Int :=
  (Refine.TypedFlow.modInverse a.toNat n.toNat).map fun (r : Nat) => (r : Int)

theorem findInverse_sound (h : Holds w fs) {hints : List Division} {a n : Term} {r : Option Term}
    (a0 : 0 ≤ a.eval w) (n0 : 0 ≤ n.eval w) (e : findInverse fs hints a n = some r) :
    inverseInt (a.eval w) (n.eval w) = r.map (Term.eval w) := by
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le a0
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le n0
  have none' : ∀ {g u v : Int}, 2 ≤ g → (m : Int) = g * u → (x : Int) = g * v →
      Refine.TypedFlow.modInverse x m = none := by
    intro g u v g2 hu hv
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ g by omega)
    exact Refine.TypedFlow.modInverse_divisor (g := k) (by omega)
      (Int.natCast_dvd_natCast.mp ⟨v, hv⟩) (Int.natCast_dvd_natCast.mp ⟨u, hu⟩)
  unfold findInverse at e
  dsimp only at e
  simp only [inverseInt, hx, hm, Int.toNat_natCast]
  split at e
  · next q found =>
    cases e
    obtain ⟨d, _, found⟩ := List.exists_of_findSome?_eq_some found
    split at found
    case isFalse => cases found
    next ok =>
    obtain ⟨k, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    have ok' := List.find?_some hit
    simp only [Bool.and_eq_true] at ok ok'
    have q0 := atLeast_sound h ok.1.2
    have q1 := atLeast_sound h ok.2
    have prod := equals_sound h ok'.2
    simp only [Term.eval, hx, hm] at q0 q1 prod
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d.quot.eval w by omega)
    rw [hy] at q0 q1 prod
    have value : y * x % m = 1 := by
      have : ((y * x % m : Nat) : Int) = 1 := by
        rw [Int.natCast_emod, Int.natCast_mul, prod, Int.add_comm, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (by decide) (by omega)
      omega
    rw [Refine.TypedFlow.modInverse_unique (by omega) value]
    simp only [Option.map_some, hy]
  · split at e
    · next one =>
      cases e
      have := equals_sound h one
      simp only [Term.eval, hm] at this
      rw [show m = 1 by omega, Refine.TypedFlow.modInverse_one]; rfl
    split at e
    case isFalse => cases e
    next ok =>
    cases e
    obtain ⟨d, _, ok⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨_, big⟩, whole⟩, ok⟩ := ok
    obtain ⟨e, _, ok⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true] at ok
    have big := atLeast_sound h big
    have whole := equals_sound h whole
    have other := equals_sound h ok.2
    have same := Term.same_sound ok.1 w
    simp only [Term.eval, hm, hx, same] at big whole other
    rw [none' (by omega) whole other]; rfl

/-! ## The table -/

/-- The low number if the limbs `high` are zero, and otherwise `None`. -/
def lowReply (fs : List Fact) : List Term → SReply → SReply
  | [], low => low
  | t :: high, low => (equal fs t (.num 0)).pick (lowReply fs high low) (.value (.enm 1 .unit))

theorem lowReply_of (h : Holds w fs) {low : SReply} {x : Reply} : ∀ {high : List Term},
    ((∀ t ∈ high, t.eval w = 0) → low.Of w x) →
    ((∃ t ∈ high, t.eval w ≠ 0) → x = .value (.option none)) → (lowReply fs high low).Of w x
  | [], yes, _ => yes nofun
  | t :: high, yes, no => by
    refine Test.pick_of (equal_sound h _ _) (fun e => ?_) fun e => ?_ <;> simp only [Term.eval] at e
    · exact lowReply_of h (fun q => yes fun s m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact e
        · exact q s m) fun ⟨s, m, q⟩ => no ⟨s, List.mem_cons_of_mem _ m, q⟩
    · exact no ⟨t, List.mem_cons_self, e⟩

/-- Is `t` zero? If the facts leave it open, they are tried again in one form. -/
def nothing (fs : List Fact) (hints : List Division) (t : Term) : Test :=
  match equal fs t (.num 0) with
  | .ask f => match resolved fs hints with
    | [] => .ask f
    | known => match equal (written known fs) (expand known t) (.num 0) with
      | .ask _ => .ask f
      | r => r
  | r => r

theorem nothing_sound (h : Holds w fs) (hints : List Division) (t : Term) :
    (nothing fs hints t).Holds (Term.eval w t = Term.eval w (.num 0)) := by
  unfold nothing; split
  · split
    · trivial
    · have eqs := resolved_sound h hints
      have := equal_sound (written_sound eqs h) (expand (resolved fs hints) t) (.num 0)
      rw [expand_eval eqs] at this
      split
      · trivial
      · exact this
  · exact equal_sound h _ _

/-- An operation on wide numbers. -/
def wideRow (fs : List Fact) (hints : List Division) : WideOp → List SV → SReply
  | .ar o, [.tup a, .tup b] => cut fs hints 2 (arTerm o (wholeTerm a) (wholeTerm b)) fun v top =>
      (nothing fs hints top).pick (.value v) (.panic [message ("u256_" ++ o.name ++ " Overflow")])
  | .overflowing o, [.tup a, .tup b] => cut fs hints 2 (arTerm o (wholeTerm a) (wholeTerm b))
      fun v top => (nothing fs hints top).pick (.value (.tup [v, .bool false]))
        (.value (.tup [v, .bool true]))
  | .wrapping o, [.tup a, .tup b] => limbReply fs hints 2 (arTerm o (wholeTerm a) (wholeTerm b))
  | .div, [.tup a, .tup b] => (equal fs (wholeTerm b) (.num 0)).pick
      (.panic [message "Division by 0"])
      (splitDivision fs hints 2 (wholeTerm a) (wholeTerm b) fun q _ => .value q)
  | .rem, [.tup a, .tup b] => (equal fs (wholeTerm b) (.num 0)).pick
      (.panic [message "Division by 0"])
      (splitDivision fs hints 2 (wholeTerm a) (wholeTerm b) fun _ r => .value r)
  | .divRem, [.tup a, .tup b] =>
      splitDivision fs hints 2 (wholeTerm a) (wholeTerm b) fun q r => .value (.tup [q, r])
  | .divRemLong, [.tup a, .tup b] =>
      splitDivision fs hints 4 (wholeTerm a) (wholeTerm b) fun q r => .value (.tup [q, r])
  | .cmp c, [.tup a, .tup b] => cmpReply fs c (wholeTerm a) (wholeTerm b)
  | .into _, [.int _ x] => limbReply fs hints 2 x
  | .tryInto t, [.tup [.int _ low, .int _ high]] => lowReply fs [high]
      (ranged fs t low (.value (.enm 0 (.int t low))) (.value (.enm 1 .unit)) (.value (.enm 1 .unit)))
  | .ofFelt, [.felt x] => match (representatives fs x).find? (stands fs 0 x) with
      | some c => limbReply fs hints 2 c
      | none => .refuse "a felt without a range"
  | .toFelt, [.tup a] => (sign fs (.sub (.num (PRIME - 1 : Int)) (wholeTerm a))).pick
      (.value (.enm 0 (.felt (wholeTerm a)))) (.value (.enm 1 .unit))
  | .mul, [.int _ a, .int _ b] => limbReply fs hints 2 (.mul a b)
  | .mulLong, [.tup a, .tup b] => limbReply fs hints 4 (.mul (wholeTerm a) (wholeTerm b))
  | .narrow, [.tup [.int _ a, .int _ b, .int _ c, .int _ d]] => lowReply fs [c, d]
      (.value (.enm 0 (.tup [.int u128 a, .int u128 b])))
  | .sqrt t, [.int _ x] => match t.rootType, findRoot fs hints x with
      | some r, some y => .value (.int r y)
      | _, _ => .refuse "no square root is known"
  | .sqrtWide, [.tup a] => match findRoot fs hints (wholeTerm a) with
      | some y => .value (.int u128 y)
      | none => .refuse "no square root is known"
  | .mulMod, [.tup a, .tup b, .tup n] => cut fs hints 4 (.mul (wholeTerm a) (wholeTerm b)) fun v _ =>
      match v with
      | .tup v => splitDivision fs hints 4 (wholeTerm v) (wholeTerm n) fun _ r => .value r
      | _ => .refuse "limbs"
  | .inverse, [.tup a, .tup n] => match findInverse fs hints (wholeTerm a) (wholeTerm n) with
      | some none => .value (.enm 1 .unit)
      | some (some r) => cut fs hints 2 r fun v _ => .value (.enm 0 v)
      | none => .refuse "no inverse is known"
  | .divMod, [.tup a, .tup b, .tup n] => match findInverse fs hints (wholeTerm b) (wholeTerm n) with
      | some none => .value (.enm 1 .unit)
      | some (some r) => cut fs hints 4 (.mul (wholeTerm a) r) fun v _ => match v with
        | .tup v => splitDivision fs hints 4 (wholeTerm v) (wholeTerm n) fun _ r =>
            .value (.enm 0 r)
        | _ => .refuse "limbs"
      | none => .refuse "no inverse is known"
  | .bit _, _ => .refuse "bitwise operations"
  | _, _ => .refuse "this operation"

/-- The limbs of a typed operand. -/
private theorem wide_typed {n : Nat} {a : List SV}
    (h : Ty.has (.tup (.replicate n (.int u128))) (.tup (SV.dens w a)) = true) :
    0 ≤ (wholeTerm a).eval w ∧ (wholeTerm a).eval w < limbSize ^ n ∧
      limbs n ((wholeTerm a).eval w) = SV.dens w a := by
  rw [wholeTerm_eval]; exact whole_typed h

private theorem one_typed {t : IntTy} {s : IntTy} {x : Term}
    (h : (Ty.int t).has (.int s (x.eval w)) = true) : s = t ∧ t.has (x.eval w) = true := by
  simp only [Ty.has, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.symm, h.2⟩

private theorem hi_small (t : IntTy) : t.hi < limbSize := by
  obtain ⟨s, v⟩ := t; cases s <;> cases v <;> decide

/-- The product of two numbers modulo a third, from its limbs. -/
private theorem mulMod_of (h : Holds w fs) {hints : List Division} {r n : Term}
    {use : SV → SReply} {x : Reply} (r0 : 0 ≤ r.eval w) (small : r.eval w < limbSize ^ 4)
    (of : ∀ v : SV, v.den w = .wide 2 ((r.eval w).tmod (n.eval w)) → (use v).Of w x) :
    (cut fs hints 4 r fun v _ => match v with
      | .tup v => splitDivision fs hints 4 (wholeTerm v) n fun _ r => use r
      | _ => .refuse "limbs").Of w x := by
  refine cut_of h fun v _ _ e _ _ _ => ?_
  split
  · next v =>
    have same : (wholeTerm v).eval w = r.eval w := by
      simp only [SV.den, Val.tup.injEq] at e
      rw [wholeTerm_eval, e, whole_limbs r0 small]
    exact splitDivision_of h fun _ s _ hs => of s (by rw [hs, same])
  · trivial

private theorem product_small {a b : Int} (_ : 0 ≤ a) (a1 : a < limbSize ^ 2) (b0 : 0 ≤ b)
    (b1 : b < limbSize ^ 2) : a * b < limbSize ^ 4 := by
  have x := Int.mul_le_mul (show a ≤ limbSize ^ 2 - 1 by omega) (show b ≤ limbSize ^ 2 - 1 by omega) b0
    (show (0 : Int) ≤ limbSize ^ 2 - 1 by decide)
  exact Int.lt_of_le_of_lt x (by decide)

private theorem inverse_small {a n r : Int} (small : n < limbSize ^ 2)
    (e : inverseInt a n = some r) : 0 ≤ r ∧ r < limbSize ^ 2 := by
  obtain ⟨m, found, rfl⟩ := Option.map_eq_some_iff.mp e
  have := (Refine.TypedFlow.modInverse_some found).2.1
  omega

/-- **The rows agree with the specification** on operands of the signature. -/
theorem wideRow_of (h : Holds w fs) (hints : List Division) (o : WideOp) (vs : List SV)
    {ts : List Ty} {out : Ty} (s : o.sig = some (ts, out)) (typed : Ty.hasAll ts (SV.dens w vs) = true) :
    (wideRow fs hints o vs).Of w (o.row (SV.dens w vs)) := by
  unfold wideRow
  split <;> (try simp only [SV.dens, SV.den]) <;> unfold WideOp.row <;> (try dsimp only) <;>
    simp only [WideOp.sig, Option.some.injEq, Prod.mk.injEq, Option.ite_none_left_eq_some,
      Option.map_eq_some_iff] at s
  case h_1 o a b =>
    refine cut_of h fun v top z e z0 z1 eq => ?_
    rw [arTerm_eval, wholeTerm_eval, wholeTerm_eval] at e eq
    refine Test.pick_of (nothing_sound h hints _) (fun q => ?_) fun q => ?_ <;>
      simp only [Term.eval, top_zero z0 z1 eq] at q
    · simp only [SReply.Of, q, and_self, ite_true, e]
    · simp only [SReply.Of, q, ite_false, message_eval]
  case h_2 o a b =>
    refine cut_of h fun v top z e z0 z1 eq => ?_
    rw [arTerm_eval, wholeTerm_eval, wholeTerm_eval] at e eq
    refine Test.pick_of (nothing_sound h hints _) (fun q => ?_) fun q => ?_ <;>
      simp only [Term.eval, top_zero z0 z1 eq] at q <;>
      simp only [SReply.Of, q, and_self, decide_true, decide_false, SV.den, SV.dens, e] <;> rfl
  case h_3 o a b =>
    have := limbReply_of (n := 2) h (hints := hints) (r := arTerm o (wholeTerm a) (wholeTerm b))
    rwa [arTerm_eval, wholeTerm_eval, wholeTerm_eval] at this
  case h_4 a b | h_5 a b =>
    refine Test.pick_of (equal_sound h _ _) (fun q => ?_) fun q => ?_ <;>
      simp only [Term.eval, wholeTerm_eval] at q
    · simp only [SReply.Of, q, ite_true, message_eval]
    · simp only [q, ite_false]
      refine splitDivision_of h fun x y hx hy => ?_
      simp only [wholeTerm_eval] at hx hy
      first | (simp only [SReply.Of, hx]; done) | simp only [SReply.Of, hy]
  case h_6 a b | h_7 a b =>
    refine splitDivision_of h fun x y hx hy => ?_
    simp only [wholeTerm_eval] at hx hy
    simp only [SReply.Of, SV.den, SV.dens, hx, hy]
  case h_8 c a b =>
    have := cmpReply_of h c (wholeTerm a) (wholeTerm b)
    rwa [wholeTerm_eval, wholeTerm_eval] at this
  case h_9 => exact limbReply_of h
  case h_10 t _ low _ high =>
    obtain ⟨_, rfl, _⟩ := s
    simp only [SV.dens, SV.den, Ty.hasAll, Bool.and_true] at typed
    have ok := typed
    simp only [Ty.has, Ty.hasAll, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, u128_has_iff] at ok
    have small := hi_small t
    simp only [whole, Int.mul_zero, Int.add_zero]
    refine lowReply_of h (fun q => ?_) fun ⟨x, m, q⟩ => ?_
    · have q := q high (List.mem_singleton_self _)
      rw [q, Int.mul_zero, Int.add_zero]
      refine ranged_of h (fun q => ?_) (fun q => ?_) fun q => ?_
      · simp only [SReply.Of, q, ite_true, SV.den]
      · simp only [SReply.Of, has_false (.inl q), Bool.false_eq_true, ite_false]; rfl
      · simp only [SReply.Of, has_false (.inr q), Bool.false_eq_true, ite_false]; rfl
    · cases List.mem_singleton.mp m
      have : t.has (low.eval w + limbSize * high.eval w) = false := has_false (.inr (by
        have : limbSize * 1 ≤ limbSize * high.eval w :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
        omega))
      simp only [this, Bool.false_eq_true, ite_false]
  case h_11 x =>
    split
    · next c e =>
      obtain ⟨same, lo, hi⟩ := stands_sound h (List.find?_some e)
      have v : ((Felt.ofInt (c.eval w)).val : Int) = c.eval w := by
        rw [val_int, Int.emod_eq_of_lt lo (by omega)]
      rw [same, v]
      exact limbReply_of h
    · trivial
  case h_12 a =>
    refine Test.pick_of (sign_sound h _) (fun q => ?_) fun q => ?_ <;>
      simp only [Term.eval, wholeTerm_eval] at q
    · simp only [SReply.Of, show whole (SV.dens w a) < PRIME by omega, ite_true, SV.den, wholeTerm_eval]
    · simp only [SReply.Of, show ¬ whole (SV.dens w a) < PRIME by omega, ite_false]; rfl
  case h_13 => exact limbReply_of h
  case h_14 a b =>
    have := limbReply_of (n := 4) h (hints := hints) (r := .mul (wholeTerm a) (wholeTerm b))
    simpa only [Term.eval, wholeTerm_eval] using this
  case h_15 a _ b _ c _ d =>
    obtain ⟨rfl, _⟩ := s
    simp only [SV.dens, SV.den, Ty.hasAll, Bool.and_true] at typed
    have ok := typed
    simp only [Ty.has, Ty.hasAll, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, u128_has_iff] at ok
    have pair : Ty.hasAll (.replicate 2 (.int u128)) [.int u128 (a.eval w), .int u128 (b.eval w)] = true := by
      simp only [Ty.hasAll, Ty.has, List.replicate, u128_has_iff, decide_true, Bool.true_and, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok.1.2, ok.2.1.2⟩
    obtain ⟨_, less, same⟩ := whole_typed pair
    obtain ⟨⟨rfl, _⟩, ⟨rfl, b0, _⟩, ⟨rfl, _⟩, ⟨rfl, d0, _⟩⟩ := ok
    refine lowReply_of h (fun q => ?_) fun ⟨x, m, q⟩ => ?_
    · have e : whole [.int u128 (a.eval w), .int u128 (b.eval w), .int u128 (c.eval w), .int u128 (d.eval w)] =
          whole [.int u128 (a.eval w), .int u128 (b.eval w)] := by
        simp only [whole, q c (by simp), q d (by simp)]; rfl
      simp only [SReply.Of, e, less, ite_true]
      exact congrArg (fun v => Reply.value (.enm 0 (.tup v))) same
    · have big : ¬ whole [.int u128 (a.eval w), .int u128 (b.eval w), .int u128 (c.eval w), .int u128 (d.eval w)] <
          limbSize ^ 2 := by
        have high : 1 ≤ c.eval w + limbSize * d.eval w := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl
          · have := Int.mul_nonneg (show 0 ≤ limbSize by decide) d0; omega
          · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x.eval w by omega)
              (show 0 ≤ limbSize by decide)
            omega
        have := Int.mul_le_mul_of_nonneg_left high (show 0 ≤ limbSize ^ 2 by decide)
        have low := Int.mul_nonneg (show 0 ≤ limbSize by decide) b0
        simp only [whole, Int.mul_zero, Int.add_zero]
        rw [show a.eval w + limbSize * (b.eval w + limbSize * (c.eval w + limbSize * d.eval w)) =
          a.eval w + limbSize * b.eval w + limbSize ^ 2 * (c.eval w + limbSize * d.eval w) by
            rw [Int.mul_add limbSize (b.eval w), ← Int.mul_assoc limbSize limbSize, Int.pow_succ,
              Int.pow_succ, Int.pow_zero, Int.one_mul]; omega]
        omega
      simp only [big, ite_false]
  case h_16 t _ x =>
    obtain ⟨r, d, rfl, _⟩ := s
    split
    · next r' y e found =>
      cases d.symm.trans e
      simp only [SV.dens, SV.den, Ty.hasAll, Bool.and_true] at typed
      obtain ⟨rfl, ok⟩ := one_typed typed
      have ok := IntTy.has_iff.mp ok
      have ok := Int.lt_of_le_of_lt ok.2 (hi_small _)
      simp only [SReply.Of, d, SV.den, findRoot_sound h found (k := 64)
        (by have : (4 : Nat) ^ 64 = limbSize.toNat := by decide
            omega)]
    · trivial
  case h_17 a =>
    obtain ⟨rfl, _⟩ := s
    simp only [SV.dens, SV.den, Ty.hasAll, Bool.and_true] at typed
    obtain ⟨_, small, _⟩ := wide_typed (n := 2) typed
    split
    · next y found =>
      simp only [SReply.Of, SV.den, ← wholeTerm_eval, findRoot_sound h found (k := 128)
        (by have : (4 : Nat) ^ 128 = (limbSize ^ 2).toNat := by decide
            omega)]
    · trivial
  case h_18 a b n =>
    obtain ⟨rfl, _⟩ := s
    simp only [SV.dens, SV.den, Ty.hasAll, Bool.and_true, Bool.and_eq_true] at typed
    obtain ⟨a0, a1, _⟩ := wide_typed (n := 2) typed.1
    obtain ⟨b0, b1, _⟩ := wide_typed (n := 2) typed.2.1
    refine mulMod_of h (use := .value) (Int.mul_nonneg a0 b0) (product_small a0 a1 b0 b1) fun v e => ?_
    simp only [Term.eval, wholeTerm_eval] at e
    simp only [SReply.Of, e]
  case h_19 a n =>
    obtain ⟨rfl, _⟩ := s
    simp only [SV.dens, SV.den, Ty.hasAll, Bool.and_true, Bool.and_eq_true] at typed
    obtain ⟨a0, _⟩ := wide_typed (n := 2) typed.1
    obtain ⟨n0, _⟩ := wide_typed (n := 2) (Ty.has_nonzero.mp typed.2).1
    have known := fun r e => findInverse_sound (r := r) (hints := hints) h a0 n0 e
    simp only [wholeTerm_eval] at known
    split
    · next found =>
      rw [show inverseOf (SV.dens w a) (SV.dens w n) = _ from known _ found]; rfl
    · next r found =>
      rw [show inverseOf (SV.dens w a) (SV.dens w n) = _ from known _ found]
      exact cut_of h fun v _ _ e _ _ _ => by simp only [SReply.Of, SV.den, e, Option.map_some]
    · trivial
  case h_20 a b n =>
    obtain ⟨rfl, _⟩ := s
    simp only [SV.dens, SV.den, Ty.hasAll, Bool.and_true, Bool.and_eq_true] at typed
    obtain ⟨a0, a1, _⟩ := wide_typed (n := 2) typed.1
    obtain ⟨b0, _⟩ := wide_typed (n := 2) typed.2.1
    obtain ⟨n0, n1, _⟩ := wide_typed (n := 2) (Ty.has_nonzero.mp typed.2.2).1
    have known := fun r e => findInverse_sound (r := r) (hints := hints) h b0 n0 e
    split
    · next found =>
      have found := known _ found
      simp only [wholeTerm_eval] at found
      rw [show inverseOf (SV.dens w b) (SV.dens w n) = _ from found]; rfl
    · next r found =>
      have found := known _ found
      obtain ⟨r0, r1⟩ := inverse_small n1 found
      simp only [wholeTerm_eval] at found
      rw [show inverseOf (SV.dens w b) (SV.dens w n) = _ from found]
      refine mulMod_of h (use := fun r => .value (.enm 0 r)) (Int.mul_nonneg a0 r0)
        (product_small a0 a1 r0 r1) fun v e => ?_
      simp only [Term.eval, wholeTerm_eval] at e
      simp only [SReply.Of, SV.den, e, Option.map_some]
    · trivial
  all_goals trivial

/-! ## Controls -/

private def limb (i : Nat) : List Fact := [.nonneg (.var i), .nonneg (.sub (.num (2 ^ 128 - 1)) (.var i))]
private def two (i : Nat) : List SV := [.int u128 (.var i), .int u128 (.var (i + 1))]
private def four : List Fact := (List.range 4).flatMap limb

/-- A sum asks for the carry first. A limb of an unknown size is not accepted. A division and an inverse that
Sierra did not compute are refused. -/
example :
    (wideRow four [] (.ar .add) [.tup (two 0), .tup (two 2)] matches .ask _) = true ∧
    (split four [] 2 (wholeTerm (two 0)) matches .ok _) = true ∧
    (split (limb 0) [] 2 (wholeTerm (two 0)) matches .ok _) = false ∧
    (wideRow (.nonneg (.sub (.add (.var 2) (.var 3)) (.num 1)) :: four) [] .div [.tup (two 0), .tup (two 2)]
      matches .refuse _) = true ∧
    (wideRow four [] .inverse [.tup (two 0), .tup (two 2)] matches .refuse _) = true := by decide +kernel

/-- An operation on bits is refused. -/
example : (wideRow four [] (.bit .and) [.tup (two 0), .tup (two 2)] matches .refuse _) = true := by
  decide +kernel

end HairyCairoSpec.SourceSierra
