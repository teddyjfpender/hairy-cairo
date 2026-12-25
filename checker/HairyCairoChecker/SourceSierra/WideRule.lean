import HairyCairoChecker.SourceSierra.Rule

/-!
# Rules for wide numbers, square roots and inverses

A 256-bit number is a pair of cells and a 512-bit number has four. The library functions of this file
compute with the whole numbers, so their facts speak about whole numbers too. The divisions and the inverse
return product tokens. Their rules are for the relation that the verifiers of the tokens enforce.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.SourceSierra
open HairyCairoSpec.Cairo (limbSize)

variable {full : Prop} {H : Heap} {n b : Nat} {w : World} {fs : List Fact}
  {outs : List Sierra.Value}

/-! ## Whole numbers -/

/-- The number with these limbs, the lowest first. -/
def limbTerm : List Term → Term
  | [] => .num 0
  | [t] => t
  | t :: ts => .add t (.mul turnTerm (limbTerm ts))

/-- The cell holds a limb. -/
def limbFacts (t : Term) : List Fact := [.nonneg t, .nonneg (.sub (.num (limbSize - 1)) t)]

theorem limbFacts_sound {t : Term} {x : Nat} (e : t.eval w = x) (small : x < 2 ^ 128) :
    Holds w (limbFacts t) := by
  intro f m
  simp only [limbFacts, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> simp only [Fact.holds, Term.eval, e, limbSize] <;> omega

/-- `a = q * b + r` and `r < b`. -/
def divisionFacts (a b q r : Term) : List Fact :=
  let back : Term := .add (.mul q b) r
  [.nonneg (.sub a back), .nonneg (.sub back a), .nonneg (.sub (.sub b r) (.num 1))]

theorem divisionFacts_sound {a b q r : Term} {A B Q R : Nat} (pos : 0 < B) (hq : Q = A / B)
    (hr : R = A % B) (ea : a.eval w = A) (eb : b.eval w = B) (eq : q.eval w = Q) (er : r.eval w = R) :
    Holds w (divisionFacts a b q r) := by
  have split := Nat.div_add_mod A B
  have less := Nat.mod_lt A pos
  rw [← hq, ← hr, Nat.mul_comm] at split
  rw [← hr] at less
  have split : (Q : Int) * B + R = A := by exact_mod_cast split
  intro f m
  simp only [divisionFacts, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> simp only [Fact.holds, Term.eval, ea, eb, eq, er] <;> omega

theorem holds_append {fs gs : List Fact} (a : Holds w fs) (b : Holds w gs) : Holds w (fs ++ gs) :=
  fun f m => (List.mem_append.mp m).elim (a f) (b f)

theorem holds_nil : Holds w [] := nofun

theorem wideValue_cast (x y : Felt) : ((wideValue x y : Nat) : Int) = x.val + limbSize * y.val := by
  simp only [wideValue, limbSize]; omega

theorem quadValue_cast (x y z v : Felt) : ((quadValue x y z v : Nat) : Int) =
    x.val + limbSize * (y.val + limbSize * (z.val + limbSize * v.val)) := by
  simp only [quadValue, limbSize]; omega

/-- A felt from its canonical integer. -/
theorem ofNat_val (x : Felt) : Felt.ofNat' x.val = x := by rw [← Felt.ofInt_natCast, ofInt_val]

/-- The values of new variables, one by one. -/
theorem extend_at (w : World) (n k : Nat) (xs : List Int) {x : Int} (e : xs[k]? = some x) :
    World.extend w n xs (n + k) = x := by
  rw [World.extend_new, List.getD_eq_getElem?_getD, e]; rfl

/-! ## Zero -/

/-- `u256_is_zero`. Neither limb is negative, so the number is zero exactly if both limbs are. -/
def wideZeroRule : Rule := fun fs _ args => match args with
  | [[x, y]] =>
    if canonical fs x && canonical fs y then
      some [{ facts := limbZero x ++ limbZero y, outs := [] },
        { branch := 1, facts := [.nonneg (.sub (.add x y) (.num 1)),
            .nonneg (.sub (limbTerm [x, y]) (.num 1))], outs := [[x, y]] }]
    else none
  | _ => none
where
  /-- A cell that is zero. -/
  limbZero (t : Term) : List Fact := [.nonneg t, .nonneg (.neg t)]

theorem wideZeroRule_sound : wideZeroRule.Sound doubleIsZero := by
  intro full H fs n args es w b outs r h fits pre rel
  unfold wideZeroRule at r; split at r
  case h_2 => cases r
  next x y =>
  split at r
  case isFalse => cases r
  next ok =>
  cases r
  simp only [Bool.and_eq_true] at ok
  have vx := val_of h ok.1
  have vy := val_of h ok.2
  have zero : (Felt.ofInt (x.eval w)).val = 0 ∧ (Felt.ofInt (y.eval w)).val = 0 ↔
      [[x, y]].map (cellsDen w) = [[0, 0]] := by
    simp only [List.map_cons, List.map_nil, words, List.cons.injEq, and_true]
    exact and_congr ⟨fun q => Fin.ext q, congrArg Fin.val⟩ ⟨fun q => Fin.ext q, congrArg Fin.val⟩
  rcases rel with ⟨rfl, z, rfl⟩ | ⟨rfl, z, rfl⟩
  · obtain ⟨zx, zy⟩ := zero.mpr z
    refine ⟨_, .head _, .plain rfl (fun f m => ?_) rfl rfl⟩
    simp only [wideZeroRule.limbZero, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> simp only [Fact.holds, Term.eval] <;> omega
  · have some_ := mt zero.mp z
    refine ⟨_, .tail _ (.head _), .plain rfl (fun f m => ?_) rfl rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only [Fact.holds, Term.eval, limbTerm, limbSize] <;> omega

/-! ## Division -/

/-- `u256_safe_divmod`, with a verified token. -/
def wideDivRule : Rule := fun fs n args => match args with
  | [[p], [x, y], [d, e]] =>
    if [x, y, d, e].all (canonical fs) then
      let v := fun (i : Nat) => (.var (n + i) : Term)
      let a := limbTerm [x, y]
      let b := limbTerm [d, e]
      let q := limbTerm [v 0, v 1]
      let r := limbTerm [v 2, v 3]
      some [{ fresh := 6
              facts := divisionFacts a b q r ++ (limbFacts (v 0) ++ limbFacts (v 1) ++
                limbFacts (v 2) ++ limbFacts (v 3))
              hints := [⟨b, q, r, a⟩]
              outs := [[.add p (.num (6 : Nat))], [v 0, v 1], [v 2, v 3], [v 0, d, v 4, v 5]] }]
    else none
  | _ => none

theorem wideDivRule_sound : wideDivRule.Sound guaranteedDoubleDiv := by
  intro full H fs n args es w b outs r h fits pre rel
  unfold wideDivRule at r; split at r
  case h_2 => cases r
  next p x y d e =>
  split at r
  case isFalse => cases r
  next ok =>
  cases r
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok fits
  obtain ⟨_, _, _, _, _, same, _, _, _, _, pos⟩ := pre
  obtain ⟨rfl, _, _, _, _, _, q, t, r, s, hi, lo, e', rfl, -, qs, ts, rs, ss, hq, hr⟩ := rel
  cases e'
  cases same
  let xs : List Int := [q.val, t.val, r.val, s.val, hi.val, lo.val]
  have old := World.extend_old w n xs
  have at_ := fun k x e => extend_at w n k xs (x := x) e
  have v0 := at_ 0 _ rfl; have v1 := at_ 1 _ rfl; have v2 := at_ 2 _ rfl
  have v3 := at_ 3 _ rfl; have v4 := at_ 4 _ rfl; have v5 := at_ 5 _ rfl
  have ex := Term.eval_congr old fits.2.1.1
  have ey := Term.eval_congr old fits.2.1.2
  have ed := Term.eval_congr old fits.2.2.1
  have ee := Term.eval_congr old fits.2.2.2
  refine ⟨_, .head _, rfl, _, old, holds_append (divisionFacts_sound pos hq hr ?_ ?_ ?_ ?_)
    (holds_append (holds_append (holds_append (limbFacts_sound v0 qs) (limbFacts_sound v1 ts))
      (limbFacts_sound v2 rs)) (limbFacts_sound v3 ss)), nofun, ?_⟩
  · simp only [limbTerm, Term.eval, wideValue_cast, ← ex, ← ey, val_of h ok.1, val_of h ok.2.1]
  · simp only [limbTerm, Term.eval, wideValue_cast, ← ed, ← ee, val_of h ok.2.2.1, val_of h ok.2.2.2]
  · simp only [limbTerm, Term.eval, wideValue_cast, v0, v1]
  · simp only [limbTerm, Term.eval, wideValue_cast, v2, v3]
  · simp only [List.map_cons, List.map_nil, words, Term.eval, v0, v1, v2, v3, v4, v5, ofNat_val,
      next_check, Felt.ofInt_natCast, ← ed, ← Term.eval_congr old fits.1]

/-- `u512_safe_divmod_by_u256`, with verified tokens. -/
def longDivRule : Rule := fun fs n args => match args with
  | [[p], [x, y, z, u], [d, e]] =>
    if [x, y, z, u, d, e].all (canonical fs) then
      let v := fun (i : Nat) => (.var (n + i) : Term)
      let a := limbTerm [x, y, z, u]
      let b := limbTerm [d, e]
      let q := limbTerm [v 0, v 1, v 2, v 3]
      let r := limbTerm [v 4, v 5]
      some [{ fresh := 16
              facts := divisionFacts a b q r ++ (limbFacts (v 0) ++ limbFacts (v 1) ++ limbFacts (v 2) ++
                limbFacts (v 3) ++ limbFacts (v 4) ++ limbFacts (v 5))
              hints := [⟨b, q, r, a⟩]
              outs := [[.add p (.num (12 : Nat))], [v 0, v 1, v 2, v 3], [v 4, v 5],
                [v 0, d, v 6, v 7], [v 0, e, v 8, v 9], [v 1, d, v 10, v 11], [v 1, e, v 12, v 13],
                [v 2, d, v 14, v 15]] }]
    else none
  | _ => none

theorem longDivRule_sound : longDivRule.Sound guaranteedQuadDiv := by
  intro full H fs n args es w b outs r h fits pre rel
  unfold longDivRule at r; split at r
  case h_2 => cases r
  next p x y z u d e =>
  split at r
  case isFalse => cases r
  next ok =>
  cases r
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok fits
  obtain ⟨_, _, _, _, _, _, _, same, _, _, _, _, _, _, pos⟩ := pre
  obtain ⟨rfl, _, _, _, _, _, _, _, q₀, q₁, q₂, q₃, r, s, h₀, l₀, h₁, l₁, h₂, l₂, h₃, l₃, h₄, l₄, e', rfl, -,
    a₀, a₁, a₂, a₃, rs, ss, hq, hr⟩ := rel
  cases e'
  cases same
  let xs : List Int := [q₀.val, q₁.val, q₂.val, q₃.val, r.val, s.val, h₀.val, l₀.val, h₂.val, l₂.val,
    h₁.val, l₁.val, h₃.val, l₃.val, h₄.val, l₄.val]
  have old := World.extend_old w n xs
  have at_ := fun k x e => extend_at w n k xs (x := x) e
  have v0 := at_ 0 _ rfl; have v1 := at_ 1 _ rfl; have v2 := at_ 2 _ rfl; have v3 := at_ 3 _ rfl
  have v4 := at_ 4 _ rfl; have v5 := at_ 5 _ rfl; have v6 := at_ 6 _ rfl; have v7 := at_ 7 _ rfl
  have v8 := at_ 8 _ rfl; have v9 := at_ 9 _ rfl; have v10 := at_ 10 _ rfl; have v11 := at_ 11 _ rfl
  have v12 := at_ 12 _ rfl; have v13 := at_ 13 _ rfl; have v14 := at_ 14 _ rfl
  have v15 := at_ 15 _ rfl
  have ex := Term.eval_congr old fits.2.1.1
  have ey := Term.eval_congr old fits.2.1.2.1
  have ez := Term.eval_congr old fits.2.1.2.2.1
  have eu := Term.eval_congr old fits.2.1.2.2.2
  have ed := Term.eval_congr old fits.2.2.1
  have ee := Term.eval_congr old fits.2.2.2
  refine ⟨_, .head _, rfl, _, old, holds_append (divisionFacts_sound pos hq hr ?_ ?_ ?_ ?_)
    (holds_append (holds_append (holds_append (holds_append (holds_append (limbFacts_sound v0 a₀)
      (limbFacts_sound v1 a₁)) (limbFacts_sound v2 a₂)) (limbFacts_sound v3 a₃))
      (limbFacts_sound v4 rs)) (limbFacts_sound v5 ss)), nofun, ?_⟩
  · simp only [limbTerm, Term.eval, quadValue_cast, ← ex, ← ey, ← ez, ← eu, val_of h ok.1,
      val_of h ok.2.1, val_of h ok.2.2.1, val_of h ok.2.2.2.1]
  · simp only [limbTerm, Term.eval, wideValue_cast, ← ed, ← ee, val_of h ok.2.2.2.2.1,
      val_of h ok.2.2.2.2.2]
  · simp only [limbTerm, Term.eval, quadValue_cast, v0, v1, v2, v3]
  · simp only [limbTerm, Term.eval, wideValue_cast, v4, v5]
  · simp only [List.map_cons, List.map_nil, words, Term.eval, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
      v11, v12, v13, v14, v15, ofNat_val, next_check, Felt.ofInt_natCast, ← ed, ← ee,
      ← Term.eval_congr old fits.1]

/-! ## Square roots -/

/-- What holds of the rounded root `r` of `x`. The bound is half as many bits as the facts give for `x`. -/
def rootFacts (fs : List Fact) (x r : Term) : List Fact :=
  let bound := ([4, 8, 16, 32, 64, 128] : List Nat).find? fun k =>
    atLeast fs (.sub (.num (4 ^ k - 1 : Int)) x)
  [.nonneg r, .nonneg (.sub x (.mul r r)),
    .nonneg (.sub (.sub (.mul (.add r (.num 1)) (.add r (.num 1))) (.num 1)) x)] ++
  bound.toList.map fun k => .nonneg (.sub (.num (2 ^ k - 1 : Int)) r)

/-- The root as a hint. The quotient is where the search for a root looks. -/
def rootHint (x r : Term) : Division := ⟨r, r, .sub x (.mul r r), x⟩

theorem rootFacts_sound {w' : World} (h : Holds w fs) {x r : Term} {X R : Nat} (root : FloorRoot X R)
    (e : x.eval w = X) (ex : x.eval w' = X) (er : r.eval w' = R) : Holds w' (rootFacts fs x r) := by
  have lo : (R : Int) * R ≤ X := by exact_mod_cast root.1
  have hi : (X : Int) < (R + 1) * (R + 1) := by exact_mod_cast root.2
  refine holds_append (fun f m => ?_) fun f m => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp only [Fact.holds, Term.eval, ex, er] <;> omega
  · obtain ⟨k, found, rfl⟩ := List.mem_map.mp m
    have found := Option.mem_toList.mp found
    have found := List.find?_some found
    have fact := atLeast_sound h found
    simp only [Term.eval, e] at fact
    have big : X < 2 ^ k * 2 ^ k := by
      rw [← Nat.mul_pow]
      have : ((4 ^ k : Nat) : Int) = 4 ^ k := by push_cast; rfl
      show X < 4 ^ k
      omega
    have small : R < 2 ^ k := by
      refine Nat.lt_of_not_le fun no => ?_
      have := Nat.mul_le_mul no no
      have := root.1
      omega
    have : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
    simp only [Fact.holds, Term.eval, er]; omega

/-- `uN_sqrt`. -/
def rootRule : Rule := fun fs n args => match args with
  | [[p], [x]] =>
    if canonical fs x then
      some [{ fresh := 1, facts := rootFacts fs x (.var n), hints := [rootHint x (.var n)]
              outs := [[.add p (.num (4 : Nat))], [.var n]] }]
    else none
  | _ => none

theorem rootRule_sound : rootRule.Sound uintSqrt := by
  intro full H fs n args es w b outs r h fits pre rel
  unfold rootRule at r; split at r
  case h_2 => cases r
  next p x =>
  split at r
  case isFalse => cases r
  next ok =>
  cases r
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fits
  obtain ⟨rfl, _, _, r, e, rfl, root⟩ := rel
  cases e
  have old := World.extend_old w n [(r.val : Int)]
  have new : World.extend w n [(r.val : Int)] n = r.val := World.extend_new w n 0 _
  have v := (val_of h ok).symm
  exact ⟨_, .head _, rfl, _, old,
    rootFacts_sound h root v ((Term.eval_congr old fits.2).symm.trans v) new, nofun, by
    simp only [List.map_cons, List.map_nil, words, Term.eval, new, ofNat_val, next_check,
      Felt.ofInt_natCast, ← Term.eval_congr old fits.1]⟩

/-- `u256_sqrt`. -/
def wideRootRule : Rule := fun fs n args => match args with
  | [[p], [x, y]] =>
    if canonical fs x && canonical fs y then
      let a := limbTerm [x, y]
      some [{ fresh := 1, facts := rootFacts fs a (.var n), hints := [rootHint a (.var n)]
              outs := [[.add p (.num (7 : Nat))], [.var n]] }]
    else none
  | _ => none

theorem wideRootRule_sound : wideRootRule.Sound doubleRoot := by
  intro full H fs n args es w b outs r h fits pre rel
  unfold wideRootRule at r; split at r
  case h_2 => cases r
  next p x y =>
  split at r
  case isFalse => cases r
  next ok =>
  cases r
  simp only [Bool.and_eq_true] at ok
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fits
  obtain ⟨rfl, _, _, _, r, e, rfl, _, root⟩ := rel
  cases e
  have old := World.extend_old w n [(r.val : Int)]
  have new : World.extend w n [(r.val : Int)] n = r.val := World.extend_new w n 0 _
  have value : (limbTerm [x, y]).eval w =
      (wideValue (Felt.ofInt (x.eval w)) (Felt.ofInt (y.eval w)) : Nat) := by
    simp only [limbTerm, Term.eval, wideValue_cast, val_of h ok.1, val_of h ok.2]
  have value' : (limbTerm [x, y]).eval (World.extend w n [(r.val : Int)]) =
      (wideValue (Felt.ofInt (x.eval w)) (Felt.ofInt (y.eval w)) : Nat) := by
    rw [← value]
    simp only [limbTerm, Term.eval, ← Term.eval_congr old fits.2.1, ← Term.eval_congr old fits.2.2]
  exact ⟨_, .head _, rfl, _, old, rootFacts_sound h root value value' new, nofun, by
    simp only [List.map_cons, List.map_nil, words, Term.eval, new, ofNat_val, next_check,
      Felt.ofInt_natCast, ← Term.eval_congr old fits.1]⟩

/-! ## The inverse -/

/-- Product tokens with free cells from variable `n` on. -/
def freeTokens : Nat → Nat → List Cells
  | _, 0 => []
  | n, k + 1 => [.var n, .var (n + 1), .var (n + 2), .var (n + 3)] :: freeTokens (n + 4) k

/-- The cells of tokens as values of variables. -/
def tokenCells (ts : List Sierra.Value) : List Int := ts.flatten.map fun x => (x.val : Int)

theorem freeTokens_den {w : World} : ∀ {ts : List Sierra.Value} {n : Nat},
    (∀ t ∈ ts, ModInverse.Ready t) → (∀ (k : Nat) (x : Int), (tokenCells ts)[k]? = some x → w (n + k) = x) →
    ts = (freeTokens n ts.length).map (cellsDen w)
  | [], _, _, _ => rfl
  | t :: ts, n, ready, vals => by
    obtain ⟨a, b, c, d, rfl, _⟩ := ready t List.mem_cons_self
    have v0 := vals 0 a.val rfl
    have v1 := vals 1 b.val rfl
    have v2 := vals 2 c.val rfl
    have v3 := vals 3 d.val rfl
    have rest := freeTokens_den (w := w) (n := n + 4) (fun s m => ready s (List.mem_cons_of_mem _ m))
      fun k x e => by rw [show n + 4 + k = n + (k + 4) by omega]; exact vals (k + 4) x e
    simp only [Nat.add_zero] at v0
    simp only [freeTokens, List.length_cons, List.map_cons, words, List.map_nil, Term.eval, v0, v1, v2, v3,
      ofInt_val]
    rw [← rest]

/-- `u256_guarantee_inv_mod_n`, with verified tokens. Without an inverse the modulus is one, or both
numbers have a common divisor. -/
def inverseRule : Rule := fun fs n args => match args with
  | [[p], [x, y], [d, e]] =>
    if [x, y, d, e].all (canonical fs) then
      let v := fun (i : Nat) => (.var (n + i) : Term)
      let a := limbTerm [x, y]
      let m := limbTerm [d, e]
      let r := limbTerm [v 0, v 1]
      let prod : Term := .mul r a
      let back : Term := .add (.mul (v 2) m) (.num 1)
      some [
        { fresh := 35
          facts := [.nonneg (.sub prod back), .nonneg (.sub back prod), .nonneg (v 2),
            .nonneg (.sub (.add (v 0) (v 1)) (.num 1)), .nonneg (.sub (.sub m r) (.num 1))] ++
            (limbFacts (v 0) ++ limbFacts (v 1))
          hints := [⟨a, r, .num 0, prod⟩, ⟨m, v 2, .num 1, prod⟩]
          outs := [.add p (.num (9 : Nat))] :: [v 0, v 1] :: freeTokens (n + 3) 8 },
        { branch := 1, fresh := 8, facts := equalFacts m (.num 1)
          outs := [.add p (.num (7 : Nat))] :: freeTokens n 2 },
        { branch := 1, fresh := 11
          facts := equalFacts m (.mul (v 0) (v 1)) ++ equalFacts a (.mul (v 0) (v 2)) ++
            [.nonneg (.sub (v 0) (.num 2)), .nonneg (v 1), .nonneg (v 2)]
          hints := [⟨v 0, v 1, .num 0, m⟩, ⟨v 0, v 2, .num 0, a⟩]
          outs := [.add p (.num (7 : Nat))] :: freeTokens (n + 3) 2 }]
    else none
  | _ => none

theorem inverseRule_sound : inverseRule.Sound guaranteedInverse := by
  intro full H fs n args es w b outs r h fits pre rel
  unfold inverseRule at r; split at r
  case h_2 => cases r
  next p x y d e =>
  split at r
  case isFalse => cases r
  next ok =>
  cases r
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok fits
  obtain ⟨⟨_, _, _, _, _, ts, e', how⟩, len, ready⟩ := rel
  cases e'
  have ea : ∀ xs, (limbTerm [x, y]).eval (World.extend w n xs) =
      (wideValue (Felt.ofInt (x.eval w)) (Felt.ofInt (y.eval w)) : Nat) := fun xs => by
    have old := World.extend_old w n xs
    simp only [limbTerm, Term.eval, wideValue_cast, ← Term.eval_congr old fits.2.1.1,
      ← Term.eval_congr old fits.2.1.2, val_of h ok.1, val_of h ok.2.1]
  have em : ∀ xs, (limbTerm [d, e]).eval (World.extend w n xs) =
      (wideValue (Felt.ofInt (d.eval w)) (Felt.ofInt (e.eval w)) : Nat) := fun xs => by
    have old := World.extend_old w n xs
    simp only [limbTerm, Term.eval, wideValue_cast, ← Term.eval_congr old fits.2.2.1,
      ← Term.eval_congr old fits.2.2.2, val_of h ok.2.2.1, val_of h ok.2.2.2]
  have ep : ∀ xs, p.eval (World.extend w n xs) = p.eval w := fun xs =>
    (Term.eval_congr (World.extend_old w n xs) fits.1).symm
  -- The cells of the tokens, after `m` other new values.
  have tokens : ∀ (vs : List Int) (k : Nat), ts.length = k → (∀ t ∈ ts, ModInverse.Ready t) →
      ts = (freeTokens (n + vs.length) k).map (cellsDen (World.extend w n (vs ++ tokenCells ts))) := by
    rintro vs k rfl ready
    refine freeTokens_den ready fun k x e => ?_
    rw [Nat.add_assoc]
    exact extend_at w n _ _ (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, e])
  simp only [ModInverse.Success, ModInverse.Failure] at how
  generalize wideValue (Felt.ofInt (x.eval w)) (Felt.ofInt (y.eval w)) = A at *
  generalize wideValue (Felt.ofInt (d.eval w)) (Felt.ofInt (e.eval w)) = M at *
  rcases how with ⟨rfl, r, s, rfl, rs, ss, pos, less, one⟩ | ⟨rfl, rfl, none⟩
  · have len : ts.length = 8 := by
      simpa [ModInverse.offset, ModInverse.count] using len
    have ready := fun t m => (ready t (by simpa [ModInverse.offset] using m)).1
    have split := Nat.div_add_mod (wideValue r s * A) M
    rw [one, Nat.mul_comm M] at split
    generalize wideValue r s * A / M = k at split
    have split : (k : Int) * M + 1 = (wideValue r s : Nat) * A := by exact_mod_cast split
    have cells := tokens [r.val, s.val, k] 8 len ready
    have old := World.extend_old w n ([(r.val : Int), s.val, k] ++ tokenCells ts)
    have v0 := extend_at w n 0 ([(r.val : Int), s.val, k] ++ tokenCells ts) rfl
    have v1 := extend_at w n 1 ([(r.val : Int), s.val, k] ++ tokenCells ts) rfl
    have v2 := extend_at w n 2 ([(r.val : Int), s.val, k] ++ tokenCells ts) rfl
    have er : (limbTerm [.var (n + 0), .var (n + 1)]).eval
        (World.extend w n ([(r.val : Int), s.val, k] ++ tokenCells ts)) = (wideValue r s : Nat) := by
      simp only [limbTerm, Term.eval, wideValue_cast, v0, v1]
    have some_ : 0 < r.val + s.val := by simp only [wideValue] at pos; omega
    refine ⟨_, .head _, rfl, _, old, holds_append (fun f m => ?_)
      (holds_append (limbFacts_sound v0 rs) (limbFacts_sound v1 ss)), nofun, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Fact.holds, Term.eval, er, ea, em, v0, v1, v2] <;> omega
    · simp only [List.map_cons, List.map_nil, words, Term.eval, v0, v1, ofNat_val, next_check,
        Felt.ofInt_natCast, ep]
      exact congrArg _ (congrArg _ cells)
  · have len : ts.length = 2 := by
      simpa [ModInverse.offset, ModInverse.count] using len
    have ready := fun t m => (ready t (by simpa [ModInverse.offset] using m)).1
    rcases none with one | ⟨g, big, ⟨v, hv⟩, ⟨u, hu⟩⟩
    · have cells := tokens [] 2 len ready
      refine ⟨_, .tail _ (.head _), rfl, _, World.extend_old w n ([] ++ tokenCells ts),
        equalFacts_sound (by rw [em, one]; rfl), nofun, ?_⟩
      simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast, ep]
      exact congrArg _ cells
    · have cells := tokens [g, u, v] 2 len ready
      have v0 := extend_at w n 0 ([(g : Int), u, v] ++ tokenCells ts) rfl
      have v1 := extend_at w n 1 ([(g : Int), u, v] ++ tokenCells ts) rfl
      have v2 := extend_at w n 2 ([(g : Int), u, v] ++ tokenCells ts) rfl
      refine ⟨_, .tail _ (.tail _ (.head _)), rfl, _, World.extend_old w n ([(g : Int), u, v] ++ tokenCells ts),
        holds_append (holds_append (equalFacts_sound ?_) (equalFacts_sound ?_)) (fun f m => ?_), nofun, ?_⟩
      · rw [em, hu]; simp only [Term.eval, v0, v1, Int.natCast_mul]
      · rw [ea, hv]; simp only [Term.eval, v0, v2, Int.natCast_mul]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> simp only [Fact.holds, Term.eval, v0, v1, v2] <;> omega
      · simp only [List.map_cons, List.map_nil, words, Term.eval, next_check, Felt.ofInt_natCast, ep]
        exact congrArg _ cells

/-! ## Controls -/

private def limbs : List Fact := (List.range 5).flatMap fun i =>
  [.nonneg (.var i), .nonneg (.sub (.num (2 ^ 128 - 1)) (.var i))]
private def pairs : List Cells := [[.var 4], [.var 0, .var 1], [.var 2, .var 3]]

/-- An inverse has one way to exist and two ways not to. Limbs without a range are refused, and so are the
arguments of another function. -/
example : ((inverseRule limbs 5 pairs).map (·.map (·.branch))) = some [0, 1, 1] ∧
    ((wideDivRule limbs 5 pairs).map (·.map (·.fresh))) = some [6] ∧
    (inverseRule [] 5 pairs).isNone = true ∧ (wideDivRule [] 5 pairs).isNone = true ∧
    (longDivRule limbs 5 pairs).isNone = true := by decide +kernel

end HairyCairoChecker.V1.SourceSierra
