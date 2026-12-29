import HairyCairoSpec.Improve.Operations
import HairyCairoSpec.Improve.Lockstep

/-!
# Facts about values

Variables that hold the same value share a class. Facts are ranges for the two limbs of the value
of a class, so a fact stays true for as long as the class is named. A division yields a fact about
its quotient only once its product claim has been checked: before that, a dishonest prover may
hold any quotient (`Controls.unchecked_quotient`).
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Opt.Limbs (pack)

/-! ## Meaning -/

/-- A word, or the low limb of a pair of words. -/
def Val.first : Val → Option Nat
  | .word n | .cons (.word n) (.cons (.word _) .nil) => some n
  | _ => none

/-- The high limb of a pair of words. -/
def Val.second : Val → Option Nat
  | .cons (.word _) (.cons (.word n) .nil) => some n
  | _ => none

/-- What may be known about the value of a class. -/
inductive Fact where
  /-- The word, or the low limb, lies in this range. -/
  | low (min max : Nat)
  /-- The high limb lies in this range. -/
  | high (min max : Nat)
  /-- The value is a product claim. If it is true, the high limb of class `cls` is at most `max`. -/
  | settles (cls max : Nat)
deriving DecidableEq, Repr, Inhabited

/-- `φ` gives the value of each class. -/
def Fact.Holds (φ : Nat → Val) (v : Val) : Fact → Prop
  | .low a b => ∀ n, v.first = some n → a ≤ n ∧ n ≤ b
  | .high a b => ∀ n, v.second = some n → a ≤ n ∧ n ≤ b
  | .settles c m => ∀ x y hi lo, v = .due x y hi lo → x * y = hi * wordBound + lo → lo < wordBound →
      ∀ n, (φ c).second = some n → n ≤ m

/-- Facts by class. -/
abbrev Facts := List (Nat × Fact)

/-- All of them hold. -/
def Facts.Hold (φ : Nat → Val) (fs : Facts) : Prop := ∀ x ∈ fs, x.2.Holds φ (φ x.1)

/-- The classes that a fact names are below `n`. -/
def Fact.below (n : Nat) : Fact → Bool
  | .settles c _ => c < n
  | _ => true

theorem Fact.Holds.congr {φ ψ : Nat → Val} {n : Nat} (same : ∀ c < n, ψ c = φ c) {v : Val} :
    ∀ {f : Fact}, f.below n = true → f.Holds φ v → f.Holds ψ v
  | .low .., _, h | .high .., _, h => h
  | .settles c m, b, h => by
    simp only [Fact.below, decide_eq_true_eq] at b
    simpa only [Fact.Holds, same c b] using h

/-- The known range of the word or low limb. -/
def Facts.low (fs : Facts) (c : Nat) : Nat × Option Nat :=
  match fs.find? (fun x => x.1 = c ∧ x.2 matches .low ..) with
  | some (_, .low a b) => (a, some b)
  | _ => (0, none)

/-- The known range of the high limb. -/
def Facts.high (fs : Facts) (c : Nat) : Nat × Option Nat :=
  match fs.find? (fun x => x.1 = c ∧ x.2 matches .high ..) with
  | some (_, .high a b) => (a, some b)
  | _ => (0, none)

/-- `n` lies in the range `r`. -/
def Within (r : Nat × Option Nat) (n : Nat) : Prop := r.1 ≤ n ∧ ∀ m, r.2 = some m → n ≤ m

/-- A fact that a search found holds for the class that it was looking for. -/
theorem Facts.found {φ : Nat → Val} {fs : Facts} (h : fs.Hold φ) {c : Nat} {q : Nat × Fact → Prop}
    [∀ x, Decidable (x.1 = c ∧ q x)] {x : Nat × Fact} (hf : fs.find? (fun x => x.1 = c ∧ q x) = some x) : x.2.Holds φ (φ c) := by
  have p := List.find?_some hf
  simp only [decide_eq_true_eq] at p
  exact p.1 ▸ h _ (List.mem_of_find?_eq_some hf)

theorem Facts.low_sound {φ : Nat → Val} {fs : Facts} (h : fs.Hold φ) {c n : Nat}
    (e : (φ c).first = some n) : Within (fs.low c) n := by
  unfold low
  split
  · rename_i hf
    obtain ⟨x, y⟩ := Facts.found h hf n e
    exact ⟨x, fun _ g => by cases g; exact y⟩
  · exact ⟨Nat.zero_le _, nofun⟩

theorem Facts.high_sound {φ : Nat → Val} {fs : Facts} (h : fs.Hold φ) {c n : Nat}
    (e : (φ c).second = some n) : Within (fs.high c) n := by
  unfold high
  split
  · rename_i hf
    obtain ⟨x, y⟩ := Facts.found h hf n e
    exact ⟨x, fun _ g => by cases g; exact y⟩
  · exact ⟨Nat.zero_le _, nofun⟩

/-- A range as a fact, if it says anything. -/
def ranged (f : Nat → Nat → Fact) (c : Nat) : Nat × Option Nat → Facts
  | (a, some b) => [(c, f a b)]
  | _ => []

/-! ## What an operation adds -/

/-- The facts about a constant. -/
def Val.facts (v : Val) (c : Nat) : Facts :=
  (match v.first with | some n => [(c, .low n n)] | none => []) ++
    match v.second with | some n => [(c, .high n n)] | none => []

/-- The range of a sum of words, reduced below `2^128` on branch 1. -/
def summed (c b : Nat) : Nat × Option Nat → Nat × Option Nat → Facts
  | (l, some m), (l', some m') => [(c, if b = 0 then .low (l + l') (m + m') else .low 0 (m + m' - wordBound))]
  | _, _ => []

/-- The range of a remainder, from that of the divisor. -/
def reduced (c : Nat) : Option Nat → Option Nat → Facts
  | some m, some 0 => [(c, .low 0 m), (c, .high 0 0)]
  | _, some n => [(c, .high 0 n)]
  | _, _ => []

/-- The classes of the results on branch `b`, and new facts. New classes start at `fresh`. -/
def Op.learn (op : Op) (cs : List Nat) (fs : Facts) (fresh b n : Nat) : List Nat × Facts :=
  match op, cs, b with
  | .keep, [c], _ | .store, [_, c], _ | .isZero, [c], 1 | .wideZero, [c], 1 => ([c], [])
  | .dup, [c], _ => ([c, c], [])
  | .const v, [], _ => ([fresh], v.facts fresh)
  | .build 2, [x, y], _ => ([fresh], ranged .low fresh (fs.low x) ++ ranged .high fresh (fs.low y))
  | .limbs, [c], _ =>
    ([fresh, fresh + 1], ranged .low fresh (fs.low c) ++ ranged .low (fresh + 1) (fs.high c))
  | .isZero, [c], 0 => ([], [(c, .low 0 0)])
  | .wideZero, [c], 0 => ([], [(c, .low 0 0), (c, .high 0 0)])
  | .mulCheck, [rc, g], _ => ([rc], fs.filterMap fun
      | (c, .settles q m) => if c = g then some (q, .high 0 m) else none
      | _ => none)
  | .addOver, [rc, x, y], b => ([rc, fresh + 1], summed (fresh + 1) b (fs.low x) (fs.low y))
  | .wideDiv, [rc, x, y], _ =>
    let top := pack ((fs.low x).2.getD (wordBound - 1)) ((fs.high x).2.getD (wordBound - 1))
    let bottom := pack (fs.low y).1 (fs.high y).1
    ([rc, fresh + 1, fresh + 2, fresh + 3],
      (fresh + 3, .settles (fresh + 1) (top / max 1 bottom / wordBound)) ::
        reduced (fresh + 2) (fs.low y).2 (fs.high y).2)
  | _, _, _ => ((List.range n).map (fresh + ·), [])

/-- The values of the classes after an operation with these results. -/
def extend (φ : Nat → Val) (fresh : Nat) (outs : List Val) (c : Nat) : Val :=
  if c < fresh then φ c else (outs[c - fresh]?).getD .token

theorem extend_old {φ : Nat → Val} {fresh c : Nat} {outs : List Val} (h : c < fresh) :
    extend φ fresh outs c = φ c := by simp [extend, h]

theorem extend_new {φ : Nat → Val} {fresh j : Nat} {outs : List Val} {v : Val}
    (h : outs[j]? = some v) : extend φ fresh outs (fresh + j) = v := by
  simp [extend, h, show ¬ fresh + j < fresh by omega]

theorem fresh_classes {φ : Nat → Val} {fresh : Nat} {outs : List Val} :
    ((List.range outs.length).map (fresh + ·)).map (extend φ fresh outs) = outs := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.map_map, List.getElem?_map]
  by_cases lt : i < outs.length
  · simp [List.getElem?_range lt, extend, List.getElem?_eq_getElem lt, show ¬ fresh + i < fresh by omega]
  · have ge : outs.length ≤ i := Nat.le_of_not_lt lt
    rw [List.getElem?_eq_none (by simpa using ge), List.getElem?_eq_none ge]; rfl

private theorem ranged_low {φ : Nat → Val} {c : Nat} {r : Nat × Option Nat}
    (h : ∀ n, (φ c).first = some n → Within r n) : (ranged .low c r).Hold φ := by
  rintro x m
  obtain ⟨a, _ | b⟩ := r
  · cases m
  · rcases List.mem_singleton.mp m with rfl
    exact fun n e => ⟨(h n e).1, (h n e).2 _ rfl⟩

private theorem ranged_high {φ : Nat → Val} {c : Nat} {r : Nat × Option Nat}
    (h : ∀ n, (φ c).second = some n → Within r n) : (ranged .high c r).Hold φ := by
  rintro x m
  obtain ⟨a, _ | b⟩ := r
  · cases m
  · rcases List.mem_singleton.mp m with rfl
    exact fun n e => ⟨(h n e).1, (h n e).2 _ rfl⟩

private theorem hold_append {φ : Nat → Val} {xs ys : Facts} (h : xs.Hold φ) (g : ys.Hold φ) :
    (xs ++ ys).Hold φ := fun x m => (List.mem_append.mp m).elim (h x) (g x)

theorem Facts.hold_nil {φ : Nat → Val} : Facts.Hold φ [] := fun _ m => nomatch m

variable {fs : Facts} {fresh b : Nat} {φ : Nat → Val} {outs : List Val}

/-- What `learn` has to show for the classes and facts `r`. -/
private abbrev Learnt (φ : Nat → Val) (fresh : Nat) (outs : List Val) (r : List Nat × Facts) : Prop :=
  r.1.map (extend φ fresh outs) = outs ∧ r.2.Hold (extend φ fresh outs)

private theorem same_class {c : Nat} (lt : c < fresh) : Learnt φ fresh [φ c] ([c], []) :=
  ⟨by simp [extend_old lt], Facts.hold_nil⟩

theorem Val.facts_hold {ψ : Nat → Val} {v : Val} {c : Nat} (here : ψ c = v) : (v.facts c).Hold ψ := by
  refine hold_append ?_ ?_
  all_goals
    split
    · rename_i n e
      rintro x m; rcases List.mem_singleton.mp m with rfl
      intro n' e'; simp only [here, e, Option.some.injEq] at e'; subst e'
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact Facts.hold_nil

private theorem learn_const {v : Val} : Learnt φ fresh [v] ([fresh], v.facts fresh) := by
  have here : extend φ fresh [v] fresh = v := extend_new (j := 0) rfl
  exact ⟨by simp [here], Val.facts_hold here⟩

private theorem learn_build (facts : fs.Hold φ) {x y : Nat} :
    Learnt φ fresh [.cons (φ x) (.cons (φ y) .nil)]
      ([fresh], ranged .low fresh (fs.low x) ++ ranged .high fresh (fs.low y)) := by
  have here : extend φ fresh [.cons (φ x) (.cons (φ y) .nil)] fresh =
      .cons (φ x) (.cons (φ y) .nil) := extend_new (j := 0) rfl
  refine ⟨by simp [here], hold_append (ranged_low fun n e => ?_) (ranged_high fun n e => ?_)⟩
  · rw [here] at e
    refine Facts.low_sound facts ?_
    unfold Val.first at e; split at e
    · rename_i eq; cases eq
    · rename_i eq; injection eq with e1 _; rw [e1]; exact e
    · cases e
  · rw [here] at e
    refine Facts.low_sound facts ?_
    unfold Val.second at e; split at e
    · rename_i eq; injection eq with _ e1; injection e1 with e1 _; rw [e1]; exact e
    · cases e

private theorem learn_limbs (facts : fs.Hold φ) {c lo hi : Nat} (eq : φ c = .wide lo hi) :
    Learnt φ fresh [.word lo, .word hi]
      ([fresh, fresh + 1], ranged .low fresh (fs.low c) ++ ranged .low (fresh + 1) (fs.high c)) := by
  have e0 : extend φ fresh [.word lo, .word hi] fresh = .word lo := extend_new (j := 0) rfl
  have e1 : extend φ fresh [.word lo, .word hi] (fresh + 1) = .word hi := extend_new (j := 1) rfl
  refine ⟨by simp [e0, e1], hold_append (ranged_low fun n e => ?_) (ranged_low fun n e => ?_)⟩
  · rw [e0] at e; cases e
    exact Facts.low_sound facts (by rw [eq]; rfl)
  · rw [e1] at e; cases e
    exact Facts.high_sound facts (by rw [eq]; rfl)

private theorem learn_zero {c : Nat} (lt : c < fresh) (z : ∀ n, (φ c).first = some n → n = 0) :
    Learnt φ fresh [] ([], [(c, .low 0 0)]) := by
  refine ⟨rfl, ?_⟩
  rintro x m; rcases List.mem_singleton.mp m with rfl
  intro n e
  rw [extend_old lt] at e
  exact ⟨Nat.zero_le _, Nat.le_of_eq (z n e)⟩

private theorem learn_wide_zero {c : Nat} (lt : c < fresh) (eq : φ c = .wide 0 0) :
    Learnt φ fresh [] ([], [(c, .low 0 0), (c, .high 0 0)]) := by
  refine ⟨rfl, ?_⟩
  rintro x m
  rcases List.mem_cons.mp m with rfl | m
  · intro n e
    rw [extend_old lt, eq] at e
    cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rcases List.mem_singleton.mp m with rfl
    intro n e
    rw [extend_old lt, eq] at e
    cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem learn_check (facts : fs.Hold φ)
    (below : ∀ x ∈ fs, x.1 < fresh ∧ x.2.below fresh = true) {rc g x y hi lo : Nat}
    (lt : rc < fresh) (e : φ g = .due x y hi lo) (ok : x * y = hi * wordBound + lo ∧ lo < wordBound) :
    Learnt φ fresh [φ rc] ([rc], fs.filterMap fun
      | (c, .settles q m) => if c = g then some (q, .high 0 m) else none
      | _ => none) := by
  refine ⟨by simp [extend_old lt], ?_⟩
  rintro z m
  obtain ⟨⟨c, f⟩, mem, eq⟩ := List.mem_filterMap.mp m
  cases f with
  | settles q m' =>
    simp only at eq
    split at eq
    · cases eq
      rename_i gg; subst gg
      obtain ⟨_, bl⟩ := below _ mem
      simp only [Fact.below, decide_eq_true_eq] at bl
      intro n e'
      rw [extend_old bl] at e'
      exact ⟨Nat.zero_le _, facts _ mem _ _ _ _ e ok.1 ok.2 n e'⟩
    · cases eq
  | _ => cases eq

/-- The largest numerator over the smallest divisor bounds the high limb of the quotient. -/
private theorem quotient_high {n d q r top bottom q0 q1 : Nat} (total : n = q * d + r) (less : r < d)
    (up : n ≤ top) (down : bottom ≤ d) (split : q = pack q0 q1) :
    q1 ≤ top / max 1 bottom / wordBound := by
  have a : q ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have b : n / d ≤ top / max 1 bottom := Nat.div_le_div up (by omega) (by omega)
  refine (Nat.le_div_iff_mul_le (show 0 < wordBound by decide)).mpr ?_
  refine Nat.le_trans ?_ (Nat.le_trans a b)
  rw [split]; unfold pack wordBound; omega

private theorem bounded {r : Nat × Option Nat} {n : Nat} (h : Within r n) (lt : n < wordBound) :
    n ≤ r.2.getD (wordBound - 1) := by
  obtain ⟨a, _ | b⟩ := r
  · simp only [Option.getD_none]; omega
  · exact h.2 _ rfl

private theorem learn_div (facts : fs.Hold φ) {rc x y n0 n1 d0 d1 q0 q1 r0 r1 hi lo : Nat}
    (lt : rc < fresh) (ex : φ x = .wide n0 n1) (ey : φ y = .wide d0 d1) (a0 : n0 < wordBound)
    (a1 : n1 < wordBound) (b0 : d0 < wordBound) (c0 : r0 < wordBound) (less : pack r0 r1 < pack d0 d1)
    (claim : q0 * d0 = hi * wordBound + lo ∧ lo < wordBound →
      pack n0 n1 = pack q0 q1 * pack d0 d1 + pack r0 r1) :
    Learnt φ fresh [φ rc, .wide q0 q1, .wide r0 r1, .due q0 d0 hi lo]
      ([rc, fresh + 1, fresh + 2, fresh + 3], (fresh + 3, .settles (fresh + 1)
        (pack ((fs.low x).2.getD (wordBound - 1)) ((fs.high x).2.getD (wordBound - 1)) /
          max 1 (pack (fs.low y).1 (fs.high y).1) / wordBound)) ::
        reduced (fresh + 2) (fs.low y).2 (fs.high y).2) := by
  have eq1 : extend φ fresh [φ rc, .wide q0 q1, .wide r0 r1, .due q0 d0 hi lo] (fresh + 1) =
      .wide q0 q1 := extend_new (j := 1) rfl
  have eq2 : extend φ fresh [φ rc, .wide q0 q1, .wide r0 r1, .due q0 d0 hi lo] (fresh + 2) =
      .wide r0 r1 := extend_new (j := 2) rfl
  have eq3 : extend φ fresh [φ rc, .wide q0 q1, .wide r0 r1, .due q0 d0 hi lo] (fresh + 3) =
      .due q0 d0 hi lo := extend_new (j := 3) rfl
  refine ⟨by simp only [List.map_cons, List.map_nil, extend_old lt, eq1, eq2, eq3], ?_⟩
  have m0' := (Facts.low_sound facts (c := y) (by rw [ey]; rfl)).2
  have m1' := (Facts.high_sound facts (c := y) (by rw [ey]; rfl)).2
  have top : r1 ≤ d1 ∧ (d1 = 0 → r0 ≤ d0) := by unfold pack wordBound at *; omega
  have rest : Facts.Hold (extend φ fresh [φ rc, .wide q0 q1, .wide r0 r1, .due q0 d0 hi lo])
      (reduced (fresh + 2) (fs.low y).2 (fs.high y).2) := by
    unfold reduced
    have high {k : Nat} (h : d1 ≤ k) : (Fact.high 0 k).Holds
        (extend φ fresh [φ rc, .wide q0 q1, .wide r0 r1, .due q0 d0 hi lo])
        (extend φ fresh [φ rc, .wide q0 q1, .wide r0 r1, .due q0 d0 hi lo] (fresh + 2)) := by
      intro n e; rw [eq2] at e; cases e; exact ⟨Nat.zero_le _, by omega⟩
    split
    · rename_i k e0 e1
      have z := m1' 0 e1
      have w := m0' k e0
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · intro n e; rw [eq2] at e; cases e; exact ⟨Nat.zero_le _, by omega⟩
      · rcases List.mem_singleton.mp m with rfl; exact high z
    · rename_i k e1 _
      rintro x m; rcases List.mem_singleton.mp m with rfl; exact high (m1' _ e1)
    · exact Facts.hold_nil
  intro z m
  rcases List.mem_cons.mp m with rfl | m
  case inr => exact rest z m
  intro x' y' hi' lo' e ok small n e'
  simp only [eq3, Val.due.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  simp only [eq1, Val.second, Option.some.injEq] at e'
  subst e'
  have n0' := bounded (Facts.low_sound facts (c := x) (by rw [ex]; rfl)) a0
  have n1' := bounded (Facts.high_sound facts (c := x) (by rw [ex]; rfl)) a1
  have m0 := (Facts.low_sound facts (c := y) (by rw [ey]; rfl)).1
  have m1 := (Facts.high_sound facts (c := y) (by rw [ey]; rfl)).1
  exact quotient_high (claim ⟨ok, small⟩) less
    (Nat.add_le_add n0' (Nat.mul_le_mul_left _ n1')) (Nat.add_le_add m0 (Nat.mul_le_mul_left _ m1)) rfl

private theorem learn_sum (facts : fs.Hold φ) {rc x y m n : Nat} (lt : rc < fresh)
    (ex : φ x = .word m) (ey : φ y = .word n) (a : m < wordBound) (c : n < wordBound) (b : Nat)
    (hb : b = if m + n < wordBound then 0 else 1) :
    Learnt φ fresh [φ rc, .word ((m + n) % wordBound)]
      ([rc, fresh + 1], summed (fresh + 1) b (fs.low x) (fs.low y)) := by
  have e1 : extend φ fresh [φ rc, .word ((m + n) % wordBound)] (fresh + 1) =
      .word ((m + n) % wordBound) := extend_new (j := 1) rfl
  refine ⟨by simp only [List.map_cons, List.map_nil, extend_old lt, e1], ?_⟩
  have h := Facts.low_sound facts (c := x) (n := m) (by rw [ex]; rfl)
  have g := Facts.low_sound facts (c := y) (n := n) (by rw [ey]; rfl)
  unfold summed
  split
  · rename_i l u l' u' e e'
    rw [e] at h; rw [e'] at g
    have h1 := h.1; have h2 := h.2 _ rfl; have g1 := g.1; have g2 := g.2 _ rfl
    simp only at h1 h2 g1 g2
    rintro z k; rcases List.mem_singleton.mp k with rfl
    subst hb
    by_cases z : m + n < wordBound
    · simp only [z, ite_true]
      intro w e2; rw [e1] at e2; cases e2
      rw [Nat.mod_eq_of_lt z]; omega
    · simp only [z, ite_false, Nat.one_ne_zero]
      intro w e2; rw [e1] at e2; cases e2
      exact ⟨Nat.zero_le _, by unfold wordBound at *; omega⟩
  · exact Facts.hold_nil

private theorem is_sum {v w z : Val} (h : Op.run .addOver [v, w, z] = some (b, outs)) :
    ∃ m n, w = .word m ∧ z = .word n ∧ m < wordBound ∧ n < wordBound ∧
      b = (if m + n < wordBound then 0 else 1) ∧ outs = [v, .word ((m + n) % wordBound)] := by
  cases w <;> cases z <;> first | (cases h; done) | skip
  simp only [Op.run] at h
  split at h
  · rename_i lt; cases h; exact ⟨_, _, rfl, rfl, lt.1, lt.2, rfl, rfl⟩
  · cases h

private theorem is_zero {v : Val} (h : Op.run .isZero [v] = some (b, outs)) :
    (b = 0 ∧ outs = [] ∧ v = .word 0) ∨ (b = 1 ∧ outs = [v]) := by
  cases v with
  | word a =>
    simp only [Op.run] at h
    split at h
    · split at h
      · rename_i z; cases h; exact .inl ⟨rfl, rfl, by rw [z]⟩
      · cases h; exact .inr ⟨rfl, rfl⟩
    · cases h
  | _ => cases h

private theorem is_wide_zero {v : Val} (h : Op.run .wideZero [v] = some (b, outs)) :
    (b = 0 ∧ outs = [] ∧ v = .wide 0 0) ∨ (b = 1 ∧ outs = [v]) := by
  simp only [Op.run, Option.map_eq_some_iff] at h
  obtain ⟨l, g, h⟩ := h
  split at h
  · rename_i z; subst z; cases h; exact .inl ⟨rfl, rfl, (Val.limbs_iff.mp g).1⟩
  · cases h; exact .inr ⟨rfl, rfl⟩

private theorem is_checked {v w : Val} (h : Op.run .mulCheck [v, w] = some (b, outs)) :
    outs = [v] ∧ ∃ x y hi lo, w = .due x y hi lo ∧ x * y = hi * wordBound + lo ∧ lo < wordBound := by
  cases w with
  | due x y hi lo =>
    simp only [Op.run] at h
    split at h
    · rename_i ok; cases h; exact ⟨rfl, _, _, _, _, rfl, ok⟩
    · cases h
  | _ => cases h

/-- **What `learn` adds is true**, whatever the prover supplied. The new values agree with the old
ones on the old classes. -/
theorem Op.learn_sound {op : Op} {cs : List Nat} {n : Nat}
    (facts : fs.Hold φ) (small : ∀ c ∈ cs, c < fresh)
    (below : ∀ x ∈ fs, x.1 < fresh ∧ x.2.below fresh = true)
    (h : op.accept (cs.map φ) b outs) (len : outs.length = n) :
    (op.learn cs fs fresh b n).1.map (extend φ fresh outs) = outs ∧
      (op.learn cs fs fresh b n).2.Hold (extend φ fresh outs) := by
  subst len
  have one {c : Nat} (m : c ∈ cs) : c < fresh := small c m
  unfold learn
  split
  · cases h; exact same_class (one (by simp))
  · cases h; exact same_class (one (by simp))
  · rcases is_zero h with ⟨no, _⟩ | ⟨_, rfl⟩
    · cases no
    · exact same_class (one (by simp))
  · rcases is_wide_zero h with ⟨no, _⟩ | ⟨_, rfl⟩
    · cases no
    · exact same_class (one (by simp))
  · rename_i c
    cases h
    exact ⟨by simp only [List.map_cons, List.map_nil, extend_old (one (c := c) (by simp))], Facts.hold_nil⟩
  · cases h; exact learn_const
  · cases h; exact learn_build facts
  · obtain ⟨⟨lo, hi⟩, l, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact learn_limbs facts (Val.limbs_iff.mp l).1
  · rcases is_zero h with ⟨_, rfl, e⟩ | ⟨no, _⟩
    · exact learn_zero (one (by simp)) (by rw [e]; rintro n ⟨⟩; rfl)
    · cases no
  · rcases is_wide_zero h with ⟨_, rfl, e⟩ | ⟨no, _⟩
    · exact learn_wide_zero (one (by simp)) e
    · cases no
  · obtain ⟨rfl, x, y, hi, lo, e, ok⟩ := is_checked h
    exact learn_check facts below (one (by simp)) e ok
  · obtain ⟨m, n, ex, ey, a, c, hb, rfl⟩ := is_sum h
    exact learn_sum facts (one (by simp)) ex ey a c _ hb
  · obtain ⟨rc', n0, n1, d0, d1, q0, q1, r0, r1, hi, lo, eq, a0, a1, b0, _, _, _, c0, _, less, _, rfl,
      claim⟩ := h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
    obtain ⟨rfl, ex, ey⟩ := eq
    exact learn_div facts (one (by simp)) ex ey a0 a1 b0 c0 less claim
  · exact ⟨fresh_classes, Facts.hold_nil⟩

end HairyCairoSpec.Improve
