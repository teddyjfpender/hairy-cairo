import HairyCairoSpec.SourceSierra.Term

/-!
# Deciding facts

Four questions about a path: is a term not negative, is its residue zero, is its residue not zero,
and is the path impossible. The search in the first half is untrusted. It solves a linear program
over the monomials of the facts, and it may fail or be wrong. The answers in the second half check a
certificate, and only they have theorems. So `false` means "not shown" and never "shown false".
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open Lean.Grind.CommRing (Poly Mon Power)

namespace Search

/-- Coefficients by monomial, and the constant. -/
structure Row where
  /-- Coefficients of the monomials that are not constant. -/
  coeffs : List (Mon × Int)
  /-- The constant. -/
  const : Int

/-- The normal form as a row. -/
def row : Poly → Row
  | .num k => ⟨[], k⟩
  | .add k m p => let r := row p; ⟨(m, k) :: r.coeffs, r.const⟩

/-- A coefficient. -/
def Row.at (r : Row) (m : Mon) : Int := (r.coeffs.find? (·.1 == m)).elim 0 (·.2)

/-- Adds a monomial to a key. -/
def mark (s : Nat) : Mon → Nat
  | .unit => (s * 1000003 + 1) % 2 ^ 40
  | .mult p m => mark ((s * 1000003 + 64 * p.x + p.k + 2) % 2 ^ 40) m

/-- The same number for rows with the same monomials. Most comparisons of two rows end with it. -/
def Row.key (r : Row) : Nat := r.coeffs.foldl (fun s c => mark s c.1) 0

/-- The product of several variables. -/
def nonlinear : Mon → Bool
  | .mult ⟨_, 1⟩ .unit => false
  | _ => true

/-- A linear system in tableau form: rows with the right-hand side last. -/
abbrev Tab := Array (Array Rat)

/-- `x - c * y`, without a search for common divisors if the three are whole. -/
def less (x c y : Rat) : Rat :=
  if y.num = 0 then x else
  if x.den = 1 && c.den = 1 && y.den = 1 then ((x.num - c.num * y.num : Int) : Rat) else x - c * y

/-- `r - c * h`, where `c` is the entry of `r` in column `j`. -/
def clear (h : Array Rat) (j : Nat) (r : Array Rat) : Array Rat :=
  let c := r.getD j 0
  if c = 0 then r else Array.zipWith (fun x y => less x c y) r h

/-- The row divided by its entry in column `j`. -/
def unit (r : Array Rat) (j : Nat) : Array Rat :=
  let p := r.getD j 1
  if p = 1 then r else r.map fun x => if x = 0 then x else x / p

/-- Solves for the columns `free`, whose factors may be negative. Returns the solved columns with their
rows, and the rows that are left. -/
def solveFree : List Nat → Tab → List (Nat × Array Rat) → List (Nat × Array Rat) × Tab
  | [], t, done => (done, t)
  | j :: js, t, done =>
    let weight := fun (r : Array Rat) => r.foldl (fun s x => if x = 0 then s else s + 1) 0
    let best := (List.range t.size).foldl (init := (none : Option (Nat × Nat))) fun b i =>
      let r := t.getD i #[]
      if r.getD j 0 = 0 then b else
        let k := weight r
        if b.all (k < ·.1) then some (k, i) else b
    match best with
    | none => solveFree js t done
    | some (_, i) =>
      let h := unit (t.getD i #[]) j
      let others := ((List.range t.size).filter (· ≠ i)).toArray.map fun k => clear h j (t.getD k #[])
      solveFree js others ((j, h) :: done.map fun d => (d.1, clear h j d.2))

/-- Removes columns that must be zero, because all entries of a row with right-hand side zero have one
sign. `none` says that there is no solution. -/
def prune (n : Nat) : Nat → List Nat → Tab → Option (List Nat × Tab)
  | 0, cols, t => some (cols, t)
  | fuel + 1, cols, t =>
    let t := t.map fun r => if r.getD n 0 < 0 then r.map (- ·) else r
    let sign := fun (r : Array Rat) => cols.foldl (init := (false, false)) fun s j =>
      let x := r.getD j 0
      (s.1 || decide (0 < x), s.2 || decide (x < 0))
    let signs := t.map fun r => (sign r, decide (r.getD n 0 = 0), r)
    if signs.any fun s => !s.1.1 && !s.2.1 then none else
    let dead := signs.filter fun s => s.2.1 && (!s.1.1 || !s.1.2)
    if dead.isEmpty then some (cols, t) else
      prune n fuel (cols.filter fun j => dead.all fun s => s.2.2.getD j 0 = 0)
        ((signs.filter fun s => !(s.2.1 && (!s.1.1 || !s.1.2))).map (·.2.2))

/-- Phase one of the simplex method with Bland's rule. The columns are `cols`; a basis entry from `n` on is
artificial. -/
def simplex (n : Nat) (cols : List Nat) : Nat → Tab → Array Nat → Option (Tab × Array Nat)
  | 0, _, _ => none
  | fuel + 1, t, basis =>
    let open_ := (List.range t.size).filter fun i => decide (n ≤ basis.getD i 0)
    if open_.all fun i => (t.getD i #[]).getD n 0 = 0 then some (t, basis) else
    let gain := fun j => open_.foldl (init := (0 : Rat)) fun s i =>
      let x := (t.getD i #[]).getD j 0
      if x.num = 0 then s else s + x
    match cols.find? fun j => decide (0 < gain j) with
    | none => none
    | some j =>
      let best := (List.range t.size).foldl (init := (none : Option (Rat × Nat × Nat))) fun b i =>
        let r := t.getD i #[]
        let a := r.getD j 0
        if 0 < a then
          let q := r.getD n 0 / a
          let v := basis.getD i 0
          match b with
          | none => some (q, v, i)
          | some (q', v', _) => if q < q' || (q == q' && v < v') then some (q, v, i) else b
        else b
      match best with
      | none => none
      | some (_, _, i) =>
        let h := unit (t.getD i #[]) j
        simplex n cols fuel ((t.map (clear h j)).setIfInBounds i h) (basis.setIfInBounds i j)

/-- Nonnegative factors `x` with `sum x_j * rows_j = goal`. The constant may be smaller. Of the rows with the
same coefficients only the strongest counts. Two rows that are negatives of each other act as one row with
any factor. -/
def combine (all : Array Row) (goal : Row) : Option (List Rat × Rat) :=
  let keys := all.map Row.key
  let kept := (List.range all.size).filter fun i => match all[i]? with
    | some a =>
      let key := a.key
      !(List.range all.size).any fun j => keys.getD j 0 == key && i != j && all[j]?.any fun b =>
        (decide (b.const < a.const) || b.const == a.const && decide (j < i)) && b.coeffs == a.coeffs
    | none => false
  let rows := (kept.filterMap (all[·]?)).toArray
  let keys := rows.map Row.key
  let monos := (rows.foldl (fun ms r => ms ++ r.coeffs.map (·.1)) (goal.coeffs.map (·.1))).eraseDups
  let n := rows.size + 1
  let line := fun (g : Row → Int) (slack : Rat) =>
    (rows.map fun r => ((g r : Int) : Rat)) ++ #[slack, ((g goal : Int) : Rat)]
  let table := (monos.map fun m => line (·.at m) 0).toArray.push (line (·.const) 1)
  let opposite := fun (a b : Row) => a.const == - b.const && a.coeffs.length == b.coeffs.length &&
    (a.coeffs.zip b.coeffs).all fun (x, y) => x.2 == - y.2 && x.1 == y.1
  let pairs := (List.range rows.size).filterMap fun i => match rows[i]? with
    | some a => if a.coeffs.isEmpty then none else
        let key := keys.getD i 0
        ((List.range rows.size).find? fun j => keys.getD j 0 == key && rows[j]?.any (opposite a)).bind fun j =>
          if i < j then some (i, j) else none
    | none => none
  let (solved, rest) := solveFree (pairs.map (·.1)) table []
  let cols := (List.range n).filter fun j => !pairs.any fun p => p.1 = j || p.2 = j
  match prune n 40 cols rest with
  | none => none
  | some (cols, rest) =>
    match simplex n cols 400 rest ((List.range rest.size).map (n + ·)).toArray with
    | none => none
    | some (t, basis) =>
      let base := (Array.range n).map fun j =>
        match (List.range t.size).find? fun i => basis.getD i 0 == j with
        | some i => (t.getD i #[]).getD n 0
        | none => 0
      let free := solved.map fun (j, r) =>
        (j, cols.foldl (fun s k => less s (r.getD k 0) (base.getD k 0)) (r.getD n 0))
      let value := fun j => match pairs.find? fun p => p.1 = j || p.2 = j with
        | some (a, _) => let x := (free.lookup a).getD 0
          if a = j then (if 0 < x then x else 0) else if x < 0 then -x else 0
        | none => base.getD j 0
      some ((List.range all.size).map fun i => ((kept.idxOf? i).map value).getD 0, base.getD rows.size 0)

/-- The facts that share monomials with the goal, directly or through other facts. -/
def reach : Nat → List (Nat × Row) → List Mon → List (Nat × Row)
  | 0, rows, _ => rows
  | fuel + 1, rows, ms =>
    let hit := rows.filter fun r => r.2.coeffs.any fun c => ms.contains c.1
    let ms' := (ms ++ hit.flatMap fun r => r.2.coeffs.map (·.1)).eraseDups
    if ms'.length = ms.length then hit else reach fuel rows ms'

/-- The variables of a monomial. -/
def vars : Mon → List Nat
  | .unit => []
  | .mult p m => p.x :: vars m

/-- Turns rational factors into a certificate. -/
def cert (names : List (List Nat)) : List Rat × Rat → Cert
  | (xs, slack) =>
    let den := (slack :: xs).foldl (fun d x => Nat.lcm d x.den) 1
    { scale := den - 1
      slack := (slack * den).num.toNat
      prods := (xs.zip names).filterMap fun (x, is) =>
        if x = 0 then none else some ((x * den).num.toNat, is) }

/-- Facts that share no monomial with the others in groups of their own. -/
def groups : Nat → List (Nat × Row) → List (List (Nat × Row))
  | 0, rows => [rows]
  | _, [] => []
  | fuel + 1, r :: rows =>
    let own := reach 8 (r :: rows) (r.2.coeffs.map (·.1))
    let rest := rows.filter fun x => !own.any (·.1 == x.1)
    own :: groups fuel rest

/-- Looks for a certificate from the rows `near`. The second attempt, if `deep`, also multiplies facts about
the variables of a product. It leaves out a fact with many products that the goal does not have, such as the
division of a wide number, because the search would be large and is hardly ever needed. -/
def attempt (deep : Bool) (fs : List Fact) (rows near : List (Nat × Row)) (goal : Row) : Option Cert :=
  let ones := near.map fun r => ([r.1], r.2)
  match combine (ones.map (·.2)).toArray goal with
  | some x => some (cert (ones.map (·.1)) x)
  | none =>
    if !deep then none else
    let light := near.filter fun r => decide (r.2.coeffs.length ≤ 6) || r.2.coeffs.any fun c =>
      nonlinear c.1 && goal.coeffs.any (·.1 == c.1)
    let near := if goal.coeffs.isEmpty then light else reach 8 light (goal.coeffs.map (·.1))
    let hard := ((goal :: near.map (·.2)).flatMap fun r => r.coeffs.map (·.1)).filter nonlinear
    if hard.isEmpty then none else
    let xs := (hard.flatMap vars).eraseDups
    let close := rows.filter fun r => r.2.coeffs.any fun c => (vars c.1).any xs.contains
    let terms : List (Nat × Term) := close.filterMap fun r => match fs[r.1]? with
      | some (Fact.nonneg f) => some (r.1, f)
      | _ => none
    let single := near ++ close.filter fun r => !near.any (·.1 == r.1)
    let monos := ((goal :: single.map (·.2)).flatMap fun r => r.coeffs.map (·.1)).eraseDups
    -- The first monomial of a product is the product of the first monomials, so it cannot cancel.
    let first := fun (t : Term) => match t.toPoly with
      | .add _ m _ => m
      | .num _ => .unit
    let terms := terms.map fun a => (a.1, a.2, first a.2)
    let pairs := terms.flatMap fun (i, a, ma) => terms.filterMap fun (j, b, mb) =>
      if i ≤ j && monos.contains (ma.mul mb) then
        let r := row (Lean.Grind.CommRing.Expr.mul a b).toPoly
        if r.coeffs.all fun c => monos.contains c.1 then some ([i, j], r) else none
      else none
    let rows := single.map (fun r => ([r.1], r.2)) ++ pairs
    (combine (rows.map (·.2)).toArray goal).map (cert (rows.map (·.1)))

/-- The facts with their positions. -/
def rowsOf (fs : List Fact) : List (Nat × Row) := fs.zipIdx.filterMap fun
  | (.nonneg f, i) => some (i, row f.toPoly)
  | _ => none

/-- Looks for a certificate that a term is not negative. -/
def bound (fs : List Fact) (t : Term) (deep : Bool := true) : Option Cert :=
  let goal := row t.toPoly
  if goal.coeffs.isEmpty && decide (0 ≤ goal.const) then some { slack := goal.const.toNat } else
  let rows := rowsOf fs
  match rows.find? fun r => r.2.coeffs == goal.coeffs && decide (r.2.const ≤ goal.const) with
  | some (i, r) => some { slack := (goal.const - r.const).toNat, prods := [(1, [i])] }
  | none => attempt deep fs rows (reach 8 rows (goal.coeffs.map (·.1))) goal

/-- Looks for a contradiction. A constant fact that is false gives it at once. Otherwise it comes
from one group, because no factor connects two groups. -/
def contradiction (fs : List Fact) : Option Cert :=
  let rows := rowsOf fs
  match rows.find? fun r => r.2.coeffs.isEmpty && decide (r.2.const < 0) with
  | some (i, r) => some { scale := (-r.const - 1).toNat, prods := [(1, [i])] }
  | none =>
    let open_ := rows.filter fun r => !r.2.coeffs.isEmpty
    (groups open_.length open_).findSome? fun near => attempt true fs rows near ⟨[], -1⟩

/-- A monomial as a term. -/
def ofMon : Mon → Term
  | .unit => .num 1
  | .mult ⟨x, 1⟩ .unit => .var x
  | .mult ⟨x, k⟩ m => .mul (.pow (.var x) k) (ofMon m)

/-- A polynomial with every coefficient divided by the prime, if that is exact. -/
def dividePrime : Poly → Option Term
  | .num k => if k % PRIME = 0 then some (.num (k / PRIME)) else none
  | .add k m p =>
    if k % PRIME = 0 then (dividePrime p).map (.add (.mul (.num (k / PRIME)) (ofMon m))) else none

/-- Is `z = m * y` up to a multiple of the prime? -/
def related (z y : Term) (m : Int) : Bool :=
  match dividePrime (Lean.Grind.CommRing.Expr.sub z (.mul (.num m) y)).toPoly with
  | some k => residue z y k m
  | none => false

end Search

/-! ## Checked answers -/

variable {w : World} {fs : List Fact} {t : Term}

/-- `0 ≤ t` is shown. -/
def atLeast (fs : List Fact) (t : Term) : Bool :=
  match Search.bound fs t with
  | some c => proves fs t c
  | none => false

theorem atLeast_sound (h : Holds w fs) (ok : atLeast fs t = true) : 0 ≤ t.eval w := by
  unfold atLeast at ok
  split at ok
  · exact proves_sound h ok
  · cases ok

/-- The facts contradict one another. -/
def refuted (fs : List Fact) : Bool :=
  fs.any (fun
    | .same t => match (t.toPoly : Poly) with
      | .num c => Term.same t (.num c) && decide (c % PRIME ≠ 0)
      | _ => false
    | .differ t => Search.related t (.num 0) 0
    | _ => false) ||
  match Search.contradiction fs with
  | some c => proves fs (.num (-1)) c
  | none => false

theorem related_sound {z y : Term} {m : Int} (ok : Search.related z y m = true)
    (h : Felt.ofInt (y.eval w) = 0) : Felt.ofInt (z.eval w) = 0 := by
  unfold Search.related at ok
  split at ok
  · exact residue_sound ok h
  · cases ok

theorem refuted_sound (ok : refuted fs = true) : ¬ Holds w fs := by
  intro h
  simp only [refuted, Bool.or_eq_true, List.any_eq_true] at ok
  rcases ok with ⟨f, mem, ok⟩ | ok
  · have own := h f mem
    split at ok
    · split at ok
      · next t c _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        have e := Term.same_sound ok.1 w
        simp only [Fact.holds, e, Term.eval] at own
        exact ok.2 (Int.emod_eq_zero_of_dvd (ofInt_zero_iff.mp own))
      · cases ok
    · exact own (related_sound ok (by simp only [Term.eval]; rfl))
    · cases ok
  · split at ok
    · exact absurd_sound ok h
    · cases ok

/-- The residue of `t` is zero by itself or by one fact. This is the fast part of `vanishes`. -/
def sameResidue (fs : List Fact) (t : Term) : Bool :=
  Search.related t (.num 0) 0 ||
  fs.any (fun
    | .same y => Search.related t y 1 || Search.related t y (-1)
    | _ => false)

theorem sameResidue_sound (h : Holds w fs) (ok : sameResidue fs t = true) :
    Felt.ofInt (t.eval w) = 0 := by
  simp only [sameResidue, Bool.or_eq_true, List.any_eq_true] at ok
  rcases ok with ok | ⟨f, mem, ok⟩
  · exact related_sound ok (by simp only [Term.eval]; rfl)
  · have own := h f mem
    split at ok
    · rcases (Bool.or_eq_true _ _ |>.mp ok) with ok | ok <;> exact related_sound ok own
    · cases ok

/-- The residue of `t` is shown to be zero. -/
def vanishes (fs : List Fact) (t : Term) : Bool :=
  sameResidue fs t || (atLeast fs t && atLeast fs (.neg t))

theorem vanishes_sound (h : Holds w fs) (ok : vanishes fs t = true) :
    Felt.ofInt (t.eval w) = 0 := by
  simp only [vanishes, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with ok | ⟨a, b⟩
  · exact sameResidue_sound h ok
  · have a := atLeast_sound h a
    have b := atLeast_sound h b
    simp only [Term.eval] at b
    rw [show t.eval w = 0 by omega]; rfl

/-- The prime, as a term. -/
abbrev primeTerm : Term := .num (PRIME : Nat)

/-- The residue of `t` is shown not to be zero. -/
def apart (fs : List Fact) (t : Term) : Bool :=
  fs.any (fun
    | .differ y => Search.related y t 1 || Search.related y t (-1)
    | _ => false) ||
  (atLeast fs (.sub t (.num 1)) && atLeast fs (.sub (.sub primeTerm t) (.num 1))) ||
  (atLeast fs (.sub (.neg t) (.num 1)) && atLeast fs (.sub (.add primeTerm t) (.num 1)))

theorem apart_sound (h : Holds w fs) (ok : apart fs t = true) : Felt.ofInt (t.eval w) ≠ 0 := by
  intro z
  simp only [apart, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at ok
  rcases ok with (⟨f, mem, ok⟩ | ⟨a, b⟩) | ⟨a, b⟩
  · have own := h f mem
    split at ok
    · rcases (Bool.or_eq_true _ _ |>.mp ok) with ok | ok <;> exact own (related_sound ok z)
    · cases ok
  all_goals
    have a := atLeast_sound h a
    have b := atLeast_sound h b
    simp only [Term.eval] at a b
    have := small z (by omega) (by omega)
    omega

/-- `t` is shown to be a canonical residue. -/
def canonical (fs : List Fact) (t : Term) : Bool :=
  atLeast fs t && atLeast fs (.sub (.sub primeTerm t) (.num 1))

theorem canonical_sound (h : Holds w fs) (ok : canonical fs t = true) :
    0 ≤ t.eval w ∧ ((Felt.ofInt (t.eval w)).val : Int) = t.eval w := by
  simp only [canonical, Bool.and_eq_true] at ok
  have a := atLeast_sound h ok.1
  have b := atLeast_sound h ok.2
  simp only [Term.eval] at b
  exact ⟨a, by rw [Felt.val_ofInt_of_nonneg a (by omega)]; omega⟩

/-! ## What a test teaches

The arithmetic works with bounds, so a test on a residue is turned into bounds where the facts allow
it. -/

/-- Facts from a residue that is zero. -/
def zeroFacts (fs : List Fact) (t : Term) : List Fact :=
  if atLeast fs (.sub (.sub primeTerm t) (.num 1)) && atLeast fs (.sub (.add primeTerm t) (.num 1))
  then [.same t, .nonneg t, .nonneg (.neg t)] else [.same t]

/-- Facts from a residue that is not zero. -/
def apartFacts (fs : List Fact) (t : Term) : List Fact :=
  .differ t :: ((if atLeast fs t then [.nonneg (.sub t (.num 1))] else []) ++
    if atLeast fs (.neg t) then [.nonneg (.sub (.neg t) (.num 1))] else [])

theorem zeroFacts_sound (h : Holds w fs) (z : Felt.ofInt (t.eval w) = 0) :
    Holds w (zeroFacts fs t) := by
  unfold zeroFacts
  split
  · next ok =>
    simp only [Bool.and_eq_true] at ok
    have a := atLeast_sound h ok.1
    have b := atLeast_sound h ok.2
    simp only [Term.eval] at a b
    have e := small z (by omega) (by omega)
    intro f m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp only [Fact.holds, Term.eval, e]
    all_goals first | rfl | decide
  · intro f m
    cases List.mem_singleton.mp m; exact z

theorem apartFacts_sound (h : Holds w fs) (z : Felt.ofInt (t.eval w) ≠ 0) :
    Holds w (apartFacts fs t) := by
  have no : t.eval w ≠ 0 := fun e => z (by rw [e]; rfl)
  intro f m
  simp only [apartFacts, List.mem_cons, List.mem_append] at m
  rcases m with rfl | m | m
  · exact z
  all_goals
    split at m
    · next ok =>
      cases List.mem_singleton.mp m
      have := atLeast_sound h ok
      simp only [Fact.holds, Term.eval] at this ⊢; omega
    · cases m

/-- A fact with the bounds that follow from it. -/
def Fact.learn (fs : List Fact) : Fact → List Fact
  | .nonneg t => [.nonneg t]
  | .same t => zeroFacts fs t
  | .differ t => apartFacts fs t

theorem Fact.learn_sound (h : Holds w fs) {f : Fact} (k : f.holds w) : Holds w (f.learn fs) := by
  cases f with
  | nonneg t => intro f m; cases List.mem_singleton.mp m; exact k
  | same t => exact zeroFacts_sound h k
  | differ t => exact apartFacts_sound h k

/-! ## Controls -/

private def x : Term := .var 0
private def y : Term := .var 1
private def word : List Fact :=
  [.nonneg x, .nonneg (.sub (.num (2 ^ 32 - 1)) x), .nonneg y, .nonneg (.sub (.num (2 ^ 32 - 1)) y)]

/-- A product of two words fits in twice the width, and not in one bit less. -/
example : atLeast word (.sub (.num (2 ^ 64 - 1)) (.mul x y)) = true ∧
    atLeast word (.sub (.num (2 ^ 63 - 1)) (.mul x y)) = false := by decide +kernel

/-- An ordinary sum is a residue, a difference is not, and a comparison refutes its negation. -/
example : canonical word (.add x y) = true ∧ canonical word (.sub x y) = false ∧
    refuted word = false ∧
    refuted (.nonneg (.sub x y) :: .nonneg (.sub (.sub y x) (.num 1)) :: word) = true := by
  decide +kernel

/-- Residues: `x - y` vanishes with `y - x`, a nonzero word is apart, and a word alone is not. -/
example : vanishes [.same (.sub y x)] (.sub x y) = true ∧ vanishes word (.sub x y) = false ∧
    vanishes [] (.num (PRIME : Nat)) = true ∧ apart word x = false ∧
    apart (.nonneg (.sub x (.num 1)) :: word) x = true := by decide +kernel

end HairyCairoSpec.SourceSierra
