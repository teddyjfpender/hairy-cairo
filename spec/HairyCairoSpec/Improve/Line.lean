import HairyCairoSpec.Improve.Region

/-!
# Straight lines with the same outcome

`Line.run` follows a few statements without gas and host requests, and writes the value of each
variable as a term over the classes at the start. It goes through a call if the call returns before
the line ends, and through a branch if the terms decide it. A term without classes is computed. So a
call on constants has known results. `Line.crosses` proves that the program does what the terms say. Two straight lines that need the same types and give the same
terms can replace each other (`Move.line`).

A `u256` division by a constant and the check of its claim count as one statement. In between only
drops are allowed, because a dishonest prover may hold any quotient there. The same holds for a
`u128` product and its check, which are one statement too. The value is written as
the long division by one limb at a time, so a program that divides that way gives the same terms.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Row Listing Lts)
open HairyCairoSpec.Opt.Limbs (pack)

/-! ## Terms with known bounds -/

/-- Upper bounds of the limbs of a value, 2 for the value as a number. -/
abbrev Caps := Nat → Nat → Option Nat

/-- The bounds are true. -/
def Caps.Hold (ρ : Actuals) (cap : Caps) : Prop :=
  (∀ i j m, cap i (min j 1) = some m → (ρ.at i).limb j ≤ m) ∧
    ∀ i m, cap i 2 = some m → (ρ.at i).num ≤ m

/-- An upper bound of a term. -/
def Tm.max (cap : Caps) : Tm → Option Nat
  | .limb i j => some (min (wordBound - 1) ((cap i (min j 1)).getD (wordBound - 1)))
  | .raw i => cap i 2
  | .lit n => some n
  | .add a b => match a.max cap, b.max cap with
    | some m, some n => some (m + n)
    | _, _ => none
  | .mul a b => match a.max cap, b.max cap with
    | some m, some n => some (m * n)
    | _, _ => none
  | .sub a _ | .and a _ => a.max cap
  | .div a b => (a.max cap).map fun m => match b with | .lit c => m / c | _ => m
  | .mod a b => match b with
    | .lit (c + 1) => some (min c ((a.max cap).getD c))
    | _ => a.max cap
  | .xor .. | .or .. => none

theorem Val.limb_lt (v : Val) (j : Nat) : v.limb j < wordBound := by
  unfold limb; split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem Tm.max_sound {ρ : Actuals} {cap : Caps} (h : cap.Hold ρ) : ∀ {t : Tm} {m : Nat},
    t.max cap = some m → t.eval ρ ≤ m
  | .limb i j, m, e => by
    have a := Val.limb_lt (ρ.at i) j
    simp only [max, Option.some.injEq] at e
    subst e
    refine Nat.le_min.mpr ⟨by simp only [eval]; omega, ?_⟩
    cases c : cap i (min j 1) with
    | none => simp only [eval, Option.getD_none]; omega
    | some n => exact h.1 _ _ _ c
  | .raw i, m, e => h.2 _ _ e
  | .lit n, m, e => by cases e; exact Nat.le_refl _
  | .add a b, m, e => by
    simp only [max] at e
    split at e
    · rename_i x y; cases e; exact Nat.add_le_add (max_sound h x) (max_sound h y)
    · cases e
  | .mul a b, m, e => by
    simp only [max] at e
    split at e
    · rename_i x y; cases e; exact Nat.mul_le_mul (max_sound h x) (max_sound h y)
    · cases e
  | .sub a b, m, e => Nat.le_trans (Nat.sub_le _ _) (max_sound h (t := a) e)
  | .and a b, m, e => Nat.le_trans Nat.and_le_left (max_sound h (t := a) e)
  | .div a b, m, e => by
    obtain ⟨n, hn, e⟩ := Option.map_eq_some_iff.mp e
    have := max_sound h hn
    split at e
    · subst e; exact Nat.div_le_div_right this
    · subst e; exact Nat.le_trans (Nat.div_le_self _ _) this
  | .mod a b, m, e => by
    simp only [max] at e
    split at e
    · rename_i c
      cases e
      have l : (Tm.mod a (.lit (c + 1))).eval ρ ≤ c := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
      refine Nat.le_min.mpr ⟨l, ?_⟩
      cases x : a.max cap with
      | none => exact l
      | some n => exact Nat.le_trans (Nat.mod_le _ _) (max_sound h x)
    · exact Nat.le_trans (Nat.mod_le _ _) (max_sound h (t := a) e)
  | .xor .., _, e | .or .., _, e => by cases e

/-- The term is below `n`. -/
def Tm.under (cap : Caps) (t : Tm) (n : Nat) : Bool := match t.max cap with
  | some m => m < n
  | none => false

theorem Tm.under_sound {ρ : Actuals} {cap : Caps} (h : cap.Hold ρ) {t : Tm} {n : Nat}
    (e : t.under cap n = true) : t.eval ρ < n := by
  unfold under at e
  split at e
  · rename_i m x
    exact Nat.lt_of_le_of_lt (max_sound h x) (by simpa using e)
  · cases e

/-- The simpler form of one operation. -/
def Tm.fold (cap : Caps) : Tm → Tm
  | .add a b => if a = .lit 0 then b else if b = .lit 0 then a else .add a b
  | .mul a b => if a = .lit 1 then b else if b = .lit 1 then a else .mul a b
  | .div a b => if b = .lit 1 then a else .div a b
  | .mod a b => match b with
    | .lit n => if a.under cap n then a else .mod a b
    | _ => .mod a b
  | .and a b => match b with
    | .lit m => if m + 1 = 2 ^ (m + 1).log2 then .mod a (.lit (m + 1)) else .and a b
    | _ => .and a b
  | t => t

/-- Zero if the bounds say so. -/
def Tm.zero (cap : Caps) (t : Tm) : Tm := if t.max cap = some 0 then .lit 0 else t

/-- A simpler term with the same value. -/
def Tm.tidy (cap : Caps) : Tm → Tm
  | .add a b => (Tm.fold cap (.add (a.tidy cap) (b.tidy cap))).zero cap
  | .sub a b => (Tm.sub (a.tidy cap) (b.tidy cap)).zero cap
  | .mul a b => (Tm.fold cap (.mul (a.tidy cap) (b.tidy cap))).zero cap
  | .div a b => (Tm.fold cap (.div (a.tidy cap) (b.tidy cap))).zero cap
  | .mod a b => ((Tm.fold cap (.mod (a.tidy cap) (b.tidy cap))).zero cap)
  | .and a b => (((Tm.fold cap (.and (a.tidy cap) (b.tidy cap))).fold cap).zero cap)
  | .xor a b => .xor (a.tidy cap) (b.tidy cap)
  | .or a b => .or (a.tidy cap) (b.tidy cap)
  | t => t.zero cap

section Tidy

variable {ρ : Actuals} {cap : Caps} (h : cap.Hold ρ)
include h

theorem Tm.fold_eval (t : Tm) : (t.fold cap).eval ρ = t.eval ρ := by
  unfold fold
  split
  · split
    · rename_i a; subst a; simp [eval]
    · split
      · rename_i a; subst a; simp [eval]
      · rfl
  · split
    · rename_i a; subst a; simp [eval]
    · split
      · rename_i a; subst a; simp [eval]
      · rfl
  · split
    · rename_i a; subst a; simp [eval]
    · rfl
  · split
    · split
      · rename_i u; exact (Nat.mod_eq_of_lt (under_sound h u)).symm
      · rfl
    · rfl
  · split
    · rename_i a _ m
      split
      · rename_i e
        have := Nat.and_two_pow_sub_one_eq_mod (a.eval ρ) (m + 1).log2
        rw [← e, Nat.add_sub_cancel] at this
        exact this.symm
      · rfl
    · rfl
  · rfl

theorem Tm.zero_eval (t : Tm) : (t.zero cap).eval ρ = t.eval ρ := by
  unfold zero; split
  · rename_i z; exact (Nat.le_zero.mp (max_sound h z)).symm
  · rfl

theorem Tm.tidy_eval : ∀ t : Tm, (t.tidy cap).eval ρ = t.eval ρ
  | .add a b | .mul a b | .div a b | .mod a b => by
    simp only [tidy, zero_eval h, fold_eval h, eval, tidy_eval a, tidy_eval b]
  | .and a b => by simp only [tidy, zero_eval h, fold_eval h, eval, tidy_eval a, tidy_eval b]
  | .sub a b => by simp only [tidy, zero_eval h, eval, tidy_eval a, tidy_eval b]
  | .xor a b | .or a b => by simp only [tidy, eval, tidy_eval a, tidy_eval b]
  | .limb .. | .raw _ | .lit _ => zero_eval h _

end Tidy

/-- The value of a term without classes. -/
def Tm.value : Tm → Option Nat
  | .lit n => some n
  | .add a b => do return (← a.value) + (← b.value)
  | .sub a b => do return (← a.value) - (← b.value)
  | .mul a b => do return (← a.value) * (← b.value)
  | .div a b => do return (← a.value) / (← b.value)
  | .mod a b => do return (← a.value) % (← b.value)
  | .and a b => do return (← a.value) &&& (← b.value)
  | .xor a b => do return (← a.value) ^^^ (← b.value)
  | .or a b => do return (← a.value) ||| (← b.value)
  | .limb .. | .raw _ => none

theorem Tm.value_eval (ρ : Actuals) : ∀ {t : Tm} {n : Nat}, t.value = some n → t.eval ρ = n
  | .lit _, _, h => by cases h; rfl
  | .add a b, _, h | .sub a b, _, h | .mul a b, _, h | .div a b, _, h | .mod a b, _, h
  | .and a b, _, h | .xor a b, _, h | .or a b, _, h => by
    simp only [value, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    cases h; simp only [eval, value_eval ρ hx, value_eval ρ hy]
  | .limb .., _, h | .raw _, _, h => by cases h

/-- A value whose terms without classes are numbers. -/
def Sv.compute : Sv → Sv
  | .word t => match t.value with
    | some n => .word (.lit n)
    | none => .word t
  | .cons x y => .cons x.compute y.compute
  | .variant i x => .variant i x.compute
  | s => s

theorem Sv.compute_eval (ρ : Actuals) : ∀ s : Sv, s.compute.eval ρ = s.eval ρ
  | .word t => by
    simp only [compute]; split
    · rename_i h; simp only [eval, Tm.eval, Tm.value_eval ρ h]
    · rfl
  | .cons x y => by simp only [compute, eval, compute_eval ρ x, compute_eval ρ y]
  | .variant i x => by simp only [compute, eval, compute_eval ρ x]
  | .param _ | .nil | .due .. => rfl

theorem Sv.map_compute (ρ : Actuals) (xs : List Sv) :
    (xs.map Sv.compute).map (·.eval ρ) = xs.map (·.eval ρ) := by
  simp [Function.comp_def, compute_eval]

/-- Whether `x < y`, if both are numbers or the bounds tell. -/
def Tm.less (cap : Caps) (x y : Tm) : Option Bool :=
  match y.value with
  | none => none
  | some n => match x.value with
    | some m => some (m < n)
    | none => if x.under cap n then some true else none

theorem Tm.less_sound {ρ : Actuals} {cap : Caps} (h : cap.Hold ρ) {x y : Tm} {b : Bool}
    (e : x.less cap y = some b) : b = decide (x.eval ρ < y.eval ρ) := by
  unfold less at e
  split at e
  · cases e
  · rename_i n hy
    rw [value_eval ρ hy]
    split at e
    · rename_i m hx
      rw [value_eval ρ hx]; cases e; rfl
    · split at e
      · rename_i u; cases e; exact (decide_eq_true (under_sound h u)).symm
      · cases e

/-! ## Operations -/

/-- A type that a value has to have, or the program is stuck. -/
inductive Need where
  /-- Class `i` holds a `u256`. -/
  | wide (i : Nat)
  /-- Class `i` holds a number. -/
  | word (i : Nat)
deriving DecidableEq, Repr

/-- Whether it has it. -/
def Need.met (ρ : Actuals) : Need → Bool
  | .wide i => (ρ.at i).limbs.isSome
  | .word i => ρ.at i matches .word _

/-- The number that a value is, and what that needs. -/
def Sv.number (cap : Caps) : Sv → Option (List Need × Tm)
  | .word t => some ([], t)
  | .param i => some ([.word i], (Tm.raw i).tidy cap)
  | _ => none

/-- The limbs of a `u256`, and what that needs. -/
def Sv.halves (cap : Caps) : Sv → Option (List Need × Tm × Tm)
  | .param i => some ([.wide i], (Tm.limb i 0).tidy cap, (Tm.limb i 1).tidy cap)
  | .cons (.word a) (.cons (.word b) .nil) =>
    if a.under cap wordBound && b.under cap wordBound then some ([], a, b) else none
  | _ => none

/-- The first `n` members of a struct that has exactly `n`. -/
def Sv.members : Nat → Sv → Option (List Sv)
  | 0, .nil => some []
  | n + 1, .cons x xs => (xs.members n).map (x :: ·)
  | _, _ => none

theorem Sv.members_eval (ρ : Actuals) : ∀ {n : Nat} {x : Sv} {ys : List Sv}, x.members n = some ys →
    (x.eval ρ).members n = some (ys.map (·.eval ρ))
  | 0, .nil, _, h => by cases h; rfl
  | n + 1, .cons x xs, _, h => by
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [eval, Val.members, members_eval ρ hz, Option.map_some, List.map_cons]
  | 0, .cons .., _, h | 0, .param _, _, h | 0, .word _, _, h | 0, .variant .., _, h | 0, .due .., _, h
  | n + 1, .nil, _, h | n + 1, .param _, _, h | n + 1, .word _, _, h | n + 1, .variant .., _, h
  | n + 1, .due .., _, h => by cases h

/-- The results of an operation with one branch, and what it needs. -/
def Op.line (cap : Caps) (op : Op) (xs : List Sv) : Option (List Need × List Sv) :=
  match op, xs with
  | .feltAdd, [x, y] => do
    let (n, a) ← x.number cap
    let (n', b) ← y.number cap
    return (n ++ n', [.word ((Tm.mod (.add a b) (.lit PRIME)).tidy cap)])
  | .feltMul, [x, y] => do
    let (n, a) ← x.number cap
    let (n', b) ← y.number cap
    return (n ++ n', [.word ((Tm.mod (.mul a b) (.lit PRIME)).tidy cap)])
  | .divRem, [rc, x, .word (.lit d)] => do
    let (n, a) ← x.number cap
    if d = 0 then none else
      return (n, [rc, .word ((Tm.div a (.lit d)).tidy cap), .word ((Tm.mod a (.lit d)).tidy cap)])
  | .bits, [bw, x, y] => do
    let (n, a) ← x.number cap
    let (n', b) ← y.number cap
    if a.under cap wordBound && b.under cap wordBound then
      return (n ++ n', [bw, .word ((Tm.and a b).tidy cap), .word ((Tm.xor a b).tidy cap),
        .word ((Tm.or a b).tidy cap)]) else none
  | .limbs, [x] => do
    let (n, a, b) ← x.halves cap
    return (n, [.word a, .word b])
  | .split k, [x] => (x.members k).map ([], ·)
  | op, xs => match op.sym xs with
    | some (.go 0 outs) => some ([], outs)
    | _ => none

section Ops

variable {ρ : Actuals} {cap : Caps} (h : cap.Hold ρ)
include h

theorem Sv.number_sound {x : Sv} {n : List Need} {a : Tm} (e : x.number cap = some (n, a)) :
    ((∀ d ∈ n, d.met ρ = true) → x.eval ρ = .word (a.eval ρ)) ∧
      ((¬ ∀ d ∈ n, d.met ρ = true) → ∀ m, x.eval ρ ≠ .word m) := by
  unfold number at e
  split at e
  · cases e; exact ⟨fun _ => rfl, fun no => (no nofun).elim⟩
  · rename_i i
    cases e
    simp only [List.mem_singleton, forall_eq, Need.met, Tm.tidy_eval h, Sv.eval, Tm.eval]
    cases ρ.at i <;> simp [Val.num]
  · cases e

theorem Sv.halves_sound {x : Sv} {n : List Need} {a b : Tm} (e : x.halves cap = some (n, a, b)) :
    (x.eval ρ).limbs = if ∀ d ∈ n, d.met ρ = true then some (a.eval ρ, b.eval ρ) else none := by
  unfold halves at e
  split at e
  · rename_i i
    cases e
    simp only [List.mem_singleton, forall_eq, Need.met, Tm.tidy_eval h, Sv.eval, Tm.eval]
    cases hl : (ρ.at i).limbs with
    | none => rfl
    | some l =>
      obtain ⟨lo, hi⟩ := l
      obtain ⟨eq, a, b⟩ := Val.limbs_iff.mp hl
      simp [eq, Val.limb, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
  · split at e
    · rename_i u
      cases e
      simp only [Bool.and_eq_true] at u
      simp only [List.not_mem_nil, false_implies, implies_true, ite_true]
      exact Val.limbs_iff.mpr ⟨rfl, Tm.under_sound h u.1, Tm.under_sound h u.2⟩
    · cases e
  · cases e

omit h in
private theorem all_append {n n' : List Need} : (∀ d ∈ n ++ n', d.met ρ = true) ↔
    (∀ d ∈ n, d.met ρ = true) ∧ ∀ d ∈ n', d.met ρ = true := by
  simp only [List.mem_append, or_imp, forall_and]

/-- The operation succeeds with these results if the needs are met, and is stuck otherwise. -/
theorem Op.line_run {op : Op} {xs outs : List Sv} {n : List Need} (e : op.line cap xs = some (n, outs)) :
    op.run (xs.map (·.eval ρ)) = if ∀ d ∈ n, d.met ρ = true then some (0, outs.map (·.eval ρ)) else none := by
  unfold line at e
  split at e
  · rename_i x y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨n1, a⟩, h1, ⟨n2, b⟩, h2, e⟩ := e
    cases e
    obtain ⟨p1, q1⟩ := Sv.number_sound h h1
    obtain ⟨p2, q2⟩ := Sv.number_sound h h2
    rw [ite_congr (propext all_append) (fun _ => rfl) (fun _ => rfl)]
    by_cases c1 : ∀ d ∈ n1, d.met ρ = true
    · by_cases c2 : ∀ d ∈ n2, d.met ρ = true
      · rw [ite_eq_left ⟨c1, c2⟩]
        simp only [p1 c1, p2 c2, run, Sv.eval, Tm.tidy_eval h, Tm.eval, List.map_cons, List.map_nil]
      · have := q2 c2
        simp only [c2, and_false, ite_false, List.map_cons, List.map_nil, p1 c1]
        cases hy : y.eval ρ <;> first | rfl | exact (this _ hy).elim
    · have := q1 c1
      simp only [c1, false_and, ite_false, List.map_cons, List.map_nil]
      cases hx : x.eval ρ <;> first | rfl | exact (this _ hx).elim
  · rename_i x y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨n1, a⟩, h1, ⟨n2, b⟩, h2, e⟩ := e
    cases e
    obtain ⟨p1, q1⟩ := Sv.number_sound h h1
    obtain ⟨p2, q2⟩ := Sv.number_sound h h2
    rw [ite_congr (propext all_append) (fun _ => rfl) (fun _ => rfl)]
    by_cases c1 : ∀ d ∈ n1, d.met ρ = true
    · by_cases c2 : ∀ d ∈ n2, d.met ρ = true
      · rw [ite_eq_left ⟨c1, c2⟩]
        simp only [p1 c1, p2 c2, run, Sv.eval, Tm.tidy_eval h, Tm.eval, List.map_cons, List.map_nil]
      · have := q2 c2
        simp only [c2, and_false, ite_false, List.map_cons, List.map_nil, p1 c1]
        cases hy : y.eval ρ <;> first | rfl | exact (this _ hy).elim
    · have := q1 c1
      simp only [c1, false_and, ite_false, List.map_cons, List.map_nil]
      cases hx : x.eval ρ <;> first | rfl | exact (this _ hx).elim
  · rename_i rc x d
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨n1, a⟩, h1, e⟩ := e
    split at e
    · cases e
    · rename_i pos
      cases e
      obtain ⟨p1, q1⟩ := Sv.number_sound h h1
      by_cases c1 : ∀ d ∈ n1, d.met ρ = true
      · rw [ite_eq_left c1]
        simp only [List.map_cons, List.map_nil, p1 c1, run, Sv.eval, Tm.eval, pos, ite_false,
          Tm.tidy_eval h]
      · rw [ite_eq_right c1]
        have := q1 c1
        simp only [List.map_cons, List.map_nil]
        cases hx : x.eval ρ <;> first | rfl | exact (this _ hx).elim
  · rename_i bw x y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨n1, a⟩, h1, ⟨n2, b⟩, h2, e⟩ := e
    split at e
    · rename_i u
      cases e
      simp only [Bool.and_eq_true] at u
      obtain ⟨p1, q1⟩ := Sv.number_sound h h1
      obtain ⟨p2, q2⟩ := Sv.number_sound h h2
      rw [ite_congr (propext all_append) (fun _ => rfl) (fun _ => rfl)]
      by_cases c1 : ∀ d ∈ n1, d.met ρ = true
      · by_cases c2 : ∀ d ∈ n2, d.met ρ = true
        · rw [ite_eq_left ⟨c1, c2⟩]
          simp only [p1 c1, p2 c2, run, Sv.eval, Tm.tidy_eval h, Tm.eval, List.map_cons,
            List.map_nil, Tm.under_sound h u.1, Tm.under_sound h u.2, and_self, ite_true]
        · have := q2 c2
          simp only [c2, and_false, ite_false, List.map_cons, List.map_nil, p1 c1]
          cases hy : y.eval ρ <;> first | rfl | exact (this _ hy).elim
      · have := q1 c1
        simp only [c1, false_and, ite_false, List.map_cons, List.map_nil]
        cases hx : x.eval ρ <;> first | rfl | exact (this _ hx).elim
    · cases e
  · rename_i x
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨n1, a, b⟩, h1, e⟩ := e
    cases e
    simp only [run, List.map_cons, List.map_nil, Sv.halves_sound h h1]
    split <;> rfl
  · obtain ⟨ys, hy, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    simp only [run, List.map_cons, List.map_nil, Sv.members_eval ρ hy, Option.map_some,
      List.not_mem_nil, false_implies, implies_true, ite_true]
  · split at e
    · rename_i o hs
      cases e
      rw [Op.sym_run ρ hs]
      simp [Out.eval]
    · cases e

end Ops

/-- The branch that an operation takes and its results, if the terms decide the branch. -/
def Op.choice (cap : Caps) (op : Op) (xs : List Sv) : Option (Nat × List Sv) :=
  match op.sym xs with
  | some (.go b outs) => some (b, outs)
  | some (.fork x y yes no) => (x.less cap y).map fun t => if t then yes else no
  | _ => none

theorem Op.choice_run {ρ : Actuals} {cap : Caps} (h : cap.Hold ρ) {op : Op} {xs outs : List Sv}
    {b : Nat} (e : op.choice cap xs = some (b, outs)) :
    op.run (xs.map (·.eval ρ)) = some (b, outs.map (·.eval ρ)) ∧
      op.act = .pure (fun vs b outs => op.run vs = some (b, outs)) op.run id := by
  unfold choice at e
  split at e
  · rename_i hs
    cases e
    exact ⟨Op.sym_run ρ hs, Op.sym_accept hs⟩
  · rename_i x y yes no hs
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp e
    refine ⟨?_, Op.sym_accept hs⟩
    rw [Op.sym_run ρ hs]
    have := Tm.less_sound h ht
    subst this
    by_cases c : x.eval ρ < y.eval ρ
    · simp only [c, decide_true, ite_true] at e
      subst e; simp only [Out.eval, c, ite_true]
    · simp only [c, decide_false, Bool.false_eq_true, ite_false] at e
      subst e; simp only [Out.eval, c, ite_false]
  · cases e

/-- These operations leave the prover no choice. -/
theorem Op.line_act {cap : Caps} {op : Op} {xs outs : List Sv} {n : List Need}
    (e : op.line cap xs = some (n, outs)) :
    op.act = .pure (fun vs b outs => op.run vs = some (b, outs)) op.run id := by
  cases op <;> first | rfl | (simp [line, sym] at e)

/-! ## Division by a constant -/

/-- Quotient and remainder of a `u256` by the constant `c`, limb by limb. The divisor is one limb,
or a multiple of `2^128`. -/
def longDivision (cap : Caps) (n0 n1 : Tm) (c : Nat) : Option (Tm × Tm × Tm × Tm) :=
  if c = 0 then none
  else if c % wordBound = 0 then
    some ((Tm.div n1 (.lit (c / wordBound))).tidy cap, .lit 0, n0,
      (Tm.mod n1 (.lit (c / wordBound))).tidy cap)
  else if c < wordBound then
    let t := Tm.add (.mul (.mod n1 (.lit c)) (.lit wordBound)) n0
    some ((Tm.div t (.lit c)).tidy cap, (Tm.div n1 (.lit c)).tidy cap,
      (Tm.mod t (.lit c)).tidy cap, .lit 0)
  else none

private theorem pack_inj {a b c d : Nat} (h : pack a b = pack c d) (ha : a < wordBound)
    (hc : c < wordBound) : a = c ∧ b = d := by
  unfold pack at h
  change a + wordBound * b = c + wordBound * d at h
  unfold wordBound at *; omega

theorem longDivision_sound {ρ : Actuals} {cap : Caps} (h : cap.Hold ρ) {n0 n1 q0 q1 r0 r1 : Tm} {c : Nat}
    (e : longDivision cap n0 n1 c = some (q0, q1, r0, r1)) (a0 : n0.eval ρ < wordBound)
    (a1 : n1.eval ρ < wordBound) : c ≠ 0 ∧ q0.eval ρ < wordBound ∧ q1.eval ρ < wordBound ∧
      r0.eval ρ < wordBound ∧ r1.eval ρ < wordBound ∧
      pack (q0.eval ρ) (q1.eval ρ) = pack (n0.eval ρ) (n1.eval ρ) / c ∧
      pack (r0.eval ρ) (r1.eval ρ) = pack (n0.eval ρ) (n1.eval ρ) % c := by
  unfold longDivision at e
  split at e
  · cases e
  rename_i pos
  refine ⟨pos, ?_⟩
  split at e
  · rename_i high
    cases e
    simp only [Tm.tidy_eval h, Tm.eval]
    generalize n0.eval ρ = x at *
    generalize n1.eval ρ = y at *
    have hc : c = wordBound * (c / wordBound) := by
      have := Nat.div_add_mod c wordBound; omega
    generalize c / wordBound = d at *
    subst hc
    have dp : 0 < d := Nat.pos_of_ne_zero fun z => pos (by rw [z]; rfl)
    have q : pack x y / (wordBound * d) = y / d := by
      rw [← Nat.div_div_eq_div_mul]
      congr 1
      change (x + wordBound * y) / wordBound = y
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt a0, Nat.zero_add]
    refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a1, by decide, a0,
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) a1, ?_, ?_⟩
    · rw [q]; rfl
    · rw [Nat.mod_mul]
      change x + wordBound * (y % d) = (x + wordBound * y) % wordBound + _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a0]
      congr 3
      change y = (x + wordBound * y) / wordBound
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt a0, Nat.zero_add]
  · split at e
    · rename_i lt
      cases e
      simp only [Tm.tidy_eval h, Tm.eval]
      generalize n0.eval ρ = x at *
      generalize n1.eval ρ = y at *
      have cp : 0 < c := Nat.pos_of_ne_zero pos
      have r := Nat.mod_lt y cp
      have eq := Nat.div_add_mod y c
      have total : pack x y = (y % c * wordBound + x) + c * (wordBound * (y / c)) := by
        change x + wordBound * y = _
        calc x + wordBound * y = x + wordBound * (c * (y / c) + y % c) := by rw [eq]
          _ = _ := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm wordBound (y % c)]; omega
      have small : y % c * wordBound + x < c * wordBound := by
        have : (y % c + 1) * wordBound ≤ c * wordBound := Nat.mul_le_mul_right _ r
        rw [Nat.add_mul] at this; omega
      have q : (y % c * wordBound + x) / c < wordBound := Nat.div_lt_of_lt_mul small
      refine ⟨q, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a1,
        Nat.lt_trans (Nat.mod_lt _ cp) lt, by decide, ?_, ?_⟩
      · rw [total, Nat.add_mul_div_left _ _ cp]; rfl
      · rw [total, Nat.add_mul_mod_self_left]
        change _ + wordBound * 0 = _
        rw [Nat.mul_zero, Nat.add_zero]
    · cases e

/-! ## The walk -/

/-- A place, the values of the variables, and what was needed on the way. -/
structure Line where
  /-- Statement. -/
  pc : Nat
  /-- Values of variables. -/
  env : Vars
  /-- Needs of all operations so far. -/
  needs : List Need

/-- The symbolic `u256`. -/
abbrev Sv.wide (lo hi : Tm) : Sv := .cons (.word lo) (.cons (.word hi) .nil)

variable (ops : Nat → Option Op) (p : Listing)

/-- Drops, and then the check of the claim `g` with the cursor `a`, whose value is `rc`. -/
def settle (a g : Nat) (rc : Sv) : Nat → Nat → Vars → Option (Nat × Vars)
  | 0, _, _ => none
  | fuel + 1, pc, env => match p.rows[pc]? with
    | some (.op lib _ [x] [(t, [])]) =>
      if ops lib = some .drop ∧ x ≠ a ∧ x ≠ g ∧ (env.find? x).isSome
      then settle a g rc fuel t (env.drop [x]) else none
    | some (.op lib _ [x, y] [(t, [b])]) =>
      if ops lib = some .mulCheck ∧ x = a ∧ y = g then some (t, (env.drop [a, g]).setAll [b] [rc])
      else none
    | _ => none

/-- One statement. -/
def Line.step (cap : Caps) (l : Line) : Option Line :=
  match p.rows[l.pc]? with
  | some (.skip to) => some { l with pc := to }
  | some (.op lib _ args [(t, xs)]) => match ops lib, l.env.get args with
    | some .wideDiv, some [rc, n, .cons (.word (.lit d0)) (.cons (.word (.lit d1)) .nil)] =>
      match xs with
      | [a, q, r, g] => do
        let (ns, n0, n1) ← n.halves cap
        let (q0, q1, r0, r1) ← longDivision cap n0 n1 (pack d0 d1)
        if d0 < wordBound ∧ d1 < wordBound ∧ [a, q, r, g].Nodup then do
          let (to, env) ← settle ops p a g rc 4 t ((l.env.drop args).setAll [a, q, r, g]
            [rc, .wide q0 q1, .wide r0 r1, .due q0 (.lit d0)])
          return ⟨to, env, ns ++ l.needs⟩
        else none
      | _ => none
    | some .mulClaim, some [.word a, .word b] =>
      match xs, p.rows[t]? with
      | [h, o, g], some (.op _ _ [c, _] _) =>
        if a.under cap wordBound ∧ b.under cap wordBound ∧ c ≠ h ∧ c ≠ o ∧ c ≠ g then do
          let rc ← (l.env.drop args).find? c
          let (to, env) ← settle ops p c g rc 1 t ((l.env.drop args).setAll [h, o, g]
            [(Sv.word (.div (.mul a b) .bound)).compute, (Sv.word (.mod (.mul a b) .bound)).compute,
              .due a b])
          return ⟨to, env, l.needs⟩
        else none
      | _, _ => none
    | some op, some vs => do
      let (ns, outs) ← op.line cap vs
      if outs.length = xs.length then
        return ⟨t, (l.env.drop args).setAll xs (outs.map Sv.compute), ns ++ l.needs⟩
      else none
    | _, _ => none
  | some (.op lib _ args brs) => match ops lib, l.env.get args with
    | some op, some vs => do
      let (b, outs) ← op.choice cap vs
      let (t, xs) ← brs[b]?
      if outs.length = xs.length then
        return ⟨t, (l.env.drop args).setAll xs (outs.map Sv.compute), l.needs⟩
      else none
    | _, _ => none
  | _ => none

/-- A caller that waits: where it goes on, its variables, and where the results go. -/
abbrev Waiting := Nat × Vars × List Nat

/-- A line inside the calls that it made. -/
structure Walk where
  /-- The running function. -/
  line : Line
  /-- Its callers since the start of the line, the last one first. -/
  callers : List Waiting

/-- One statement, a call or a return to a caller of the line. -/
def Walk.step (cap : Caps) (l : Walk) : Option Walk :=
  match p.rows[l.line.pc]? with
  | some (.call entry ps args xs) => match l.line.env.get args with
    | some vs => if vs.length = ps.length then
        some ⟨⟨entry, .ofList ps vs, l.line.needs⟩, (l.line.pc + 1, l.line.env.drop args, xs) :: l.callers⟩
      else none
    | none => none
  | some (.ret args) => match l.line.env.get args, l.callers with
    | some vs, (pc, saved, xs) :: k => if vs.length = xs.length then
        some ⟨⟨pc, saved.setAll xs vs, l.line.needs⟩, k⟩ else none
    | _, _ => none
  | _ => (l.line.step ops p cap).map (⟨·, l.callers⟩)

/-- `n` statements. -/
def Walk.run (cap : Caps) : Nat → Walk → Option Walk
  | 0, l => some l
  | n + 1, l => (l.step ops p cap).bind (Walk.run cap n)

/-- `n` statements of one function, and of the functions that it calls and that have returned. -/
def Line.run (cap : Caps) (n : Nat) (l : Line) : Option Line :=
  match Walk.run ops p cap n ⟨l, []⟩ with
  | some ⟨l, []⟩ => some l
  | _ => none

/-! ## Soundness -/

theorem find_setAll_not {xs : List Nat} {v : Nat} (h : v ∉ xs) :
    ∀ {vs : List Val} {e : Refine.Env Val}, (e.setAll xs vs).find? v = e.find? v := by
  induction xs with
  | nil => intro vs e; simp [Refine.Env.setAll]
  | cons x xs ih =>
    intro vs e
    simp only [List.mem_cons, not_or] at h
    cases vs with
    | nil => simp [Refine.Env.setAll]
    | cons a vs => rw [Refine.Env.setAll, ih h.2, Refine.Env.find?_set]; simp [h.1]

theorem find_setAll {xs : List Nat} (nodup : xs.Nodup) : ∀ {vs : List Val} {e : Refine.Env Val}
    {i x : Nat}, vs.length = xs.length → xs[i]? = some x → (e.setAll xs vs).find? x = vs[i]? := by
  induction xs with
  | nil => intro _ _ _ _ _ h; cases h
  | cons y xs ih =>
    intro vs e i x len h
    obtain ⟨no, nodup⟩ := List.nodup_cons.mp nodup
    cases vs with
    | nil => cases len
    | cons a vs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        rw [Refine.Env.setAll, find_setAll_not no, Refine.Env.find?_set]; simp
      | succ i => exact ih nodup (by simpa using len) (by simpa using h)

/-- The variables have the values that the terms say. -/
def Rep (ρ : Actuals) (env : Vars) (e : Refine.Env Val) : Prop :=
  ∀ x s, env.find? x = some s → e.find? x = some (s.eval ρ)

section Rep

variable {ρ : Actuals} {env : Vars} {e : Refine.Env Val}

theorem Rep.get (h : Rep ρ env e) : ∀ {xs : List Nat} {as : List Sv}, env.get xs = some as →
    e.get xs = some (as.map (·.eval ρ))
  | [], as, g => by cases g; rfl
  | x :: xs, as, g => by
    simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at g ⊢
    obtain ⟨a, ha, bs, hbs, eq⟩ := g
    cases eq
    exact ⟨_, h _ _ ha, _, h.get hbs, rfl⟩

theorem Rep.drop (h : Rep ρ env e) (xs : List Nat) : Rep ρ (env.drop xs) (e.drop xs) := by
  intro x s g
  rw [Refine.Env.find?_drop] at g ⊢
  split at g
  · cases g
  · rename_i c; simp only [c]; exact h x s g

theorem Rep.set (h : Rep ρ env e) : ∀ (xs : List Nat) (as : List Sv),
    Rep ρ (env.setAll xs as) (e.setAll xs (as.map (·.eval ρ))) := by
  intro xs
  induction xs generalizing env e with
  | nil => intro as; simpa [Refine.Env.setAll] using h
  | cons x xs ih =>
    intro as
    cases as with
    | nil => simpa [Refine.Env.setAll] using h
    | cons a as =>
      simp only [Refine.Env.setAll, List.map_cons]
      refine ih (fun y s g => ?_) as
      rw [Refine.Env.find?_set] at g ⊢
      split at g
      · rename_i c; cases g; simp [c]
      · rename_i c; simp only [c]; exact h y s g

end Rep

variable {ops p} {M : Model Val} {decode : List Val → Ending}

section Sound

variable {m : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat}
  {live : Bool} {E : State Val → Prop}

/-- What the reference prover shows for a division. -/
private theorem divided_run (v : Val) {x y d0 d1 q0 q1 r0 r1 : Nat} (b0 : d0 < wordBound)
    (b1 : d1 < wordBound) (a0 : x < wordBound) (a1 : y < wordBound) (pos : pack d0 d1 ≠ 0)
    (l0 : q0 < wordBound) (l2 : r0 < wordBound) (eq : pack q0 q1 = pack x y / pack d0 d1)
    (er : pack r0 r1 = pack x y % pack d0 d1) :
    Op.run .wideDiv [v, .wide x y, .wide d0 d1] = some (0, [v, .wide q0 q1, .wide r0 r1,
      .due q0 d0 (q0 * d0 / wordBound) (q0 * d0 % wordBound)]) := by
  have low (a b : Nat) (h : a < wordBound) : pack a b % wordBound = a ∧ pack a b / wordBound = b := by
    change (a + wordBound * b) % wordBound = a ∧ (a + wordBound * b) / wordBound = b
    unfold wordBound at *; omega
  have e1 := Val.limbs_iff.mpr ⟨rfl, a0, a1⟩
  have e2 := Val.limbs_iff.mpr ⟨rfl, b0, b1⟩
  simp only [Op.run, e1, e2, Option.bind_eq_bind, Option.bind_some, pos, ite_false, ← eq, ← er,
    (low _ _ l0).1, (low _ _ l0).2, (low _ _ l2).1, (low _ _ l2).2]

/-- What any prover shows for a division. A true claim fixes the results. -/
private theorem divided_accept {v : Val} {x y d0 d1 q0 q1 r0 r1 b : Nat} {outs : List Val}
    (eq : pack q0 q1 = pack x y / pack d0 d1)
    (er : pack r0 r1 = pack x y % pack d0 d1) (l0 : q0 < wordBound) (l2 : r0 < wordBound)
    (h : Op.accept .wideDiv [v, .wide x y, .wide d0 d1] b outs) :
    ∃ vq vr z hi lo, b = 0 ∧ outs = [v, vq, vr, .due z d0 hi lo] ∧
      (z * d0 = hi * wordBound + lo ∧ lo < wordBound →
        vq = .wide q0 q1 ∧ vr = .wide r0 r1 ∧ z = q0) := by
  obtain ⟨_, _, _, _, _, a, a', c, c', hi, lo, eqs, _, _, _, _, la, _, lc, _, less, rfl, rfl, sure⟩ := h
  cases eqs
  refine ⟨_, _, _, _, _, rfl, rfl, fun claim => ?_⟩
  have total := sure claim
  have pos : 0 < pack d0 d1 := Nat.lt_of_le_of_lt (Nat.zero_le _) less
  have q : pack a a' = pack q0 q1 := by
    rw [eq, total, Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt less, Nat.zero_add]
  have r : pack c c' = pack r0 r1 := by
    rw [er, total, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt less]
  obtain ⟨rfl, rfl⟩ := pack_inj q la l0
  obtain ⟨rfl, rfl⟩ := pack_inj r lc l2
  exact ⟨rfl, rfl, rfl⟩

/-- One silent move with one outcome, as a part of a span. -/
theorem Span.one {s t : State Val} (one : (values M decode m host price p).step s [] t)
    (only : ∀ e u, (values M decode m host price p).step s e u → e = [] ∧ u = t)
    (h : Span (values M decode m host price p) live E t) :
    Span (values M decode m host price p) live E s :=
  .move (fun _ fin => (values M decode m host price p).halted fin one) (fun _ => ⟨_, _, one⟩)
    (fun e u a => (only e u a).1) fun e u a => (only e u a).2 ▸ h

/-- An operation that leaves the prover no choice moves as `run` says, or is stuck. -/
theorem op_moves {pc lib site : Nat} {args : List Nat} {brs : List (Nat × List Nat)}
    {env : Refine.Env Val} {vs : List Val} {op : Op} {k : List (Frame Val)} {w : Wallet}
    (row : p.rows[pc]? = some (.op lib site args brs)) (hop : M lib = some op.act)
    (act : op.act = .pure (fun vs b outs => op.run vs = some (b, outs)) op.run id)
    (get : env.get args = some vs) :
    (∀ b outs t xs, op.run vs = some (b, outs) → brs[b]? = some (t, xs) → outs.length = xs.length →
      (values M decode m host price p).step ⟨pc, env, k, w⟩ [] ⟨t, (env.drop args).setAll xs outs, k, w⟩) ∧
    ∀ e u, (values M decode m host price p).step ⟨pc, env, k, w⟩ e u → ∃ b outs t xs,
      op.run vs = some (b, outs) ∧ brs[b]? = some (t, xs) ∧ e = [] ∧
        u = ⟨t, (env.drop args).setAll xs outs, k, w⟩ := by
  refine ⟨fun b outs t xs hr br len => .op row (hop.trans (congrArg some act)) get (.pure ?_) br len,
    fun e u a => ?_⟩
  · split <;> exact hr
  · cases a with
    | op row' hact get' does br len =>
      cases Option.some.inj (row.symm.trans row')
      rw [hop, act] at hact
      cases Option.some.inj hact
      cases Option.some.inj (get.symm.trans get')
      cases does with
      | pure h => exact ⟨_, _, _, _, by split at h <;> exact h, br, rfl, rfl⟩
    | call row' | ret row' | skip row' => cases row.symm.trans row'

/-- Drops and the check of a claim. Only a true claim passes, and then `right` gives the values. -/
theorem settle_sound (known : ∀ lib op, ops lib = some op → M lib = some op.act) {ρ : Actuals}
    {a g : Nat} {rc : Sv} (ne : a ≠ g) {x y hi lo : Nat} {k : List (Frame Val)} {w : Wallet} :
    ∀ {fuel pc : Nat} {env : Vars} {to : Nat} {env' : Vars},
      settle ops p a g rc fuel pc env = some (to, env') → ∀ {e : Refine.Env Val},
      e.find? a = some (rc.eval ρ) → e.find? g = some (.due x y hi lo) →
      (x * y = hi * wordBound + lo ∧ lo < wordBound → Rep ρ env e) →
      ((live = true → x * y = hi * wordBound + lo ∧ lo < wordBound) →
        (∀ e', Rep ρ env' e' → Span (values M decode m host price p) live E ⟨to, e', k, w⟩) →
        Span (values M decode m host price p) live E ⟨pc, e, k, w⟩) ∧
      (x * y = hi * wordBound + lo ∧ lo < wordBound → ∃ n e', Rep ρ env' e' ∧
        (values M decode m host price p).Steps n ⟨pc, e, k, w⟩ [] ⟨to, e', k, w⟩) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
  intro pc env to env' h e fa fg right
  unfold settle at h
  split at h
  · rename_i lib site z t row
    split at h
    · rename_i c
      obtain ⟨hop, za, zg, some_⟩ := c
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp some_
      have fa' : (e.drop [z]).find? a = some (rc.eval ρ) := by
        rw [Refine.Env.find?_drop]; simpa [Ne.symm za] using fa
      have fg' : (e.drop [z]).find? g = some (.due x y hi lo) := by
        rw [Refine.Env.find?_drop]; simpa [Ne.symm zg] using fg
      obtain ⟨spans, goes⟩ := ih h fa' fg' fun c => (right c).drop [z]
      have moves (v : Val) (hv : e.find? z = some v) := op_moves (decode := decode) (m := m) (host := host)
        (price := price) (env := e) (k := k) (w := w) row (known _ _ hop) rfl (vs := [v])
        (by simp only [Refine.Env.get, List.mapM_cons, hv]; rfl)
      constructor
      · intro l next
        refine .move (fun o ⟨_, _, no, _⟩ => by cases row.symm.trans no) (fun hl => ?_) ?_ ?_
        · exact ⟨_, _, (moves _ (right (l hl) _ _ hs)).1 0 [] t [] rfl rfl rfl⟩
        · intro _ _ st
          cases hv : e.find? z with
          | some v => obtain ⟨_, _, _, _, _, _, h, _⟩ := (moves v hv).2 _ _ st; exact h
          | none =>
            cases st with
            | op row' _ get' =>
              cases Option.some.inj (row.symm.trans row')
              simp [Refine.Env.get, hv] at get'
            | call row' | ret row' | skip row' => cases row.symm.trans row'
        · intro _ _ st
          cases hv : e.find? z with
          | some v =>
            obtain ⟨_, _, _, _, r1, r2, _, rfl⟩ := (moves v hv).2 _ _ st
            cases r1; cases r2
            exact spans l next
          | none =>
            cases st with
            | op row' _ get' =>
              cases Option.some.inj (row.symm.trans row')
              simp [Refine.Env.get, hv] at get'
            | call row' | ret row' | skip row' => cases row.symm.trans row'
      · intro c
        obtain ⟨n, e', rep, run⟩ := goes c
        exact ⟨n + 1, e', rep, by
          simpa using Lts.Steps.cons ((moves _ (right c _ _ hs)).1 0 [] t [] rfl rfl rfl) run⟩
    · cases h
  · rename_i lib site z z' t b row
    split at h
    · rename_i c
      obtain ⟨hop, rfl, rfl⟩ := c
      cases h
      have moves := op_moves (decode := decode) (m := m) (host := host)
        (price := price) (env := e) (k := k) (w := w) row (known _ _ hop) rfl (vs := [rc.eval ρ, .due x y hi lo])
        (by simp only [Refine.Env.get, List.mapM_cons, fa, fg]; rfl)
      have rep (c : x * y = hi * wordBound + lo ∧ lo < wordBound) :=
        ((right c).drop [z, z']).set [b] [rc]
      constructor
      · intro l next
        refine .move (fun o ⟨_, _, no, _⟩ => by cases row.symm.trans no) (fun hl => ?_) ?_ ?_
        · exact ⟨_, _, moves.1 0 [rc.eval ρ] _ _ (by simp [Op.run, l hl]) rfl rfl⟩
        · intro _ _ st
          obtain ⟨_, _, _, _, _, _, h, _⟩ := moves.2 _ _ st; exact h
        · intro _ _ st
          obtain ⟨_, _, _, _, r1, r2, _, rfl⟩ := moves.2 _ _ st
          simp only [Op.run] at r1
          split at r1
          · rename_i c
            cases r1; cases r2
            exact next _ (rep c)
          · cases r1
      · intro c
        exact ⟨1, _, rep c, .one (moves.1 0 [rc.eval ρ] _ _ (by simp [Op.run, c]) rfl rfl)⟩
    · cases h
  · cases h

theorem Line.step_needs {cap : Caps} {l l' : Line} (h : l.step ops p cap = some l') :
    ∀ d ∈ l.needs, d ∈ l'.needs := by
  unfold step at h
  repeat' split at h
  all_goals
    first
    | (cases h; done)
    | (cases h; exact fun _ => id)
    | skip
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  · obtain ⟨_, _, _, _, _, _, h⟩ := h
    cases h; exact fun d => List.mem_append_right _
  · obtain ⟨_, _, _, _, h⟩ := h; cases h
  · obtain ⟨_, _, _, _, h⟩ := h
    cases h; exact fun _ => id
  · obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; exact fun d => List.mem_append_right _
    · cases h
  · obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h; exact fun _ => id
    · cases h

/-- What one statement does: it is stuck if a new need is not met, else it goes where it says. -/
theorem Line.step_sound (known : ∀ lib op, ops lib = some op → M lib = some op.act) {ρ : Actuals}
    {cap : Caps} (hc : cap.Hold ρ) {l l' : Line} (h : l.step ops p cap = some l')
    {e : Refine.Env Val} (rep : Rep ρ l.env e) (met : ∀ d ∈ l.needs, d.met ρ = true)
    {k : List (Frame Val)} {w : Wallet} (honest : live = true → m.honest = true) :
    (∀ o, ¬ (values M decode m host price p).final ⟨l.pc, e, k, w⟩ o) ∧
    if ∀ d ∈ l'.needs, d.met ρ = true then
      ((∀ e', Rep ρ l'.env e' → Span (values M decode m host price p) live E ⟨l'.pc, e', k, w⟩) →
        Span (values M decode m host price p) live E ⟨l.pc, e, k, w⟩) ∧
      (m.honest = true → ∃ n e', Rep ρ l'.env e' ∧
        (values M decode m host price p).Steps n ⟨l.pc, e, k, w⟩ [] ⟨l'.pc, e', k, w⟩)
    else ∀ es t, ¬ (values M decode m host price p).step ⟨l.pc, e, k, w⟩ es t := by
  unfold step at h
  split at h
  · -- a jump
    rename_i to row
    cases h
    have one : (values M decode m host price p).step ⟨l.pc, e, k, w⟩ [] ⟨to, e, k, w⟩ := .skip row
    refine ⟨fun o fin => ?_, ?_⟩
    · obtain ⟨_, _, no, _⟩ := fin; cases row.symm.trans no
    rw [ite_eq_left met]
    exact ⟨fun next => .one one (fun e u a => by
      cases a with
      | skip row' => cases Option.some.inj (row.symm.trans row'); exact ⟨rfl, rfl⟩
      | op row' | call row' | ret row' => cases row.symm.trans row') (next _ rep),
      fun _ => ⟨1, e, rep, .one one⟩⟩
  · rename_i lib site args t xs row
    have stay o : ¬ (values M decode m host price p).final ⟨l.pc, e, k, w⟩ o :=
      fun ⟨_, _, no, _⟩ => by cases row.symm.trans no
    split at h
    · -- a division and the check of its claim
      rename_i rc n d0 d1 hop get
      split at h
      · rename_i a q r g
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨ns, n0, n1⟩, hn, ⟨q0, q1, r0, r1⟩, hd, h⟩ := h
        split at h
        · rename_i c
          obtain ⟨b0, b1, nodup⟩ := c
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨to, env⟩, hs, h⟩ := h
          cases h
          have limbs := Sv.halves_sound hc hn
          have get' := rep.get get
          simp only [List.map_cons, List.map_nil, Sv.eval, Tm.eval] at get'
          refine ⟨stay, ?_⟩
          have needs : (∀ d ∈ ns ++ l.needs, d.met ρ = true) ↔ ∀ d ∈ ns, d.met ρ = true :=
            ⟨fun f d md => f d (List.mem_append_left _ md),
              fun f d md => (List.mem_append.mp md).elim (f d) (met d)⟩
          rw [ite_congr (propext needs) (fun _ => rfl) (fun _ => rfl)]
          split
          · rename_i ok
            rw [ite_eq_left ok] at limbs
            obtain ⟨en, a0, a1⟩ := Val.limbs_iff.mp limbs
            obtain ⟨pos, l0, l1, l2, l3, eq, er⟩ := longDivision_sound hc hd a0 a1
            rw [en] at get'
            have base := (rep.drop args).set [a, q, r, g]
              [rc, .wide q0 q1, .wide r0 r1, .due q0 (.lit d0)]
            simp only [List.map_cons, List.map_nil, Sv.eval, Tm.eval] at base
            have ends {vq vr : Val} {x y hi lo : Nat} := settle_sound (m := m) (host := host) (price := price)
              (decode := decode) (live := live) (E := E) known (a := a) (g := g) (rc := rc)
              (by simp_all : a ≠ g) (x := x) (y := y) (hi := hi) (lo := lo) (k := k) (w := w) hs
              (e := (e.drop args).setAll [a, q, r, g] [rc.eval ρ, vq, vr, .due x y hi lo])
              (find_setAll nodup (i := 0) rfl rfl) (find_setAll nodup (i := 3) rfl rfl)
            have good : (Tm.eval ρ q0 * d0 = Tm.eval ρ q0 * d0 / wordBound * wordBound +
                Tm.eval ρ q0 * d0 % wordBound ∧ Tm.eval ρ q0 * d0 % wordBound < wordBound) :=
              ⟨(Nat.div_add_mod' _ _).symm, Nat.mod_lt _ (by decide)⟩
            have first (hon : m.honest = true) : (values M decode m host price p).step ⟨l.pc, e, k, w⟩ []
                ⟨t, (e.drop args).setAll [a, q, r, g] [rc.eval ρ, .wide (q0.eval ρ) (q1.eval ρ),
                  .wide (r0.eval ρ) (r1.eval ρ), .due (q0.eval ρ) d0 (q0.eval ρ * d0 / wordBound)
                    (q0.eval ρ * d0 % wordBound)], k, w⟩ := by
              refine .op (b := 0) row (known _ _ hop) get' (.pure ?_) rfl rfl
              rw [ite_eq_left hon]
              exact divided_run (rc.eval ρ) b0 b1 a0 a1 pos l0 l2 eq er
            have any (es u) (st : (values M decode m host price p).step ⟨l.pc, e, k, w⟩ es u) :
                es = [] ∧ ∃ vq vr x hi lo, u = ⟨t, (e.drop args).setAll [a, q, r, g]
                    [rc.eval ρ, vq, vr, .due x d0 hi lo], k, w⟩ ∧
                  (m.honest = true → x * d0 = hi * wordBound + lo ∧ lo < wordBound) ∧
                  (x * d0 = hi * wordBound + lo ∧ lo < wordBound →
                    vq = .wide (q0.eval ρ) (q1.eval ρ) ∧ vr = .wide (r0.eval ρ) (r1.eval ρ) ∧
                    x = q0.eval ρ) := by
              cases st with
              | op row' hact get2 does br len =>
                cases Option.some.inj (row.symm.trans row')
                cases Option.some.inj ((known _ _ hop).symm.trans hact)
                cases Option.some.inj (get'.symm.trans get2)
                cases does with
                | pure hh =>
                  split at hh
                  · rw [divided_run (rc.eval ρ) b0 b1 a0 a1 pos l0 l2 eq er] at hh
                    cases hh; cases br
                    exact ⟨rfl, _, _, _, _, _, rfl, fun _ => good, fun _ => ⟨rfl, rfl, rfl⟩⟩
                  · rename_i dis
                    obtain ⟨vq, vr, x, hi, lo, rfl, rfl, sure⟩ := divided_accept eq er l0 l2 hh
                    cases br
                    exact ⟨rfl, _, _, _, _, _, rfl, fun hon => (dis hon).elim, sure⟩
              | call row' | ret row' | skip row' => cases row.symm.trans row'
            have reps {vq vr x hi lo} (sure : x * d0 = hi * wordBound + lo ∧ lo < wordBound →
                vq = .wide (q0.eval ρ) (q1.eval ρ) ∧ vr = .wide (r0.eval ρ) (r1.eval ρ) ∧ x = q0.eval ρ)
                (c : x * d0 = hi * wordBound + lo ∧ lo < wordBound) :
                Rep ρ ((l.env.drop args).setAll [a, q, r, g]
                  [rc, .wide q0 q1, .wide r0 r1, .due q0 (.lit d0)])
                  ((e.drop args).setAll [a, q, r, g] [rc.eval ρ, vq, vr, .due x d0 hi lo]) := by
              obtain ⟨rfl, rfl, rfl⟩ := sure c
              have : hi = q0.eval ρ * d0 / wordBound ∧ lo = q0.eval ρ * d0 % wordBound := by
                generalize q0.eval ρ * d0 = z at c ⊢; unfold wordBound at *; omega
              rw [this.1, this.2]; exact base
            constructor
            · intro next
              refine .move (stay) (fun hl => ⟨_, _, first (honest hl)⟩) (fun _ _ st => (any _ _ st).1) ?_
              intro _ _ st
              obtain ⟨_, vq, vr, x, hi, lo, rfl, claim, sure⟩ := any _ _ st
              exact (ends (reps sure)).1 (fun hl => claim (honest hl)) next
            · intro hon
              obtain ⟨n, e', r', run⟩ := (ends (reps fun _ => ⟨rfl, rfl, rfl⟩)).2 good
              exact ⟨n + 1, e', r', by simpa using Lts.Steps.cons (first hon) run⟩
          · rename_i bad
            rw [ite_eq_right bad] at limbs
            intro es u st
            cases st with
            | op row' hact get2 does br len =>
              cases Option.some.inj (row.symm.trans row')
              cases Option.some.inj ((known _ _ hop).symm.trans hact)
              cases Option.some.inj (get'.symm.trans get2)
              cases does with
              | pure hh =>
                have acc : ∃ b outs, Op.accept .wideDiv [rc.eval ρ, n.eval ρ, .wide d0 d1] b outs := by
                  split at hh
                  · exact ⟨_, _, Op.run_accept hh⟩
                  · exact ⟨_, _, hh⟩
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eqs, x0, x1, _⟩ := acc
                injection eqs with _ eqs
                injection eqs with e1 _
                rw [e1, Val.limbs_iff.mpr ⟨rfl, x0, x1⟩] at limbs
                cases limbs
            | call row' | ret row' | skip row' => cases row.symm.trans row'
        · cases h
      · cases h
    · -- a product claim and its check
      rename_i a b hop get
      split at h
      · rename_i hh o g lib' site' c g' brs' row'
        split at h
        · rename_i cond
          obtain ⟨ua, ub, ch, co, cg⟩ := cond
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨rc, hrc, ⟨to, env⟩, hs, h⟩ := h
          cases h
          have la := Tm.under_sound hc ua
          have lb := Tm.under_sound hc ub
          have get' := rep.get get
          simp only [List.map_cons, List.map_nil, Sv.eval] at get'
          refine ⟨stay, ?_⟩
          rw [ite_eq_left met]
          have base := (rep.drop args).set [hh, o, g]
            [(Sv.word (.div (.mul a b) .bound)).compute, (Sv.word (.mod (.mul a b) .bound)).compute,
              .due a b]
          simp only [List.map_cons, List.map_nil, Sv.compute_eval, Sv.eval, Tm.eval] at base
          have fc (x y z : Val) : ((e.drop args).setAll [hh, o, g] [x, y, z]).find? c = some (rc.eval ρ) := by
            rw [find_setAll_not (by simp [ch, co, cg])]; exact rep.drop args c rc hrc
          have fg (x y z : Val) : ((e.drop args).setAll [hh, o, g] [x, y, z]).find? g = some z := by
            simp [Refine.Env.setAll, Refine.Env.find?_set]
          have good : a.eval ρ * b.eval ρ = a.eval ρ * b.eval ρ / wordBound * wordBound +
              a.eval ρ * b.eval ρ % wordBound ∧ a.eval ρ * b.eval ρ % wordBound < wordBound :=
            ⟨(Nat.div_add_mod' _ _).symm, Nat.mod_lt _ (by decide)⟩
          have right {hi lo : Nat} (cl : a.eval ρ * b.eval ρ = hi * wordBound + lo ∧ lo < wordBound) :
              Rep ρ ((l.env.drop args).setAll [hh, o, g]
                [(Sv.word (.div (.mul a b) .bound)).compute, (Sv.word (.mod (.mul a b) .bound)).compute,
                  .due a b])
                ((e.drop args).setAll [hh, o, g] [.word hi, .word lo, .due (a.eval ρ) (b.eval ρ) hi lo]) := by
            have : hi = a.eval ρ * b.eval ρ / wordBound ∧ lo = a.eval ρ * b.eval ρ % wordBound := by
              generalize a.eval ρ * b.eval ρ = z at cl ⊢; unfold wordBound at *; omega
            rw [this.1, this.2]; exact base
          have ends {hi lo : Nat} := settle_sound (m := m) (host := host) (price := price)
            (decode := decode) (live := live) (E := E) known (a := c) (g := g) (rc := rc) cg
            (x := a.eval ρ) (y := b.eval ρ) (hi := hi) (lo := lo) (k := k) (w := w) hs
            (fc _ _ _) (fg (.word hi) (.word lo) _) right
          have first (hon : m.honest = true) : (values M decode m host price p).step ⟨l.pc, e, k, w⟩ []
              ⟨t, (e.drop args).setAll [hh, o, g] [.word (a.eval ρ * b.eval ρ / wordBound),
                .word (a.eval ρ * b.eval ρ % wordBound), .due (a.eval ρ) (b.eval ρ)
                  (a.eval ρ * b.eval ρ / wordBound) (a.eval ρ * b.eval ρ % wordBound)], k, w⟩ := by
            refine .op (b := 0) row (known _ _ hop) get' (.pure ?_) rfl rfl
            rw [ite_eq_left hon]
            exact ite_eq_left ⟨la, lb⟩
          have any (es u) (st : (values M decode m host price p).step ⟨l.pc, e, k, w⟩ es u) :
              es = [] ∧ ∃ hi lo, u = ⟨t, (e.drop args).setAll [hh, o, g]
                  [.word hi, .word lo, .due (a.eval ρ) (b.eval ρ) hi lo], k, w⟩ ∧
                (m.honest = true → a.eval ρ * b.eval ρ = hi * wordBound + lo ∧ lo < wordBound) := by
            cases st with
            | op row' hact get2 does br len =>
              cases Option.some.inj (row.symm.trans row')
              cases Option.some.inj ((known _ _ hop).symm.trans hact)
              cases Option.some.inj (get'.symm.trans get2)
              cases does with
              | pure hh =>
                split at hh
                · simp only [Op.run, la, lb, and_self, ite_true] at hh
                  cases hh; cases br
                  exact ⟨rfl, _, _, rfl, fun _ => good⟩
                · rename_i dis
                  simp only [Op.accept] at hh
                  obtain ⟨_, _, x, y, eq, _, _, rfl, rfl⟩ := hh
                  cases eq; cases br
                  exact ⟨rfl, _, _, rfl, fun hon => absurd hon dis⟩
            | call row' | ret row' | skip row' => cases row.symm.trans row'
          constructor
          · intro next
            refine .move (stay) (fun hl => ⟨_, _, first (honest hl)⟩) (fun _ _ st => (any _ _ st).1) ?_
            intro _ _ st
            obtain ⟨_, hi, lo, rfl, claim⟩ := any _ _ st
            exact ends.1 (fun hl => claim (honest hl)) next
          · intro hon
            obtain ⟨n, e', r', run⟩ := ends.2 good
            exact ⟨n + 1, e', r', by simpa using Lts.Steps.cons (first hon) run⟩
        · cases h
      · cases h
    · rename_i op vs _ _ hop get
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ns, outs⟩, hl, h⟩ := h
      split at h
      · rename_i width
        cases h
        have needs : (∀ d ∈ ns ++ l.needs, d.met ρ = true) ↔ ∀ d ∈ ns, d.met ρ = true :=
          ⟨fun f d md => f d (List.mem_append_left _ md),
            fun f d md => (List.mem_append.mp md).elim (f d) (met d)⟩
        have ran := Op.line_run hc hl
        obtain ⟨go, only⟩ := op_moves (decode := decode) (m := m) (host := host) (price := price) (k := k)
          (w := w) row (known _ _ hop) (Op.line_act hl) (rep.get get)
        refine ⟨stay, ?_⟩
        rw [ite_congr (propext needs) (fun _ => rfl) (fun _ => rfl)]
        split
        · rename_i ok
          rw [ite_eq_left ok] at ran
          have one := go _ _ _ _ ran rfl (by simpa using width)
          have next' := (rep.drop args).set xs (outs.map Sv.compute)
          rw [Sv.map_compute] at next'
          refine ⟨fun next => .one one (fun e u a => ?_) (next _ next'), fun _ => ⟨1, _, next', .one one⟩⟩
          obtain ⟨_, _, _, _, r1, r2, h, h'⟩ := only _ _ a
          cases ran.symm.trans r1; cases r2; exact ⟨h, h'⟩
        · rename_i bad
          rw [ite_eq_right bad] at ran
          intro es u a
          obtain ⟨_, _, _, _, r1, _⟩ := only _ _ a
          cases ran.symm.trans r1
      · cases h
    · cases h
  · -- an operation whose branch the terms decide
    rename_i lib site args brs _ row
    split at h
    · rename_i op vs hop get
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨b, outs⟩, hl, ⟨t, xs⟩, br, h⟩ := h
      split at h
      · rename_i width
        cases h
        obtain ⟨ran, act⟩ := Op.choice_run hc hl
        obtain ⟨go, only⟩ := op_moves (decode := decode) (m := m) (host := host) (price := price) (k := k)
          (w := w) row (known _ _ hop) act (rep.get get)
        refine ⟨fun o fin => (by obtain ⟨_, _, no, _⟩ := fin; cases row.symm.trans no), ?_⟩
        rw [ite_eq_left met]
        have one := go _ _ _ _ ran br (by simpa using width)
        have next' := (rep.drop args).set xs (outs.map Sv.compute)
        rw [Sv.map_compute] at next'
        refine ⟨fun next => .one one (fun e u a => ?_) (next _ next'), fun _ => ⟨1, _, next', .one one⟩⟩
        obtain ⟨_, _, _, _, r1, r2, h, h'⟩ := only _ _ a
        cases ran.symm.trans r1; cases br.symm.trans r2; exact ⟨h, h'⟩
      · cases h
    · cases h
  · cases h

/-- The waiting activations have the values that the terms say. -/
def Stand (ρ : Actuals) : List Waiting → List (Frame Val) → Prop
  | [], [] => True
  | a :: as, f :: fs => (f.pc = a.1 ∧ f.results = a.2.2 ∧ Rep ρ a.2.1 f.saved) ∧ Stand ρ as fs
  | _, _ => False

theorem Rep.ofList {ρ : Actuals} (ps : List Nat) (as : List Sv) :
    Rep ρ (.ofList ps as) (.ofList ps (as.map (·.eval ρ))) :=
  Rep.set (env := []) (e := []) nofun ps as

theorem Walk.step_needs {cap : Caps} {l l' : Walk} (h : l.step ops p cap = some l') :
    ∀ d ∈ l.line.needs, d ∈ l'.line.needs := by
  unfold step at h
  split at h
  · split at h
    · split at h
      · cases h; exact fun _ => id
      · cases h
    · cases h
  · split at h
    · split at h
      · cases h; exact fun _ => id
      · cases h
    · cases h
  · obtain ⟨_, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Line.step_needs hl

/-- What one statement of a walk does. -/
theorem Walk.step_sound (known : ∀ lib op, ops lib = some op → M lib = some op.act) {ρ : Actuals}
    {cap : Caps} (hc : cap.Hold ρ) {l l' : Walk} (h : l.step ops p cap = some l')
    {e : Refine.Env Val} (rep : Rep ρ l.line.env e) (met : ∀ d ∈ l.line.needs, d.met ρ = true)
    {fs k : List (Frame Val)} (stand : Stand ρ l.callers fs) {w : Wallet}
    (honest : live = true → m.honest = true) :
    (∀ o, ¬ (values M decode m host price p).final ⟨l.line.pc, e, fs ++ k, w⟩ o) ∧
    if ∀ d ∈ l'.line.needs, d.met ρ = true then
      ((∀ e' fs', Rep ρ l'.line.env e' → Stand ρ l'.callers fs' →
          Span (values M decode m host price p) live E ⟨l'.line.pc, e', fs' ++ k, w⟩) →
        Span (values M decode m host price p) live E ⟨l.line.pc, e, fs ++ k, w⟩) ∧
      (m.honest = true → ∃ n e' fs', Rep ρ l'.line.env e' ∧ Stand ρ l'.callers fs' ∧
        (values M decode m host price p).Steps n ⟨l.line.pc, e, fs ++ k, w⟩ []
          ⟨l'.line.pc, e', fs' ++ k, w⟩)
    else ∀ es t, ¬ (values M decode m host price p).step ⟨l.line.pc, e, fs ++ k, w⟩ es t := by
  unfold step at h
  split at h
  · -- a call
    rename_i entry ps args xs row
    split at h
    · rename_i vs get
      split at h
      · rename_i len
        cases h
        have get' := rep.get get
        refine ⟨fun o fin => (by obtain ⟨_, _, no, _⟩ := fin; cases row.symm.trans no), ?_⟩
        rw [ite_eq_left met]
        have one : (values M decode m host price p).step ⟨l.line.pc, e, fs ++ k, w⟩ []
            ⟨entry, .ofList ps (vs.map (·.eval ρ)), ⟨l.line.pc + 1, e.drop args, xs⟩ :: (fs ++ k), w⟩ :=
          .call row get' (by simpa using len)
        have st : Stand ρ ((l.line.pc + 1, l.line.env.drop args, xs) :: l.callers)
            (⟨l.line.pc + 1, e.drop args, xs⟩ :: fs) := ⟨⟨rfl, rfl, rep.drop args⟩, stand⟩
        refine ⟨fun next => .one one (fun e u a => ?_) (next _ _ (.ofList ps vs) st),
          fun _ => ⟨1, _, _, .ofList ps vs, st, .one one⟩⟩
        cases a with
        | call row' get2 _ =>
          cases Option.some.inj (row.symm.trans row')
          cases Option.some.inj (get'.symm.trans get2)
          exact ⟨rfl, rfl⟩
        | op row' | ret row' | skip row' => cases row.symm.trans row'
      · cases h
    · cases h
  · -- a return
    rename_i args row
    split at h
    · rename_i vs pc saved xs as get eq
      split at h
      · rename_i len
        cases h
        rw [eq] at stand
        cases fs with
        | nil => exact stand.elim
        | cons f fs =>
          obtain ⟨⟨rfl, rfl, rf⟩, stand⟩ := stand
          have get' := rep.get get
          refine ⟨fun o fin => (by obtain ⟨_, _, _, _, no, _⟩ := fin; cases no), ?_⟩
          rw [ite_eq_left met]
          have one : (values M decode m host price p).step ⟨l.line.pc, e, (f :: fs) ++ k, w⟩ []
              ⟨f.pc, f.saved.setAll f.results (vs.map (·.eval ρ)), fs ++ k, w⟩ :=
            .ret row get' rfl (by simpa using len)
          refine ⟨fun next => .one one (fun e u a => ?_) (next _ _ (rf.set _ _) stand),
            fun _ => ⟨1, _, _, rf.set _ _, stand, .one one⟩⟩
          cases a with
          | ret row' get2 top _ =>
            cases Option.some.inj (row.symm.trans row')
            cases Option.some.inj (get'.symm.trans get2)
            cases top
            exact ⟨rfl, rfl⟩
          | op row' | call row' | skip row' => cases row.symm.trans row'
      · cases h
    · cases h
  · obtain ⟨l1, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨stay, this⟩ := Line.step_sound (m := m) (host := host) (price := price)
      (decode := decode) (live := live) (E := E) known hc hl rep met (k := fs ++ k) (w := w) honest
    refine ⟨stay, ?_⟩
    split at this
    · rename_i ok
      rw [ite_eq_left ok]
      refine ⟨fun next => this.1 fun e' r => next e' fs r stand, fun hon => ?_⟩
      obtain ⟨n, e', r, run⟩ := this.2 hon
      exact ⟨n, e', fs, r, stand, run⟩
    · rename_i bad
      rw [ite_eq_right bad]; exact this

/-- **A straight line does what its terms say**, also through calls that return and branches that
the terms decide. -/
theorem Line.crosses (known : ∀ lib op, ops lib = some op → M lib = some op.act) {ρ : Actuals}
    {cap : Caps} (hc : cap.Hold ρ) {n pc : Nat} {env : Vars} {l : Line}
    (h : Line.run ops p cap n ⟨pc, env, []⟩ = some l) (ne : pc ≠ l.pc) {e : Refine.Env Val}
    (rep : Rep ρ env e) :
    Crosses M decode p pc e (decide (∀ d ∈ l.needs, d.met ρ = true)) l.pc (Rep ρ l.env) := by
  have h : Walk.run ops p cap n ⟨⟨pc, env, []⟩, []⟩ = some ⟨l, []⟩ := by
    unfold Line.run at h
    split at h
    · cases h; assumption
    · cases h
  have main : ∀ (n : Nat) (s : Walk), Walk.run ops p cap n s = some ⟨l, []⟩ →
      (∀ d ∈ s.line.needs, d.met ρ = true) → ∀ e fs, Rep ρ s.line.env e → Stand ρ s.callers fs →
      ∀ (m : Mode) (host : EndToEnd.Env Request Reply) (price : Nat → Nat) (k : List (Frame Val))
        (w : Wallet), Span (values M decode m host price p)
          (m.honest && decide (∀ d ∈ l.needs, d.met ρ = true))
          (fun t => decide (∀ d ∈ l.needs, d.met ρ = true) = true ∧ t.pc = l.pc ∧ t.stack = k ∧
            t.wallet = w ∧ Rep ρ l.env t.env) ⟨s.line.pc, e, fs ++ k, w⟩ ∧
        (decide (∀ d ∈ l.needs, d.met ρ = true) = false → m.honest = true → ∃ n t,
          (values M decode m host price p).Steps n ⟨s.line.pc, e, fs ++ k, w⟩ [] t ∧
            (values M decode m host price p).Stuck t) := by
    intro n
    induction n with
    | zero =>
      intro s h met e fs rep stand m host price k w
      cases h
      cases fs with
      | cons => exact stand.elim
      | nil =>
        exact ⟨.here ⟨by simpa using met, rfl, rfl, rfl, rep⟩, fun no => (of_decide_eq_false no met).elim⟩
    | succ n ih =>
      intro s h met e fs rep stand m host price k w
      obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have sub : ∀ (n : Nat) (a : Walk), Walk.run ops p cap n a = some ⟨l, []⟩ →
          ∀ d ∈ a.line.needs, d ∈ l.needs := by
        intro n
        induction n with
        | zero => intro a h d; cases h; exact id
        | succ n ih =>
          intro a h d md
          obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
          exact ih b h d (Walk.step_needs hb d md)
      obtain ⟨stay, this⟩ := Walk.step_sound (m := m) (host := host) (price := price)
        (decode := decode) (live := m.honest && decide (∀ d ∈ l.needs, d.met ρ = true))
        (E := fun t => decide (∀ d ∈ l.needs, d.met ρ = true) = true ∧ t.pc = l.pc ∧ t.stack = k ∧
            t.wallet = w ∧ Rep ρ l.env t.env) known hc h1 rep met (k := k) stand (w := w)
        (fun h => (Bool.and_eq_true_iff.mp h).1)
      split at this
      · rename_i met1
        refine ⟨this.1 fun e' fs' r st => (ih s1 h2 met1 e' fs' r st m host price k w).1, fun no hon => ?_⟩
        obtain ⟨n1, e', fs', r, st, run⟩ := this.2 hon
        obtain ⟨n2, t, run', bad⟩ := (ih s1 h2 met1 e' fs' r st m host price k w).2 no hon
        exact ⟨n1 + n2, t, by simpa using run.trans run', bad⟩
      · rename_i bad
        have no : decide (∀ d ∈ l.needs, d.met ρ = true) = false :=
          decide_eq_false fun f => bad fun d md => f d (sub _ _ h2 d md)
        exact ⟨.move stay (by simp [no]) (fun _ _ a => (this _ _ a).elim) fun _ _ a => (this _ _ a).elim,
          fun _ _ => ⟨0, _, .refl _, stay, this⟩⟩
  have all := main n ⟨⟨pc, env, []⟩, []⟩ h nofun e [] rep trivial
  exact ⟨ne, fun m host price k w => (all m host price k w).1,
    fun no m host price k w => (all m host price k w).2 no⟩

end Sound

end HairyCairoSpec.Improve
