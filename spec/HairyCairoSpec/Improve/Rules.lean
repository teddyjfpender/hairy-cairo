import HairyCairoSpec.Improve.Equations

/-!
# The equations that the checker knows

`Rules.library` is the list that `hc-check improve` uses. `hc rule --lean spec` writes a rule as such
an equation and tries the tactic `equation`. The tactic says for each operation what its run means
for the numbers, and leaves the arithmetic to `omega` and `grind`.
-/

namespace HairyCairoSpec.Improve.Rules

open HairyCairoSpec.EndToEnd
open HairyCairoSpec (PRIME)

/-! ## Names of results -/

/-- Class `c`. -/
abbrev var (c : Nat) : Ex := .cls c

/-- A number. -/
abbrev num (n : Nat) : Ex := .lit (.word n)

/-- Result `j` of the `n` results of an operation on branch `b`. Neither counts cursors. -/
abbrev res (op : Op) (b n j : Nat) (args : List Ex) : Ex := .app (.known op b) n j (.list args)

/-! ## What a run says -/

theorem list_iff {o : Others} {ψ : Nat → Val} : ∀ {es : List Ex} {a : Val},
    (Ex.list es).eval o ψ = some a ↔ ∃ vs, es.map (·.eval o ψ) = vs.map some ∧ a = .list vs
  | [], a => by
    constructor
    · intro h; cases h; exact ⟨[], rfl, rfl⟩
    · rintro ⟨vs, h, rfl⟩
      have : vs = [] := by simpa using h.symm
      subst this; rfl
  | e :: es, a => by
    simp only [Ex.list, Ex.pair_eval, List.map_cons]
    constructor
    · intro h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨vs, hv, rfl⟩ := list_iff.mp hy
      exact ⟨x :: vs, by simp [hx, hv], rfl⟩
    · rintro ⟨vs, h, rfl⟩
      match vs, h with
      | v :: vs, h =>
        simp only [List.map_cons, List.cons.injEq] at h
        have := list_iff.mpr ⟨vs, h.2, rfl⟩
        simp only [h.1, this, Option.bind_some, Option.map_some, Val.list]

/-- A result has a value where the operation ran with its branch. -/
theorem res_iff {o : Others} {ψ : Nat → Val} {op : Op} {b n j : Nat} {es : List Ex} {v : Val} :
    (res op b n j es).eval o ψ = some v ↔ ∃ vs outs, es.map (·.eval o ψ) = vs.map some ∧
      op.run (.replicate op.cursors .token ++ vs) = some (b, outs) ∧
      (outs.drop op.cursors).length = n ∧ (outs.drop op.cursors)[j]? = some v := by
  simp only [Ex.eval, Option.bind_eq_some_iff, list_iff]
  constructor
  · rintro ⟨_, ⟨vs, hv, rfl⟩, ys, hy, h⟩
    rw [Val.items_list] at hy
    simp only [Head.compute] at hy
    split at hy
    · split at hy
      · rename_i eq same
        subst same; cases hy
        split at h
        · exact ⟨vs, _, hv, eq, by assumption, h⟩
        · cases h
      · cases hy
    · cases hy
  · rintro ⟨vs, outs, hv, run, len, get⟩
    refine ⟨_, ⟨vs, hv, rfl⟩, outs.drop op.cursors, ?_, by simp only [len, ite_true, get]⟩
    simp only [Val.items_list, Head.compute, run, ite_true]

variable {b : Nat} {t x y : Val} {outs : List Val}

/-- The two ways of a checked sum of words below `m`, without a remainder. -/
theorem add_iff {m a c : Nat} (ha : a < m) (hc : c < m) :
    (if a + c < m then 0 else 1) = b ∧ [t, .word ((a + c) % m)] = outs ↔
      (a + c < m ∧ b = 0 ∧ outs = [t, .word (a + c)]) ∨
        (m ≤ a + c ∧ b = 1 ∧ outs = [t, .word (a + c - m)]) := by
  by_cases lt : a + c < m
  · simp only [lt, ite_true, Nat.mod_eq_of_lt lt]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .inl ⟨trivial, rfl, rfl⟩
    · rintro (⟨_, rfl, rfl⟩ | ⟨h, _⟩)
      · exact ⟨rfl, rfl⟩
      · omega
  · have : (a + c) % m = a + c - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [lt, ite_false, this]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .inr ⟨by omega, rfl, rfl⟩
    · rintro (⟨h, _⟩ | ⟨_, rfl, rfl⟩)
      · exact h.elim
      · exact ⟨rfl, rfl⟩

/-- The two ways of a checked difference of words below `m`, without a remainder. -/
theorem sub_iff {m a c : Nat} (ha : a < m) (hc : c < m) :
    (if a < c then 1 else 0) = b ∧ [t, .word ((m + a - c) % m)] = outs ↔
      (c ≤ a ∧ b = 0 ∧ outs = [t, .word (a - c)]) ∨
        (a < c ∧ b = 1 ∧ outs = [t, .word (m + a - c)]) := by
  by_cases lt : a < c
  · have : (m + a - c) % m = m + a - c := Nat.mod_eq_of_lt (by omega)
    simp only [lt, ite_true, this]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .inr ⟨trivial, rfl, rfl⟩
    · rintro (⟨h, _⟩ | ⟨_, rfl, rfl⟩)
      · omega
      · exact ⟨rfl, rfl⟩
  · have : (m + a - c) % m = a - c := by
      rw [show m + a - c = a - c + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [lt, ite_false, this]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .inl ⟨by omega, rfl, rfl⟩
    · rintro (⟨_, rfl, rfl⟩ | ⟨h, _⟩)
      · exact ⟨rfl, rfl⟩
      · exact h.elim

theorem addOver_iff : Op.run .addOver [t, x, y] = some (b, outs) ↔
    ∃ a c, x = .word a ∧ y = .word c ∧ a < wordBound ∧ c < wordBound ∧
      ((a + c < wordBound ∧ b = 0 ∧ outs = [t, .word (a + c)]) ∨
        (wordBound ≤ a + c ∧ b = 1 ∧ outs = [t, .word (a + c - wordBound)])) := by
  cases x <;> cases y <;> try (simp [Op.run]; done)
  rename_i a c
  simp only [Op.run, Val.word.injEq]
  constructor
  · intro h; split at h
    · rename_i lt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, c, rfl, rfl, lt.1, lt.2, (add_iff lt.1 lt.2).mp h⟩
    · cases h
  · rintro ⟨_, _, rfl, rfl, ha, hc, h⟩
    simp only [ha, hc, and_self, ite_true, Option.some.injEq, Prod.mk.injEq]
    exact (add_iff ha hc).mpr h

theorem subOver_iff : Op.run .subOver [t, x, y] = some (b, outs) ↔
    ∃ a c, x = .word a ∧ y = .word c ∧ a < wordBound ∧ c < wordBound ∧
      ((c ≤ a ∧ b = 0 ∧ outs = [t, .word (a - c)]) ∨
        (a < c ∧ b = 1 ∧ outs = [t, .word (wordBound + a - c)])) := by
  cases x <;> cases y <;> try (simp [Op.run]; done)
  rename_i a c
  simp only [Op.run, Val.word.injEq]
  constructor
  · intro h; split at h
    · rename_i lt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, c, rfl, rfl, lt.1, lt.2, (sub_iff lt.1 lt.2).mp h⟩
    · cases h
  · rintro ⟨_, _, rfl, rfl, ha, hc, h⟩
    simp only [ha, hc, and_self, ite_true, Option.some.injEq, Prod.mk.injEq]
    exact (sub_iff ha hc).mpr h

theorem addWord_iff {w : Nat} : Op.run (.addWord w) [t, x, y] = some (b, outs) ↔
    ∃ a c, x = .word a ∧ y = .word c ∧ a < 2 ^ w ∧ c < 2 ^ w ∧
      ((a + c < 2 ^ w ∧ b = 0 ∧ outs = [t, .word (a + c)]) ∨
        (2 ^ w ≤ a + c ∧ b = 1 ∧ outs = [t, .word (a + c - 2 ^ w)])) := by
  cases x <;> cases y <;> try (simp [Op.run]; done)
  rename_i a c
  simp only [Op.run, Val.word.injEq]
  constructor
  · intro h; split at h
    · rename_i lt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, c, rfl, rfl, lt.1, lt.2, (add_iff lt.1 lt.2).mp h⟩
    · cases h
  · rintro ⟨_, _, rfl, rfl, ha, hc, h⟩
    simp only [ha, hc, and_self, ite_true, Option.some.injEq, Prod.mk.injEq]
    exact (add_iff ha hc).mpr h

theorem subWord_iff {w : Nat} : Op.run (.subWord w) [t, x, y] = some (b, outs) ↔
    ∃ a c, x = .word a ∧ y = .word c ∧ a < 2 ^ w ∧ c < 2 ^ w ∧
      ((c ≤ a ∧ b = 0 ∧ outs = [t, .word (a - c)]) ∨
        (a < c ∧ b = 1 ∧ outs = [t, .word (2 ^ w + a - c)])) := by
  cases x <;> cases y <;> try (simp [Op.run]; done)
  rename_i a c
  simp only [Op.run, Val.word.injEq]
  constructor
  · intro h; split at h
    · rename_i lt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, c, rfl, rfl, lt.1, lt.2, (sub_iff lt.1 lt.2).mp h⟩
    · cases h
  · rintro ⟨_, _, rfl, rfl, ha, hc, h⟩
    simp only [ha, hc, and_self, ite_true, Option.some.injEq, Prod.mk.injEq]
    exact (sub_iff ha hc).mpr h

theorem divRem_iff : Op.run .divRem [t, x, y] = some (b, outs) ↔
    ∃ a c, x = .word a ∧ y = .word c ∧ 0 < c ∧ b = 0 ∧ outs = [t, .word (a / c), .word (a % c)] := by
  cases x <;> cases y <;> try (simp [Op.run]; done)
  rename_i a c
  simp only [Op.run, Val.word.injEq]
  by_cases z : c = 0
  · simp only [z, ite_true, reduceCtorEq, false_iff]
    rintro ⟨_, _, _, rfl, h, _⟩; omega
  · simp only [z, ite_false, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨a, c, rfl, rfl, by omega, rfl, rfl⟩
    · rintro ⟨_, _, rfl, rfl, _, rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem bits_iff : Op.run .bits [t, x, y] = some (b, outs) ↔
    ∃ a c, x = .word a ∧ y = .word c ∧ a < wordBound ∧ c < wordBound ∧ b = 0 ∧
      outs = [t, .word (a &&& c), .word (a ^^^ c), .word (a ||| c)] := by
  cases x <;> cases y <;> try (simp [Op.run]; done)
  rename_i a c
  simp only [Op.run, Val.word.injEq]
  constructor
  · intro h; split at h
    · rename_i lt; cases h; exact ⟨a, c, rfl, rfl, lt.1, lt.2, rfl, rfl⟩
    · cases h
  · rintro ⟨_, _, rfl, rfl, ha, hc, rfl, rfl⟩
    simp only [ha, hc, and_self, ite_true]

theorem feltAdd_iff : Op.run .feltAdd [x, y] = some (b, outs) ↔
    ∃ a c, x = .word a ∧ y = .word c ∧ b = 0 ∧ outs = [.word ((a + c) % PRIME)] := by
  cases x <;> cases y <;> try (simp [Op.run]; done)
  simp [Op.run, eq_comm]

theorem feltMul_iff : Op.run .feltMul [x, y] = some (b, outs) ↔
    ∃ a c, x = .word a ∧ y = .word c ∧ b = 0 ∧ outs = [.word (a * c % PRIME)] := by
  cases x <;> cases y <;> try (simp [Op.run]; done)
  simp [Op.run, eq_comm]

theorem feltSplit_iff : Op.run .feltSplit [t, x] = some (b, outs) ↔
    ∃ a, x = .word a ∧ a < PRIME ∧ ((a < wordBound ∧ b = 0 ∧ outs = [t, .word a]) ∨
      (wordBound ≤ a ∧ b = 1 ∧ outs = [t, .word (a / wordBound), .word (a % wordBound)])) := by
  cases x <;> try (simp [Op.run]; done)
  rename_i a
  simp only [Op.run, Val.word.injEq]
  constructor
  · intro h; split at h
    · rename_i small
      simp only [Option.some.injEq] at h
      split at h
      · rename_i lt; cases h; exact ⟨a, rfl, small, .inl ⟨lt, rfl, rfl⟩⟩
      · rename_i lt; cases h; exact ⟨a, rfl, small, .inr ⟨by omega, rfl, rfl⟩⟩
    · cases h
  · rintro ⟨_, rfl, small, ⟨lt, rfl, rfl⟩ | ⟨le, rfl, rfl⟩⟩
    · simp only [small, lt, ite_true]
    · simp only [small, Nat.not_lt.mpr le, ite_true, ite_false]

theorem isZero_iff : Op.run .isZero [x] = some (b, outs) ↔
    ∃ a, x = .word a ∧ a < wordBound ∧
      ((a = 0 ∧ b = 0 ∧ outs = []) ∨ (0 < a ∧ b = 1 ∧ outs = [.word a])) := by
  cases x <;> try (simp [Op.run]; done)
  rename_i a
  simp only [Op.run, Val.word.injEq]
  constructor
  · intro h; split at h
    · rename_i small
      simp only [Option.some.injEq] at h
      split at h
      · rename_i z; cases h; exact ⟨a, rfl, small, .inl ⟨z, rfl, rfl⟩⟩
      · rename_i z; cases h; exact ⟨a, rfl, small, .inr ⟨by omega, rfl, rfl⟩⟩
    · cases h
  · rintro ⟨_, rfl, small, ⟨rfl, rfl, rfl⟩ | ⟨pos, rfl, rfl⟩⟩
    · simp only [small, ite_true]
    · simp only [small, Nat.ne_of_gt pos, ite_true, ite_false]

/-! ## Statements about numbers -/

theorem cons_iff {a : Option Val} {l : List (Option Val)} {ys : List Val} :
    a :: l = ys.map some ↔ ∃ v ws, ys = v :: ws ∧ a = some v ∧ l = ws.map some := by
  constructor
  · intro h
    match ys, h with
    | v :: ws, h =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact ⟨v, ws, rfl, h⟩
  · rintro ⟨v, ws, rfl, rfl, rfl⟩; rfl

theorem nil_iff {vs : List Val} : [] = vs.map some ↔ vs = [] := by cases vs <;> simp

/-- A result of an operation on two numbers. -/
theorem two {o : Others} {ψ : Nat → Val} {op : Op} {b n j : Nat} {e f : Ex} {v : Val}
    {P : Nat → Nat → List Val → Prop}
    (h : ∀ x y outs, op.run (.replicate op.cursors .token ++ [x, y]) = some (b, outs) ↔
      ∃ a c, x = .word a ∧ y = .word c ∧ P a c outs) :
    (res op b n j [e, f]).eval o ψ = some v ↔ ∃ a c, e.eval o ψ = some (.word a) ∧
      f.eval o ψ = some (.word c) ∧ ∃ outs, P a c outs ∧ (outs.drop op.cursors).length = n ∧
        (outs.drop op.cursors)[j]? = some v := by
  rw [res_iff]
  constructor
  · rintro ⟨vs, outs, hv, run, len, get⟩
    obtain ⟨x, _, rfl, he, hv⟩ := cons_iff.mp hv
    obtain ⟨y, _, rfl, hf, hv⟩ := cons_iff.mp hv
    cases nil_iff.mp hv
    obtain ⟨a, c, rfl, rfl, p⟩ := (h ..).mp run
    exact ⟨a, c, he, hf, outs, p, len, get⟩
  · rintro ⟨a, c, he, hf, outs, p, len, get⟩
    exact ⟨[.word a, .word c], outs, by simp [he, hf], (h ..).mpr ⟨a, c, rfl, rfl, p⟩, len, get⟩

/-- A result of an operation on one number. -/
theorem one {o : Others} {ψ : Nat → Val} {op : Op} {b n j : Nat} {e : Ex} {v : Val}
    {P : Nat → List Val → Prop}
    (h : ∀ x outs, op.run (.replicate op.cursors .token ++ [x]) = some (b, outs) ↔
      ∃ a, x = .word a ∧ P a outs) :
    (res op b n j [e]).eval o ψ = some v ↔ ∃ a, e.eval o ψ = some (.word a) ∧
      ∃ outs, P a outs ∧ (outs.drop op.cursors).length = n ∧
        (outs.drop op.cursors)[j]? = some v := by
  rw [res_iff]
  constructor
  · rintro ⟨vs, outs, hv, run, len, get⟩
    obtain ⟨x, _, rfl, he, hv⟩ := cons_iff.mp hv
    cases nil_iff.mp hv
    obtain ⟨a, rfl, p⟩ := (h ..).mp run
    exact ⟨a, he, outs, p, len, get⟩
  · rintro ⟨a, he, outs, p, len, get⟩
    exact ⟨[.word a], outs, by simp [he], (h ..).mpr ⟨a, rfl, p⟩, len, get⟩

theorem var_iff {o : Others} {ψ : Nat → Val} {c : Nat} {v : Val} :
    (Ex.cls c).eval o ψ = some v ↔ ψ c = v := by simp only [Ex.eval, Option.some.injEq]

theorem num_iff {o : Others} {ψ : Nat → Val} {v w : Val} : (Ex.lit v).eval o ψ = some w ↔ v = w := by
  simp only [Ex.eval, Option.some.injEq]

/-- An equation for an operation on two values. -/
theorem follows_two {op : Op} {known results : List Ex} {e f : Ex} {b : Nat}
    (h : ∀ (o : Others) (ψ : Nat → Val) x y, (∀ e ∈ known, ∃ v, e.eval o ψ = some v) →
      e.eval o ψ = some x → f.eval o ψ = some y → ∃ ys,
        op.run (.replicate op.cursors .token ++ [x, y]) = some (b, .replicate op.cursors .token ++ ys) ∧
          results.map (·.eval o ψ) = ys.map some) : Follows op known [e, f] b results := by
  intro o ψ vs k hv
  obtain ⟨x, _, rfl, he, hv⟩ := cons_iff.mp hv
  obtain ⟨y, _, rfl, hf, hv⟩ := cons_iff.mp hv
  cases nil_iff.mp hv
  exact h o ψ x y k he hf

/-- An equation for an operation on one value. -/
theorem follows_one {op : Op} {known results : List Ex} {e : Ex} {b : Nat}
    (h : ∀ (o : Others) (ψ : Nat → Val) x, (∀ e ∈ known, ∃ v, e.eval o ψ = some v) →
      e.eval o ψ = some x → ∃ ys,
        op.run (.replicate op.cursors .token ++ [x]) = some (b, .replicate op.cursors .token ++ ys) ∧
          results.map (·.eval o ψ) = ys.map some) : Follows op known [e] b results := by
  intro o ψ vs k hv
  obtain ⟨x, _, rfl, he, hv⟩ := cons_iff.mp hv
  cases nil_iff.mp hv
  exact h o ψ x k he

/-! ## The tactic -/

/-- What the runs in the goal say, as formulas about numbers. -/
macro "equation_simp" : tactic => `(tactic|
  simp only [var, num, var_iff, num_iff, cons_iff, nil_iff,
    two (op := .addOver) fun _ _ _ => addOver_iff, two (op := .subOver) fun _ _ _ => subOver_iff,
    two (op := .addWord _) fun _ _ _ => addWord_iff, two (op := .subWord _) fun _ _ _ => subWord_iff,
    two (op := .divRem) fun _ _ _ => divRem_iff, two (op := .bits) fun _ _ _ => bits_iff,
    two (op := .feltAdd) fun _ _ _ => feltAdd_iff, two (op := .feltMul) fun _ _ _ => feltMul_iff,
    one (op := .feltSplit) fun _ _ => feltSplit_iff, one (op := .isZero) fun _ _ => isZero_iff,
    addOver_iff, subOver_iff, addWord_iff, subWord_iff, divRem_iff, bits_iff, feltAdd_iff, feltMul_iff,
    feltSplit_iff, isZero_iff,
    List.forall_mem_cons, List.not_mem_nil, List.map_cons, List.map_nil, List.replicate, Op.cursors,
    List.nil_append, List.cons_append, List.drop, List.length_cons, List.length_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.append_eq, List.drop_zero, Nat.zero_add,
    Option.some.injEq, Val.word.injEq, List.cons.injEq, reduceCtorEq, forall_exists_index, and_imp,
    and_assoc, or_and_right, exists_and_left, exists_and_right, exists_eq_left, exists_eq_left',
    exists_eq_right, exists_eq_right', exists_eq, exists_eq', false_implies, implies_true, and_true,
    true_and, and_false, false_and, or_false, false_or, exists_or, exists_false, *])

/-- Say `Follows` in numbers. The hypotheses are what the earlier operations found, with
`ψ c = .word n` for the operands. The goal is what the last operation has to find. -/
macro "equation_numbers" : tactic => `(tactic| (
  first | apply follows_two | apply follows_one
  intro o ψ
  equation_simp
  intros
  subst_vars
  try equation_simp
  -- Several operations can say what one operand is.
  all_goals try simp_all only [Val.word.injEq, and_true, true_and]
  all_goals try subst_vars))

/-- The remainder is below the divisor, or a hypothesis says so. -/
macro "equation_side" : tactic => `(tactic|
  first | assumption | omega | (apply Nat.mod_lt; first | assumption | omega))

/-- Prove an equation. What is left if it does not get through is about numbers. -/
macro "equation" : tactic => `(tactic| (
  equation_numbers
  all_goals try simp only [PRIME, wordBound] at *
  all_goals
    first
    | done
    | omega
    | (simp (disch := equation_side) only [Nat.div_eq_of_lt, Nat.mod_eq_of_lt, Nat.mod_mod, Nat.and_zero,
         Nat.zero_and, Nat.or_zero, Nat.zero_or, Nat.xor_zero, Nat.zero_xor, and_true, true_and]; done)
    | (simp (disch := equation_side) only [Nat.div_eq_of_lt, Nat.mod_eq_of_lt, Nat.mod_mod, Nat.and_zero,
         Nat.zero_and, Nat.or_zero, Nat.zero_or, Nat.xor_zero, Nat.zero_xor, and_true, true_and]; omega)
    | grind
    | skip))

/-! ## The library -/

/-- `a - b` without borrow, and then `(a - b) + b`: no overflow, and `a`. -/
def addBack : Equation where
  op := .addOver
  args := [res .subOver 0 1 0 [var 0, var 1], var 1]
  branch := 0
  results := [var 0]
  sound := by equation

/-- The same for the words below 128 bits. -/
def addBackWord (w : Nat) : Equation where
  op := .addWord w
  args := [res (.subWord w) 0 1 0 [var 0, var 1], var 1]
  branch := 0
  results := [var 0]
  sound := by equation

/-- `a + b` without overflow, and then `(a + b) - b`: no borrow, and `a`. -/
def subBack : Equation where
  op := .subOver
  args := [res .addOver 0 1 0 [var 0, var 1], var 1]
  branch := 0
  results := [var 0]
  sound := by equation

/-- And `(a + b) - a`. -/
def subFront : Equation where
  op := .subOver
  args := [res .addOver 0 1 0 [var 0, var 1], var 0]
  branch := 0
  results := [var 1]
  sound := by equation

/-- The same for the words below 128 bits. -/
def subBackWord (w : Nat) : Equation where
  op := .subWord w
  args := [res (.addWord w) 0 1 0 [var 0, var 1], var 1]
  branch := 0
  results := [var 0]
  sound := by equation

/-- And `(a + b) - a`. -/
def subFrontWord (w : Nat) : Equation where
  op := .subWord w
  args := [res (.addWord w) 0 1 0 [var 0, var 1], var 0]
  branch := 0
  results := [var 1]
  sound := by equation

/-- `a < b`, so `a / b = 0` with the remainder `a`. -/
def smallDivision : Equation where
  op := .divRem
  known := [res .subOver 1 1 0 [var 0, var 1]]
  args := [var 0, var 1]
  branch := 0
  results := [num 0, var 0]
  sound := by equation

/-- The remainder of a division, divided by the same number. -/
def remainderAgain : Equation where
  op := .divRem
  args := [res .divRem 0 2 1 [var 0, var 1], var 1]
  branch := 0
  results := [num 0, res .divRem 0 2 1 [var 0, var 1]]
  sound := by equation

/-- The equations that the checker uses, in this order. -/
def library : List Equation :=
  [addBack, subBack, subFront, smallDivision, remainderAgain] ++
    [8, 16, 32, 64].flatMap fun w => [addBackWord w, subBackWord w, subFrontWord w]

end HairyCairoSpec.Improve.Rules
