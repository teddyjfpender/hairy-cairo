import HairyCairoChecker.Improve.JoinRun

/-! # The gas that refunds can still give back

`redeposit_gas` adds to the gas counter. The counter stays small all the same, because a refund returns only what
the program withdrew before and did not use. `Join.reserve` proposes an amount for each statement: what the
refunds after it can return at most, without what later withdrawals pay for. `Join.banked` checks the
amounts. Then the counter and the amount of its statement together never grow (`gas_step`), so the counter stays
below the gas at the start of the run and the amount there.

A program that squashes a dictionary is not covered, since what a squash returns depends on the run.
-/

namespace HairyCairoChecker.Improve

open HairyCairoChecker (Impl)
open HairyCairoChecker.Gas.Pointers (strictSem)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext)

/-! ## Amounts -/

/-- An amount of gas, with a number of uses for each builtin that has its own price, as in `Tariff`. -/
structure Owed where
  /-- The part without builtins. -/
  amount : Nat := 0
  /-- Uses of each priced builtin. -/
  tokens : List Nat := []
deriving BEq, Repr, Inhabited

namespace Owed

private def sums (π : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | n, x :: xs => x * π n + sums π (n + 1) xs

/-- The amount when the builtins cost `π`. -/
def worth (π : Nat → Nat) (a : Owed) : Nat := a.amount + sums π 0 a.tokens

private def zip (f : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | [], ys => ys.map (f 0)
  | xs, [] => xs.map (f · 0)
  | x :: xs, y :: ys => f x y :: zip f xs ys

/-- Both amounts. -/
def add (a b : Owed) : Owed := ⟨a.amount + b.amount, zip (· + ·) a.tokens b.tokens⟩

/-- The first amount without the second, or nothing where the second is larger. -/
def less (a b : Owed) : Owed := ⟨a.amount - b.amount, zip (· - ·) a.tokens b.tokens⟩

/-- The larger of two amounts, for each builtin. -/
def most (a b : Owed) : Owed := ⟨max a.amount b.amount, zip max a.tokens b.tokens⟩

private def below : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, [] => x == 0 && below xs []
  | x :: xs, y :: ys => x ≤ y && below xs ys

/-- At most the second amount, for each builtin. -/
def le (a b : Owed) : Bool := a.amount ≤ b.amount && below a.tokens b.tokens

/-- At most `2^127`, whatever small prices the builtins have. -/
def small (a : Owed) : Bool :=
  a.tokens.length ≤ Sierra.Price.slots.length && a.amount + a.tokens.sum * Sierra.Price.cap ≤ 2 ^ 127

variable {π : Nat → Nat}

private theorem sums_zero : ∀ (n : Nat) (xs : List Nat), below xs [] = true → sums π n xs = 0
  | _, [], _ => rfl
  | n, x :: xs, h => by
    simp only [below, Bool.and_eq_true, beq_iff_eq] at h
    simp [sums, h.1, sums_zero (n + 1) xs h.2]

private theorem sums_le : ∀ (n : Nat) (xs ys : List Nat), below xs ys = true → sums π n xs ≤ sums π n ys
  | _, [], _, _ => Nat.zero_le _
  | n, x :: xs, [], h => by rw [sums_zero n (x :: xs) h]; exact Nat.zero_le _
  | n, x :: xs, y :: ys, h => by
    simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h.1) (sums_le (n + 1) xs ys h.2)

theorem worth_le {a b : Owed} (h : a.le b = true) : a.worth π ≤ b.worth π := by
  simp only [le, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.add_le_add h.1 (sums_le 0 _ _ h.2)

private theorem sums_add : ∀ (n : Nat) (xs ys : List Nat), sums π n (zip (· + ·) xs ys) = sums π n xs + sums π n ys
  | n, [], ys => by simp [zip, sums]
  | n, x :: xs, [] => by simp [zip, sums]
  | n, x :: xs, y :: ys => by simp only [zip, sums, sums_add (n + 1) xs ys, Nat.add_mul]; omega

theorem worth_add (a b : Owed) : (a.add b).worth π = a.worth π + b.worth π := by
  simp only [add, worth, sums_add]; omega

private theorem sums_small : ∀ (n : Nat) (xs : List Nat), (∀ i < xs.length, π (n + i) ≤ Sierra.Price.cap) →
    sums π n xs ≤ xs.sum * Sierra.Price.cap
  | _, [], _ => by simp [sums]
  | n, x :: xs, h => by
    have here := Nat.mul_le_mul_left x (h 0 (by simp))
    have rest := sums_small (n + 1) xs fun i lt => by
      have := h (i + 1) (by simpa using lt)
      rwa [show n + 1 + i = n + (i + 1) by omega]
    simp only [sums, List.sum_cons, Nat.add_mul, Nat.add_zero] at here ⊢
    omega

theorem worth_small {R : RunContext} {a : Owed} (h : a.small = true) (costs : Trust.BuiltinCosts R) :
    a.worth (Join.pricesOf R) ≤ 2 ^ 127 := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at h
  have := sums_small (π := Join.pricesOf R) 0 a.tokens fun i lt => by
    have lt : i < Sierra.Price.slots.length := by omega
    have mem : Sierra.Price.slots.getD i 0 ∈ Sierra.Price.slots := by simp [List.getD, List.getElem?_eq_getElem lt]
    rw [Nat.zero_add]
    exact Nat.le_of_lt (costs.read mem).2
  simp only [worth]
  omega

private theorem sums_price : ∀ (n : Nat) (xs : List Nat), ((xs.zipIdx n).map fun x => x.1 * π x.2).sum = sums π n xs
  | _, [] => rfl
  | n, x :: xs => by simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, sums, sums_price (n + 1) xs]

end Owed

/-- What the withdrawal or refund of a statement moves. -/
def moved (t : Tariff) (site : Nat) : Owed := ⟨t.amount site, t.tokens site⟩

private theorem moved_worth (t : Tariff) (π : Nat → Nat) (site : Nat) : (moved t site).worth π = t.price π site := by
  simp only [moved, Owed.worth, Tariff.price, Owed.sums_price]

/-! ## The check -/

/-- The amount at a statement. -/
def Join.owed (φ : Array Owed) (i : Nat) : Owed := φ[i]?.getD {}

namespace Join

variable (J : Join)

/-- The amount of a statement covers what follows. A refund uses it up, a withdrawal adds to it, and a call
needs what the function and the rest of the caller need. -/
def covers (φ : Array Owed) (i : Nat) : Bool :=
  let cost := moved J.pair.new.tariff i
  match J.pair.new.listing.rows[i]? with
  | some (.op lib _ _ brs) => match J.pair.decl lib with
    | some (.known .refund) => brs.all fun (t, _) => ((owed φ t).add cost).le (owed φ i)
    | some (.known .withdraw) => match brs with
      | [(t, _), (u, _)] => (owed φ t).le ((owed φ i).add cost) && (owed φ u).le (owed φ i)
      | _ => false
    | some .squash | none => false
    | some _ => brs.all fun (t, _) => (owed φ t).le (owed φ i)
  | some (.call entry _ _ _) => ((owed φ entry).add (owed φ (i + 1))).le (owed φ i)
  | some (.skip t) => (owed φ t).le (owed φ i)
  | _ => true

/-- Amounts that cover every reachable statement. The result is not trusted. -/
def reserve : Array Owed := Id.run do
  let rows := J.pair.new.listing.rows
  let T := J.typing
  let mut φ : Array Owed := .replicate rows.size {}
  -- The amounts only grow, and more rounds than this mean that no small ones exist.
  for _ in [0:256] do
    let mut still := true
    for k in [0:rows.size] do
      let i := rows.size - 1 - k
      if let some (some _) := T[i]? then
        let cost := moved J.pair.new.tariff i
        let need : Owed := match rows[i]? with
          | some (.op lib _ _ brs) => match J.pair.decl lib, brs with
            | some (.known .refund), _ => brs.foldl (init := {}) fun a (t, _) => a.most ((owed φ t).add cost)
            | some (.known .withdraw), [(t, _), (u, _)] => ((owed φ t).less cost).most (owed φ u)
            | _, _ => brs.foldl (init := {}) fun a (t, _) => a.most (owed φ t)
          | some (.call entry _ _ _) => (owed φ entry).add (owed φ (i + 1))
          | some (.skip t) => owed φ t
          | _ => {}
        unless need == owed φ i do
          φ := φ.set! i need
          still := false
    if still then break
  return φ

/-- **Refunds return no more than what was withdrawn or was there at the start.** -/
def banked : Bool :=
  let φ := J.reserve
  let T := J.typing
  (J.code.funcs.all fun f => (owed φ f.entry).small) &&
    (List.range J.pair.new.listing.rows.size).all fun i => match T[i]? with
      | some (some _) => J.covers φ i
      | _ => true

end Join

/-! ## One operation -/

variable {J : Join} {R : RunContext} {φ : Array Owed} {i lib b g : Nat} {k : Impl} {ss ts : List Shape}
  {tss : List (List Shape)} {ins outs : List Value}

variable (R φ) in
/-- The amount at a statement, with the prices of the run. -/
def Join.due (i : Nat) : Nat := (Join.owed φ i).worth (Join.pricesOf R)

theorem carries_cell : ∀ {ts : List Shape} {outs : List Value}, Carries R g ts outs → ∀ {n : Nat} {w : Value},
    ts[n]? = some .gas → outs[n]? = some w → ∃ c, w = [c] ∧ c.val = g
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, h, 0, _, a, b => by cases a; cases b; exact h.1.2 rfl
  | _ :: _, _ :: _, h, n + 1, _, a, b => carries_cell h.2 (n := n) (by simpa using a) (by simpa using b)

private theorem withdraw_outs (h : J.agrees i k ss tss .withdraw = true) (rel : (strictSem k R).rel b ins outs) :
    ∃ rc c, outs = [[rc], [c]] := by
  unfold Join.agrees at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, -, rfl, -⟩ := rel; exact ⟨_, _, rfl⟩
  · obtain ⟨_, _, _, -, rfl, -⟩ := rel; exact ⟨_, _, rfl⟩
  · obtain ⟨_, _, _, -, _, _, _, -, rfl, -⟩ := rel; exact ⟨_, _, rfl⟩
  · cases h

private theorem refund_outs (h : J.agrees i k ss tss .refund = true) (rel : (strictSem k R).rel b ins outs) :
    ∃ c, outs = [[c]] := by
  unfold Join.agrees at h
  dsimp only at h
  split at h
  · obtain ⟨-, _, -, rfl⟩ := rel; exact ⟨_, rfl⟩
  · obtain ⟨-, _, -, rfl⟩ := rel; exact ⟨_, rfl⟩
  · cases h

/-- **The counter and the amount of its statement together do not grow.** The operands hold the counter `g`.
The results hold a counter `g'`, unless there is none. -/
theorem gas_step {d : Decl} {args : List Nat} {brs : List (Nat × List Nat)} {t : Nat} {xs : List Nat}
    (row : J.pair.new.listing.rows[i]? = some (.op lib i args brs)) (covers : J.covers φ i = true)
    (target : brs[b]? = some (t, xs)) (decl : J.pair.decl lib = some d)
    (join : J.joinable lib i d k ss tss = true) (at_ : tss[b]? = some ts)
    (rel : k ≠ .wordWitness → (strictSem k R).rel b ins outs) (fit : AllFit ss ins) (carry : Carries R g ss ins)
    (costs : Trust.BuiltinCosts R)
    (reply : (J.call lib).isSome = true → gasIn ts outs ≤ gasIn ss ins) :
    ∃ g', (∀ {n : Nat} {w : Value}, ts[n]? = some .gas → outs[n]? = some w → ∃ c, w = [c] ∧ c.val = g') ∧
      (.gas ∈ ts → .gas ∈ ss) ∧ g' + Join.due R φ t ≤ g + Join.due R φ i ∧
      (.gas ∉ ss → Join.due R φ t ≤ Join.due R φ i) := by
  have mem : (t, xs) ∈ brs := List.mem_of_getElem? target
  simp only [Join.covers, row, decl] at covers
  have same (h : (brs.all fun (t, _) => (Join.owed φ t).le (Join.owed φ i)) = true) :
      Join.due R φ t ≤ Join.due R φ i := Owed.worth_le (List.all_eq_true.mp h _ mem)
  have none (p : ts.all plain = true) {n : Nat} {w : Value} (h : ts[n]? = some .gas) : ∃ c, w = [c] ∧ c.val = g :=
    (plain_no_gas p (List.mem_of_getElem? h)).elim
  cases d with
  | known op =>
    replace rel := rel (no_split join)
    by_cases pure : Pure op = true
    · have le := same (by cases op <;> first | exact covers | cases pure)
      have move := flow join pure at_ rel fit.1 carry
      exact ⟨g, carries_cell move.1, move.2, by omega, fun _ => le⟩
    · cases op <;> first | exact (pure rfl).elim | skip
      · obtain ⟨gas, shapes⟩ := withdraw_shapes join
        have shape := shapes ts (List.mem_of_getElem? at_)
        have move := (J.agrees_withdraw join costs (carries_tabled carry) at_ rel).2
        rw [gas_in carry fit.1 gas] at move
        obtain ⟨rc, c, rfl⟩ := withdraw_outs join rel
        subst shape
        simp only [gasIn, List.zip_cons_cons, List.findSome?_cons, Option.getD_some] at move
        dsimp only at covers
        split at covers
        · simp only [Bool.and_eq_true] at covers
          have one := Owed.worth_le (π := Join.pricesOf R) covers.1
          have two := Owed.worth_le (π := Join.pricesOf R) covers.2
          rw [Owed.worth_add, moved_worth] at one
          refine ⟨c.val, fun {n w} h v => ?_, fun _ => gas, ?_, fun no => (no gas).elim⟩
          · match n, h, v with
            | 1, _, v => cases v; exact ⟨c, rfl, rfl⟩
          · rcases move with ⟨rfl, enough, eq⟩ | ⟨rfl, -, eq⟩ <;> cases target <;>
              simp only [Join.due] <;> omega
        · cases covers
      · obtain ⟨rfl, shapes⟩ := refund_shapes join
        have shape := shapes ts (List.mem_of_getElem? at_)
        obtain ⟨-, -, eq⟩ := J.agrees_refund join costs at_ rel fit
        rw [gas_in carry fit.1 (by simp)] at eq
        obtain ⟨c, rfl⟩ := refund_outs join rel
        subst shape
        simp only [gasIn, List.zip_cons_cons, List.findSome?_cons, Option.getD_some] at eq
        have le := Owed.worth_le (π := Join.pricesOf R) (List.all_eq_true.mp covers _ mem)
        rw [Owed.worth_add, moved_worth] at le
        dsimp only at le
        refine ⟨c.val, fun {n w} h v => ?_, fun _ => by simp, by simp only [Join.due]; omega, fun no => (no (by simp)).elim⟩
        match n, h, v with
        | 0, _, v => cases v; exact ⟨c, rfl, rfl⟩
  | function n =>
    have le := same covers
    simp only [Join.joinable, Bool.and_eq_true, beq_iff_eq] at join
    obtain ⟨⟨_, computes⟩, rfl⟩ := join
    have p := function_plain computes ts (List.mem_of_getElem? at_)
    exact ⟨g, fun h _ => none p h, fun h => (plain_no_gas p h).elim, by omega, fun _ => le⟩
  | total => exact (Bool.false_ne_true join).elim
  | squash => cases covers
  | other =>
    have le := same covers
    simp only [Join.joinable, Bool.and_eq_true, Bool.or_eq_true] at join
    rcases join.2 with closed | price
    · have p := closedAll_plain (List.all_eq_true.mp closed ts (List.mem_of_getElem? at_))
      exact ⟨g, fun h _ => none p h, fun h => (plain_no_gas p h).elim, by omega, fun _ => le⟩
    · split at price
      · have : ts = [.prices] := List.mem_singleton.mp (List.mem_of_getElem? at_)
        subst this
        exact ⟨g, fun {n _} h _ => by cases n <;> simp at h, by simp, by omega, fun _ => le⟩
      · exact (Bool.false_ne_true price).elim
  | syscall ws =>
    have le := same covers
    replace rel := rel (by rintro rfl; simp [Join.joinable] at join)
    simp only [Join.joinable] at join
    split at join
    · rename_i op as ds f
      simp only [Bool.and_eq_true, beq_iff_eq] at join
      obtain ⟨⟨⟨⟨⟨⟨⟨call, -⟩, -⟩, -⟩, -⟩, closed⟩, other⟩, -⟩ := join
      have less := reply (by simp [call])
      rw [gas_in carry fit.1 (by simp)] at less
      obtain ⟨_, ptr, _, _, r, -, -, -, -, rfl, rfl⟩ := rel
      have shape : ∃ us, ts = .gas :: .system :: us ∧ us.all plain = true := by
        rcases (by unfold Sierra.SystemCall.Reply.branch; split <;> simp : r.branch = 0 ∨ r.branch = 1) with z | z <;>
          rw [z] at at_ <;> cases at_
        · exact ⟨ds, rfl, closedAll_plain closed⟩
        · exact ⟨[f], rfl, closedAll_plain (by simp [Shape.closedAll, other])⟩
      obtain ⟨us, rfl, p⟩ := shape
      have cell : gasIn (.gas :: .system :: us) (op.results ptr r) = r.gas.val := by
        simp [gasIn, Sierra.SystemCall.results]
      rw [cell] at less
      refine ⟨r.gas.val, fun {n w} h v => ?_, fun _ => by simp, by omega, fun no => (no (by simp)).elim⟩
      match n, h, v with
      | 0, _, v =>
        simp only [Sierra.SystemCall.results, List.getElem?_cons_zero, Option.some.injEq] at v
        exact ⟨_, v.symm, rfl⟩
      | n + 2, h, _ => exact (plain_no_gas p (List.mem_of_getElem? (i := n) (by simpa using h))).elim
    · cases join

end HairyCairoChecker.Improve
