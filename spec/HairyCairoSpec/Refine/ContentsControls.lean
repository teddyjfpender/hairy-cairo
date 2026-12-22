import HairyCairoSpec.Refine.ContentsOps
import HairyCairoSpec.Sierra.Libfuncs.Dictionary
import HairyCairoSpec.Sierra.Libfuncs.Locals
import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # What `Selects` and `Rule` refuse

Controls for the sound half of exact contents, on small programs over the
declared types of `toy`.

* `panic_selects`: the panic helper, which allocates an array and appends one
  word, selects exactly that word. No allocator is assumed honest.
* `countdown_selects`: a program that calls a function that calls itself, and
  allocates once per round, has the rule-based proof for every number of rounds.
* `wrong_word_refused`: with any other panic word the claim is false.
* `missing_store_refused`: if the append does not record its store, no result
  at all can be claimed.
* `dict_get_no_rule`, `pedersen_no_rule`: under the bare premises on memory these
  two operations have no rule, whatever address-free step is proposed. They need
  a premise in `Frame.hold`, or a fact about the whole run.
* `nullable_from_box_no_rule`: a prover may place a box at address zero, where its
  pointer reads as null. A premise that boxes are elsewhere would give a rule.

The controls of the whole contract (an empty domain, an address as a number, a
wrong gas amount) are in `HairyCairoChecker/Target/ExactContents.lean`.
-/

namespace HairyCairoSpec.Refine.Contents

open HairyCairoSpec.Sierra HairyCairoSpec.Refine.WriteOnce

/-- Type 0 is `felt252`, 1 an array of it, 2 a box of it, 3 a builtin pointer,
4 a `NonZero` of type 0, 5 an array of boxes and 6 a nullable `felt252`. -/
def toy : Decls where
  node
    | 0 => some ⟨false, .num 0 PRIME (by omega)⟩
    | 1 => some ⟨false, .arr 0⟩
    | 2 => some ⟨false, .box 0⟩
    | 3 => some ⟨false, .cursor⟩
    | 4 => some ⟨true, .num 0 PRIME (by omega)⟩
    | 5 => some ⟨false, .arr 2⟩
    | 6 => some ⟨false, .nullable 0⟩
    | _ => none
  size
    | 1 | 5 => 2
    | _ => 1

/-- No premise beyond total, field-indexed memory. -/
def bare (cap : Nat) : Frame := ⟨toy, cap, fun _ => True⟩

/-- A heap with one value in every cell. -/
def flat (c : Felt) : RunContext := ⟨fun _ => some c, 0⟩

theorem flat_admits (cap : Nat) (c : Felt) : (bare cap).Admits (flat c) := ⟨fun _ => rfl, fun _ => rfl, trivial⟩

/-- A `felt252` reads as its value, in any memory. -/
theorem toy_num {cap : Nat} {start : Nat → Option Felt} {H : Heap} {x : Int} {c : Value} :
    Reads ⟨toy, cap, start, H⟩ (.num x) 0 c ↔ c = [Felt.ofInt x] ∧ 0 ≤ x ∧ x < PRIME := by
  simp only [Reads, toy, Option.some.injEq, Node.mk.injEq, Shape.num.injEq]
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, _, _, rest⟩
    exact rest
  · rintro ⟨rfl, rest⟩
    exact ⟨_, _, _, by omega, ⟨rfl, rfl, rfl⟩, rfl, by simp, rfl, rest⟩

/-! ## Panic data -/

/-- The payload helper of a panic: a new array, the word, an append. `store` says
whether the append records what it stored, as the checker's recorded meaning does. -/
def panicCode (store : Bool) (w : Int) : Nat → Option PStmt
  | 0 => some (.invoke (fun _ => arrayNew) [] [(1, [0])])
  | 1 => some (.invoke (fun _ => felt252Const w) [] [(2, [1])])
  | 2 => some (.invoke (if store then recordSem fun _ => arrayAppend else fun _ => arrayAppend) [0, 1] [(3, [2])])
  | 3 => some (.ret [2])
  | _ => none

/-- The same helper without addresses. -/
def panicSource (cap : Nat) (w : Int) : Nat → Option AStmt
  | 0 => some (.invoke (newF 1) [] [(1, [0])])
  | 1 => some (.invoke (constF 0 w) [] [(2, [1])])
  | 2 => some (.invoke (appendF cap 1 1 0) [0, 1] [(3, [2])])
  | 3 => some (.ret [2])
  | _ => none

/-- It takes nothing and returns an array of `felt252`. -/
def panicFace : Face := ⟨0, [], [], [1]⟩

variable {cap : Nat} {hold : List Value → RunContext → Prop} {start : List Value → Nat → Option Felt} {w w' : Int}

/-- **The panic word is part of the claim**, for every memory and every address. -/
theorem panic_selects (one : 1 ≤ cap) (low : 0 ≤ w) (high : w < PRIME) :
    Selects toy cap hold start (panicCode true w) panicFace (· = []) fun _ => [.arr [.num w]] := by
  refine selects_of_matches (Q := panicSource cap w) (fun args i st q => ?_) ?_
  · match i with
    | 0 => cases q; exact ⟨_, rfl, .invoke (rule_new (u := 0) rfl rfl (Nat.zero_lt_one))⟩
    | 1 => cases q; exact ⟨_, rfl, .invoke (rule_const (nz := false) rfl rfl low high (by simp))⟩
    | 2 => cases q; exact ⟨_, rfl, .invoke (rule_append (S := ⟨toy, cap, hold args⟩) rfl rfl)⟩
    | 3 => cases q; exact ⟨_, rfl, .ret⟩
    | _ + 4 => cases q
  · rintro _ rfl
    refine ⟨rfl, ?_⟩
    refine .invoke (outs := [(1, .arr [])]) rfl rfl rfl rfl rfl ?_
    refine .invoke (outs := [(0, .num w)]) rfl rfl rfl rfl rfl ?_
    refine .invoke (b := 0) (outs := [(1, .arr [.num w])]) rfl rfl ?_ rfl rfl (.ret rfl rfl)
    simp [appendF, one]

/-- The helper does return, in a heap that holds the word. Without the recorded store any heap will do. -/
theorem panic_returns (store : Bool) (c : Felt) (h : store = true → c = Felt.ofInt w) :
    Returns (panicCode store w) (flat c) 0 [] [[0, 0 + Felt.ofNat' 1]] := by
  refine .invoke (outs := [[0, 0]]) rfl rfl rfl ⟨rfl, rfl, 0, rfl⟩ rfl rfl ?_
  refine .invoke (outs := [[Felt.ofInt w]]) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (vals := [[0, 0], [Felt.ofInt w]]) (outs := [[0, 0 + Felt.ofNat' 1]]) rfl rfl ?_ ?_ rfl rfl
    (.ret rfl rfl)
  · cases store <;> exact ⟨0, 0, _, rfl⟩
  · cases store with
    | false => exact ⟨rfl, 0, 0, _, rfl, rfl⟩
    | true =>
      refine ⟨⟨rfl, 0, 0, _, rfl, rfl⟩, fun a b v e => ?_⟩
      cases e
      exact ⟨0, ⟨rfl, by decide⟩, by simp [flat, h rfl], trivial⟩

/-- **A wrong panic word is refused**, whatever word is claimed instead. -/
theorem wrong_word_refused (one : 1 ≤ cap) (field : cap < PRIME) (low : 0 ≤ w) (high : w < PRIME) (ne : w' ≠ w) :
    ¬Selects toy cap (fun _ _ => True) start (panicCode true w) panicFace (· = []) fun _ => [.arr [.num w']] := by
  intro h
  have := (panic_selects one low high).agree field h rfl (flat_admits cap (Felt.ofInt w)) Shown.nil
    (panic_returns true _ fun _ => rfl)
  simp only [List.cons.injEq, AVal.arr.injEq, AVal.num.injEq, and_true] at this
  exact ne this.symm

/-- What the returned cells hold in a flat heap. -/
private theorem flat_word (one : 1 ≤ cap) {st : Nat → Option Felt} (c : Felt) :
    Shown ⟨toy, cap, st, (flat c).heap⟩ [.arr [.num c.val]] [1] [[0, 0 + Felt.ofNat' 1]] := by
  refine Shown.cons_iff.mpr ⟨?_, .nil⟩
  refine Reads.append (W := ⟨toy, cap, st, (flat c).heap⟩) (vs := []) (g := [c]) (u := 0) (nz := false) rfl ?_ rfl ?_
    (by simp) (by simpa [toy] using one)
  · simp only [Reads]
    exact ⟨false, 0, 0, 0, [], rfl, rfl, by simp, rfl, by decide, ⟨trivial, rfl⟩, by simp, by simp⟩
  · refine toy_num.mpr ⟨?_, Int.natCast_nonneg _, Int.ofNat_lt.mpr c.isLt⟩
    rw [Felt.ofInt_natCast]
    exact congrArg (fun x => [x]) (Fin.ext (val_small c.isLt).symm)

/-- **A missing store is refused.** If the append only relates pointers, two
memories show two words, so no result can be claimed, right or wrong. -/
theorem missing_store_refused (one : 1 ≤ cap) (field : cap < PRIME) (w : Int) (spec : List AVal → List AVal) :
    ¬Selects toy cap (fun _ _ => True) start (panicCode false w) panicFace (· = []) spec := by
  intro h
  have show_ : ∀ c : Felt, spec [] = [.arr [.num c.val]] := fun c =>
    Shown.unique field ((h [] rfl (flat c) [] (flat_admits cap c) Shown.nil).2 _ (panic_returns false c (by simp)))
      (flat_word one c)
  have := (show_ 0).symm.trans (show_ 1)
  simp at this
  exact absurd this (by decide)

/-! ## Loops, calls and any number of allocations -/

/-- `main(n)` makes an array and calls `fill(n, array)`. That function returns at
zero. Otherwise it boxes `n - 1`, appends the box and calls itself. -/
def countdown : Nat → Option PStmt
  | 0 => some (.invoke (fun _ => arrayNew) [] [(1, [1])])
  | 1 => some (.call 3 [0, 1] [0, 1] [2])
  | 2 => some (.ret [2])
  | 3 => some (.invoke (fun _ => duplicate) [0] [(4, [0, 6])])
  | 4 => some (.invoke (fun _ => felt252IsZero) [6] [(12, []), (5, [7])])
  | 5 => some (.invoke (fun _ => dropValue) [7] [(6, [])])
  | 6 => some (.invoke (fun _ => felt252Const 1) [] [(7, [8])])
  | 7 => some (.invoke (fun _ => felt252BinOp (· - ·)) [0, 8] [(8, [0])])
  | 8 => some (.invoke (fun _ => duplicate) [0] [(9, [0, 9])])
  | 9 => some (.invoke (HeapSem.atRun (intoBox 1)) [9] [(10, [10])])
  | 10 => some (.invoke (recordSem fun _ => arrayAppend) [1, 10] [(11, [1])])
  | 11 => some (.call 3 [0, 1] [0, 1] [1])
  | 12 => some (.ret [1])
  | _ => none

/-- The same program without addresses. -/
def countdownSource (cap : Nat) : Nat → Option AStmt
  | 0 => some (.invoke (newF 5) [] [(1, [1])])
  | 1 => some (.call 3 [0, 1] [0, 1] [2])
  | 2 => some (.ret [2])
  | 3 => some (.invoke (dupF 0 0 0) [0] [(4, [0, 6])])
  | 4 => some (.invoke (isZeroF 0 4) [6] [(12, []), (5, [7])])
  | 5 => some (.invoke (dropF 4) [7] [(6, [])])
  | 6 => some (.invoke (constF 0 1) [] [(7, [8])])
  | 7 => some (.invoke (feltF (· - ·) 0) [0, 8] [(8, [0])])
  | 8 => some (.invoke (dupF 0 0 0) [0] [(9, [0, 9])])
  | 9 => some (.invoke (boxF 0 2) [9] [(10, [10])])
  | 10 => some (.invoke (appendF cap 1 5 2) [1, 10] [(11, [1])])
  | 11 => some (.call 3 [0, 1] [0, 1] [1])
  | 12 => some (.ret [1])
  | _ => none

/-- `n - 1` down to `0`, each in a box. -/
def rounds : Nat → List AVal
  | 0 => []
  | n + 1 => .box (.num n) :: rounds n

private theorem round_down {n : Nat} (small : n + 1 < PRIME) :
    ((Felt.ofInt ((n + 1 : Nat) : Int) - Felt.ofInt 1).val : Int) = n := by
  rw [Felt.val_sub, Felt.val_ofInt, Felt.val_ofInt]
  simp only [PRIME_eq] at *
  omega

/-- `fill` evaluates, by induction on the number of rounds. -/
private theorem fill_eval (field : cap < PRIME) : ∀ (n : Nat) (old : List AVal), old.length + n ≤ cap →
    Eval (countdownSource cap) 3 (Env.ofList [0, 1] [(0, .num n), (5, .arr old)]) [(5, .arr (old ++ rounds n))]
  | 0, old, _ => by
    refine .invoke (outs := [(0, .num (0 : Nat)), (0, .num (0 : Nat))]) rfl rfl rfl rfl rfl ?_
    refine .invoke (b := 0) (outs := []) rfl rfl rfl rfl rfl ?_
    rw [show old ++ rounds 0 = old from List.append_nil _]
    exact .ret rfl rfl
  | n + 1, old, small => by
    have low : n + 1 < PRIME := by omega
    have down := round_down low
    have go : Felt.ofInt ((n + 1 : Nat) : Int) ≠ 0 := by
      intro h
      have h := congrArg Fin.val h
      rw [Felt.ofInt_natCast, val_small low] at h
      cases h
    refine .invoke (outs := [(0, .num (n + 1 : Nat)), (0, .num (n + 1 : Nat))]) rfl rfl rfl rfl rfl ?_
    refine .invoke (b := 1) (vals := [(0, .num (n + 1 : Nat))]) (outs := [(4, .num (n + 1 : Nat))]) rfl rfl
      (by simp only [isZeroF, ite_true, ite_eq_right go]) rfl rfl ?_
    refine .invoke (outs := []) rfl rfl rfl rfl rfl ?_
    refine .invoke (outs := [(0, .num 1)]) rfl rfl rfl rfl rfl ?_
    refine .invoke (b := 0) (vals := [(0, .num (n + 1 : Nat)), (0, .num 1)]) (outs := [(0, .num n)]) rfl rfl
      (by simp only [feltF, and_self, ite_true, down]) rfl rfl ?_
    refine .invoke (outs := [(0, .num n), (0, .num n)]) rfl rfl rfl rfl rfl ?_
    refine .invoke (outs := [(2, .box (.num n))]) rfl rfl rfl rfl rfl ?_
    refine .invoke (b := 0) (vals := [(5, .arr old), (2, .box (.num n))]) (outs := [(5, .arr (old ++ [.box (.num n)]))]) rfl rfl
      (by simp only [appendF, true_and]; rw [ite_eq_left (by omega)]) rfl rfl ?_
    have rest := fill_eval field n (old ++ [.box (.num n)]) (by simp; omega)
    rw [List.append_assoc] at rest
    exact .call rfl rfl rest rfl (.ret rfl rfl)

/-- **A recursive function that allocates in every round.** For every `n` up to
the bound, whatever `main` returns reads as the boxes of `n - 1` down to `0`.
There are `n + 1` allocations, and none is assumed fresh. -/
theorem countdown_selects (field : cap < PRIME) : Selects toy cap hold start countdown ⟨0, [0], [0], [5]⟩
    (fun xs => ∃ n : Nat, n ≤ cap ∧ xs = [.num n]) fun
      | [.num n] => [.arr (rounds n.toNat)]
      | _ => [] := by
  refine selects_of_matches (Q := countdownSource cap) (fun args i st q => ?_) ?_
  · have same := similar_eq toy
    match i with
    | 0 => cases q; exact ⟨_, rfl, .invoke (rule_new (u := 2) rfl rfl Nat.zero_lt_one)⟩
    | 1 => cases q; exact ⟨_, rfl, .call⟩
    | 2 => cases q; exact ⟨_, rfl, .ret⟩
    | 3 => cases q; exact ⟨_, rfl, .invoke (rule_dup same rfl rfl)⟩
    | 4 => cases q; exact ⟨_, rfl, .invoke (rule_isZero (nz := false) rfl rfl rfl ⟨Int.le_refl _, Int.le_refl _⟩)⟩
    | 5 => cases q; exact ⟨_, rfl, .invoke (rule_drop 4)⟩
    | 6 => cases q; exact ⟨_, rfl, .invoke (rule_const (nz := false) rfl rfl (by decide) (by decide) (by simp))⟩
    | 7 => cases q; exact ⟨_, rfl, .invoke (rule_felt _ rfl rfl)⟩
    | 8 => cases q; exact ⟨_, rfl, .invoke (rule_dup same rfl rfl)⟩
    | 9 => cases q; exact ⟨_, rfl, .invoke (rule_box rfl rfl rfl)⟩
    | 10 => cases q; exact ⟨_, rfl, .invoke (rule_append (S := ⟨toy, cap, hold args⟩) rfl rfl)⟩
    | 11 => cases q; exact ⟨_, rfl, .call⟩
    | 12 => cases q; exact ⟨_, rfl, .ret⟩
    | _ + 13 => cases q
  · rintro _ ⟨n, small, rfl⟩
    refine ⟨rfl, .invoke (outs := [(5, .arr [])]) rfl rfl rfl rfl rfl ?_⟩
    exact .call rfl rfl (fill_eval field n [] (by simpa using small)) rfl (.ret rfl rfl)

/-! ## Operations without a rule -/

/-- All cells `x`, except those whose residue is `k`, which hold `y`. -/
private def two (k : Nat) (x y : Felt) : RunContext := ⟨fun a => some (if a % PRIME = k then y else x), 0⟩

private theorem two_admits (cap k : Nat) (x y : Felt) : (bare cap).Admits (two k x y) :=
  ⟨fun _ => rfl, fun a => by simp [two], trivial⟩

private theorem cursor_zero {cap : Nat} {H : RunContext} : Reads ((bare cap).view (fun _ => some 0) H) (.used 0) 3 [0] := by
  simp only [Reads]
  exact ⟨false, 0, rfl, rfl, by simp, rfl, rfl, Nat.zero_le _⟩

private theorem num_zero {cap : Nat} {H : RunContext} : Reads ((bare cap).view (fun _ => some 0) H) (.num 0) 0 [0] :=
  toy_num.mpr ⟨rfl, by decide, by decide⟩

/-- A result that every value of a cell can take is no result. -/
private theorem no_choice {v : Int} (out : ∀ y : Felt, y = Felt.ofInt v) : False :=
  absurd ((out 0).trans (out 1).symm) (by decide)

/-- **`felt252_dict_get` has no rule of this form.** Under the bare premises the
value read is the prover's choice, so no step can predict it. -/
theorem dict_get_no_rule (f : Step) (b k : Nat) (v : Int)
    (e : f [(3, .used 0), (0, .num 0)] = some (b, [(3, .used k), (0, .num v)])) :
    ¬Rule (bare cap) (HeapSem.atRun dictGet) f := by
  intro rule
  refine no_choice (v := v) fun y => ?_
  have r := (rule (two 1 0 y) (fun _ => some 0) (two_admits cap 1 0 y) [[0], [0]] _
    (Carries.cons_iff.mpr ⟨cursor_zero, Carries.cons_iff.mpr ⟨num_zero, .nil⟩⟩) _ _ e).2 0 [[0 + Felt.ofNat' 3], [y]]
    ⟨rfl, 0, 0, 0, y, rfl, ⟨rfl, by decide⟩, by refine ⟨?_, ?_⟩ <;> simp [two, PRIME_eq], rfl⟩
  have r := (Carries.cons_iff.mp (Carries.cons_iff.mp r.2).2).1
  exact (List.cons.inj (toy_num.mp r).1).1

/-- **`pedersen` has none either**: the hash cell is free until a builtin contract fixes it. -/
theorem pedersen_no_rule (f : Step) (b k : Nat) (v : Int)
    (e : f [(3, .used 0), (0, .num 0), (0, .num 0)] = some (b, [(3, .used k), (0, .num v)])) :
    ¬Rule (bare cap) (HeapSem.atRun (builtin .pedersen)) f := by
  intro rule
  refine no_choice (v := v) fun y => ?_
  have r := (rule (two 2 0 y) (fun _ => some 0) (two_admits cap 2 0 y) [[0], [0], [0]] _
    (Carries.cons_iff.mpr ⟨cursor_zero, Carries.cons_iff.mpr ⟨num_zero, Carries.cons_iff.mpr ⟨num_zero, .nil⟩⟩⟩) _ _ e).2
    0 [[0 + Felt.ofNat' 3], [y]] ⟨rfl, 0, [0, 0], [y], rfl, rfl, rfl, rfl, 0, 0, by decide, rfl,
      by refine ⟨?_, ?_, trivial⟩ <;> simp [two, PRIME_eq], by refine ⟨?_, trivial⟩; simp [two, PRIME_eq, Builtin.inputs]⟩
  have r := (Carries.cons_iff.mp (Carries.cons_iff.mp r.2).2).1
  exact (List.cons.inj (toy_num.mp r).1).1

/-- **`nullable_from_box` has none.** The same boxed value can be at address zero and
elsewhere, and only the second pointer is not null. -/
theorem nullable_from_box_no_rule (f : Step) (b : Nat) (v : AVal)
    (e : f [(2, .box (.num 0))] = some (b, [(6, v)])) : ¬Rule (bare cap) (fun _ => passthrough) f := by
  intro rule
  have box : ∀ a : Felt, Reads ((bare cap).view (fun _ => some 0) (flat 0)) (.box (.num 0)) 2 [a] := fun a => by
    simp only [Reads]
    exact ⟨false, 0, a, [0], rfl, rfl, by simp, rfl, rfl, num_zero⟩
  have out : ∀ a : Felt, Reads ((bare cap).view (fun _ => some 0) (flat 0)) v 6 [a] := fun a =>
    (Carries.cons_iff.mp ((rule (flat 0) (fun _ => some 0) (flat_admits cap 0) [[a]] _
      (Carries.cons_iff.mpr ⟨box a, .nil⟩) _ _ e).2 0 [[a]] ⟨rfl, rfl⟩).2).1
  have null := out 0
  have full := out 1
  rcases null.is_nullable (nz := false) (u := 0) rfl with rfl | ⟨x, rfl⟩
  · simp only [Reads] at full
    obtain ⟨_, _, _, _, _, bad⟩ := full
    exact absurd bad (by decide)
  · simp only [Reads] at null
    obtain ⟨_, _, _, _, _, _, _, bad, ne, _⟩ := null
    cases bad
    exact ne rfl

end HairyCairoSpec.Refine.Contents
