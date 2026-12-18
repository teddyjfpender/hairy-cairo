import HairyCairoSpec.Opt.Loop

/-! # The field identities behind the O2 rules

The O2 checker (`HairyCairoChecker/Opt`) does not trust any rule: it re-runs the old and the new
loop symbolically and proves them equal through the witness's state map
(`HairyCairoChecker.Opt.checkLoop_sound`). The map's shape per rule
(docs/spec/07-optimiser.o2-addendum.md §O2.3) is:

| rule | new state cell | old value it must equal |
|---|---|---|
| O2-FRAME (copy deleted, value in place) | `[ap + q']` | `[ap + q]` (a renaming of cells) |
| O2-FRAME (invariant to an fp home) | none: readers use `[fp + c]` | invariant `old[q] = home` |
| O2-CONST | none: readers use an immediate or an fp home | invariant `old[q] = v` |
| O2-IV | `d` in `s`'s slot | `sign * (s - e)` |
| O2-AFFINE | `w` in `acc`'s slot | `acc + c`, `c = e / (a - 1)` |
| O2-ROTATE | (the cut point is the body, so rotation is not a map) | `rotate_eq` below |

This file proves the identities those comparisons rely on, so a reader can see *why* each rule
is meaning-preserving, independently of the checker's normaliser. The checker itself only needs
`Poly.eval` and the lemmas of `Opt/Poly.lean`.
-/

namespace HairyCairoSpec.Opt

open HairyCairoSpec

/-! ## O2-IV: the exit test on a carried difference -/

/-- The new test `d ≠ 0` is the old test `s - e ≠ 0` (for `sign = ±1`). -/
theorem iv_test (s e : Felt) (sign : Felt) (hs : sign = 1 ∨ sign = -1) :
    (sign * (s - e) ≠ 0) ↔ (s - e ≠ 0) := by
  rcases hs with h | h <;> subst h <;> constructor <;> intro hne heq <;> apply hne <;> grind

/-- The step `s' = s + k` becomes `d' = d + sign * k`. -/
theorem iv_step (s e k sign : Felt) : sign * ((s + k) - e) = sign * (s - e) + sign * k := by
  grind

/-- An exit copy recomputes `s = e + sign * d` (for `sign = ±1`). -/
theorem iv_exit (s e sign : Felt) (hs : sign = 1 ∨ sign = -1) :
    s = e + sign * (sign * (s - e)) := by
  rcases hs with h | h <;> subst h <;> grind

/-! ## O2-AFFINE: the felt252 accumulator shift -/

/-- With `c * (a - 1) = e`, carrying `w = acc + c` turns `acc' = a * acc + s` into
`w' = a * w + (s - e)`, and `s - e = sign * d` is the carried induction variable. -/
theorem affine_step (a acc s e c : Felt) (hc : c * (a - 1) = e) :
    (a * acc + s) + c = a * (acc + c) + (s - e) := by
  grind

/-- An exit copy recomputes `acc = w - c`. -/
theorem affine_exit (acc c : Felt) : acc = (acc + c) - c := by grind

/-- Review 3 finding 1: after the rewrite the add's own cell holds `w' = acc' + c`. A reader of
that cell in the same iteration (`y = y + x` after `x = x * 3 + i`) sees `acc' + c`, which is
not `acc'` unless `c = 0`. So the rule is only meaning-preserving when nothing but the back edge
reads the cell; the checker finds the difference in the reader's next-state value. -/
theorem affine_reader_shifted (acc' c : Felt) (hc : c ≠ 0) : acc' + c ≠ acc' := by
  intro h; apply hc; grind

/-! ## O2-ROTATE: testing at the bottom -/

/-- A loop `while t s do s := f s; return s`, tested at the header, `fuel` iterations at most. -/
def whileTop {S : Type} (t : S → Bool) (f : S → S) : Nat → S → Option S
  | 0, _ => none
  | n + 1, s => if t s then whileTop t f n (f s) else some s

/-- The body of the rotated loop: run `f`, then the duplicated test jumps back to the body. -/
def rotBody {S : Type} (t : S → Bool) (f : S → S) : Nat → S → Option S
  | 0, _ => none
  | n + 1, s => let s' := f s; if t s' then rotBody t f n s' else some s'

/-- The rotated loop: the header test once, then the body with the test at its bottom. -/
def rotated {S : Type} (t : S → Bool) (f : S → S) (n : Nat) (s : S) : Option S :=
  if t s then rotBody t f n s else some s

theorem rotBody_eq {S : Type} (t : S → Bool) (f : S → S) (n : Nat) (s : S) :
    rotBody t f n s = whileTop t f n (f s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      simp only [rotBody, whileTop]
    | succ m =>
      simp only [rotBody] at ih ⊢
      rw [whileTop]
      split
      · exact ih (f s)
      · rfl

/-- Rotation does not change what the loop computes: with one more unit of fuel for the
header's test, the rotated loop returns what the original returns. -/
theorem rotate_eq {S : Type} (t : S → Bool) (f : S → S) (n : Nat) (s : S) :
    rotated t f n s = whileTop t f (n + 1) s := by
  simp only [rotated, whileTop]
  split
  · exact rotBody_eq t f n s
  · rfl

end HairyCairoSpec.Opt
