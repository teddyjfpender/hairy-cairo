import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Enum
import HairyCairoSpec.Sierra.Libfuncs.Narrow

/-! # One-way enum matches and narrowing a positive interval -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Legacy matching on a zero-variant enum emits no instruction. It can
only consume a single dereferenced selector and has no exit. The v2
implementation instead emits a real trap, even on malformed inputs. -/
def enumMatchZeroImpl : List RefExpr → Option Compiled
  | [[.deref _]] => some ⟨[], [], 0, none⟩
  | _ => none

/-- The usual constructor validity condition for an enum is impossible
when its constructor table is empty. This is a typing obligation, not
an assertion that a VM trap would occur. -/
theorem enumMatchZeroImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : enumMatchZeroImpl ins = some c) :
    c = ⟨[], [], 0, none⟩ ∧ c.Implements (enumMatchN 0 []) ins := by
  unfold enumMatchZeroImpl at h
  split at h
  case h_2 => cases h
  cases h
  refine ⟨rfl, ?_⟩
  intro mem s t n vs hs
  obtain ⟨_, _, _, _, k, hk, _⟩ := hs.typed
  exact False.elim (Nat.not_lt_zero k hk)

/-- The singleton match consumes exactly one selector and retains the
entire payload. It needs no VM branch or selector-dependent jump. -/
def enumMatchOneImpl (n : Nat) : List RefExpr → Option Compiled
  | [_ :: fields] =>
    if fields.length = n then
      some ⟨[], [⟨.fallthrough, 0, 0, [fields]⟩], 0, none⟩
    else none
  | _ => none

theorem enumMatchOneImpl_sound {n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : enumMatchOneImpl n ins = some c) : c.Implements (enumMatchOne n) ins := by
  unfold enumMatchOneImpl at h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  cases h
  apply implements_of_noCode
  intro mem s vs inputs typed
  obtain ⟨xs, rfl, len⟩ := typed
  simp only [evalRefs, RefExpr.eval, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at inputs
  obtain ⟨_, ⟨_, _, _, fields, rfl⟩, _, rfl, same⟩ := inputs
  cases same
  exact ⟨[xs], by simp [evalRefs, RefExpr.eval, fields], rfl, xs, rfl, len, rfl⟩

/-- The CASM check is identical to the zero-based interval check.
Retain the lower bound from the typed input on both exits. -/
theorem positiveCastImpl_sound (lower : Nat) {source target : Nat}
    (upper : source ≤ 2^128) (small : target < 2^128) {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : downcastImpl target T ins = some c) :
    c.Implements (positiveCast lower source target) ins := by
  intro mem s t n vs entry run exit
  obtain ⟨rc, x, rfl, lo, hi⟩ := entry.typed
  have weak : c.Setting (downcast source target) ins mem s [[rc], [x]] :=
    { entry with typed := ⟨rc, x, rfl, hi⟩ }
  obtain ⟨b, ws, br, branch, pc, ap, fp, steps, refs, _, _, eq, rel⟩ :=
    downcastImpl_sound upper small h mem s t n _ weak run exit
  cases eq
  exact ⟨b, ws, br, branch, pc, ap, fp, steps, refs, rc, x, rfl, lo, rel⟩

theorem positiveCastImpl_constrained (lower : Nat) {source target : Nat}
    (upper : source ≤ 2^128) (small : target < 2^128) {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : downcastImpl target T ins = some c) :
    c.HintsConstrained (positiveCast lower source target) ins :=
  hintsConstrained (positiveCast_det _ _ _) (positiveCastImpl_sound lower upper small h)

end HairyCairoSpec.Refine
