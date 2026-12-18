import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.Tuples

/-! # Field pointers and popping tuples of cells -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Upstream elides the addition of a zero pointer offset. -/
def fieldRefs (p : CellRef) (k : Nat) : List Nat → List RefExpr
  | [] => []
  | n :: ns =>
    (if k = 0 then [.deref p] else [.binOp .add p (.imm k)]) :: fieldRefs p (k+n) ns

theorem fieldRefs_eval {mem : Memory} {s : Registers} {p : CellRef} {x : Felt}
    (hp : p.read mem s = some x) (k : Nat) (ns : List Nat) :
    evalRefs mem s (fieldRefs p k ns) = some (fieldPointers (x + Felt.ofInt k) ns) := by
  induction ns generalizing k with
  | nil => rfl
  | cons n ns ih =>
    refine evalRefs_cons.mpr ⟨[x + Felt.ofInt k], _, ?_, ?_, rfl⟩
    · split
      · rename_i zero
        subst k
        rw [show Felt.ofInt (0 : Nat) = 0 by decide, Fin.add_zero]
        simp [RefExpr.eval, CellExpr.eval, hp]
      · exact evalRefs_buffer hp
    · rw [Felt.add_assoc', ← Felt.ofInt_add_nat]
      exact ih _

/-- Compute the field references from the Sierra member sizes. -/
def boxedStructImpl (sizes : List Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let (p, k) ← r.asBuffer
    if k + sizes.sum < 2 ^ 15 then linear [] (fieldRefs p k sizes) else none
  | _ => none

theorem boxedStructImpl_sound {sizes : List Nat} {ins : List RefExpr} {c : Compiled}
    (h : boxedStructImpl sizes ins = some c) : c.Implements (boxedStruct sizes) ins := by
  unfold boxedStructImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, k⟩, hp, h⟩ := h
  split at h
  case isFalse => cases h
  apply linear_sound (sem := fun _ => boxedStruct sizes) h
  intro mem s vals e _
  obtain ⟨x, _, hx, tail, rfl⟩ := inputBuffer hp e.inputs
  cases tail
  exact ⟨_, fieldRefs_eval hx k sizes, rfl, x + Felt.ofInt k, rfl, rfl⟩

/-- The success test measures the length of the shortened array. -/
def popTuple (rc : CellRef) (k : Nat) (a b : CellRef) (back : Bool) (n : Nat) : Choice :=
  { start := []
    flag := tmp 0
    inc := true
    ok := if back then
            ⟨[diff (tmp 2) b (.imm n), diff (tmp 1) (tmp 2) (.deref a), atPtr (tmp 1) rc k],
             [rcNext rc k, [.deref a, .deref (tmp 2)], [.deref (tmp 2)]]⟩
          else
            ⟨[plus (tmp 2) a (.imm n), diff (tmp 1) b (.deref (tmp 2)), atPtr (tmp 1) rc k],
             [rcNext rc k, [.deref (tmp 2), .deref b], [.deref a]]⟩
    fail := ⟨[diff (tmp 1) a (.deref b), plus (tmp 2) (tmp 1) (.imm ((n-1 : Nat) : Int)),
      atPtr (tmp 2) rc k], [rcNext rc k, [.deref a, .deref b]]⟩ }

/-- Pop a nonempty tuple of the given cell width. -/
def multiPopImpl (back : Bool) (n : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, arr] => do
    let (rc, k) ← r.asBuffer
    let (a, b) ← arr.asArray
    if 0 < n ∧ n < 2 ^ 32 then (popTuple rc k a b back n).build T (some (rc, k)) 1
    else none
  | _ => none

theorem multiPopImpl_sound {back : Bool} {n : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : multiPopImpl back n T ins = some c) : c.Implements (multiPop back n) ins := by
  unfold multiPopImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, ⟨a, b⟩, ha, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i limits
  apply Choice.sound (sem := fun _ => multiPop back n) h
  intro mem s vs e _ _ _
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, y, _, hx, hy, tail, rfl⟩ := inputPair ha h₁
  cases tail
  obtain ⟨_, _, _, he, le, lt⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨rfl, ⟨rfl, rfl⟩⟩ := he
  have prime := two_pow_251_lt_PRIME
  have val : (Felt.ofInt n).val = n := by
    rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro _ checks
    cases back with
    | false =>
      obtain ⟨add, sub, read, -⟩ := checks
      have left := read_plus add hx rfl
      have checked := check_bound e hp read (read_diff sub hy left)
      have ok : x.val + n ≤ y.val := by
        rw [Felt.val_sub, Felt.val_add, val] at checked
        simp only [PRIME_eq] at checked
        omega
      refine ⟨[[p + Felt.ofInt k + 1], [x + Felt.ofInt n, y], [x]], ?_, p + Felt.ofInt k,
        x, y, rfl, Or.inl ⟨rfl, ok, rfl⟩⟩
      simp [popTuple, evalRefs, rcNext_eval hp]
      simp [RefExpr.eval, CellExpr.eval, left, hx, hy, List.mapM_cons]
    | true =>
      obtain ⟨dec, sub, read, -⟩ := checks
      have right := read_diff dec hy rfl
      have checked := check_bound e hp read (read_diff sub right hx)
      have ok : x.val + n ≤ y.val := by
        rw [Felt.val_sub, Felt.val_sub, val] at checked
        simp only [PRIME_eq] at checked
        omega
      refine ⟨[[p + Felt.ofInt k + 1], [x, y - Felt.ofInt n], [y - Felt.ofInt n]], ?_,
        p + Felt.ofInt k, x, y, rfl, Or.inl ⟨rfl, ok, rfl⟩⟩
      simp [popTuple, evalRefs, rcNext_eval hp]
      simp [RefExpr.eval, CellExpr.eval, right, hx, List.mapM_cons]
  · rintro _ ⟨sub, add, read, -⟩
    have checked := check_bound e hp read (read_plus add (read_diff sub hx hy) rfl)
    have fail : y.val < x.val + n := by
      rw [Felt.val_add, Felt.val_sub, Felt.ofInt_natCast, Felt.val_ofNat',
        Nat.mod_eq_of_lt (show n-1 < PRIME by omega)] at checked
      simp only [PRIME_eq] at checked
      omega
    refine ⟨[[p + Felt.ofInt k + 1], [x, y]], ?_, p + Felt.ofInt k, x, y, rfl,
      Or.inr ⟨rfl, fail, rfl⟩⟩
    simp [popTuple, evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hx, hy, List.mapM_cons]

end HairyCairoSpec.Refine
