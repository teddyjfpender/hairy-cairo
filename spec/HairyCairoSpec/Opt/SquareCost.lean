import HairyCairoSpec.Opt.Fold
import HairyCairoSpec.Refine.Field

/-! # Guarded square fold at instruction-expression level

Run records exactly the wrapper instructions executed on each path, including
the call and return when control is delegated to the original body. Counts
exclude the callee. The model reads arguments by value and a range-check
write denotes membership in [0,2^128). Frame, memory and relocation are
separate from these field and control-flow obligations. -/

namespace HairyCairoSpec.Opt.SquareCost

private abbrev lift := Felt.ofNat'

private theorem lift_add (x y : Nat) : lift (x + y) = lift x + lift y := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.add_mod]

private theorem lift_mul (x y : Nat) : lift (x * y) = lift x * lift y := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.mul_mod]

/-- TestLessThan supplies a field element. The fixed point assertion and
a single actual range check determine the only permitted result. -/
def Guard (v : Felt) (k : Nat) (bit : Felt) : Prop :=
  bit = bit * bit ∧
    (if bit = 0 then (v + Felt.ofInt (-(k : Int))).val
     else (v + Felt.ofInt (2^128 - (k : Int))).val) < 2^128

/-- Both directions include the equality boundary and dishonest hints. -/
theorem guard_iff {v k : Nat} (hv : v < 2^128) (hk : 0 < k)
    (hu : k ≤ 2^128) (bit : Felt) :
    Guard (lift v) k bit ↔ (bit = 0 ∧ k ≤ v) ∨ (bit = 1 ∧ v < k) := by
  have add : Felt.ofInt (2^128 - (k : Int)) = lift (2^128 - k) := by
    unfold lift
    rw [← Felt.ofInt_natCast]
    congr 1
    omega
  have diff := Fold.guard_false hv hk hu
  have less := Fold.guard_true hv hu
  have ne : (1 : Felt) ≠ 0 := by decide
  constructor
  · rintro ⟨fixed, cell⟩
    rcases Refine.CairoPrime.idempotent fixed with h | h
    · rw [h, ite_eq_left rfl] at cell
      exact .inl ⟨h,diff.mp cell⟩
    · rw [h, ite_eq_right ne, add] at cell
      exact .inr ⟨h,less.mp cell⟩
  · rintro (⟨rfl,ge⟩ | ⟨rfl,lt⟩)
    · exact ⟨by decide, by rw [ite_eq_left rfl]; exact diff.mpr ge⟩
    · exact ⟨by decide, by rw [ite_eq_right ne, add]; exact less.mpr lt⟩

/-- Operands for the second comparison, in emitted order. -/
def top (s t n : Nat) : Felt := lift s * (lift n + Felt.ofInt (-1)) + lift t

/-- Subtracting one is legal because the zero count has already returned. -/
theorem top_eq {n : Nat} (pos : 0 < n) (s t : Nat) :
    top s t n = lift (s*(n-1)+t) := by
  cases n with
  | zero => omega
  | succ n =>
    change lift s * (lift (n+1) + Felt.ofInt (-1)) + lift t = lift (s*n+t)
    rw [lift_add n 1, lift_add, lift_mul, Felt.add_assoc',
      show lift 1 + Felt.ofInt (-1) = 0 by decide, Fin.add_zero]

/-- The actual field multiplies, immediates and additions before solving
the last assertion for the answer. Large products may wrap. -/
def emitted (step base bias scale n : Nat) : Felt :=
  let s := lift step
  let t := lift base
  let count := lift n
  let a6 := (t*t + lift bias) * lift (6*scale)
  let b3 := (s*t) * lift (6*scale)
  let c := (s*s) * lift scale
  let h := (c*count)*2 + b3
  let k := h + c * Felt.ofInt (-3)
  let z := (k*count + a6) + b3 * Felt.ofInt (-1)
  (z+c)*count

/-- The generated Horner order gives the proved field numerator. -/
theorem emitted_eq (step base bias scale n : Nat) :
    emitted step base bias scale n =
      Fold.numerator (lift ((base*base+bias)*scale)) (lift (2*step*base*scale))
        (lift (step*step*scale)) (lift n) := by
  simp only [emitted, Fold.numerator, lift_mul, lift_add, show lift 6 = 6 by decide,
    show lift 2 = 2 by decide, show Felt.ofInt (-3) = -(3:Felt) by decide,
    show Felt.ofInt (-1) = -(1:Felt) by decide]
  grind

/-- The original checked accumulator, with the panic arm kept distinct. -/
def source (s t bias scale n : Nat) : Option Felt :=
  (Fold.checkedSquare s t bias scale n).map lift

private theorem div_sound {x b q : Felt} (eq : Felt.div? x b = some q) : q*b = x := by
  obtain ⟨i, hi, hq⟩ := Option.map_eq_some_iff.mp eq
  rw [← hq, Fin.mul_assoc, Fin.mul_comm i, Felt.inverse?_sound hi, Fin.mul_one]

/-- The final solved multiplication has exactly the checked source answer. -/
theorem solved {s t bias scale n : Nat} (hb : bias < 2^32)
    (small : s*(n-1)+t < 2^32) (bounded : n*scale < 2^64) (answer : Felt) :
    answer * 6 = emitted s t bias scale n ↔ source s t bias scale n = some answer := by
  have exactSum := Fold.square_refine s t bias scale n hb small bounded
  change Felt.div? (Fold.numerator _ _ _ _) 6 = source s t bias scale n at exactSum
  rw [← emitted_eq] at exactSum
  constructor
  · intro eq
    unfold source at exactSum ⊢
    rw [Fold.square_safe _ _ _ _ _ hb small bounded, Option.map] at exactSum ⊢
    rw [← eq] at exactSum
    rw [Felt.div?_of_product exactSum]
  · intro eq
    exact div_sound (exactSum.trans eq)

/-- Positive compile-time limit, with the first forbidden length excluded. -/
def limit (scale : Nat) : Nat := (2^64-1)/scale + 1

private theorem lengthGuard {n scale : Nat} (hn : n < 2^64) (hs : 0 < scale) (bit : Felt) :
    Guard (lift n) (limit scale) bit ↔
      (bit = 0 ∧ limit scale ≤ n) ∨ (bit = 1 ∧ n*scale < 2^64) := by
  have upper : limit scale ≤ 2^128 := by
    have le := Nat.div_le_self (2^64-1) scale
    unfold limit
    omega
  have positive : 0 < limit scale := Nat.succ_pos _
  rw [guard_iff (v := n) (by omega) positive upper]
  unfold limit
  rw [Fold.length_limit hs]

private theorem topGuard {n s t : Nat} (hn : n < 2^64) (pos : 0 < n)
    (hs : s < 2^64) (ht : t < 2^64) (bit : Felt) :
    Guard (top s t n) (2^32) bit ↔
      (bit = 0 ∧ 2^32 ≤ s*(n-1)+t) ∨ (bit = 1 ∧ s*(n-1)+t < 2^32) := by
  rw [top_eq pos]
  exact guard_iff (Fold.top_fits hs ht hn) (by decide) (by decide) bit

/-- The wrapper emits a zero case, two checked guards and a solved assertion.
The last three indices count steps and range checks and mark delegation.
The original body receives the same value arguments and an advanced RC cursor. -/
inductive Run (s t bias scale params : Nat) : Nat → Option Felt → Nat → Nat → Bool → Prop
  /-- JNZ and a five-instruction result. -/
  | zero : Run s t bias scale params 0 (some 0) 6 0 false
  /-- JNZ, two inputs, guard, fallback of length params + 2. -/
  | firstFail {n} (pos : 0 < n) (g : Guard (lift n) (limit scale) 0) :
      Run s t bias scale params n (source s t bias scale n) (8+(params-1)+2) 1 true
  /-- Three instructions for top and four for the second guard. -/
  | secondFail {n bit} (pos : 0 < n) (g : Guard (lift n) (limit scale) bit)
      (taken : bit ≠ 0) (h : Guard (top s t n) (2^32) 0) :
      Run s t bias scale params n (source s t bias scale n) (15+(params-1)+2) 2 true
  /-- Fourteen up to the second comparison, nineteen for arithmetic and
the solved assertion, and five to return. -/
  | fast {n x y answer} (pos : 0 < n)
      (g : Guard (lift n) (limit scale) x) (gx : x ≠ 0)
      (h : Guard (top s t n) (2^32) y) (hy : y ≠ 0)
      (eq : answer * 6 = emitted s t bias scale n) :
      Run s t bias scale params n (some answer) 38 2 false

/-- Refinement and exact path costs, including both original-code escapes.
The original body itself is outside these counts. -/
theorem Run.refine {s t bias scale params n result steps checks retry}
    (run : Run s t bias scale params n result steps checks retry)
    (hn : n < 2^64) (hs : s < 2^64) (ht : t < 2^64)
    (hb : bias < 2^32) (hp : 0 < scale) (arity : 1 ≤ params) :
    source s t bias scale n = result ∧
    ((n = 0 ∧ steps = 6 ∧ checks = 0 ∧ retry = false) ∨
     (0 < n ∧ limit scale ≤ n ∧ steps = params+9 ∧ checks = 1 ∧ retry = true) ∨
     (0 < n ∧ n < limit scale ∧ 2^32 ≤ s*(n-1)+t ∧
       steps = params+16 ∧ checks = 2 ∧ retry = true) ∨
     (0 < n ∧ n < limit scale ∧ s*(n-1)+t < 2^32 ∧
       steps = 38 ∧ checks = 2 ∧ retry = false)) ∧ steps ≤ max 38 (params+16) := by
  have limitEq : n < limit scale ↔ n*scale < 2^64 := Fold.length_limit hp
  have ne : (0 : Felt) ≠ 1 := by decide
  cases run with
  | zero => exact ⟨rfl,.inl ⟨rfl,rfl,rfl,rfl⟩,by omega⟩
  | firstFail pos g =>
    have ge := ((lengthGuard hn hp _).mp g).resolve_right (fun h => ne h.1)
    exact ⟨rfl,.inr (.inl ⟨pos,ge.2,by omega,rfl,rfl⟩),by omega⟩
  | secondFail pos g taken h =>
    have small := ((lengthGuard hn hp _).mp g).resolve_left (fun hx => taken hx.1)
    have ge := ((topGuard hn pos hs ht _).mp h).resolve_right (fun hx => ne hx.1)
    exact ⟨rfl,.inr (.inr (.inl ⟨pos,limitEq.mpr small.2,ge.2,by omega,rfl,rfl⟩)),by omega⟩
  | fast pos g gx h hy eq =>
    have small := ((lengthGuard hn hp _).mp g).resolve_left (fun hx => gx hx.1)
    have bounded := ((topGuard hn pos hs ht _).mp h).resolve_left (fun hx => hy hx.1)
    exact ⟨(solved hb bounded.2 small.2 _).mp eq,
      .inr (.inr (.inr ⟨pos,limitEq.mpr small.2,bounded.2,rfl,rfl,rfl⟩)),by omega⟩

/-- Each admissible input has a run with all guard witnesses constrained.
A length rejection never needs to manufacture the second guard. -/
theorem total {s t bias scale params n : Nat} (hn : n < 2^64)
    (hs : s < 2^64) (ht : t < 2^64) (hb : bias < 2^32) (hp : 0 < scale) :
    ∃ result steps checks retry, Run s t bias scale params n result steps checks retry := by
  by_cases zero : n = 0
  · subst n
    exact ⟨_,_,_,_,.zero⟩
  have pos : 0 < n := Nat.pos_of_ne_zero zero
  by_cases small : n < limit scale
  · have below : n*scale < 2^64 := (Fold.length_limit hp).mp small
    have g := (lengthGuard hn hp 1).mpr (.inr ⟨rfl, below⟩)
    have ne : (1 : Felt) ≠ 0 := by decide
    by_cases ok : s*(n-1)+t < 2^32
    · have h := (topGuard hn pos hs ht 1).mpr (.inr ⟨rfl, ok⟩)
      have eq : source s t bias scale n = some (lift (Fold.total (Fold.square s t bias scale) n)) := by
        unfold source
        rw [Fold.square_safe _ _ _ _ _ hb ok below]
        rfl
      exact ⟨_,_,_,_,.fast pos g ne h ne ((solved hb ok below _).mpr eq)⟩
    · have h := (topGuard hn pos hs ht 0).mpr (.inl ⟨rfl,Nat.le_of_not_gt ok⟩)
      exact ⟨_,_,_,_,.secondFail pos g ne h⟩
  · have g := (lengthGuard hn hp 0).mpr (.inl ⟨rfl, Nat.le_of_not_gt small⟩)
    exact ⟨_,_,_,_,.firstFail pos g⟩

end HairyCairoSpec.Opt.SquareCost
