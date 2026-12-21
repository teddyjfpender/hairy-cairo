import HairyCairoSpec.Refine.Typing
import HairyCairoSpec.Sierra.Libfuncs.QuadDiv
import HairyCairoSpec.Sierra.Libfuncs.Locals
import HairyCairoSpec.Sierra.Libfuncs.Signed

/-! # Constructive semantic typing

A finite derivation with deterministic steps provides the invariant needed by
`Typing`, including every invocation result and every callee return. The executable
combinators below build these derivations for arbitrary well-typed inputs.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- A terminating computation whose choices are forced by the actual Sierra relations. -/
inductive Total (P : Nat → Option PStmt) (H : RunContext) : Nat → Env Value → List Value → Prop where
  /-- A defined return. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → Total P H i V vs
  /-- One deterministic invocation and its continuation. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).Deterministic → (sem H).rel b vals outs → brs[b]? = some (t, xs) →
      outs.length = xs.length → Total P H t ((V.drop args).setAll xs outs) vs → Total P H i V vs
  /-- A deterministic callee and its caller's continuation. -/
  | call {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals rets : List Value}
      {vs : List Value} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Total P H entry (Env.ofList ps vals) rets → rets.length = xs.length →
      Total P H (i + 1) ((V.drop args).setAll xs rets) vs → Total P H i V vs

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value} {vs : List Value}

theorem Total.returns (h : Total P H i V vs) : Returns P H i V vs := by
  induction h with
  | ret hp hv => exact .ret hp hv
  | invoke hp hv pre _ rel br len _ ih => exact .invoke hp hv pre rel br len ih
  | call hp hv _ len _ callee resume => exact .call hp hv callee len resume

-- Invert a total computation at the actual statement. Both uniqueness and
-- semantic typing need the continuation for every possible transition.
private theorem Total.observe {s : PStmt} (h : Total P H i V vs) (hp : P i = some s) :
    match s with
    | .ret args => V.get args = some vs
    | .invoke sem args brs => ∀ {vals}, V.get args = some vals → (sem H).pre vals ∧
        ∀ {b outs t xs}, (sem H).rel b vals outs → brs[b]? = some (t, xs) →
          Total P H t ((V.drop args).setAll xs outs) vs
    | .call entry ps args xs => ∀ {vals}, V.get args = some vals →
        ∃ rets, Total P H entry (Env.ofList ps vals) rets ∧
          Total P H (i + 1) ((V.drop args).setAll xs rets) vs := by
  cases h with
  | ret hp' hv => cases Option.some.inj (hp.symm.trans hp'); exact hv
  | invoke hp' hv pre det rel br _ tail =>
    cases Option.some.inj (hp.symm.trans hp')
    intro _ get
    cases Option.some.inj (get.symm.trans hv)
    refine ⟨pre, ?_⟩
    intro _ _ _ _ result target
    obtain ⟨rfl, rfl⟩ := det _ _ _ _ _ pre rel result
    cases Option.some.inj (br.symm.trans target)
    exact tail
  | call hp' hv callee _ resume =>
    cases Option.some.inj (hp.symm.trans hp')
    intro _ get
    cases Option.some.inj (get.symm.trans hv)
    exact ⟨_, callee, resume⟩

theorem Total.unique (h : Total P H i V vs) {other : List Value}
    (r : Returns P H i V other) : other = vs := by
  induction r generalizing vs with
  | ret hp hv => exact Option.some.inj (hv.symm.trans (h.observe hp))
  | invoke hp hv _ rel br _ _ ih => exact ih ((h.observe hp hv).2 rel br)
  | call hp hv _ _ _ callee resume =>
    obtain ⟨_, run, tail⟩ := h.observe hp hv
    cases callee run
    exact resume tail

/-- The invariant is inhabited precisely where we can exhibit a total computation. -/
def typing (P : Nat → Option PStmt) (H : RunContext) : Typing P H where
  holds i V := ∃ vs, Total P H i V vs
  inputs h hp hv := h.elim fun _ run => (run.observe hp hv).1
  next h hp hv _ rel br _ := h.elim fun _ run => ⟨_, (run.observe hp hv).2 rel br⟩
  enter h hp hv := h.elim fun _ run => (run.observe hp hv).imp fun _ e => e.1
  resume := by
    rintro _ _ _ _ _ _ _ _ ⟨_, run⟩ hp hv ret _
    obtain ⟨_, callee, tail⟩ := run.observe hp hv
    cases callee.unique ret
    exact ⟨_, tail⟩

theorem Total.safe (h : Total P H i V vs) : ¬ IllTyped P H i V :=
  (typing P H).safe ⟨vs, h⟩

/-- Distinct Starknet scalar types with the same numerical bound. -/
inductive AddressKind where
  /-- A contract address. -/
  | contract
  /-- A class hash. -/
  | classHash
  /-- A checked storage address, distinct from a storage base address. -/
  | storage
  deriving DecidableEq, Repr

/-- A legal nonpositive interval, inhabited even after removing zero when wrapped. -/
abbrev Nonpositive (lo hi : Int) (wrapped : Bool) :=
  -(PRIME : Int) < lo ∧ lo ≤ hi ∧ hi ≤ 0 ∧ (wrapped = true → lo < 0)

/-- Opaque single-cell pointers: builtin segment pointers, the system pointer and
heap boxes. Their contents are never tracked, so every cell value is admitted and
the only rules that accept them move the cell unchanged. -/
inductive HandleKind where
  /-- Bitwise builtin pointer. -/
  | bitwise
  /-- Starknet system pointer. -/
  | system
  /-- Segment arena pointer. -/
  | segmentArena
  /-- Poseidon builtin pointer. -/
  | poseidon
  /-- Pedersen builtin pointer. -/
  | pedersen
  /-- Pointer to the runtime builtin cost table. -/
  | builtinCosts
  /-- AddMod builtin pointer. -/
  | addMod
  /-- MulMod builtin pointer. -/
  | mulMod
  /-- 96-bit range-check builtin pointer. -/
  | rangeCheck96
  /-- EC operation builtin pointer. -/
  | ecOp
  /-- A boxed value, by address only. The flags record whether the boxed type
  may be dropped and duplicated, which the box inherits. -/
  | box (drop dup : Bool)
  /-- A nullable box, by address only, with the inherited flags. -/
  | nullable (drop dup : Bool)
  deriving DecidableEq, Repr

/-- Single-cell domains used by the automatic fragment. -/
inductive Cell where
  /-- Arbitrary field element. -/
  | field
  /-- Field element produced by the nonzero branch. -/
  | nonzero
  /-- Integer below the width bound. -/
  | word (bits : Nat)
  /-- Signed word encoded as a residue, with no conversion to an unsigned word. -/
  | signed (bits : Nat)
  /-- The exact nominal type is preserved by checked conversions. -/
  | address (kind : AddressKind)
  /-- Nonzero unsigned divisor. Positive width keeps this domain inhabited. -/
  | divisor (bits : Nat) (pos : 0 < bits)
  /-- Strictly positive bounded integers. The flag distinguishes the NonZero wrapper. -/
  | positive (lo hi : Int) (valid : 0 < lo ∧ lo ≤ hi ∧ hi < PRIME) (wrapped : Bool)
  /-- A small signed interval containing both signs. Its NonZero wrapper excludes zero. -/
  | crossing (lo hi : Int) (valid : -(2^127) ≤ lo ∧ lo < 0 ∧ 0 < hi ∧ hi < 2^127) (wrapped : Bool)
  /-- Nonnegative bounded carry, with both zero and the upper endpoint admitted. -/
  | carry (hi : Nat) (valid : 0 < hi ∧ hi < 2^128)
  /-- Nonpositive bounded integers, including the ordinary singleton [0,0]. -/
  | nonpositive (lo hi : Int) (wrapped : Bool) (valid : Nonpositive lo hi wrapped)
  /-- NonZero applied to the bounded carry [0,hi]. Its lower endpoint remains part of the type. -/
  | nonzeroCarry (hi : Nat) (valid : 0 < hi ∧ hi < 2^128)
  /-- Pointer, with the physical range-check assumption handled by the backend. -/
  | rc
  /-- Linear, read-only GasBuiltin under the 64-bit available_gas profile. -/
  | gas
  /-- A zero selector or padding cell in a verified success result. -/
  | zero
  /-- Discriminant for two nullary alternatives. -/
  | bit
  /-- An opaque pointer of the given kind. Every cell is admitted. -/
  | handle (k : HandleKind)
  deriving DecidableEq, Repr

/-- Endpoint domains for the checked Sierra IntRange declarations. -/
inductive RangeKind where
  /-- A signed i16 range may cross from a large field residue to zero. -/
  | signed16
  /-- A u32 range uses nonnegative endpoints. -/
  | unsigned32
  deriving DecidableEq, Repr

/-- Both endpoints inhabit the same scalar domain. -/
def RangeKind.cell : RangeKind → Cell
  | .signed16 => .signed 16
  | .unsigned32 => .word 32

/-- Flat aggregates retain their exact Sierra type id. A relationship
between several cells needs its own constructor and cannot be reconstructed
merely by flattening and splitting a list of ordinary words. -/
inductive Ty where
  /-- Ordinary cellwise domains. -/
  | mk (tag : Option Nat) (cells : List Cell)
  /-- A divisor with two limbs, at least one nonzero. -/
  | divisor256 (id : Nat)
  /-- A linear four-cell multiplication witness, including its equation. -/
  | product (id : Nat)
  /-- An enum with a single word, a pair, and a unit, in declaration order. -/
  | variant (id bits : Nat)
  /-- Ordered endpoints are required even on external calls to loop bodies. -/
  | orderedRange (id : Nat) (kind : RangeKind)
  deriving DecidableEq, Repr

/-- Nominal identity independent of representation. -/
def Ty.tag : Ty → Option Nat
  | .mk id _ => id
  | .divisor256 id | .product id | .variant id _ | .orderedRange id _ => some id

/-- Stack shape. This projection alone does not admit a value. -/
def Ty.cells : Ty → List Cell
  | .mk _ cs => cs
  | .divisor256 _ => [.word 128, .word 128]
  | .product _ => List.replicate 4 (.word 128)
  | .variant _ bits => [.word 3, .word bits, .word bits]
  | .orderedRange _ kind => [kind.cell, kind.cell]

/-- Can be flattened and reconstructed from independent cell proofs. -/
def Ty.flat : Ty → Bool
  | .mk .. => true
  | _ => false

/-- A single primitive cell. -/
def scalar (c : Cell) : Ty := .mk none [c]

/-- Exclusive upper endpoint for a signed machine word. -/
def signedBound (bits : Nat) : Int := ((2 ^ (bits - 1) : Nat) : Int)

/-- The unique representative in (−P,0]. Zero must remain zero. -/
def nonpositiveInt (x : Felt) : Int :=
  if x.val = 0 then 0 else (x.val : Int) - PRIME

/-- Logical bounds are checked on field representatives. -/
def Cell.ok : Cell → Felt → Prop
  | .field, _ | .rc, _ | .handle _, _ => True
  | .gas, x => x.val < 2 ^ 64
  | .nonzero, x => x ≠ 0
  | .word bits, x => x.val < 2 ^ bits
  | .signed bits, x => -signedBound bits ≤ asInt x ∧ asInt x < signedBound bits
  | .address _, x => x.val < 2 ^ 251
  | .divisor bits _, x => 0 < x.val ∧ x.val < 2 ^ bits
  | .positive lo hi _ _, x => lo ≤ (x.val : Int) ∧ (x.val : Int) ≤ hi
  | .crossing lo hi _ nz, x => lo ≤ asInt x ∧ asInt x ≤ hi ∧ (nz → x.val ≠ 0)
  | .carry hi _, x => x.val ≤ hi
  | .nonpositive lo hi nz _, x =>
    lo ≤ nonpositiveInt x ∧ nonpositiveInt x ≤ hi ∧ (nz → nonpositiveInt x ≠ 0)
  | .nonzeroCarry hi _, x => 0 < x.val ∧ x.val ≤ hi
  | .zero, x => x = 0
  | .bit, x => x = 0 ∨ x = 1

instance (c : Cell) (x : Felt) : Decidable (c.ok x) := by
  cases c <;> simp only [Cell.ok] <;> infer_instance

/-- Encoding is injective on signed machine integers, including the negative endpoint. -/
theorem signed_roundtrip {bits : Nat} (width : bits ≤ 128) {z : Int}
    (lo : -signedBound bits ≤ z) (hi : z < signedBound bits) :
    asInt (Felt.ofInt z) = z := by
  have hpow : 2 ^ (bits - 1) ≤ (2 ^ 128 : Nat) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have bound : signedBound bits ≤ 2 ^ 128 := Int.ofNat_le.mpr hpow
  exact asInt_ofInt (by omega) (by omega)

/-- The accepted residues encode exactly the signed integers in the indicated range. -/
theorem signed_iff {bits : Nat} (width : bits ≤ 128) (x : Felt) :
    (Cell.signed bits).ok x ↔
      ∃ z : Int, -signedBound bits ≤ z ∧ z < signedBound bits ∧ x = Felt.ofInt z := by
  constructor
  · intro h
    exact ⟨asInt x, h.1, h.2, (ofInt_asInt x).symm⟩
  · rintro ⟨z, lo, hi, rfl⟩
    change -signedBound bits ≤ asInt (Felt.ofInt z) ∧ asInt (Felt.ofInt z) < signedBound bits
    rw [signed_roundtrip width lo hi]
    exact ⟨lo, hi⟩

/-- Residues in a nonpositive interval have the specified original sign,
including values beyond the signed machine range. -/
theorem nonpositive_roundtrip {n : Int} (low : -(PRIME : Int) < n) (high : n ≤ 0) :
    nonpositiveInt (Felt.ofInt n) = n := by
  unfold nonpositiveInt
  by_cases neg : n < 0
  · rw [Felt.val_ofInt_of_neg neg (by omega)]
    split <;> omega
  · rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
    split <;> omega

theorem nonpositive_iff {lo hi : Int} {wrapped : Bool}
    (valid : Nonpositive lo hi wrapped) (x : Felt) :
    (Cell.nonpositive lo hi wrapped valid).ok x ↔
      ∃ z : Int, lo ≤ z ∧ z ≤ hi ∧ (wrapped = true → z ≠ 0) ∧ x = Felt.ofInt z := by
  constructor
  · intro h
    refine ⟨nonpositiveInt x, h.1, h.2.1, h.2.2, ?_⟩
    apply Fin.ext
    have : x.val < PRIME := x.isLt
    unfold nonpositiveInt
    split
    · rw [Felt.val_ofInt_of_nonneg (by decide) (by omega)]
      omega
    · rw [Felt.val_ofInt_of_neg (by omega) (by omega)]
      omega
  · rintro ⟨z, lower, upper, nz, rfl⟩
    unfold Nonpositive at valid
    rw [Cell.ok, nonpositive_roundtrip (by omega) (by omega)]
    exact ⟨lower, upper, nz⟩

theorem nonzeroCarry_iff {hi : Nat} (valid : 0 < hi ∧ hi < 2^128) (x : Felt) :
    (Cell.nonzeroCarry hi valid).ok x ↔ ∃ z : Int, 0 < z ∧ z ≤ hi ∧ x = Felt.ofInt z := by
  rw [Cell.ok]
  constructor
  · intro h
    refine ⟨x.val, by omega, by omega, ?_⟩
    apply Fin.ext
    rw [Felt.val_ofInt_of_nonneg (by omega) (by have := x.isLt; omega)]
    rfl
  · rintro ⟨z, lower, upper, rfl⟩
    rw [Felt.val_ofInt_of_nonneg (by omega) (by have := PRIME_eq; omega)]
    omega

/-- Pointwise evidence with exact arity at both levels of the value layout. -/
inductive Aligned {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  /-- Empty struct or no arguments. -/
  | nil : Aligned R [] []
  /-- One valid cell or argument followed by the remainder. -/
  | cons {a as b bs} : R a b → Aligned R as bs → Aligned R (a :: as) (b :: bs)

variable {α β : Type} {R : α → β → Prop}

instance alignedDec [∀ a b, Decidable (R a b)] : ∀ as bs, Decidable (Aligned R as bs)
  | [], [] => isTrue .nil
  | _ :: _, [] | [], _ :: _ => isFalse (by intro h; cases h)
  | a :: as, b :: bs =>
    if h : R a b then
      match alignedDec as bs with
      | .isTrue hs => isTrue (.cons h hs)
      | .isFalse hn => isFalse (by rintro (_ | ⟨_, ht⟩); exact hn ht)
    else isFalse (by rintro (_ | ⟨hv, _⟩); exact h hv)

theorem Aligned.length {as bs} (h : Aligned R as bs) : bs.length = as.length := by
  induction h <;> simp_all

private theorem Aligned.inhabited (witness : ∀ a, ∃ b, R a b) (as : List α) :
    ∃ bs, Aligned R as bs := by
  induction as with
  | nil => exact ⟨_, .nil⟩
  | cons a _ ih =>
    obtain ⟨_, ha⟩ := witness a
    obtain ⟨_, hs⟩ := ih
    exact ⟨_, .cons ha hs⟩

/-- A flattened value with exactly the prescribed cells. -/
abbrev Good := Aligned Cell.ok

/-- Projection used only with exact shape evidence. -/
def part (v : Value) (i : Nat) : Felt := v[i]?.getD 0

/-- Long-selector encoding. The discriminant determines the number of
leading padding cells. Padding is always zero, including on open inputs. -/
abbrev VariantOK (s x y : Felt) : Prop :=
  (s = 5 ∧ x = 0) ∨ s = 3 ∨ (s = 1 ∧ x = 0 ∧ y = 0)

/-- Relational types strengthen all their ordinary per-limb bounds. -/
def Ty.Valid : Ty → Value → Prop
  | .mk _ cs, v => Good cs v
  | .divisor256 id, v => Good (Ty.divisor256 id).cells v ∧ 0 < wideValue (part v 0) (part v 1)
  | .product id, v => Good (Ty.product id).cells v ∧ MulOK (part v 0) (part v 1) (part v 2) (part v 3)
  | .orderedRange id kind, v =>
    Good (Ty.orderedRange id kind).cells v ∧ asInt (part v 0) ≤ asInt (part v 1)
  | .variant id bits, v =>
    Good (Ty.variant id bits).cells v ∧ VariantOK (part v 0) (part v 1) (part v 2)

instance (t : Ty) (v : Value) : Decidable (t.Valid v) := by
  cases t <;> simp only [Ty.Valid, MulOK, VariantOK] <;> infer_instance

theorem Ty.Valid.good {t : Ty} {v : Value} (h : t.Valid v) : Good t.cells v := by
  cases t with
  | mk => exact h
  | _ => exact h.1

theorem Ty.ofFlat {t : Ty} {v : Value} (h : t.flat) (ok : Good t.cells v) : t.Valid v := by
  cases t <;> first | exact ok | contradiction

/-- Typed lists at libfunc and function boundaries. -/
abbrev Typed := Aligned Ty.Valid

variable {ts : List Ty} {cs : List Cell} {v : Value}

theorem Typed.sizes (h : Typed ts vs) : vs.map List.length = ts.map (·.cells.length) := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp [hv.good.length, ih]

theorem Typed.inhabited (ts : List Ty) : ∃ vs, Typed ts vs := by
  have cell : ∀ c : Cell, ∃ x, c.ok x := by
    intro c
    cases c with
    | field | rc | handle _ => exact ⟨0, trivial⟩
    | gas => exact ⟨0, Nat.two_pow_pos 64⟩
    | carry _ _ => exact ⟨0, Nat.zero_le _⟩
    | nonpositive lo hi wrapped valid =>
      exact ⟨Felt.ofInt lo, (nonpositive_iff valid _).mpr
        ⟨lo, Int.le_refl _, valid.2.1, fun w => Int.ne_of_lt (valid.2.2.2 w), rfl⟩⟩
    | nonzeroCarry _ h => exact ⟨1, by rw [Cell.ok]; exact ⟨Nat.zero_lt_one, h.1⟩⟩
    | zero => exact ⟨0, rfl⟩
    | bit => exact ⟨0, Or.inl rfl⟩
    | nonzero => exact ⟨1, by decide⟩
    | word n => exact ⟨0, Nat.two_pow_pos n⟩
    | address _ => exact ⟨0, Nat.two_pow_pos 251⟩
    | signed n =>
      have pos : 0 < signedBound n := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
      exact ⟨0, by rw [Cell.ok, show asInt 0 = 0 by decide]; omega⟩
    | positive lo hi valid _ =>
      exact ⟨⟨lo.toNat, by omega⟩, by simp only [Cell.ok]; omega⟩
    | crossing _ _ valid _ =>
      refine ⟨1, ?_⟩
      simp only [Cell.ok, show asInt 1 = 1 by decide, show (1 : Felt).val = 1 by decide]
      omega
    | divisor _ pos => exact ⟨1, Nat.zero_lt_one, Nat.one_lt_pow (Nat.ne_of_gt pos) (by decide)⟩
  apply Aligned.inhabited
  intro t
  have zero : Cell.ok (.word 128) 0 := by decide
  cases t with
  | mk _ cs => exact Aligned.inhabited cell cs
  | orderedRange _ kind =>
    have z : kind.cell.ok 0 := by cases kind <;> decide
    exact ⟨[0, 0], .cons z (.cons z .nil), Int.le_refl _⟩
  | variant _ bits =>
    have z : Cell.ok (.word bits) 0 := Nat.two_pow_pos bits
    exact ⟨[1, 0, 0], .cons (by decide) (.cons z (.cons z .nil)), .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
  | divisor256 =>
    exact ⟨[0, 1], .cons zero (.cons (by decide) .nil), by decide⟩
  | product =>
    exact ⟨[0, 0, 0, 0], .cons zero (.cons zero (.cons zero (.cons zero .nil))),
      by unfold MulOK; decide⟩

theorem Good.append {ds : List Cell} {w : Value} (h : Good cs v) (g : Good ds w) :
    Good (cs ++ ds) (v ++ w) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem Typed.flatten (h : Typed ts vs) : Good (ts.flatMap Ty.cells) vs.flatten := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact h.good.append ih

theorem Good.split {ds : List Cell} (h : Good (cs ++ ds) v) :
    Good cs (v.take cs.length) ∧ Good ds (List.drop cs.length v) := by
  induction cs generalizing v with
  | nil => exact ⟨.nil, h⟩
  | cons _ _ ih =>
    cases h with
    | cons hv ht => exact ⟨.cons hv (ih ht).1, (ih ht).2⟩

theorem Good.members (h : Good (ts.flatMap Ty.cells) v) (flat : ts.all Ty.flat) :
    Typed ts (splitBy (ts.map (·.cells.length)) v) := by
  induction ts generalizing v with
  | nil => exact .nil
  | cons t ts ih =>
    rw [List.flatMap_cons] at h
    simp only [List.all_cons, Bool.and_eq_true] at flat
    exact .cons (Ty.ofFlat flat.1 h.split.1) (ih h.split.2 flat.2)

/-- All values tracked by the analysis exist and meet their cell domains. -/
def Fits (T : Env Ty) (V : Env Value) : Prop :=
  ∀ x t, T.find? x = some t → ∃ v, V.find? x = some v ∧ t.Valid v

variable {T : Env Ty} {args : List Nat}

theorem Fits.drop (h : Fits T V) (xs : List Nat) : Fits (T.drop xs) (V.drop xs) := by
  intro x t ht
  rw [Env.find?_drop] at ht ⊢
  split at ht
  · cases ht
  · rename_i hx; simp only [hx]; exact h x t ht

theorem Fits.setAll (h : Fits T V) (xs : List Nat) (g : Typed ts vs) :
    Fits (T.setAll xs ts) (V.setAll xs vs) := by
  induction g generalizing T V xs with
  | nil => cases xs <;> exact h
  | @cons t _ v _ hv _ ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      apply ih
      intro y u hu
      rw [Env.find?_set] at hu ⊢
      split at hu
      · subst y; cases hu; exact ⟨v, by simp, hv⟩
      · rename_i hy; simp only [hy]; exact h y u hu

theorem Typed.env (h : Typed ts vs) (xs : List Nat) : Fits (Env.ofList xs ts) (Env.ofList xs vs) :=
  Fits.setAll (T := []) (V := []) (by intro x t ht; cases ht) xs h

theorem Fits.get (h : Fits T V) : ∀ {xs : List Nat} {us : List Ty}, T.get xs = some us →
    ∃ vs, V.get xs = some vs ∧ Typed us vs
  | [], _, ht => by cases ht; exact ⟨[], rfl, .nil⟩
  | x :: xs, _, ht => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ht
    obtain ⟨t, ht, _, hts, rfl⟩ := ht
    obtain ⟨v, hv, he⟩ := h x t ht
    obtain ⟨vs, hvs, hevs⟩ := Fits.get h (xs := xs) hts
    refine ⟨v :: vs, ?_, .cons he hevs⟩
    simp only [Env.get] at hvs
    simp [Env.get, List.mapM_cons, hv, hvs]

/-- A computational introduction rule for an actual libfunc semantics. -/
structure Rule (sem : ExecSem) where
  /-- Admissible types. -/
  inputs : List Ty
  /-- Types produced on each branch, in order. -/
  outputs : List (List Ty)
  /-- Compute a branch index and values without inspecting the execution context. -/
  eval : List Value → Nat × List Value
  /-- For every valid input, the result is well-typed and forced by the relation. -/
  valid : ∀ vs, Typed inputs vs → ∃ ts, outputs[(eval vs).1]? = some ts ∧
    Typed ts (eval vs).2 ∧ ∀ H, (sem H).pre vs ∧ (sem H).Deterministic ∧
    (sem H).rel (eval vs).1 vs (eval vs).2

/-- An executable proof that an entire continuation is total. -/
structure Runner (P : Nat → Option PStmt) (i : Nat) (T : Env Ty) (post : List Ty) where
  /-- Computed return values. -/
  run : Env Value → List Value
  /-- Correct for all admissible inputs and all execution contexts. -/
  valid : ∀ V, Fits T V → Typed post (run V) ∧ ∀ H, Total P H i V (run V)

/-- Continuations for all branches. `T` is the environment after consuming the arguments. -/
structure Routes (P : Nat → Option PStmt) (T : Env Ty) (post : List Ty)
    (brs : List (Nat × List Nat)) (sigs : List (List Ty)) where
  /-- Dispatch the selected branch. -/
  run : Nat → Env Value → List Value → List Value
  /-- Every output signature has a target and a well-typed, terminating continuation. -/
  valid : ∀ {b ts V ys}, sigs[b]? = some ts → Fits T V → Typed ts ys →
    Typed post (run b V ys) ∧ ∃ t xs, brs[b]? = some (t, xs) ∧ ys.length = xs.length ∧
    ∀ H, Total P H t (V.setAll xs ys) (run b V ys)

variable {post : List Ty} {brs : List (Nat × List Nat)} {sigs : List (List Ty)} {xs : List Nat}

/-- Empty branch table. -/
def Routes.nil : Routes P T post [] [] where
  run _ _ _ := []
  valid := by intro b _ _ _ h; cases b <;> cases h

/-- Check the head and tail against exactly the branches supplied by Sierra. -/
def Routes.cons {t : Nat} (len : ts.length = xs.length)
    (head : Runner P t (T.setAll xs ts) post) (tail : Routes P T post brs sigs) :
    Routes P T post ((t, xs) :: brs) (ts :: sigs) where
  run b V ys := match b with
    | 0 => head.run (V.setAll xs ys)
    | n+1 => tail.run n V ys
  valid := by
    rintro (_ | b) _ V ys hb hv hy
    · cases hb
      obtain ⟨ht, hr⟩ := head.valid _ (hv.setAll xs hy)
      exact ⟨ht, _, _, rfl, hy.length.trans len, hr⟩
    · exact tail.valid hb hv hy

/-- Return the values the static environment promises are present. -/
def Runner.ret (hp : P i = some (.ret args)) (ht : T.get args = some post) :
    Runner P i T post where
  run V := (V.get args).getD []
  valid := by
    intro V hv
    obtain ⟨vs, he, hs⟩ := hv.get ht
    rw [he]
    exact ⟨hs, fun _ => .ret hp he⟩

/-- Interpret one instruction and use the continuation for its selected branch. -/
def Runner.invoke {sem : ExecSem} (hp : P i = some (.invoke sem args brs)) (r : Rule sem)
    (ht : T.get args = some r.inputs)
    (tail : Routes P (T.drop args) post brs r.outputs) : Runner P i T post where
  run V :=
    let o := r.eval ((V.get args).getD [])
    tail.run o.1 (V.drop args) o.2
  valid := by
    intro V hv
    obtain ⟨vs, he, hs⟩ := hv.get ht
    rw [he]
    obtain ⟨ts, hb, hy, h⟩ := r.valid vs hs
    obtain ⟨ho, _, _, hbr, hlen, hn⟩ := tail.valid hb (hv.drop args) hy
    exact ⟨ho, fun H => .invoke hp he (h H).1 (h H).2.1 (h H).2.2 hbr hlen (hn H)⟩

/-- Check the callee and the continuation using a common return signature. -/
def Runner.call {entry : Nat} {ps : List Nat} {rets : List Ty}
    (hp : P i = some (.call entry ps args xs)) (ht : T.get args = some ts)
    (len : rets.length = xs.length) (callee : Runner P entry (Env.ofList ps ts) rets)
    (resume : Runner P (i + 1) ((T.drop args).setAll xs rets) post) : Runner P i T post where
  run V := resume.run ((V.drop args).setAll xs (callee.run (Env.ofList ps ((V.get args).getD []))))
  valid := by
    intro V hv
    obtain ⟨vs, he, hs⟩ := hv.get ht
    rw [he]
    obtain ⟨hr, hc⟩ := callee.valid _ (hs.env ps)
    obtain ⟨ho, hn⟩ := resume.valid _ ((hv.drop args).setAll xs hr)
    exact ⟨ho, fun H => .call hp he (hc H) (hr.length.trans len) (hn H)⟩

end HairyCairoSpec.Refine.TypedFlow
