import HairyCairoSpec.Felt

/-!
# Types and values of Cairo source

A value has no address, no cell layout and no builtin. Structs are tuples in declaration order,
and enums carry the index of the variant in declaration order. `bool` is such an enum with `false`
first, `Option` puts `Some` first, and `never` is the enum without variants. Trusted specification;
see docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-! ## Integers -/

/-- The widths of the built-in integers. `u256` is a struct and `usize` is `u32`. -/
inductive Width where
  /-- 8 bits. -/
  | w8
  /-- 16 bits. -/
  | w16
  /-- 32 bits. -/
  | w32
  /-- 64 bits. -/
  | w64
  /-- 128 bits. -/
  | w128
  deriving DecidableEq, Repr

/-- The number of bits. -/
def Width.bits : Width → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

/-- A built-in integer type. Every value of this structure names a Cairo type. -/
structure IntTy where
  /-- `true` for `i8` to `i128`. -/
  signed : Bool
  /-- The width. -/
  width : Width
  deriving DecidableEq, Repr

namespace IntTy

/-- The least value. -/
def lo (t : IntTy) : Int := if t.signed then -((2 ^ (t.width.bits - 1) : Nat) : Int) else 0

/-- The greatest value. -/
def hi (t : IntTy) : Int :=
  if t.signed then ((2 ^ (t.width.bits - 1) : Nat) : Int) - 1
  else ((2 ^ t.width.bits : Nat) : Int) - 1

/-- `z` is a value of the type. -/
def has (t : IntTy) (z : Int) : Bool := decide (t.lo ≤ z ∧ z ≤ t.hi)

/-- Every value of `a` is a value of `b`. -/
def fits (a b : IntTy) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

/-- The ten types, for finite checks. -/
def all : List IntTy :=
  [false, true].flatMap fun s => [.w8, .w16, .w32, .w64, .w128].map fun w => ⟨s, w⟩

theorem mem_all (t : IntTy) : t ∈ all := by
  obtain ⟨s, w⟩ := t; cases s <;> cases w <;> decide

theorem has_iff {t : IntTy} {z : Int} : t.has z = true ↔ t.lo ≤ z ∧ z ≤ t.hi := by simp [has]

theorem lo_le_zero (t : IntTy) : t.lo ≤ 0 := by
  obtain ⟨s, w⟩ := t; cases s <;> cases w <;> decide

theorem zero_le_hi (t : IntTy) : 0 ≤ t.hi := by
  obtain ⟨s, w⟩ := t; cases s <;> cases w <;> decide

theorem has_of_fits {a b : IntTy} (h : a.fits b = true) {z : Int} (hz : a.has z = true) :
    b.has z = true := by
  simp only [fits, has, decide_eq_true_eq] at *; omega

end IntTy

/-- `u8`. -/
abbrev u8 : IntTy := ⟨false, .w8⟩
/-- `u16`. -/
abbrev u16 : IntTy := ⟨false, .w16⟩
/-- `u32` and `usize`. -/
abbrev u32 : IntTy := ⟨false, .w32⟩
/-- `u64`. -/
abbrev u64 : IntTy := ⟨false, .w64⟩
/-- `u128`. -/
abbrev u128 : IntTy := ⟨false, .w128⟩
/-- `i8`. -/
abbrev i8 : IntTy := ⟨true, .w8⟩
/-- `i16`. -/
abbrev i16 : IntTy := ⟨true, .w16⟩
/-- `i32`. -/
abbrev i32 : IntTy := ⟨true, .w32⟩
/-- `i64`. -/
abbrev i64 : IntTy := ⟨true, .w64⟩
/-- `i128`. -/
abbrev i128 : IntTy := ⟨true, .w128⟩

/-! ## Types -/

/-- Types of the core. A snapshot `@T` has the values of `T`. Nominal identity of structs and
enums is a matter for the front end, because two of them can share one structure here. -/
inductive Ty where
  /-- `felt252`. -/
  | felt
  /-- A built-in integer. -/
  | int (t : IntTy)
  /-- `NonZero`, with the values of the type inside that are not zero. -/
  | nonzero (t : Ty)
  /-- A tuple or a struct. -/
  | tup (ts : List Ty)
  /-- An enum: one payload type for each variant. -/
  | enm (ts : List Ty)
  /-- `Array`. -/
  | arr (t : Ty)

mutual
/-- Equality of types is decidable. `deriving` does not cover nested inductives. -/
def Ty.dec : (a b : Ty) → Decidable (a = b)
  | .felt, .felt => isTrue rfl
  | .int s, .int t => if h : s = t then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .nonzero s, .nonzero t => match Ty.dec s t with
      | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse (by simp [h])
  | .tup s, .tup t => match Ty.decs s t with
      | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse (by simp [h])
  | .enm s, .enm t => match Ty.decs s t with
      | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse (by simp [h])
  | .arr s, .arr t => match Ty.dec s t with
      | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse (by simp [h])
  | .felt, .int _ | .felt, .nonzero _ | .felt, .tup _ | .felt, .enm _ | .felt, .arr _
  | .int _, .felt | .int _, .nonzero _ | .int _, .tup _ | .int _, .enm _ | .int _, .arr _
  | .nonzero _, .felt | .nonzero _, .int _ | .nonzero _, .tup _ | .nonzero _, .enm _
  | .nonzero _, .arr _
  | .tup _, .felt | .tup _, .int _ | .tup _, .nonzero _ | .tup _, .enm _ | .tup _, .arr _
  | .enm _, .felt | .enm _, .int _ | .enm _, .nonzero _ | .enm _, .tup _ | .enm _, .arr _
  | .arr _, .felt | .arr _, .int _ | .arr _, .nonzero _ | .arr _, .tup _ | .arr _, .enm _ =>
      isFalse nofun
/-- Equality of type lists is decidable. -/
def Ty.decs : (a b : List Ty) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | x :: xs, y :: ys => match Ty.dec x y, Ty.decs xs ys with
      | isTrue h, isTrue g => isTrue (by rw [h, g])
      | isFalse h, _ => isFalse (by simp [h])
      | _, isFalse g => isFalse (by simp [g])
end

instance : DecidableEq Ty := Ty.dec

/-- `()`. -/
abbrev Ty.unit : Ty := .tup []
/-- `bool`, with `false` as variant 0. -/
abbrev Ty.bool : Ty := .enm [.unit, .unit]
/-- `Option<T>`, with `Some` as variant 0. -/
abbrev Ty.option (t : Ty) : Ty := .enm [t, .unit]
/-- `Result<T, E>`, with `Ok` as variant 0. -/
abbrev Ty.result (t e : Ty) : Ty := .enm [t, e]
/-- `never`, which has no value. -/
abbrev Ty.never : Ty := .enm []

/-! ## Values -/

/-- A Cairo value. An integer keeps its type, so a wrong width is visible. -/
inductive Val where
  /-- A field element. -/
  | felt (x : Felt)
  /-- An integer. A `NonZero` has the value inside it. -/
  | int (t : IntTy) (z : Int)
  /-- A tuple or a struct. -/
  | tup (vs : List Val)
  /-- A variant with its payload. -/
  | enm (tag : Nat) (v : Val)
  /-- An array. -/
  | arr (vs : List Val)

mutual
/-- Equality of values is decidable. `deriving` does not cover nested inductives. -/
def Val.dec : (a b : Val) → Decidable (a = b)
  | .felt x, .felt y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .int t x, .int s y =>
      if h : t = s ∧ x = y then isTrue (by simp [h]) else isFalse (by simpa using h)
  | .tup x, .tup y => match Val.decs x y with
      | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse (by simp [h])
  | .arr x, .arr y => match Val.decs x y with
      | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse (by simp [h])
  | .enm k x, .enm l y => match Val.dec x y with
      | isTrue h => if g : k = l then isTrue (by simp [h, g]) else isFalse (by simp [g])
      | isFalse h => isFalse (by simp [h])
  | .felt _, .int .. | .felt _, .tup _ | .felt _, .enm .. | .felt _, .arr _
  | .int .., .felt _ | .int .., .tup _ | .int .., .enm .. | .int .., .arr _
  | .tup _, .felt _ | .tup _, .int .. | .tup _, .enm .. | .tup _, .arr _
  | .enm .., .felt _ | .enm .., .int .. | .enm .., .tup _ | .enm .., .arr _
  | .arr _, .felt _ | .arr _, .int .. | .arr _, .tup _ | .arr _, .enm .. => isFalse nofun
/-- Equality of value lists is decidable. -/
def Val.decs : (a b : List Val) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | x :: xs, y :: ys => match Val.dec x y, Val.decs xs ys with
      | isTrue h, isTrue g => isTrue (by rw [h, g])
      | isFalse h, _ => isFalse (by simp [h])
      | _, isFalse g => isFalse (by simp [g])
end

instance : DecidableEq Val := Val.dec

/-- `()`. -/
abbrev Val.unit : Val := .tup []
/-- A `bool`. -/
abbrev Val.bool (b : Bool) : Val := .enm (if b then 1 else 0) .unit
/-- An `Option`: `Some(v)` or `None`. There is no `Val.some`, because Lean would then read `some`
as that name inside every definition named `Val._`. -/
abbrev Val.option : Option Val → Val
  | .some v => .enm 0 v
  | .none => .enm 1 .unit

mutual
/-- The value is the zero of its type. A struct of numbers is zero if all of them are. -/
def Val.zero : Val → Bool
  | .felt x => decide (x = 0)
  | .int _ z => decide (z = 0)
  | .tup vs => Val.zeros vs
  | .enm .. | .arr _ => false
/-- `Val.zero` for each member. -/
def Val.zeros : List Val → Bool
  | [] => true
  | v :: vs => v.zero && Val.zeros vs
end

/-! ## Typing of values -/

mutual
/-- `v` is a value of the type. Range and nonzero facts are part of it. -/
def Ty.has : Ty → Val → Bool
  | .felt, .felt _ => true
  | .int t, .int s z => decide (t = s) && t.has z
  | .nonzero t, v => t.has v && !v.zero
  | .tup ts, .tup vs => Ty.hasAll ts vs
  | .enm ts, .enm k v => Ty.hasAt ts k v
  | .arr t, .arr vs => vs.all fun v => t.has v
  | _, _ => false
/-- Pointwise typing of equally long lists. -/
def Ty.hasAll : List Ty → List Val → Bool
  | [], [] => true
  | t :: ts, v :: vs => t.has v && Ty.hasAll ts vs
  | _, _ => false
/-- `v` has the type at index `k`. -/
def Ty.hasAt : List Ty → Nat → Val → Bool
  | t :: _, 0, v => t.has v
  | _ :: ts, k + 1, v => Ty.hasAt ts k v
  | [], _, _ => false
end

mutual
/-- Equality on the type runs without a loop. An array comparison is a corelib loop that can
withdraw gas, so it is not a primitive. -/
def Ty.comparable : Ty → Bool
  | .felt | .int _ => true
  | .nonzero t => t.comparable
  | .tup ts | .enm ts => Ty.allComparable ts
  | .arr _ => false
/-- `Ty.comparable` for each member. -/
def Ty.allComparable : List Ty → Bool
  | [] => true
  | t :: ts => t.comparable && Ty.allComparable ts
end

theorem Ty.hasAll_length : ∀ {ts : List Ty} {vs : List Val}, Ty.hasAll ts vs = true →
    vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Ty.hasAll, Bool.and_eq_true] at h
    simp [Ty.hasAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.hasAll] at h

theorem Ty.hasAll_append {as : List Ty} {xs : List Val} (h : Ty.hasAll as xs = true) :
    ∀ {bs : List Ty} {ys : List Val}, Ty.hasAll (as ++ bs) (xs ++ ys) = Ty.hasAll bs ys := by
  induction as generalizing xs with
  | nil => cases xs with
    | nil => intros; rfl
    | cons => simp [Ty.hasAll] at h
  | cons a as ih => cases xs with
    | nil => simp [Ty.hasAll] at h
    | cons x xs =>
      simp only [Ty.hasAll, Bool.and_eq_true] at h
      intro bs ys
      simp [Ty.hasAll, h.1, ih h.2]

/-- `Ty.hasAt` is typing at an index that exists. -/
theorem Ty.hasAt_iff {v : Val} : ∀ {ts : List Ty} {k : Nat},
    Ty.hasAt ts k v = true ↔ ∃ t, ts[k]? = some t ∧ t.has v = true
  | [], _ => by simp [Ty.hasAt]
  | _ :: _, 0 => by simp [Ty.hasAt]
  | _ :: ts, k + 1 => by simp [Ty.hasAt, Ty.hasAt_iff (ts := ts)]

/-- Reading a member of a typed tuple gives a typed value. -/
theorem Ty.hasAll_get : ∀ {ts : List Ty} {vs : List Val} {k : Nat} {t : Ty},
    Ty.hasAll ts vs = true → ts[k]? = some t → ∃ v, vs[k]? = some v ∧ t.has v = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by simp [Ty.hasAll] at h
  | _ :: _, v :: _, 0, _, h, e => by
    simp only [Ty.hasAll, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    exact ⟨v, rfl, e ▸ h.1⟩
  | _ :: _, _ :: _, k + 1, _, h, e => by
    simp only [Ty.hasAll, Bool.and_eq_true] at h
    simpa using Ty.hasAll_get h.2 (by simpa using e)

/-- `never` is empty, so no run can return at that type. -/
theorem Ty.never_empty (v : Val) : Ty.never.has v = false := by cases v <;> simp [Ty.has, Ty.hasAt]

end HairyCairoSpec.Cairo
