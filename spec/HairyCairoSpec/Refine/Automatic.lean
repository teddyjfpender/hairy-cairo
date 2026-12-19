import HairyCairoSpec.Refine.Typing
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

theorem Total.unique (h : Total P H i V vs) {other : List Value}
    (r : Returns P H i V other) : other = vs := by
  induction h generalizing other with
  | ret hp hv =>
    cases r with
    | call hp' | invoke hp' => rw [hp] at hp'; cases hp'
    | ret hp' hv' => rw [hp] at hp'; cases hp'; rw [hv] at hv'; cases hv'; rfl
  | invoke hp hv pre det rel br len _ ih =>
    cases r with
    | ret hp' _ | call hp' => rw [hp] at hp'; cases hp'
    | invoke hp' hv' _ rel' br' _ r =>
      rw [hp] at hp'; cases hp'
      rw [hv] at hv'; cases hv'
      obtain ⟨rfl, rfl⟩ := det _ _ _ _ _ pre rel rel'
      rw [br] at br'; cases br'
      exact ih r
  | call hp hv _ _ _ callee resume =>
    cases r with
    | ret hp' _ | invoke hp' => rw [hp] at hp'; cases hp'
    | call hp' hv' callee' _ resume' =>
      rw [hp] at hp'; cases hp'
      rw [hv] at hv'; cases hv'
      cases callee callee'
      exact resume resume'

/-- The invariant is inhabited precisely where we can exhibit a total computation. -/
def typing (P : Nat → Option PStmt) (H : RunContext) : Typing P H where
  holds i V := ∃ vs, Total P H i V vs
  inputs := by
    rintro _ _ _ _ _ _ ⟨_, h⟩ hp hv
    cases h with
    | ret hp' _ | call hp' => rw [hp] at hp'; cases hp'
    | invoke hp' hv' pre =>
      rw [hp] at hp'; cases hp'
      rw [hv] at hv'; cases hv'
      exact pre
  next := by
    rintro _ _ _ _ _ _ _ _ _ _ ⟨_, h⟩ hp hv pre rel br _
    cases h with
    | ret hp' _ | call hp' => rw [hp] at hp'; cases hp'
    | invoke hp' hv' _ det rel' br' _ hnext =>
      rw [hp] at hp'; cases hp'
      rw [hv] at hv'; cases hv'
      obtain ⟨rfl, rfl⟩ := det _ _ _ _ _ pre rel rel'
      rw [br] at br'; cases br'
      exact ⟨_, hnext⟩
  enter := by
    rintro _ _ _ _ _ _ _ ⟨_, h⟩ hp hv
    cases h with
    | ret hp' _ | invoke hp' => rw [hp] at hp'; cases hp'
    | call hp' hv' callee =>
      rw [hp] at hp'; cases hp'
      rw [hv] at hv'; cases hv'
      exact ⟨_, callee⟩
  resume := by
    rintro _ _ _ _ _ _ _ _ ⟨_, h⟩ hp hv callee' _
    cases h with
    | ret hp' _ | invoke hp' => rw [hp] at hp'; cases hp'
    | call hp' hv' callee _ resume =>
      rw [hp] at hp'; cases hp'
      rw [hv] at hv'; cases hv'
      cases callee.unique callee'
      exact ⟨_, resume⟩

theorem Total.safe (h : Total P H i V vs) : ¬ IllTyped P H i V :=
  (typing P H).safe ⟨vs, h⟩

/-- Distinct Starknet scalar types with the same numerical bound. -/
inductive AddressKind where
  /-- A contract address. -/
  | contract
  /-- A class hash. -/
  | classHash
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
  /-- Pointer, with the physical range-check assumption handled by the backend. -/
  | rc
  /-- Linear, read-only GasBuiltin under the 64-bit available_gas profile. -/
  | gas
  /-- A zero selector or padding cell in a verified success result. -/
  | zero
  /-- Discriminant for two nullary alternatives. -/
  | bit
  deriving DecidableEq, Repr

/-- An aggregate retains its Sierra type id as well as the domain of each cell. -/
structure Ty where
  /-- Aggregate type id. Scalar types have canonical semantics. -/
  tag : Option Nat
  /-- Domains in stack order. -/
  cells : List Cell
  deriving DecidableEq, Repr

/-- A single primitive cell. -/
def scalar (c : Cell) : Ty := ⟨none, [c]⟩

/-- Exclusive upper endpoint for a signed machine word. -/
def signedBound (bits : Nat) : Int := ((2 ^ (bits - 1) : Nat) : Int)

/-- Logical bounds are checked on field representatives. -/
def Cell.ok : Cell → Felt → Prop
  | .field, _ | .rc, _ => True
  | .gas, x => x.val < 2 ^ 64
  | .nonzero, x => x ≠ 0
  | .word bits, x => x.val < 2 ^ bits
  | .signed bits, x => -signedBound bits ≤ asInt x ∧ asInt x < signedBound bits
  | .address _, x => x.val < 2 ^ 251
  | .divisor bits _, x => 0 < x.val ∧ x.val < 2 ^ bits
  | .positive lo hi _ _, x => lo ≤ (x.val : Int) ∧ (x.val : Int) ≤ hi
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

/-- A flattened value with exactly the prescribed cells. -/
inductive Good : List Cell → Value → Prop where
  /-- Empty struct. -/
  | nil : Good [] []
  /-- One valid cell and the remainder. -/
  | cons {c cs x xs} : Cell.ok c x → Good cs xs → Good (c :: cs) (x :: xs)

instance goodDec : ∀ cs xs, Decidable (Good cs xs)
  | [], [] => isTrue .nil
  | _ :: _, [] | [], _ :: _ => isFalse (by intro h; cases h)
  | c :: cs, x :: xs =>
    if h : c.ok x then
      match goodDec cs xs with
      | .isTrue hg => isTrue (.cons h hg)
      | .isFalse hn => isFalse (by rintro (_ | ⟨_, ht⟩); exact hn ht)
    else isFalse (by rintro (_ | ⟨hx, _⟩); exact h hx)

/-- Typed lists at libfunc and function boundaries. -/
inductive Typed : List Ty → List Value → Prop where
  /-- No arguments. -/
  | nil : Typed [] []
  /-- One argument followed by the others. -/
  | cons {t ts v vs} : Good (Ty.cells t) v → Typed ts vs → Typed (t :: ts) (v :: vs)

instance typedDec : ∀ ts vs, Decidable (Typed ts vs)
  | [], [] => isTrue .nil
  | _ :: _, [] | [], _ :: _ => isFalse (by intro h; cases h)
  | t :: ts, v :: vs =>
    if h : Good t.cells v then
      match typedDec ts vs with
      | .isTrue hg => isTrue (.cons h hg)
      | .isFalse hn => isFalse (by rintro (_ | ⟨_, ht⟩); exact hn ht)
    else isFalse (by rintro (_ | ⟨hv, _⟩); exact h hv)

variable {ts : List Ty} {cs : List Cell} {v : Value}

theorem Good.length (h : Good cs v) : v.length = cs.length := by
  induction h <;> simp_all

theorem Typed.length (h : Typed ts vs) : vs.length = ts.length := by
  induction h <;> simp_all

theorem Typed.sizes (h : Typed ts vs) : vs.map List.length = ts.map (·.cells.length) := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp [hv.length, ih]

theorem Typed.inhabited (ts : List Ty) : ∃ vs, Typed ts vs := by
  have cell : ∀ c : Cell, ∃ x, c.ok x := by
    intro c
    cases c with
    | field | rc => exact ⟨0, trivial⟩
    | gas => exact ⟨0, Nat.two_pow_pos 64⟩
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
    | divisor _ pos => exact ⟨1, Nat.zero_lt_one, Nat.one_lt_pow (Nat.ne_of_gt pos) (by decide)⟩
  have cells : ∀ cs, ∃ v, Good cs v := by
    intro cs
    induction cs with
    | nil => exact ⟨_, .nil⟩
    | cons c _ ih =>
      obtain ⟨_, hc⟩ := cell c
      obtain ⟨_, ht⟩ := ih
      exact ⟨_, .cons hc ht⟩
  induction ts with
  | nil => exact ⟨_, .nil⟩
  | cons t _ ih =>
    obtain ⟨_, hc⟩ := cells t.cells
    obtain ⟨_, ht⟩ := ih
    exact ⟨_, .cons hc ht⟩

theorem Good.append {ds : List Cell} {w : Value} (h : Good cs v) (g : Good ds w) :
    Good (cs ++ ds) (v ++ w) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem Typed.flatten (h : Typed ts vs) : Good (ts.flatMap Ty.cells) vs.flatten := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact h.append ih

theorem Good.split {ds : List Cell} (h : Good (cs ++ ds) v) :
    Good cs (v.take cs.length) ∧ Good ds (List.drop cs.length v) := by
  induction cs generalizing v with
  | nil => exact ⟨.nil, h⟩
  | cons _ _ ih =>
    cases h with
    | cons hv ht => exact ⟨.cons hv (ih ht).1, (ih ht).2⟩

theorem Good.members (h : Good (ts.flatMap Ty.cells) v) :
    Typed ts (splitBy (ts.map (·.cells.length)) v) := by
  induction ts generalizing v with
  | nil => exact .nil
  | cons t ts ih =>
    rw [List.flatMap_cons] at h
    exact .cons h.split.1 (ih h.split.2)

/-- All values tracked by the analysis exist and meet their cell domains. -/
def Fits (T : Env Ty) (V : Env Value) : Prop :=
  ∀ x t, T.find? x = some t → ∃ v, V.find? x = some v ∧ Good t.cells v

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
