import HairyCairoSpec.Refine.Soundness
import HairyCairoSpec.Trust.Contracts

/-! # Lifting a Sierra execution through builtin-pointer provenance

This module is independent of the concrete checker. A *table* `T` records,
for every statement and every builtin kind, the variable that holds the
segment pointer there and the return position of the function the
statement belongs to. `Covers F T P Q i` is the local obligation at one
statement: the table is preserved along every branch, a pointer moves only
by a whole number of instances, and the strengthened relation `Q i` holds
once the instances the statement used satisfy the contract.

`lift` proves, by induction on `Returns`, that every returning execution of
`P` from a statement whose tracked pointers sit at instance indices `k`
returns pointers at some indices `c ≥ k`, and is an execution of `Q`
whenever the instances in `[k, c)` satisfy the contract. The indices are
determined by the execution, so the contract is only ever applied to
instances the run used and then returned past.
-/

namespace HairyCairoChecker.V1.Lift

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Sierra (Heap RunContext)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-- Per kind and statement: the pointer variable and the function's return position. -/
abbrev Table := Kind → Nat → Option (Nat × Nat)

/-- The tracked pointers at `i` hold instance `k K` of their segments. -/
def Inv (T : Table) (b : Kind → Felt) (i : Nat) (V : Env Value) (k : Kind → Nat) : Prop :=
  ∀ K v r, T K i = some (v, r) → V.find? v = some [Chain K.width (b K) (k K)]

/-- The returned values carry the pointers at instance `c K`. -/
def RetOK (T : Table) (b : Kind → Felt) (i : Nat) (vs : List Value) (c : Kind → Nat) : Prop :=
  ∀ K v r, T K i = some (v, r) → vs[r]? = some [Chain K.width (b K) (c K)]

/-- Two statements belong to the same function for every kind. -/
def Same (T : Table) (i t : Nat) : Prop := ∀ K, (T K i).map Prod.snd = (T K t).map Prod.snd

/-- The local obligation at statement `i`. -/
def Covers (F : AirFns) (T : Table) (P Q : Nat → Option PStmt) (i : Nat) : Prop :=
  match P i with
  | none => True
  | some (.ret args) => Q i = P i ∧ ∀ K v r, T K i = some (v, r) → args[r]? = some v
  | some (.invoke sem args brs) => ∃ sem', Q i = some (.invoke sem' args brs) ∧
      (∀ H, (sem' H).pre = (sem H).pre) ∧
      ∀ (b : Kind → Felt) (H : RunContext) (br : Nat) (vals outs : List Value) (t : Nat)
        (xs : List Nat) (V : Env Value) (k : Kind → Nat),
        V.get args = some vals → (sem H).pre vals → (sem H).rel br vals outs →
        brs[br]? = some (t, xs) → outs.length = xs.length → Inv T b i V k →
        Same T i t ∧ ∃ k' : Kind → Nat, (∀ K, k K ≤ k' K) ∧ (∀ K, T K i = none → k' K = k K) ∧
          Inv T b t ((V.drop args).setAll xs outs) k' ∧
          (Contracts F H.heap b k k' → (sem' H).rel br vals outs)
  | some (.call e ps args xs) => Q i = P i ∧ Same T i (i + 1) ∧
      (∀ K, T K i = none → T K e = none) ∧
      ∀ (b : Kind → Felt) (V : Env Value) (k : Kind → Nat) (vals : List Value),
        V.get args = some vals → Inv T b i V k →
        Inv T b e (Env.ofList ps vals) k ∧
        ∀ (rets : List Value) (c : Kind → Nat), rets.length = xs.length → RetOK T b e rets c →
          (∀ K, T K e = none → c K = k K) → (∀ K, k K ≤ c K) →
          Inv T b (i + 1) ((V.drop args).setAll xs rets) c

theorem Same.off {T : Table} {i t : Nat} (same : Same T i t) {K : Kind} (h : T K i = none) :
    T K t = none := by
  have e := same K
  rw [h] at e
  cases g : T K t with
  | none => rfl
  | some _ => rw [g] at e; cases e

theorem Same.ret {T : Table} {b : Kind → Felt} {i t : Nat} {vs : List Value} {c : Kind → Nat}
    (same : Same T i t) (h : RetOK T b t vs c) : RetOK T b i vs c := by
  intro K v r hi
  have e := same K
  rw [hi] at e
  cases g : T K t with
  | none => rw [g] at e; cases e
  | some x =>
    obtain ⟨u, r'⟩ := x
    rw [g] at e
    simp only [Option.map_some, Option.some.injEq] at e
    subst r'
    exact h K u r g

theorem Contracts.left {F : AirFns} {H : Heap} {b : Kind → Felt} {lo mid hi : Kind → Nat}
    (h : Contracts F H b lo hi) (le : ∀ K, mid K ≤ hi K) : Contracts F H b lo mid :=
  fun K j a z => h K j a (Nat.lt_of_lt_of_le z (le K))

theorem Contracts.right {F : AirFns} {H : Heap} {b : Kind → Felt} {lo mid hi : Kind → Nat}
    (h : Contracts F H b lo hi) (le : ∀ K, lo K ≤ mid K) : Contracts F H b mid hi :=
  fun K j a z => h K j (Nat.le_trans (le K) a) z

theorem get_index {V : Env Value} {args : List Nat} {vals : List Value} {a v : Nat}
    (get : V.get args = some vals) (at_ : args[a]? = some v) :
    ∃ x, V.find? v = some x ∧ vals[a]? = some x := by
  induction args generalizing vals a with
  | nil => cases at_
  | cons y ys ih =>
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at get
    obtain ⟨x, hx, rest, hrest, rfl⟩ := get
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      exact ⟨x, hx, rfl⟩
    | succ a =>
      simp only [List.getElem?_cons_succ] at at_ ⊢
      exact ih hrest at_

theorem get_length {V : Env Value} {args : List Nat} {vals : List Value}
    (get : V.get args = some vals) : vals.length = args.length := by
  induction args generalizing vals with
  | nil => simp only [Env.get, List.mapM_nil, Option.pure_def, Option.some.injEq] at get; subst get; rfl
  | cons y ys ih =>
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at get
    obtain ⟨x, -, rest, hrest, rfl⟩ := get
    simp [ih hrest]

theorem find_setAll_not {e : Env Value} {xs : List Nat} {as : List Value} {y : Nat}
    (h : y ∉ xs) : (e.setAll xs as).find? y = e.find? y := by
  induction xs generalizing e as with
  | nil => cases as <;> rfl
  | cons x xs ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [List.mem_cons, not_or] at h
      simp only [Env.setAll]
      rw [ih h.2, Env.find?_set, ite_eq_right_iff.mpr (fun e => absurd e h.1)]

theorem find_setAll_at {e : Env Value} {xs : List Nat} {as : List Value} {y j : Nat}
    (once : xs.count y = 1) (at_ : xs[j]? = some y) (len : j < as.length) :
    (e.setAll xs as).find? y = as[j]? := by
  induction xs generalizing e as j with
  | nil => cases at_
  | cons x xs ih =>
    cases as with
    | nil => cases len
    | cons a as =>
      simp only [Env.setAll]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
        subst at_
        have none : x ∉ xs := by
          intro m
          have := List.count_pos_iff.mpr m
          simp only [List.count_cons_self] at once
          omega
        rw [find_setAll_not none, Env.find?_set, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        rfl
      | succ j =>
        simp only [List.getElem?_cons_succ] at at_ ⊢
        have ne : y ≠ x := by
          rintro rfl
          have m : y ∈ xs := List.mem_of_getElem? at_
          have := List.count_pos_iff.mpr m
          simp only [List.count_cons_self] at once
          omega
        have once' : xs.count y = 1 := by
          rw [List.count_cons] at once
          simpa [beq_iff_eq, ne, Ne.symm ne] using once
        exact ih once' at_ (by simpa using len)

theorem find_drop_not {V : Env Value} {args : List Nat} {y : Nat} (h : y ∉ args) :
    (V.drop args).find? y = V.find? y := by
  rw [Env.find?_drop]
  have : args.contains y = false := by simpa using h
  rw [this]
  rfl

theorem chain_zero (w : Nat) (b : Felt) : Chain w b 0 = b := by
  simp only [Chain, Nat.zero_mul]
  apply Fin.ext
  simp [Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt b.isLt]

theorem ofNat'_add (x y : Nat) : Felt.ofNat' x + Felt.ofNat' y = Felt.ofNat' (x + y) := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.add_mod]

theorem chain_add (w : Nat) (b : Felt) (k s : Nat) :
    Chain w b k + Felt.ofNat' (s * w) = Chain w b (k + s) := by
  simp only [Chain]
  rw [HairyCairoSpec.Felt.add_assoc', ofNat'_add, Nat.add_mul]

/-- **Provenance lift.** -/
theorem lift {F : AirFns} {T : Table} {P Q : Nat → Option PStmt}
    (ok : ∀ i, Covers F T P Q i) {H : RunContext} {i : Nat} {V : Env Value} {vs : List Value}
    (run : Returns P H i V vs) :
    ∀ (b : Kind → Felt) (k : Kind → Nat), Inv T b i V k →
      ∃ c : Kind → Nat, (∀ K, k K ≤ c K) ∧ (∀ K, T K i = none → c K = k K) ∧
        RetOK T b i vs c ∧ (Contracts F H.heap b k c → Returns Q H i V vs) := by
  induction run with
  | @ret i V args vs stmt get =>
    intro b k inv
    have h := ok i
    unfold Covers at h
    rw [stmt] at h
    obtain ⟨same, rets⟩ := h
    refine ⟨k, fun _ => Nat.le_refl _, fun _ _ => rfl, ?_, fun _ => .ret same get⟩
    intro K v r hv
    obtain ⟨x, hx, hr⟩ := get_index get (rets K v r hv)
    rw [inv K v r hv] at hx
    cases hx
    exact hr
  | @invoke i V sem args brs br vals outs t xs vs stmt get typed rel target len tail ih =>
    intro b k inv
    have h := ok i
    unfold Covers at h
    rw [stmt] at h
    obtain ⟨sem', hq, pre, step⟩ := h
    obtain ⟨same, k', up, off, inv', strong⟩ := step b H br vals outs t xs V k get typed rel target len inv
    obtain ⟨c, up', off', rets, run⟩ := ih b k' inv'
    refine ⟨c, fun K => Nat.le_trans (up K) (up' K), ?_, same.ret rets, ?_⟩
    · intro K hK
      rw [off' K (same.off hK), off K hK]
    · intro con
      exact .invoke hq get (by rw [pre]; exact typed) (strong (Contracts.left con up'))
        target len (run (Contracts.right con up))
  | @call i V e ps args xs vals rets vs stmt get first len rest ih₁ ih₂ =>
    intro b k inv
    have h := ok i
    unfold Covers at h
    rw [stmt] at h
    obtain ⟨hq, same, sub, step⟩ := h
    obtain ⟨entry, back⟩ := step b V k vals get inv
    obtain ⟨c₁, up₁, off₁, rets₁, run₁⟩ := ih₁ b k entry
    have inv' := back rets c₁ len rets₁ off₁ up₁
    obtain ⟨c₂, up₂, off₂, rets₂, run₂⟩ := ih₂ b c₁ inv'
    refine ⟨c₂, fun K => Nat.le_trans (up₁ K) (up₂ K), ?_, same.ret rets₂, ?_⟩
    · intro K hK
      rw [off₂ K (same.off hK), off₁ K (sub K hK)]
    · intro con
      exact .call hq get (run₁ (Contracts.left con up₂)) len (run₂ (Contracts.right con up₁))

end HairyCairoChecker.V1.Lift
