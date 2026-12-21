import HairyCairoSpec.Gas.Ledger

/-! # Executions with the branches they took

`Costed` indexes a returning execution by one number, the sum of the modelled fees. Comparing the
model with the machine needs several sums over the *same* execution: modelled fees, machine steps,
range checks, builtin records, memory holes. `Traced P H i V vs π` indexes the execution by the
list `π` of the `(statement, branch)` pairs it takes, callees included (a call contributes
`(i, 0)`), so every such quantity is `total f π` for a per-branch function `f`.

* `Traced.costed`: the modelled cost of the execution is `total L.fee π` (with `Sound.costed`, the
  entry counter and wallet pay for it).
* `Cursors.Sound.advance`: **builtin pointer accounting.** `Cursors` names, at every statement, the
  variable holding a function's pointer into one builtin segment and the cells each branch advances
  it by. If every step that touches that variable advances it by exactly the declared amount and
  every other step declares zero, then on every returning execution the returned pointer is the
  entry pointer plus the sum of the declared advances; a function without such a pointer declares
  zero throughout. Nothing consumes cells of the segment without being counted.
* `Holes.Sound.balance`: **local cells.** `Holes` gives, at every statement, the number of local
  cells reserved in the current frame and not stored yet. If a branch never stores more than is
  reserved, the signed hole terms (reserve positive, store negative) of every returning execution
  sum to at least zero.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext ExecSem)

/-- `Returns` with the branches taken as an index, callees included. -/
inductive Traced (P : Nat → Option PStmt) (H : RunContext) :
    Nat → Env Value → List Value → List (Nat × Nat) → Prop where
  /-- `return(args)`. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → Traced P H i V vs []
  /-- An invocation taking branch `b`. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} {π : List (Nat × Nat)} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Traced P H t ((V.drop args).setAll xs outs) vs π → Traced P H i V vs ((i, b) :: π)
  /-- A call that returns, then the rest of the caller. -/
  | call {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals rets : List Value}
      {vs : List Value} {κ π : List (Nat × Nat)} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Traced P H entry (Env.ofList ps vals) rets κ → rets.length = xs.length →
      Traced P H (i + 1) ((V.drop args).setAll xs rets) vs π → Traced P H i V vs ((i, 0) :: (κ ++ π))

/-- The sum of a per-branch quantity over the branches taken. -/
def total (f : Nat → Nat → Int) (π : List (Nat × Nat)) : Int := (π.map fun q => f q.1 q.2).sum

section Total

variable {f g : Nat → Nat → Int} {π κ : List (Nat × Nat)}

@[simp] theorem total_nil : total f [] = 0 := rfl

@[simp] theorem total_cons {q : Nat × Nat} : total f (q :: π) = f q.1 q.2 + total f π := by
  simp [total]

@[simp] theorem total_append : total f (κ ++ π) = total f κ + total f π := by
  simp [total]

theorem total_le (h : ∀ q ∈ π, f q.1 q.2 ≤ g q.1 q.2) : total f π ≤ total g π := by
  induction π with
  | nil => exact Int.le_refl _
  | cons q π ih =>
    have := h q List.mem_cons_self
    have := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [total_cons]
    omega

theorem total_add : total (fun i b => f i b + g i b) π = total f π + total g π := by
  induction π with
  | nil => rfl
  | cons q π ih => simp only [total_cons, ih]; omega

theorem total_mul (k : Int) : total (fun i b => k * f i b) π = k * total f π := by
  induction π with
  | nil => simp
  | cons q π ih => simp only [total_cons, ih, Int.mul_add]

end Total

variable {P : Nat → Option PStmt} {H : RunContext}

/-- Every returning execution takes some list of branches. -/
theorem Traced.of_returns {i : Nat} {V : Env Value} {vs : List Value} (h : Returns P H i V vs) :
    ∃ π, Traced P H i V vs π := by
  induction h with
  | ret hp hv => exact ⟨[], .ret hp hv⟩
  | invoke hp hv pre rel br len _ ih =>
    obtain ⟨π, c⟩ := ih
    exact ⟨_, .invoke hp hv pre rel br len c⟩
  | call hp hv _ len _ ihc ihr =>
    obtain ⟨κ, c⟩ := ihc
    obtain ⟨π, r⟩ := ihr
    exact ⟨_, .call hp hv c len r⟩

/-- A traced execution is an execution. -/
theorem Traced.returns {i : Nat} {V : Env Value} {vs : List Value} {π : List (Nat × Nat)}
    (h : Traced P H i V vs π) : Returns P H i V vs := by
  induction h with
  | ret hp hv => exact .ret hp hv
  | invoke hp hv pre rel br len _ ih => exact .invoke hp hv pre rel br len ih
  | call hp hv _ len _ ihc ihr => exact .call hp hv ihc len ihr

/-- The modelled cost of an execution is the sum of the fees of the branches it takes. -/
theorem Traced.costed {L : Layout} {i : Nat} {V : Env Value} {vs : List Value}
    {π : List (Nat × Nat)} (h : Traced L.P H i V vs π) : Costed L H i V vs (total L.fee π) := by
  induction h with
  | ret hp hv => exact .ret hp hv
  | invoke hp hv pre rel br len _ ih =>
    rw [total_cons]; exact .invoke hp hv pre rel br len ih
  | @call i V e ps args xs vals rets vs κ π hp hv _ len _ ihc ihr =>
    have e : total L.fee ((i, 0) :: (κ ++ π)) = total L.fee κ + L.fee i 0 + total L.fee π := by
      simp only [total_cons, total_append]; omega
    rw [e]; exact .call hp hv ihc len ihr

/-! ## The statements of a trace -/

/-- Branch `b` of statement `i` can be taken. -/
def Taken (P : Nat → Option PStmt) (i b : Nat) : Prop :=
  (∃ sem args brs, P i = some (.invoke sem args brs) ∧ b < brs.length) ∨
    ∃ e ps args xs, P i = some (.call e ps args xs) ∧ b = 0

/-- `dom` is closed under the program's edges. -/
structure Edges (P : Nat → Option PStmt) (dom : Nat → Prop) : Prop where
  /-- Every branch target. -/
  invoke : ∀ {i sem args brs}, dom i → P i = some (.invoke sem args brs) →
    ∀ {b t : Nat} {xs : List Nat}, brs[b]? = some (t, xs) → dom t
  /-- Every callee and continuation. -/
  call : ∀ {i e ps args xs}, dom i → P i = some (.call e ps args xs) → dom e ∧ dom (i + 1)

/-- A sound ledger's domain is closed. -/
theorem Sound.edges {L : Layout} {R : Nat → Env Value → Prop} (S : Sound L H R) :
    Edges L.P L.dom where
  invoke dom hp _ _ _ br := (S.invoke dom hp br).1
  call dom hp := ⟨(S.call dom hp).1, (S.call dom hp).2.1⟩

/-- Every branch an execution takes is a branch of a statement of the domain. -/
theorem Traced.mem {dom : Nat → Prop} (E : Edges P dom) {i : Nat} {V : Env Value}
    {vs : List Value} {π : List (Nat × Nat)} (h : Traced P H i V vs π) (d : dom i) :
    ∀ q ∈ π, dom q.1 ∧ Taken P q.1 q.2 := by
  induction h with
  | ret => intro q hq; cases hq
  | @invoke i V sem args brs b vals outs t xs vs π hp _ _ _ br _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨d, .inl ⟨sem, args, brs, hp, (List.getElem?_eq_some_iff.mp br).choose⟩⟩
    · exact ih (E.invoke d hp br) q hq
  | @call i V e ps args xs vals rets vs κ π hp _ _ _ _ ihc ihr =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨d, .inr ⟨e, ps, args, xs, hp, rfl⟩⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact ihc (E.call d hp).1 q hq
      · exact ihr (E.call d hp).2 q hq

/-! ## Builtin pointers -/

/-- One builtin segment's pointer through a program: the variable holding it at each statement
(`none` in a function without one), its position among the enclosing function's returned values,
and the cells each branch advances it by. -/
structure Cursors where
  /-- Variable holding the pointer. -/
  owner : Nat → Option Nat
  /-- Its position among the returned values. -/
  retPos : Nat → Option Nat
  /-- Cells consumed by branch `b` of statement `i`. -/
  adv : Nat → Nat → Nat

/-- Branch `b` returns in slot `o` the pointer passed in slot `a`, advanced by `n` cells. -/
def Advances (sem : ExecSem) (H : RunContext) (b a o n : Nat) : Prop :=
  ∀ vals outs (p : Felt), (sem H).rel b vals outs → vals[a]? = some [p] →
    outs[o]? = some [p + Felt.ofNat' n]

/-- The owner and return positions as a layout, to share `Passes` and `RetOk`. -/
def Cursors.layout (C : Cursors) (P : Nat → Option PStmt) (dom : Nat → Prop) : Layout where
  P := P
  dom := dom
  w _ := 0
  fee _ _ := 0
  owner := C.owner
  retPos := C.retPos

/-- How the pointer continues on one branch. -/
def Cursors.Moves (C : Cursors) (H : RunContext) (i : Nat) (sem : ExecSem) (args : List Nat)
    (b t : Nat) (xs : List Nat) : Prop :=
  match C.owner i with
  | none => C.owner t = none ∧ C.adv i b = 0
  | some x => (x ∉ args ∧ x ∉ xs ∧ C.owner t = some x ∧ C.adv i b = 0) ∨
      ∃ a o y : Nat, args[a]? = some x ∧ xs[o]? = some y ∧ (∀ j : Nat, xs[j]? = some y → j = o) ∧
        C.owner t = some y ∧ Advances sem H b a o (C.adv i b)

/-- The local conditions of a pointer's accounting. -/
structure Cursors.Sound (C : Cursors) (P : Nat → Option PStmt) (dom : Nat → Prop)
    (H : RunContext) : Prop where
  /-- Every branch keeps the pointer or advances it by the declared cells. -/
  invoke : ∀ {i sem args brs}, dom i → P i = some (.invoke sem args brs) →
    ∀ {b t : Nat} {xs : List Nat}, brs[b]? = some (t, xs) → C.retPos t = C.retPos i ∧ C.Moves H i sem args b t xs
  /-- A call hands it to the callee and takes it back, consuming nothing itself. -/
  call : ∀ {i e ps args xs}, dom i → P i = some (.call e ps args xs) →
    C.retPos (i + 1) = C.retPos i ∧ C.adv i 0 = 0 ∧ Passes (C.layout P dom) i e ps args xs
  /-- A return returns it in the function's slot. -/
  ret : ∀ {i args}, dom i → P i = some (.ret args) → RetOk (C.layout P dom) i args

/-- Cells consumed along a trace. -/
def Cursors.uses (C : Cursors) (π : List (Nat × Nat)) : Nat := (π.map fun q => C.adv q.1 q.2).sum

theorem Cursors.uses_total (C : Cursors) (π : List (Nat × Nat)) :
    (C.uses π : Int) = total (fun i b => (C.adv i b : Int)) π := by
  induction π with
  | nil => rfl
  | cons q π ih =>
    simp only [total_cons, ← ih]
    simp [Cursors.uses]

theorem ofNat'_add (a b : Nat) : Felt.ofNat' (a + b) = Felt.ofNat' a + Felt.ofNat' b := by
  apply Fin.ext
  rw [Felt.val_ofNat', Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', ← Nat.add_mod]

theorem add_ofNat'_zero (p : Felt) : p + Felt.ofNat' 0 = p := by
  have : Felt.ofNat' 0 = 0 := by decide
  rw [this]; simp

/-- **Builtin pointer accounting.** On every returning execution, a function whose frame holds the
pointer `p` returns `p` plus the cells declared along the execution; one that holds none declares
none. -/
theorem Cursors.Sound.advance {C : Cursors} {dom : Nat → Prop} (S : C.Sound P dom H)
    (E : Edges P dom) {i : Nat} {V : Env Value} {vs : List Value} {π : List (Nat × Nat)}
    (h : Traced P H i V vs π) (d : dom i) :
    (C.owner i = none → C.uses π = 0) ∧
    ∀ x (p : Felt), C.owner i = some x → V.find? x = some [p] →
      ∃ o, C.retPos i = some o ∧ vs[o]? = some [p + Felt.ofNat' (C.uses π)] := by
  induction h with
  | @ret i V args vs hp hv =>
    refine ⟨fun _ => rfl, fun x p hx hp' => ?_⟩
    have rk := S.ret d hp
    simp only [RetOk, Cursors.layout, hx] at rk
    obtain ⟨o, hro, at_o⟩ := rk
    obtain ⟨v, hv', hvo⟩ := get_at hv at_o
    rw [hp'] at hv'
    cases hv'
    refine ⟨o, hro, ?_⟩
    rw [hvo, show C.uses [] = 0 from rfl, add_ofNat'_zero]
  | @invoke i V sem args brs b vals outs t xs vs π hp hv pre rel br len _ ih =>
    obtain ⟨rp, mv⟩ := S.invoke d hp br
    obtain ⟨ih0, ih1⟩ := ih (E.invoke d hp br)
    have cons : C.uses ((i, b) :: π) = C.adv i b + C.uses π := by simp [Cursors.uses]
    unfold Cursors.Moves at mv
    refine ⟨fun h0 => ?_, fun x p hx hp' => ?_⟩
    · rw [h0] at mv
      rw [cons, mv.2, ih0 mv.1]
    · rw [hx] at mv
      rcases mv with ⟨na, nx, ht, z⟩ | ⟨a, o, y, at_a, at_o, only, ht, adv⟩
      · obtain ⟨o, hro, out⟩ := ih1 x p ht (by
          rw [find?_setAll_not_mem _ _ nx, find?_drop_not_mem _ na]; exact hp')
        exact ⟨o, by rw [← rp]; exact hro, by rw [cons, z, Nat.zero_add]; exact out⟩
      · obtain ⟨v, hv', hva⟩ := get_at hv at_a
        rw [hp'] at hv'
        cases hv'
        have out := adv vals outs p rel hva
        obtain ⟨r, hro, res⟩ := ih1 y _ ht (by rw [find?_moved at_o only len]; exact out)
        exact ⟨r, by rw [← rp]; exact hro, by rw [cons, ofNat'_add, ← Felt.add_assoc']; exact res⟩
  | @call i V e ps args xs vals rets vs κ π hp hv _ len _ ihc ihr =>
    obtain ⟨rp, z, pass⟩ := S.call d hp
    obtain ⟨de, dn⟩ := E.call d hp
    obtain ⟨c0, c1⟩ := ihc de
    obtain ⟨r0, r1⟩ := ihr dn
    have cons : C.uses ((i, 0) :: (κ ++ π)) = C.uses κ + C.uses π := by
      simp [Cursors.uses, z]
    unfold Passes at pass
    simp only [Cursors.layout] at pass
    refine ⟨fun h0 => ?_, fun x p hx hp' => ?_⟩
    · rw [h0] at pass
      cases he : C.owner e with
      | none => rw [he] at pass; rw [cons, c0 he, r0 pass]
      | some z => rw [he] at pass; exact pass.elim
    · rw [hx] at pass
      cases he : C.owner e with
      | none =>
        rw [he] at pass
        obtain ⟨na, nx, ht⟩ := pass
        obtain ⟨o, hro, out⟩ := r1 x p ht (by
          rw [find?_setAll_not_mem _ _ nx, find?_drop_not_mem _ na]; exact hp')
        exact ⟨o, by rw [← rp]; exact hro, by rw [cons, c0 he, Nat.zero_add]; exact out⟩
      | some z =>
        rw [he] at pass
        obtain ⟨a, o, y, at_a, at_p, only, hro, at_o, onlyX, ht⟩ := pass
        obtain ⟨v, hv', hva⟩ := get_at hv at_a
        rw [hp'] at hv'
        cases hv'
        have alen : a < vals.length := (List.getElem?_eq_some_iff.mp hva).choose
        have bound := find?_setAll_unique ([] : Env Value) at_p only alen
        obtain ⟨o', hro', ret⟩ := c1 z p he (by simp only [Env.ofList, bound, hva])
        rw [hro] at hro'
        cases hro'
        obtain ⟨r, hrr, res⟩ := r1 y _ ht (by rw [find?_moved at_o onlyX len]; exact ret)
        exact ⟨r, by rw [← rp]; exact hrr, by rw [cons, ofNat'_add, ← Felt.add_assoc']; exact res⟩

/-! ## Local cells -/

/-- The local cells of a program: `held i` cells are reserved in the frame of statement `i` and not
stored yet when it starts; `term i` is the signed number of cells statement `i` reserves (positive)
or stores (negative). -/
structure Holes where
  /-- Reserved cells not stored yet. -/
  held : Nat → Nat
  /-- Cells reserved less cells stored by the statement. -/
  term : Nat → Int

/-- A statement stores no more than is reserved in its frame, and a frame starts with nothing
reserved. -/
structure Holes.Sound (h : Holes) (P : Nat → Option PStmt) (dom : Nat → Prop) : Prop where
  /-- What is left after a branch was held before it, plus what it reserved. -/
  invoke : ∀ {i sem args brs}, dom i → P i = some (.invoke sem args brs) →
    ∀ {b t : Nat} {xs : List Nat}, brs[b]? = some (t, xs) → (h.held t : Int) ≤ h.held i + h.term i
  /-- The callee's frame starts empty; the caller's keeps its cells. -/
  call : ∀ {i e ps args xs}, dom i → P i = some (.call e ps args xs) →
    h.held e = 0 ∧ (h.held (i + 1) : Int) ≤ h.held i + h.term i

/-- **Stores are backed by reservations.** From any statement of the domain, the hole terms of a
returning execution sum to at least minus the cells held there; from a function entry, where none
are held, to at least zero. -/
theorem Holes.Sound.balance {h : Holes} {dom : Nat → Prop} (S : h.Sound P dom) (E : Edges P dom)
    {i : Nat} {V : Env Value} {vs : List Value} {π : List (Nat × Nat)}
    (tr : Traced P H i V vs π) (d : dom i) : 0 ≤ (h.held i : Int) + total (fun i _ => h.term i) π := by
  induction tr with
  | ret => simp only [total_nil]; omega
  | invoke hp _ _ _ br _ _ ih =>
    have := S.invoke d hp br
    have := ih (E.invoke d hp br)
    simp only [total_cons]
    omega
  | call hp _ _ _ _ ihc ihr =>
    obtain ⟨z, le⟩ := S.call d hp
    obtain ⟨de, dn⟩ := E.call d hp
    have := ihc de
    have := ihr dn
    simp only [total_cons, total_append]
    omega

end HairyCairoSpec.Gas
