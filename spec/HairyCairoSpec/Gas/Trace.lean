import HairyCairoSpec.Gas.Ledger

/-! # Executions with the branches they took

`Costed` indexes a returning execution by one number, the sum of the modelled fees. Comparing the
model with the machine needs several sums over the *same* execution: modelled fees, machine steps,
range checks, builtin records, memory holes. `Traced P H i V vs π` indexes the execution by the
list `π` of the branches it takes, callees included, each with the values the statement related
(`Took`; a call contributes branch `0` with no values), so every such quantity is `total f π` for a
per-branch function `f`, or `amount f π` when it also depends on the values.

* `Traced.costed`: the modelled cost of the execution is `amount L.cost π`, fees and
  value-dependent costs (with `Sound.costed`, the entry counter, credit and wallet pay for it).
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

/-- One branch taken: the statement, the branch, and the argument and result values. A call has
branch `0` and no values. -/
structure Took where
  /-- The statement. -/
  stmt : Nat
  /-- The branch. -/
  branch : Nat
  /-- The argument values its relation consumed. -/
  vals : List Value := []
  /-- The result values its relation produced. -/
  outs : List Value := []

/-- `Returns` with the branches taken as an index, callees included. -/
inductive Traced (P : Nat → Option PStmt) (H : RunContext) :
    Nat → Env Value → List Value → List Took → Prop where
  /-- `return(args)`. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → Traced P H i V vs []
  /-- An invocation taking branch `b`. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} {π : List Took} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Traced P H t ((V.drop args).setAll xs outs) vs π → Traced P H i V vs (⟨i, b, vals, outs⟩ :: π)
  /-- A call that returns, then the rest of the caller. -/
  | call {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals rets : List Value}
      {vs : List Value} {κ π : List Took} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Traced P H entry (Env.ofList ps vals) rets κ → rets.length = xs.length →
      Traced P H (i + 1) ((V.drop args).setAll xs rets) vs π → Traced P H i V vs (⟨i, 0, [], []⟩ :: (κ ++ π))

/-- The sum of a quantity over the branches taken. -/
def amount (f : Took → Int) (π : List Took) : Int := (π.map f).sum

/-- The sum of a per-branch quantity over the branches taken. -/
def total (f : Nat → Nat → Int) (π : List Took) : Int := amount (fun q => f q.stmt q.branch) π

section Total

variable {f g : Nat → Nat → Int} {F G : Took → Int} {π κ : List Took}

@[simp] theorem amount_nil : amount F [] = 0 := rfl

@[simp] theorem amount_cons {q : Took} : amount F (q :: π) = F q + amount F π := by
  simp [amount]

@[simp] theorem amount_append : amount F (κ ++ π) = amount F κ + amount F π := by
  simp [amount]

theorem amount_le (h : ∀ q ∈ π, F q ≤ G q) : amount F π ≤ amount G π := by
  induction π with
  | nil => exact Int.le_refl _
  | cons q π ih =>
    have := h q List.mem_cons_self
    have := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [amount_cons]
    omega

theorem amount_add : amount (fun q => F q + G q) π = amount F π + amount G π := by
  induction π with
  | nil => rfl
  | cons q π ih => simp only [amount_cons, ih]; omega

theorem amount_mul (k : Int) : amount (fun q => k * F q) π = k * amount F π := by
  induction π with
  | nil => simp
  | cons q π ih => simp only [amount_cons, ih, Int.mul_add]

@[simp] theorem total_nil : total f [] = 0 := rfl

@[simp] theorem total_cons {q : Took} : total f (q :: π) = f q.stmt q.branch + total f π :=
  amount_cons

@[simp] theorem total_append : total f (κ ++ π) = total f κ + total f π := amount_append

theorem total_le (h : ∀ q ∈ π, f q.stmt q.branch ≤ g q.stmt q.branch) : total f π ≤ total g π :=
  amount_le h

theorem total_mul (k : Int) : total (fun i b => k * f i b) π = k * total f π := amount_mul k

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
theorem Traced.returns {i : Nat} {V : Env Value} {vs : List Value} {π : List Took}
    (h : Traced P H i V vs π) : Returns P H i V vs := by
  induction h with
  | ret hp hv => exact .ret hp hv
  | invoke hp hv pre rel br len _ ih => exact .invoke hp hv pre rel br len ih
  | call hp hv _ len _ ihc ihr => exact .call hp hv ihc len ihr

/-- The modelled cost of a branch taken: its fee and its value-dependent cost. -/
def Layout.cost (L : Layout) (q : Took) : Int :=
  L.fee q.stmt q.branch + L.dyn q.stmt q.branch q.vals q.outs

/-- The modelled cost of an execution is the sum of the costs of the branches it takes (`free`: a
call has no value-dependent cost of its own). -/
theorem Traced.costed {L : Layout} {i : Nat} {V : Env Value} {vs : List Value}
    {π : List Took} (h : Traced L.P H i V vs π) (free : ∀ i, L.dyn i 0 [] [] = 0) :
    Costed L H i V vs (amount L.cost π) := by
  induction h with
  | ret hp hv => exact .ret hp hv
  | invoke hp hv pre rel br len _ ih =>
    rw [amount_cons]; exact .invoke hp hv pre rel br len ih
  | @call i V e ps args xs vals rets vs κ π hp hv _ len _ ihc ihr =>
    have e : amount L.cost (⟨i, 0, [], []⟩ :: (κ ++ π)) =
        amount L.cost κ + L.fee i 0 + amount L.cost π := by
      simp only [amount_cons, amount_append, Layout.cost, free]; omega
    rw [e]; exact .call hp hv ihc len ihr

/-! ## The statements of a trace -/

/-- The branch `q` was taken by an execution whose states are in `R`: an invocation related its
values, read at a state of `R`, on an existing branch; or a call was made. -/
def Taken (P : Nat → Option PStmt) (H : RunContext) (R : Nat → Env Value → Prop) (q : Took) :
    Prop :=
  (∃ sem args brs, P q.stmt = some (.invoke sem args brs) ∧ q.branch < brs.length ∧
    (sem H).rel q.branch q.vals q.outs ∧ Seen R q.stmt args q.vals) ∨
    ∃ e ps args xs, P q.stmt = some (.call e ps args xs) ∧ q.branch = 0 ∧ q.vals = [] ∧ q.outs = []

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

/-- Every branch an execution takes is a branch of a statement of the domain, on values read at a
state of `R`. -/
theorem Traced.mem {dom : Nat → Prop} {R : Nat → Env Value → Prop} (E : Edges P dom)
    (cl : Closed P H R) {i : Nat} {V : Env Value}
    {vs : List Value} {π : List Took} (h : Traced P H i V vs π) (d : dom i) (rch : R i V) :
    ∀ q ∈ π, dom q.stmt ∧ Taken P H R q := by
  induction h with
  | ret => intro q hq; cases hq
  | @invoke i V sem args brs b vals outs t xs vs π hp hv pre rel br len _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨d, .inl ⟨sem, args, brs, hp, (List.getElem?_eq_some_iff.mp br).choose, rel, V, rch, hv⟩⟩
    · exact ih (E.invoke d hp br) (cl rch (Prefix.step hp hv pre rel br len)) q hq
  | @call i V e ps args xs vals rets vs κ π hp hv cc len _ ihc ihr =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨d, .inr ⟨e, ps, args, xs, hp, rfl, rfl, rfl⟩⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact ihc (E.call d hp).1 (cl rch (.callIn hp hv .here)) q hq
      · exact ihr (E.call d hp).2 (cl rch (.callRet hp hv cc.returns len .here)) q hq

/-! ## Builtin pointers -/

/-- One builtin segment's pointer through a program: the variable holding it at each statement
(`none` in a function without one), its position among the enclosing function's returned values,
and the cells each branch advances it by. -/
structure Cursors where
  /-- Variable holding the pointer. -/
  owner : Nat → Option Nat
  /-- Its position among the returned values. -/
  retPos : Nat → Option Nat
  /-- Cells consumed by branch `b` of statement `i`, on the values it relates. -/
  adv : Nat → Nat → List Value → List Value → Nat

/-- Branch `b` returns in slot `o` the pointer passed in slot `a`, advanced by `n` cells (which may
depend on the related values). -/
def Advances (sem : ExecSem) (H : RunContext) (b a o : Nat)
    (n : List Value → List Value → Nat) : Prop :=
  ∀ vals outs (p : Felt), (sem H).rel b vals outs → vals[a]? = some [p] →
    outs[o]? = some [p + Felt.ofNat' (n vals outs)]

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
  | none => C.owner t = none ∧ ∀ vals outs, C.adv i b vals outs = 0
  | some x => (x ∉ args ∧ x ∉ xs ∧ C.owner t = some x ∧ ∀ vals outs, C.adv i b vals outs = 0) ∨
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
    C.retPos (i + 1) = C.retPos i ∧ C.adv i 0 [] [] = 0 ∧ Passes (C.layout P dom) i e ps args xs
  /-- A return returns it in the function's slot. -/
  ret : ∀ {i args}, dom i → P i = some (.ret args) → RetOk (C.layout P dom) i args

/-- Cells consumed by a branch taken. -/
def Cursors.took (C : Cursors) (q : Took) : Nat := C.adv q.stmt q.branch q.vals q.outs

/-- Cells consumed along a trace. -/
def Cursors.uses (C : Cursors) (π : List Took) : Nat := (π.map C.took).sum

theorem Cursors.uses_total (C : Cursors) (π : List Took) :
    (C.uses π : Int) = amount (fun q => (C.took q : Int)) π := by
  induction π with
  | nil => rfl
  | cons q π ih =>
    simp only [amount_cons, ← ih]
    simp [Cursors.uses]

theorem ofNat'_add (a b : Nat) : Felt.ofNat' (a + b) = Felt.ofNat' a + Felt.ofNat' b := by
  apply Fin.ext
  rw [Felt.val_ofNat', Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', ← Nat.add_mod]

/-- A field element is the embedding of its value. -/
theorem ofNat'_val (a : Felt) : Felt.ofNat' a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem add_ofNat'_zero (p : Felt) : p + Felt.ofNat' 0 = p := by
  have : Felt.ofNat' 0 = 0 := by decide
  rw [this]; simp

/-- **Builtin pointer accounting.** On every returning execution, a function whose frame holds the
pointer `p` returns `p` plus the cells declared along the execution; one that holds none declares
none. -/
theorem Cursors.Sound.advance {C : Cursors} {dom : Nat → Prop} (S : C.Sound P dom H)
    (E : Edges P dom) {i : Nat} {V : Env Value} {vs : List Value} {π : List Took}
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
    have cons : C.uses (⟨i, b, vals, outs⟩ :: π) = C.adv i b vals outs + C.uses π := by
      simp [Cursors.uses, Cursors.took]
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
    have cons : C.uses (⟨i, 0, [], []⟩ :: (κ ++ π)) = C.uses κ + C.uses π := by
      simp [Cursors.uses, Cursors.took, z]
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
    {i : Nat} {V : Env Value} {vs : List Value} {π : List Took}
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
