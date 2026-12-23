import HairyCairoSpec.Refine.AutomaticRules
import HairyCairoSpec.Sierra.Libfuncs.Gas

/-! # Gas-measured recursion for the automatic fragment

A `Runner` is a finite derivation, so it cannot describe a function that calls
itself. This module adds one generic fixpoint, `Measured.fix`, proved by strong
induction on the value of the function's `GasBuiltin` argument.

The body is checked once, against a hypothesis `Measure.Below n f`: `f` is a
correct implementation of the function for every typed input whose gas is
strictly below a ghost bound `n`. Along the body a `Meter` tracks the variable
that currently holds the gas and a slack `s` with `gas + s ≤ n`:

* the success branch of `withdraw_gas k` raises the slack by `k`;
* `redeposit_gas k` lowers it by `k` and needs `k ≤ s` (so the refunded counter
  also stays inside the 64-bit gas domain);
* a recursive call needs slack at least one, so its argument is below `n`;
* any other consumer of the gas variable forgets the meter.

Nothing here depends on a particular program or layout. The checker supplies
executable evidence for each step; the only semantic facts used are the actual
`withdraw_gas`/`redeposit_gas` relations (`Sierra/Libfuncs/Gas.lean`) and the
proved typing rules.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

variable {P : Nat → Option PStmt}

/-! ## Environment lemmas -/

theorem find?_setAll_of_not_mem {α : Type} :
    ∀ (e : Env α) (xs : List Nat) (as : List α) {y : Nat}, y ∉ xs →
      (e.setAll xs as).find? y = e.find? y
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | e, x :: xs, a :: as, y, h => by
    simp only [List.mem_cons, not_or] at h
    show ((e.set x a).setAll xs as).find? y = _
    rw [find?_setAll_of_not_mem _ xs as h.2, Env.find?_set, ite_eq_right h.1]

theorem find?_setAll_index {α : Type} :
    ∀ (e : Env α) (xs : List Nat) (as : List α) {k y : Nat}, xs.Nodup →
      xs[k]? = some y → k < as.length → (e.setAll xs as).find? y = as[k]?
  | _, [], _, _, _, _, h, _ => by cases h
  | _, _ :: _, [], _, _, _, _, hk => by cases hk
  | e, x :: xs, a :: as, k, y, nd, h, hk => by
    show ((e.set x a).setAll xs as).find? y = _
    rw [List.nodup_cons] at nd
    cases k with
    | zero =>
      cases h
      rw [find?_setAll_of_not_mem _ xs as nd.1, Env.find?_set, ite_eq_left rfl]
      rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact find?_setAll_index _ xs as nd.2 h (by simp at hk; omega)

theorem get_index {α : Type} :
    ∀ {e : Env α} {xs : List Nat} {as : List α} {k x : Nat},
      e.get xs = some as → xs[k]? = some x → as[k]? = e.find? x
  | _, [], _, _, _, _, h => by cases h
  | e, y :: ys, as, k, x, he, hk => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at he
    obtain ⟨a, ha, bs, hbs, rfl⟩ := he
    cases k with
    | zero => cases hk; simp [ha]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk ⊢
      exact get_index (e := e) (xs := ys) hbs hk

theorem Aligned.index {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {k : Nat} {a : α}, Aligned R as bs → as[k]? = some a →
      ∃ b, bs[k]? = some b ∧ R a b
  | _, _, _, _, .nil, h => by cases h
  | _, _, k, _, .cons hr rest, h => by
    cases k with
    | zero => cases h; exact ⟨_, rfl, hr⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact Aligned.index rest h

/-- A gas value is exactly one cell inside the 64-bit domain. -/
theorem gas_value {v : Value} (h : (scalar .gas).Valid v) : ∃ g : Felt, v = [g] ∧ g.val < 2 ^ 64 := by
  cases h with
  | cons hg rest => cases rest; exact ⟨_, rfl, hg⟩

/-! ## Measures and meters -/

/-- The gas counter value carried by argument `k`. -/
def gasAt (vs : List Value) (k : Nat) : Nat := (part (vs.getD k []) 0).val

/-- The function whose recursive calls are measured by its gas argument. -/
structure Measure where
  /-- Entry statement. -/
  entry : Nat
  /-- Parameter variables. -/
  params : List Nat
  /-- Parameter domains. -/
  ins : List Ty
  /-- Return domains. -/
  rets : List Ty
  /-- Position of the `GasBuiltin` parameter. -/
  gas : Nat

/-- `f` computes the function on every typed input whose gas is below `n`. -/
def Measure.Below (P : Nat → Option PStmt) (M : Measure) (n : Nat)
    (f : List Value → List Value) : Prop :=
  ∀ vs, Typed M.ins vs → gasAt vs M.gas < n →
    Typed M.rets (f vs) ∧ ∀ H, Total P H M.entry (Env.ofList M.params vs) (f vs)

theorem Measure.Below.mono {M : Measure} {n m : Nat} {f : List Value → List Value}
    (h : M.Below P n f) (le : m ≤ n) : M.Below P m f :=
  fun vs ht hg => h vs ht (Nat.lt_of_lt_of_le hg le)

/-- The variable holding the measured gas and its slack against the bound. -/
abbrev Meter := Option (Nat × Nat)

/-- The meter's promise about an environment. -/
def Meter.Holds (n : Nat) (V : Env Value) : Meter → Prop
  | none => True
  | some (x, s) => ∃ g : Felt, V.find? x = some [g] ∧ g.val + s ≤ n

/-- The meter of branch `b`, forgotten when absent. -/
def Meter.at (ms : List Meter) (b : Nat) : Meter := (ms[b]?).getD none

/-- Keep the meter while its variable is neither consumed nor rebound. -/
def Meter.after (args xs : List Nat) : Meter → Meter
  | some (x, s) => if args.contains x || xs.contains x then none else some (x, s)
  | none => none

theorem Meter.after_holds {n : Nat} {V : Env Value} {m : Meter} (args xs : List Nat)
    (ys : List Value) (h : m.Holds n V) :
    (m.after args xs).Holds n ((V.drop args).setAll xs ys) := by
  cases m with
  | none => trivial
  | some p =>
    obtain ⟨x, s⟩ := p
    obtain ⟨g, hg, hs⟩ := h
    simp only [Meter.after]
    by_cases hc : (args.contains x || xs.contains x) = true
    · rw [ite_eq_left hc]; trivial
    · rw [ite_eq_right hc]
      have h1 : x ∉ args := fun hm => hc (by simp [hm])
      have h2 : x ∉ xs := fun hm => hc (by simp [hm])
      refine ⟨g, ?_, hs⟩
      rw [find?_setAll_of_not_mem _ _ _ h2, Env.find?_drop]
      simp [h1, hg]

/-! ## Measured continuations -/

/-- A continuation that is total given an implementation of the measured
function below the bound, for every environment satisfying the meter. -/
structure Measured (P : Nat → Option PStmt) (M : Measure) (i : Nat) (T : Env Ty) (m : Meter)
    (post : List Ty) where
  /-- Computed return values, given the recursive implementation. -/
  run : (List Value → List Value) → Env Value → List Value
  /-- Correct for every admissible bound, implementation and input. -/
  valid : ∀ n f, n < 2 ^ 64 → M.Below P n f → ∀ V, Fits T V → m.Holds n V →
    Typed post (run f V) ∧ ∀ H, Total P H i V (run f V)
  /-- The contents of slots and tokens cannot influence the return. -/
  blind : ∀ n f, n < 2 ^ 64 → M.Below P n f → ∀ {V W}, Fits T V → Fits T W → m.Holds n V →
    Alike T V W → run f V = run f W

/-- Continuations for all branches, each with its own meter. -/
structure MRoutes (P : Nat → Option PStmt) (M : Measure) (T : Env Ty) (post : List Ty)
    (brs : List (Nat × List Nat)) (sigs : List (List Ty)) (ms : List Meter) where
  /-- Dispatch the selected branch. -/
  run : (List Value → List Value) → Nat → Env Value → List Value → List Value
  /-- Every output signature has a target and a total continuation. -/
  valid : ∀ n f, n < 2 ^ 64 → M.Below P n f → ∀ {b ts V ys}, sigs[b]? = some ts → Fits T V →
    Typed ts ys → (∀ t xs, brs[b]? = some (t, xs) → (Meter.at ms b).Holds n (V.setAll xs ys)) →
    Typed post (run f b V ys) ∧ ∃ t xs, brs[b]? = some (t, xs) ∧ ys.length = xs.length ∧
      ∀ H, Total P H t (V.setAll xs ys) (run f b V ys)
  /-- No branch depends on the contents of a slot or token. -/
  blind : ∀ n f, n < 2 ^ 64 → M.Below P n f → ∀ {b ts V W ys zs}, sigs[b]? = some ts →
    Fits T V → Fits T W → Typed ts ys → Typed ts zs →
    (∀ t xs, brs[b]? = some (t, xs) → (Meter.at ms b).Holds n (V.setAll xs ys)) →
    Alike T V W → Same ts ys zs → run f b V ys = run f b W zs

variable {M : Measure} {i : Nat} {T : Env Ty} {m : Meter} {post : List Ty}

/-- An ordinary derivation needs neither the hypothesis nor the meter. -/
def Measured.ofRunner (r : Runner P i T post) : Measured P M i T m post where
  run _ V := r.run V
  valid _ _ _ _ V hv _ := r.valid V hv
  blind _ _ _ _ _ _ hv hw _ same := r.blind hv hw same

/-- With no meter, the bound zero makes the hypothesis vacuous. -/
def Measured.toRunner (r : Measured P M i T none post) : Runner P i T post where
  run V := r.run (fun _ => []) V
  valid V hv := r.valid 0 _ (by decide) (fun _ _ h => absurd h (Nat.not_lt_zero _)) V hv trivial
  blind hv hw same :=
    r.blind 0 _ (by decide) (fun _ _ h => absurd h (Nat.not_lt_zero _)) hv hw trivial same

/-- Empty branch table. -/
def MRoutes.nil : MRoutes P M T post [] [] [] where
  run _ _ _ _ := []
  valid := by intro _ _ _ _ b _ _ _ h; cases b <;> cases h
  blind := by intros; rfl

/-- Check one branch with its meter, then the rest. -/
def MRoutes.cons {t : Nat} {xs : List Nat} {ts : List Ty} {mb : Meter}
    {brs : List (Nat × List Nat)} {sigs : List (List Ty)} {ms : List Meter}
    (len : ts.length = xs.length) (head : Measured P M t (T.setAll xs ts) mb post)
    (tail : MRoutes P M T post brs sigs ms) :
    MRoutes P M T post ((t, xs) :: brs) (ts :: sigs) (mb :: ms) where
  run f b V ys := match b with
    | 0 => head.run f (V.setAll xs ys)
    | n+1 => tail.run f n V ys
  valid := by
    rintro n f hn hf (_ | b) _ V ys hb hv hy hm
    · cases hb
      obtain ⟨ht, hr⟩ := head.valid n f hn hf _ (hv.setAll xs hy) (hm t xs rfl)
      exact ⟨ht, _, _, rfl, hy.length.trans len, hr⟩
    · exact tail.valid n f hn hf hb hv hy fun t xs h => hm t xs h
  blind := by
    rintro n f hn hf (_ | b) _ V W ys zs hb hv hw hy hz hm same eq
    · cases hb
      exact head.blind n f hn hf (hv.setAll xs hy) (hw.setAll xs hz) (hm t xs rfl)
        (same.setAll xs hy.length hz.length eq)
    · exact tail.blind n f hn hf hb hv hw hy hz (fun t xs h => hm t xs h) same eq

/-- How the meter of each branch follows from the meter before an invocation. -/
def Transfer {sem : ExecSem} (r : Rule sem) (args : List Nat) (brs : List (Nat × List Nat))
    (m : Meter) (ms : List Meter) : Prop :=
  ∀ n V vs, V.get args = some vs → Typed r.inputs vs → m.Holds n V →
    ∀ t xs, brs[(r.eval vs).1]? = some (t, xs) →
      (Meter.at ms (r.eval vs).1).Holds n ((V.drop args).setAll xs (r.eval vs).2)

/-- Any rule keeps a meter whose variable it neither consumes nor rebinds. -/
theorem Transfer.after {sem : ExecSem} (r : Rule sem) (args : List Nat)
    (brs : List (Nat × List Nat)) (m : Meter) :
    Transfer r args brs m (brs.map fun br => m.after args br.2) := by
  intro n V vs _ _ hm t xs hb
  simp only [Meter.at, List.getElem?_map, hb, Option.map_some, Option.getD_some]
  exact Meter.after_holds args xs _ hm

/-- One invocation whose branch meters follow by a transfer. -/
def Measured.invoke {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    {ms : List Meter} (hp : P i = some (.invoke sem args brs)) (r : Rule sem)
    (ht : T.get args = some r.inputs) (read : r.inputs.all Ty.readable) (tr : Transfer r args brs m ms)
    (tail : MRoutes P M (T.drop args) post brs r.outputs ms) : Measured P M i T m post where
  run f V :=
    let o := r.eval ((V.get args).getD [])
    tail.run f o.1 (V.drop args) o.2
  valid := by
    intro n f hn hf V hv hm
    obtain ⟨vs, he, hs⟩ := hv.get ht
    simp only [he, Option.getD_some]
    obtain ⟨ts, hb, hy, h⟩ := r.valid vs hs
    obtain ⟨ho, _, _, hbr, hlen, hn'⟩ :=
      tail.valid n f hn hf hb (hv.drop args) hy fun t xs hbr => tr n V vs he hs hm t xs hbr
    exact ⟨ho, fun H => .invoke hp he (h H).1 (h H).2.1 (h H).2.2 hbr hlen (hn' H)⟩
  blind := by
    intro n f hn hf V W hv hw hm same
    obtain ⟨vs, he, hs⟩ := hv.get ht
    obtain ⟨_, hb, hy, _⟩ := r.valid vs hs
    rw [← same.get ht read, he]
    exact tail.blind n f hn hf hb (hv.drop args) (hw.drop args) hy hy
      (fun t xs hbr => tr n V vs he hs hm t xs hbr) (same.drop args) .refl

/-- One step with free unreadable results. It never measures the gas counter. -/
def Measured.take {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (hp : P i = some (.invoke sem args brs)) (r : Step sem) (ht : T.get args = some r.inputs)
    (tail : MRoutes P M (T.drop args) post brs r.outputs (brs.map fun br => m.after args br.2)) :
    Measured P M i T m post where
  run f V :=
    let o := r.eval ((V.get args).getD [])
    tail.run f o.1 (V.drop args) o.2
  valid := by
    intro n f hn hf V hv hm
    obtain ⟨vs, he, hs⟩ := hv.get ht
    simp only [he, Option.getD_some]
    obtain ⟨ts, hb, hy, h⟩ := r.valid vs hs
    have live := hv.drop args
    have hold (b : Nat) (ys : List Value) t xs (br : brs[b]? = some (t, xs)) :
        (Meter.at (brs.map fun br => m.after args br.2) b).Holds n ((V.drop args).setAll xs ys) := by
      simp only [Meter.at, List.getElem?_map, br, Option.map_some, Option.getD_some]
      exact Meter.after_holds args xs _ hm
    refine ⟨(tail.valid n f hn hf hb live hy (hold _ _)).1,
      fun H => .choose hp he (h H).1 ⟨_, _, (h H).2.1⟩ ?_ ?_⟩
    · intro b ys rel
      obtain ⟨rfl, typed, _⟩ := (h H).2.2 b ys rel
      obtain ⟨_, t, xs, br, len, _⟩ := tail.valid n f hn hf hb live typed (hold _ _)
      exact ⟨t, xs, br, len⟩
    · intro b ys t xs rel br
      obtain ⟨rfl, typed, same⟩ := (h H).2.2 b ys rel
      obtain ⟨_, _, _, br', _, runs⟩ := tail.valid n f hn hf hb live typed (hold _ _)
      cases Option.some.inj (br.symm.trans br')
      rw [tail.blind n f hn hf hb live live hy typed (hold _ _) Alike.refl same]
      exact runs H
  blind := by
    intro n f hn hf V W hv hw hm same
    obtain ⟨vs, he, hs⟩ := hv.get ht
    obtain ⟨ws, hg, hr⟩ := hw.get ht
    obtain ⟨_, hb, hy, _⟩ := r.valid vs hs
    simp only [he, hg, Option.getD_some]
    rw [← r.blind vs ws hs hr (same.values ht he hg)]
    refine tail.blind n f hn hf hb (hv.drop args) (hw.drop args) hy hy ?_ (same.drop args) .refl
    intro t xs br
    simp only [Meter.at, List.getElem?_map, br, Option.map_some, Option.getD_some]
    exact Meter.after_holds args xs _ hm

/-- A call to an independently derived callee. The meter survives when the
call neither consumes nor rebinds its variable. -/
def Measured.call {entry : Nat} {ps args xs : List Nat} {ts rets : List Ty}
    (hp : P i = some (.call entry ps args xs)) (ht : T.get args = some ts)
    (read : ts.all Ty.readable) (len : rets.length = xs.length) (callee : Runner P entry (Env.ofList ps ts) rets)
    (resume : Measured P M (i + 1) ((T.drop args).setAll xs rets) (m.after args xs) post) :
    Measured P M i T m post where
  run f V := resume.run f
    ((V.drop args).setAll xs (callee.run (Env.ofList ps ((V.get args).getD []))))
  valid := by
    intro n f hn hf V hv hm
    obtain ⟨vs, he, hs⟩ := hv.get ht
    simp only [he, Option.getD_some]
    obtain ⟨hr, hc⟩ := callee.valid _ (hs.env ps)
    obtain ⟨ho, hn'⟩ := resume.valid n f hn hf _ ((hv.drop args).setAll xs hr)
      (Meter.after_holds args xs _ hm)
    exact ⟨ho, fun H => .call hp he (hc H) (hr.length.trans len) (hn' H)⟩
  blind := by
    intro n f hn hf V W hv hw hm same
    obtain ⟨vs, he, hs⟩ := hv.get ht
    have hr := (callee.valid _ (hs.env ps)).1
    rw [← same.get ht read, he]
    exact resume.blind n f hn hf ((hv.drop args).setAll xs hr) ((hw.drop args).setAll xs hr)
      (Meter.after_holds args xs _ hm) ((same.drop args).setAll xs hr.length hr.length .refl)

/-- Positive slack puts the gas argument strictly below the bound. -/
theorem spent_below {n x s : Nat} {args : List Nat} {V : Env Value} {vs : List Value}
    (he : V.get args = some vs) (hx : args[M.gas]? = some x) (slack : 0 < s)
    (hm : Meter.Holds n V (some (x, s))) : gasAt vs M.gas < n := by
  obtain ⟨g, hg, hb⟩ := hm
  have hi := get_index he hx
  rw [hg] at hi
  simp only [gasAt, List.getD_eq_getElem?_getD, hi, Option.getD_some, part,
    List.getElem?_cons_zero]
  omega

/-- A recursive call: the measured gas argument has slack, so it is below the
bound and the hypothesis applies. The meter is spent. -/
def Measured.recurse {args xs : List Nat} {x s : Nat}
    (hp : P i = some (.call M.entry M.params args xs)) (ht : T.get args = some M.ins)
    (read : M.ins.all Ty.readable) (len : M.rets.length = xs.length) (hx : args[M.gas]? = some x) (slack : 0 < s)
    (resume : Measured P M (i + 1) ((T.drop args).setAll xs M.rets) none post) :
    Measured P M i T (some (x, s)) post where
  run f V := resume.run f ((V.drop args).setAll xs (f ((V.get args).getD [])))
  valid := by
    intro n f hn hf V hv hm
    obtain ⟨vs, he, hs⟩ := hv.get ht
    simp only [he, Option.getD_some]
    have below := spent_below he hx slack hm
    obtain ⟨hr, hc⟩ := hf vs hs below
    obtain ⟨ho, hn'⟩ := resume.valid n f hn hf _ ((hv.drop args).setAll xs hr) trivial
    exact ⟨ho, fun H => .call hp he (hc H) (hr.length.trans len) (hn' H)⟩
  blind := by
    intro n f hn hf V W hv hw hm same
    obtain ⟨vs, he, hs⟩ := hv.get ht
    have hr := (hf vs hs (spent_below he hx slack hm)).1
    rw [← same.get ht read, he]
    exact resume.blind n f hn hf ((hv.drop args).setAll xs hr) ((hw.drop args).setAll xs hr) trivial
      ((same.drop args).setAll xs hr.length hr.length .refl)

/-! ## Gas steps -/

/-- `withdraw_gas k` on the typed counter, for every amount. -/
def withdrawEval (k : Nat) : List Value → Nat × List Value
  | [[rc], [g]] => if k ≤ g.val then (0, [[rc + 1], [Felt.ofNat' (g.val - k)]]) else (1, [[rc + 1], [g]])
  | _ => (1, [])

theorem small_val {a : Nat} (h : a < 2 ^ 64) : (Felt.ofNat' a).val = a := by
  rw [Felt.val_ofNat']
  have : 2 ^ 64 < PRIME := by decide
  exact Nat.mod_eq_of_lt (by omega)

/-- Both branches return the range pointer and a typed counter. -/
def withdrawRule (k : Nat) : Rule (fun _ => withdrawGas k) where
  inputs := [scalar .rc, scalar .gas]
  outputs := [[scalar .rc, scalar .gas], [scalar .rc, scalar .gas]]
  eval := withdrawEval k
  valid := by
    intro vs h
    obtain ⟨rc, vs', rfl, _, h'⟩ := takeCell h
    obtain ⟨g, vs'', rfl, hg, h''⟩ := takeCell h'
    cases h''
    change g.val < 2 ^ 64 at hg
    have wide : g.val < 2 ^ 128 := Nat.lt_trans hg (by decide)
    by_cases hk : k ≤ g.val
    · have hv := small_val (a := g.val - k) (by omega)
      simp only [withdrawEval, ite_eq_left hk]
      refine ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons (by
        show (Felt.ofNat' (g.val - k)).val < 2 ^ 64
        omega) .nil) .nil), fun _ => ⟨⟨rc, g, rfl, wide⟩, withdrawGas_det k, ?_⟩⟩
      exact ⟨rc, g, _, rfl, rfl, .inl ⟨rfl, hk, hv⟩⟩
    · simp only [withdrawEval, ite_eq_right hk]
      refine ⟨_, rfl, .cons (.cons trivial .nil) (.cons (.cons hg .nil) .nil),
        fun _ => ⟨⟨rc, g, rfl, wide⟩, withdrawGas_det k, ?_⟩⟩
      exact ⟨rc, g, g, rfl, rfl, .inr ⟨rfl, by omega, rfl⟩⟩

/-- The success branch earns the withdrawn amount as slack; failure keeps it. -/
theorem Transfer.withdraw (k : Nat) {r x t₀ a₀ b₀ t₁ a₁ b₁ s : Nat} :
    Transfer (withdrawRule k) [r, x] [(t₀, [a₀, b₀]), (t₁, [a₁, b₁])] (some (x, s))
      [some (b₀, s + k), some (b₁, s)] := by
  intro n V vs he hs hm t xs hb
  obtain ⟨rc, vs', rfl, _, h'⟩ := takeCell hs
  obtain ⟨g, vs'', rfl, hg, h''⟩ := takeCell h'
  cases h''
  change g.val < 2 ^ 64 at hg
  obtain ⟨g', hx, hle⟩ := hm
  have same : [g] = [g'] := by
    have := get_index (k := 1) he rfl
    rw [hx] at this
    exact Option.some.inj this
  cases same
  by_cases hk : k ≤ g.val
  · simp only [withdrawRule, withdrawEval, ite_eq_left hk, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb ⊢
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨Felt.ofNat' (g.val - k), ?_, ?_⟩
    · show ((((V.drop [r, x]).set a₀ [rc + 1]).set b₀ _).find? b₀) = _
      rw [Env.find?_set, ite_eq_left rfl]
    · rw [small_val (by omega)]; omega
  · simp only [withdrawRule, withdrawEval, ite_eq_right hk, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb ⊢
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨g, ?_, hle⟩
    show ((((V.drop [r, x]).set a₁ [rc + 1]).set b₁ [g]).find? b₁) = _
    rw [Env.find?_set, ite_eq_left rfl]

/-- Moving the counter (`store_temp`, `rename`) moves the meter. -/
theorem Transfer.move {x t₀ y s : Nat} :
    Transfer (forward (scalar .gas)) [x] [(t₀, [y])] (some (x, s)) [some (y, s)] := by
  intro n V vs he hs hm t xs hb
  obtain ⟨v, rfl, _⟩ := oneValid hs
  obtain ⟨g, hx, hle⟩ := hm
  have same : v = [g] := by
    have := get_index (k := 0) he rfl
    rw [hx] at this
    exact Option.some.inj this
  subst same
  simp only [TypedFlow.forward, single, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb ⊢
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨g, ?_, hle⟩
  show (((V.drop [x]).set y [g]).find? y) = _
  rw [Env.find?_set, ite_eq_left rfl]

/-- A refund within the slack stays inside the bound and the gas domain. -/
theorem redeposited {n k x y s : Nat} {V : Env Value} (hn : n < 2 ^ 64) (hk : k ≤ s)
    (hm : Meter.Holds n V (some (x, s))) : ∃ g : Felt, V.find? x = some [g] ∧
      Typed [scalar .gas] [[g + Felt.ofNat' k]] ∧
      Meter.Holds n ((V.drop [x]).setAll [y] [[g + Felt.ofNat' k]]) (some (y, s - k)) := by
  obtain ⟨g, hfx, hle⟩ := hm
  have hP : 2 ^ 64 < PRIME := by decide
  have sum : (g + Felt.ofNat' k).val = g.val + k := by
    have hkv : (Felt.ofNat' k).val = k := small_val (by omega)
    rw [Felt.val_add_of_lt (by omega), hkv]
  refine ⟨g, hfx, .cons (.cons (show (g + Felt.ofNat' k).val < 2 ^ 64 by omega) .nil) .nil,
    g + Felt.ofNat' k, ?_, by omega⟩
  show (((V.drop [x]).set y _).find? y) = _
  rw [Env.find?_set, ite_eq_left rfl]

/-- `redeposit_gas k` refunds part of the slack. The refunded counter stays
below the bound, hence inside the gas domain. -/
def Measured.redeposit {k x y t s : Nat}
    (hp : P i = some (.invoke (fun _ => redepositGas k) [x] [(t, [y])]))
    (hx : T.get [x] = some [scalar .gas]) (hk : k ≤ s)
    (tail : Measured P M t ((T.drop [x]).setAll [y] [scalar .gas]) (some (y, s - k)) post) :
    Measured P M i T (some (x, s)) post where
  run f V := tail.run f ((V.drop [x]).setAll [y] [[part ((V.find? x).getD []) 0 + Felt.ofNat' k]])
  valid := by
    intro n f hn hf V hv hm
    obtain ⟨g, hfx, typed, holds⟩ := redeposited hn hk hm (y := y)
    have he : V.get [x] = some [[g]] := by simp [Env.get, hfx]
    simp only [hfx, Option.getD_some, part, List.getElem?_cons_zero, Option.getD_some]
    obtain ⟨ho, hn'⟩ := tail.valid n f hn hf _ ((hv.drop [x]).setAll [y] typed) holds
    exact ⟨ho, fun H => .invoke hp he ⟨_, rfl⟩ (redepositGas_det k)
      ⟨rfl, g, rfl, rfl⟩ rfl rfl (hn' H)⟩
  blind := by
    intro n f hn hf V W hv hw hm same
    obtain ⟨g, hfx, typed, holds⟩ := redeposited hn hk hm (y := y)
    have ht : T.find? x = some (scalar .gas) := (get_index (k := 0) hx rfl).symm
    rw [← same _ _ ht rfl, hfx]
    exact tail.blind n f hn hf ((hv.drop [x]).setAll [y] typed) ((hw.drop [x]).setAll [y] typed)
      holds ((same.drop [x]).setAll [y] typed.length typed.length .refl)

/-! ## The fixpoint -/

/-- Unfold the body `m` times. -/
def Measured.iter {gx : Nat}
    (body : Measured P M M.entry (Env.ofList M.params M.ins) (some (gx, 0)) M.rets) :
    Nat → List Value → List Value
  | 0 => fun _ => []
  | m + 1 => fun vs => body.run (body.iter m) (Env.ofList M.params vs)

/-- The gas argument of a typed input is a single cell of the gas domain, and
it is the value of the gas parameter variable. -/
theorem measure_input {gx : Nat} (hgx : M.params[M.gas]? = some gx) (nodup : M.params.Nodup)
    (hgas : M.ins[M.gas]? = some (scalar .gas)) (hlen : M.ins.length = M.params.length)
    {vs : List Value} (ht : Typed M.ins vs) :
    ∃ g : Felt, (Env.ofList M.params vs).find? gx = some [g] ∧ gasAt vs M.gas = g.val ∧
      g.val < 2 ^ 64 := by
  obtain ⟨v, hv, hval⟩ := Aligned.index ht hgas
  obtain ⟨g, rfl, hg⟩ := gas_value hval
  have hk : M.gas < vs.length := by
    rw [ht.length, hlen]
    exact (List.getElem?_eq_some_iff.mp hgx).1
  refine ⟨g, ?_, ?_, hg⟩
  · rw [Env.ofList, find?_setAll_index [] M.params vs nodup hgx hk, hv]
  · simp [gasAt, List.getD_eq_getElem?_getD, hv, part]

theorem Measured.iter_below {gx : Nat} (hgx : M.params[M.gas]? = some gx)
    (nodup : M.params.Nodup) (hgas : M.ins[M.gas]? = some (scalar .gas))
    (hlen : M.ins.length = M.params.length)
    (body : Measured P M M.entry (Env.ofList M.params M.ins) (some (gx, 0)) M.rets) :
    ∀ m, M.Below P m (body.iter m)
  | 0 => fun _ _ h => absurd h (Nat.not_lt_zero _)
  | m + 1 => by
    intro vs ht hg
    obtain ⟨g, hf, hat, hsmall⟩ := measure_input hgx nodup hgas hlen ht
    have ih := (body.iter_below hgx nodup hgas hlen m).mono (n := m) (m := gasAt vs M.gas)
      (by omega)
    exact body.valid (gasAt vs M.gas) (body.iter m) (by omega) ih _ (ht.env M.params)
      ⟨g, hf, by omega⟩

/-- The gas parameter has the gas domain in the entry environment. -/
theorem gas_param {gx : Nat} (hgx : M.params[M.gas]? = some gx) (nodup : M.params.Nodup)
    (hgas : M.ins[M.gas]? = some (scalar .gas)) (hlen : M.ins.length = M.params.length) :
    (Env.ofList M.params M.ins).find? gx = some (scalar .gas) := by
  have hk : M.gas < M.ins.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp hgx).1
  rw [Env.ofList, find?_setAll_index [] M.params M.ins nodup hgx hk, hgas]

/-- Tie the knot: a body checked against the hypothesis, with the gas
parameter metered at zero slack, is a total derivation for every typed input. -/
def Measured.fix {gx : Nat} (hgx : M.params[M.gas]? = some gx) (nodup : M.params.Nodup)
    (hgas : M.ins[M.gas]? = some (scalar .gas)) (hlen : M.ins.length = M.params.length)
    (body : Measured P M M.entry (Env.ofList M.params M.ins) (some (gx, 0)) M.rets) :
    Runner P M.entry (Env.ofList M.params M.ins) M.rets where
  run V := body.run (body.iter ((part ((V.find? gx).getD []) 0).val)) V
  valid := by
    intro V hv
    have hT := gas_param hgx nodup hgas hlen
    obtain ⟨v, hfv, hval⟩ := hv gx _ hT
    obtain ⟨g, rfl, hg⟩ := gas_value hval
    simp only [hfv, Option.getD_some, part, List.getElem?_cons_zero, Option.getD_some]
    exact body.valid g.val (body.iter g.val) hg
      (body.iter_below hgx nodup hgas hlen g.val) V hv ⟨g, hfv, by omega⟩
  blind := by
    intro V W hv hw same
    have hT := gas_param hgx nodup hgas hlen
    obtain ⟨v, hfv, hval⟩ := hv gx _ hT
    obtain ⟨g, rfl, hg⟩ := gas_value hval
    rw [← same _ _ hT rfl, hfv]
    exact body.blind g.val (body.iter g.val) hg
      (body.iter_below hgx nodup hgas hlen g.val) hv hw ⟨g, hfv, by omega⟩ same

end HairyCairoSpec.Refine.TypedFlow
