import HairyCairoSpec.Refine.AutomaticBook

/-! # Gas, calls and the induction for a book

A call is allowed only with a proof that its weight is smaller than the weight of
the caller's activation (`Funded`). `Bodies.program` closes the induction over the
whole book. It takes no external bound: the fallback at weight zero is never used.
-/

namespace HairyCairoSpec.Refine.TypedFlow.Book

open HairyCairoSpec.Sierra

variable {P : Nat → Option PStmt} {book : List Sig} {R : Nat} {s c : Sig} {i t : Nat} {S : State}
  {brs : List (Nat × List Nat)} {args xs : List Nat} {ts : List Ty}
  {G : Gauge} {n : Nat} {p q : Felt} {V W : Env Value} {F : Dispatch}

/-! ## The gas counter -/

/-- A gas counter inside a program or returned by it. It keeps its declared type. A
refund can lift a counter over the 64-bit bound of an entry argument. It always stays
in the 128-bit range that `withdraw_gas` requires. -/
def counter (id : Nat) : Ty := .mk (some id) [.carry (2 ^ 128 - 1) (by decide)]

theorem counter_iff {id : Nat} {v : Value} :
    (counter id).Valid v ↔ ∃ g : Felt, v = [g] ∧ g.val < 2 ^ 128 := by
  constructor
  · intro h
    cases h with
    | cons hg rest => cases rest; exact ⟨_, rfl, by simp only [Cell.ok] at hg; omega⟩
  · rintro ⟨g, rfl, h⟩
    exact .cons (by simp only [Cell.ok]; omega) .nil

/-- An entry counter is an internal counter. All other types are unchanged. -/
def widen (id : Nat) (t : Ty) : Ty := if t = scalar .gas then counter id else t

theorem widen_valid {id : Nat} {t : Ty} {v : Value} (h : t.Valid v) : (widen id t).Valid v := by
  unfold widen
  split
  · rename_i eq
    subst eq
    obtain ⟨g, rfl, hg⟩ := gas_value h
    exact counter_iff.mpr ⟨g, rfl, Nat.lt_trans hg (by decide)⟩
  · exact h

theorem widen_typed {id : Nat} {vs : List Value} (h : Typed ts vs) :
    Typed (ts.map (widen id)) vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (widen_valid h) ih

private theorem takeCounter {id : Nat} {vs : List Value} (h : Typed (counter id :: ts) vs) :
    ∃ (g : Felt) (ws : List Value), vs = [g] :: ws ∧ g.val < 2 ^ 128 ∧ Typed ts ws := by
  cases h with
  | cons h rest =>
    obtain ⟨g, rfl, hg⟩ := counter_iff.mp h
    exact ⟨g, _, rfl, hg, rest⟩

/-- Withdraw any amount. Both branches return the range pointer and a counter. -/
def withdraw (id k : Nat) : Rule (fun _ => withdrawGas k) where
  inputs := [scalar .rc, counter id]
  outputs := [[scalar .rc, counter id], [scalar .rc, counter id]]
  eval := withdrawEval k
  valid := by
    intro vs h
    obtain ⟨rc, _, rfl, _, h⟩ := takeCell h
    obtain ⟨g, _, rfl, hg, h⟩ := takeCounter h
    cases h
    have ok {x : Felt} (hx : x.val < 2 ^ 128) :
        Typed [scalar .rc, counter id] [[rc + 1], [x]] :=
      .cons (.cons trivial .nil) (.cons (counter_iff.mpr ⟨x, rfl, hx⟩) .nil)
    by_cases hk : k ≤ g.val
    · have hv : (Felt.ofNat' (g.val - k)).val = g.val - k := by
        rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by have := g.isLt; omega)]
      simp only [withdrawEval, ite_eq_left hk]
      exact ⟨_, rfl, ok (by omega), fun _ => ⟨⟨rc, g, rfl, hg⟩, withdrawGas_det k,
        rc, g, _, rfl, rfl, .inl ⟨rfl, hk, hv⟩⟩⟩
    · simp only [withdrawEval, ite_eq_right hk]
      exact ⟨_, rfl, ok hg, fun _ => ⟨⟨rc, g, rfl, hg⟩, withdrawGas_det k,
        rc, g, g, rfl, rfl, .inr ⟨rfl, by omega, rfl⟩⟩⟩

theorem Known.cons {f : Fact} {fs : List Fact} (h : f.Holds G n V) (g : Known G n V fs) :
    Known G n V (f :: fs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact g x hx

theorem Known.at {f : Fact} {fs : List Fact} (h : Known G n V fs) (m : f ∈ fs) : f.Holds G n V :=
  h f m

/-- Only a successful withdrawal earns its amount. -/
theorem Moves.withdraw {k r x a : Nat} {t₀ a₀ b₀ t₁ a₁ b₁ : Nat} {fs : List Fact}
    {ins : List Ty} {outs : List (List Ty)} (h : .spare x a ∈ fs) :
    Moves (fun _ => withdrawGas k) .gas ins outs [r,x] [(t₀,[a₀,b₀]),(t₁,[a₁,b₁])] fs
      fun b => if b = 0 then .spare b₀ (a+k) :: after [r,x] [a₀,b₀] fs
        else .spare b₁ a :: after [r,x] [a₁,b₁] fs := by
  intro n H V vs b ys ts t xs he _ rel _ _ hb _ known
  obtain ⟨g, hx, le⟩ := known.at h
  obtain ⟨rc, g', z, rfl, rfl, way⟩ := rel
  have same : g' = g := by
    have := get_index (k := 1) he rfl
    rw [hx] at this
    simpa using this
  subst same
  simp only [Gauge.size] at le
  rcases way with ⟨rfl, le', eq⟩ | ⟨rfl, _, rfl⟩
  · cases hb
    refine .cons ⟨z, ?_, by simp only [Gauge.size]; omega⟩ (known.after _ _ _)
    show (((V.drop [r,x]).set a₀ _).set b₀ [z]).find? b₀ = _
    rw [Env.find?_set, ite_eq_left rfl]
  · cases hb
    refine .cons ⟨z, ?_, by simp only [Gauge.size]; omega⟩ (known.after _ _ _)
    show (((V.drop [r,x]).set a₁ _).set b₁ [z]).find? b₁ = _
    rw [Env.find?_set, ite_eq_left rfl]

/-- Restate a fact about `x` for a variable with the same value. -/
def Fact.renamed (x y : Nat) (f : Fact) : List Fact :=
  if f.var = x then
    match f with
    | .spare _ a => [.spare y a]
    | .value _ v => [.value y v]
  else []

theorem Known.renamed {fs : List Fact} {x y : Nat} (h : Known G n V fs)
    (eq : W.find? y = V.find? x) : Known G n W (fs.flatMap (Fact.renamed x y)) := by
  intro f hf
  obtain ⟨g, hg, hf⟩ := List.mem_flatMap.mp hf
  have known := h g hg
  unfold Fact.renamed at hf
  split at hf
  · rename_i hv
    cases g <;> simp only [List.mem_singleton] at hf <;> subst hf <;>
      simp only [Fact.var] at hv <;> subst hv <;> simp only [Fact.Holds] at known ⊢ <;>
      rw [eq] <;> exact known
  · cases hf

/-- A moved value keeps its facts under the new name. -/
theorem Moves.move {x y t : Nat} {fs : List Fact} {ins : List Ty} {outs : List (List Ty)} :
    Moves (fun _ => identity) G ins outs [x] [(t,[y])] fs
      fun _ => fs.flatMap (Fact.renamed x y) ++ after [x] [y] fs := by
  intro n H V vs b ys ts t' xs he _ rel _ _ hb _ known
  obtain ⟨rfl, v, rfl, rfl⟩ := rel
  cases hb
  refine .append (known.renamed ?_) (known.after _ _ _)
  have := get_index (k := 0) he rfl
  show ((V.drop [x]).set y v).find? y = _
  rw [Env.find?_set, ite_eq_left rfl, ← this]
  rfl

/-- Refund part of the spare amount. The refunded counter stays below the bound. -/
def Body.redeposit {id k x y a : Nat}
    (hp : P i = some (.invoke (fun _ => redepositGas k) [x] [(t,[y])]))
    (hx : S.types.find? x = some (counter id)) (gas : s.gauge = .gas)
    (h : .spare x a ∈ S.facts) (pays : k ≤ a) (ha : S.Apart [x]) (hy : S.Apart [y])
    (tail : Body P book R s t ⟨(S.types.drop [x]).setAll [y] [counter id],
      .spare y (a-k) :: after [x] [y] S.facts, S.held⟩) : Body P book R s i S :=
  have step : ∀ {n p V}, n < s.gauge.room → S.Holds s.gauge n p V →
      ∃ g : Felt, V.find? x = some [g] ∧ Typed [counter id] [[g + Felt.ofNat' k]] ∧
        State.Holds s.gauge n ⟨(S.types.drop [x]).setAll [y] [counter id],
          .spare y (a-k) :: after [x] [y] S.facts, S.held⟩ p
          ((V.drop [x]).setAll [y] [[g + Felt.ofNat' k]]) := by
    intro n p V room hv
    obtain ⟨g, hg, le⟩ := hv.known.at h
    rw [gas] at room le
    simp only [Gauge.size, Gauge.room] at room le
    have small : 2 ^ 128 < PRIME := by decide
    have hk : (Felt.ofNat' k).val = k := by
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    have sum : (g + Felt.ofNat' k).val = g.val + k := by
      rw [Felt.val_add_of_lt (by omega), hk]
    have typed : Typed [counter id] [[g + Felt.ofNat' k]] :=
      .cons (counter_iff.mpr ⟨_, rfl, by omega⟩) .nil
    refine ⟨g, hg, typed, hv.next ha hy typed (.cons ⟨g + Felt.ofNat' k, ?_, ?_⟩ (hv.known.after _ _ _))⟩
    · show ((V.drop [x]).set y _).find? y = _
      rw [Env.find?_set, ite_eq_left rfl]
    · rw [gas]
      simp only [Gauge.size]
      omega
  { run := fun F V =>
      tail.run F ((V.drop [x]).setAll [y] [[part ((V.find? x).getD []) 0 + Felt.ofNat' k]])
    valid := by
      intro n F ready p V hv
      obtain ⟨g, hg, _, next⟩ := step ready.room hv
      simp only [hg, Option.getD_some, part, List.getElem?_cons_zero]
      obtain ⟨good, go⟩ := tail.valid n F ready p _ next
      refine ⟨good, fun H => ?_⟩
      have get : V.get [x] = some [[g]] := by simp [Env.get, hg]
      refine ⟨.deterministic hp get ⟨_, rfl⟩ (redepositGas_det k) ⟨rfl, g, rfl, rfl⟩ rfl rfl
        (go H).1, fun out => Iff.trans ⟨?_, ?_⟩ ((go H).2 out)⟩
      · intro done
        cases done with
        | invoke step get' _ rel br _ rest =>
          cases Option.some.inj (step.symm.trans hp)
          cases Option.some.inj (get'.symm.trans get)
          obtain ⟨rfl, _, e, rfl⟩ := rel
          cases e
          cases br
          exact rest
        | _ => simp [hp] at *
      · exact .invoke hp get ⟨_, rfl⟩ (outs := [[g + Felt.ofNat' k]]) ⟨rfl, g, rfl, rfl⟩ rfl rfl
    blind := by
      intro n F ready p q V W hv hw same
      obtain ⟨g, hg, typed, next⟩ := step ready.room hv
      obtain ⟨g', hg', _, next'⟩ := step ready.room hw
      have eq := same.alike x _ hx rfl
      rw [hg, hg'] at eq
      cases eq
      simp only [hg, hg', Option.getD_some, part, List.getElem?_cons_zero]
      exact tail.blind n F ready next next' (same.next ha hy typed.length typed.length .refl) }

/-! ## Returns -/

private theorem returned {vs : List Value} {held : Bool} {o : Outcome}
    (hp : P i = some (.ret args)) (get : V.get args = some vs)
    (eq : vs = o.render p) (only : held = false → ∀ x, o.render x = o.render p) (H : RunContext) :
    Claim P H i V held p o := by
  refine ⟨.ret hp get, fun out => ⟨?_, ?_⟩⟩
  · intro done
    cases done with
    | ret step get' =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get'.symm.trans get)
      exact ⟨p, fun _ => rfl, eq⟩
    | _ => simp [hp] at *
  · rintro ⟨x, hx, rfl⟩
    refine .ret hp (get.trans ?_)
    cases held with
    | true => rw [hx rfl, eq]
    | false => rw [only rfl x, eq]

/-- The returned counter is a tracked variable, so it is at most the entry bound. -/
def Accounted (s : Sig) (args : List Nat) (fs : List Fact) : Prop :=
  ∀ j ∈ s.refund, ∃ x ∈ args[j]?, ∃ f ∈ fs, ∃ a, f = .spare x a

instance : Decidable (Accounted s args S.facts) :=
  decidable_of_iff (∀ j ∈ s.refund, ∃ x ∈ args[j]?, ∃ f ∈ S.facts,
      (match f with | .spare y _ => y == x | _ => false) = true) <| by
    unfold Accounted
    refine forall_congr' fun j => forall_congr' fun _ => exists_congr fun x =>
      and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ => ?_
    cases f <;> simp

private theorem Accounted.bound {vs : List Value} {fs : List Fact} (h : Accounted s args fs)
    (gas : s.refund.isSome → s.gauge = .gas) (known : Known s.gauge n V fs)
    (get : V.get args = some vs) :
    ∀ j, s.refund = some j → ∃ g : Felt, vs[j]? = some [g] ∧ g.val ≤ n := by
  intro j hj
  obtain ⟨x, hx, f, hf, a, rfl⟩ := h j hj
  obtain ⟨g, hg, le⟩ := known.at hf
  rw [gas (by simp [hj])] at le
  simp only [Gauge.size] at le
  exact ⟨g, by rw [get_index get hx, hg], by omega⟩

/-- Return a success, or ordinary data. -/
def Body.ret (hp : P i = some (.ret args)) (ht : S.types.get args = some ts)
    (post : s.post.success? = some ts) (read : ts.all Ty.readable)
    (gas : s.refund.isSome → s.gauge = .gas) (acc : Accounted s args S.facts) :
    Body P book R s i S where
  run _ V := .success ((V.get args).getD [])
  valid := by
    intro n F _ p V hv
    obtain ⟨vs, he, hs⟩ := hv.fits.get ht
    simp only [he, Option.getD_some]
    refine ⟨⟨?_, acc.bound gas hv.known he⟩, returned hp he rfl fun _ _ => rfl⟩
    cases hq : s.post with
    | ordinary _ => rw [hq] at post; cases post; exact hs
    | panicking _ r =>
      rw [hq] at post
      cases r with
      | none => cases post
      | some r => cases post; exact hs
    | _ => rw [hq] at post; cases post
  blind := by
    intro _ _ _ _ _ _ _ _ _ same
    rw [same.alike.get ht read]

/-- Return the panic value after the ordinary leading results. -/
def Body.fail {l : List Nat} {x : Nat} {h : Held} {r : Option (Nat × Ty)}
    (hp : P i = some (.ret (l ++ [x]))) (ht : S.types.get l = some ts)
    (read : ts.all Ty.readable) (held : S.held = some (x,h)) (post : s.post = .panicking ts r)
    (pad : h.pad = r.map fun x => x.2.cells.length - 2)
    (gas : s.refund.isSome → s.gauge = .gas) (acc : Accounted s l S.facts) :
    Body P book R s i S where
  run _ V :=
    let e := ends ((V.find? x).getD [])
    .panic ((V.get l).getD []) h.pad (e.2 - e.1)
  valid := by
    intro n F _ p V hv
    obtain ⟨vs, he, hs⟩ := hv.fits.get ht
    obtain ⟨z, hx⟩ := hv.held x h held
    simp only [he, hx, Option.getD_some, ends_errorCells, size_of_ends]
    refine ⟨⟨?_, acc.bound gas hv.known he⟩, ?_⟩
    · rw [post]
      cases r <;> exact ⟨hs, pad⟩
    · refine returned hp (get_append he (get_cons hx rfl)) rfl ?_
      simp [held]
  blind := by
    intro _ _ _ _ _ V W hv _ same
    obtain ⟨a, b, z, e, f⟩ := same.held x h held
    simp only [same.alike.get ht read, e, f, Option.getD_some, ends_errorCells, size_of_ends]

/-! ## Calls -/

/-- The callee is legal and strictly smaller. `spare` is what remains above its bound. -/
structure Funded (R : Nat) (s c : Sig) (args : List Nat) (fs : List Fact) (spare : Option Nat) :
    Prop where
  /-- For every activation of the caller in range. -/
  pay : ∀ n V vs, n < s.gauge.room → V.get args = some vs → Typed c.ins vs →
    Known s.gauge n V fs → c.cost vs + c.credit < c.gauge.room ∧
      c.weight R (c.cost vs + c.credit) < s.weight R n ∧
      ∀ d, spare = some d → s.gauge = .gas ∧ c.cost vs + c.credit + d ≤ n

private theorem weigh {a b r r' : Nat} (hr : r' < R) (lt : a < b ∨ (a ≤ b ∧ r' < r)) :
    a * R + r' < b * R + r := by
  rcases lt with lt | ⟨le, lt⟩
  · have := Nat.mul_le_mul_right R (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right R le
    omega

/-- A cell of the prime field is in range for every gauge except gas. -/
theorem size_lt {g : Gauge} (top : ∀ m, g = .rises m → m < PRIME) (x : Felt) : g.size x < PRIME := by
  cases g with
  | rises m => have := top m rfl; simp only [Gauge.size]; omega
  | _ => exact x.isLt

/-- A callee in an earlier cycle is smaller, whatever its argument. -/
theorem Funded.lower {fs : List Fact} (level : c.level < s.level) (rank : c.rank < R)
    (credit : c.credit = 0) (safe : c.measure = none ∨ c.gauge ≠ .gas)
    (top : ∀ m, c.gauge = .rises m → m < PRIME) : Funded R s c args fs none := by
  constructor
  intro n V vs _ _ _ _
  have cost : c.cost vs + c.credit < c.gauge.room ∧ c.cost vs + c.credit < PRIME := by
    rw [credit, Nat.add_zero]
    rcases safe with none | other
    · simp only [Sig.cost, none]
      cases c.gauge <;> simp only [Gauge.room] <;> decide
    · have : c.cost vs < PRIME := by
        unfold Sig.cost
        cases hm : c.measure with
        | none => exact PRIME_eq ▸ Nat.succ_pos _
        | some m =>
          have : c.gauge = m.2 := by simp [Sig.gauge, hm]
          exact size_lt (fun k hk => top k (this.trans hk)) _
      cases hg : c.gauge with
      | gas => exact absurd hg other
      | _ => exact ⟨this, this⟩
  refine ⟨cost.1, weigh rank (.inl ?_), by intro _ h; cases h⟩
  have := Nat.mul_le_mul_right PRIME (Nat.succ_le_of_lt level)
  rw [Nat.succ_mul] at this
  omega

private theorem measured {fs : List Fact} {vs : List Value} {k x a : Nat} {g : Gauge}
    (hm : c.measure = some (k,g)) (hx : args[k]? = some x) (h : .spare x a ∈ fs)
    (same : g = s.gauge) (he : V.get args = some vs) (known : Known s.gauge n V fs) :
    c.cost vs + a ≤ n := by
  obtain ⟨z, hz, le⟩ := known.at h
  have := get_index he hx
  simp only [Sig.cost, hm, List.getD_eq_getElem?_getD, this, hz, Option.getD_some, part,
    List.getElem?_cons_zero, same]
  exact le

/-- A callee with the same gauge is smaller if it is in an earlier cycle, if the caller
keeps something above the callee's credit, or if its rank is lower. -/
theorem Funded.spend {fs : List Fact} {k x a : Nat} {g : Gauge} (rank : c.rank < R)
    (hm : c.measure = some (k,g)) (hx : args[k]? = some x) (h : .spare x a ∈ fs)
    (same : g = s.gauge) (pays : c.credit ≤ a)
    (less : c.level < s.level ∨ (c.level = s.level ∧ (c.credit < a ∨ c.rank < s.rank))) :
    Funded R s c args fs (if s.gauge = .gas then some (a - c.credit) else none) := by
  constructor
  intro n V vs room he _ known
  have le := measured hm hx h same he known
  have eq : c.gauge = s.gauge := by rw [← same]; simp [Sig.gauge, hm]
  refine ⟨by rw [eq]; omega, weigh rank ?_, ?_⟩
  · have bound := s.gauge.room_le
    rcases less with level | ⟨level, spent | lower⟩
    · have := Nat.mul_le_mul_right PRIME (Nat.succ_le_of_lt level)
      rw [Nat.succ_mul] at this
      exact .inl (by omega)
    · exact .inl (by rw [level]; omega)
    · exact .inr ⟨by rw [level]; omega, lower⟩
  · intro d hd
    split at hd
    · rename_i gas
      cases hd
      exact ⟨gas, by omega⟩
    · cases hd

/-- What is known about the gas that a call returned. -/
def refunded (c : Sig) (xs : List Nat) (spare : Option Nat) : List Fact :=
  match c.refund, spare with
  | some j, some d => match xs[j]? with
    | some y => [.spare y d]
    | none => []
  | _, _ => []

private theorem refunded_known {vs ys : List Value} {spare : Option Nat} {o : Outcome}
    {fs : List Fact} (fund : Funded R s c args fs spare) (room : n < s.gauge.room)
    (he : V.get args = some vs) (hs : Typed c.ins vs) (known : Known s.gauge n V fs)
    (good : Ends c (c.cost vs + c.credit) o) (nodup : xs.Nodup)
    (at' : ∀ (j : Nat) (v : Value), o.values[j]? = some v → ys[j]? = some v) :
    Known s.gauge n ((V.drop args).setAll xs ys) (refunded c xs spare) := by
  unfold refunded
  split
  · rename_i j d hj
    split
    · rename_i y hy
      obtain ⟨gas, le⟩ := (fund.pay n V vs room he hs known).2.2 d rfl
      obtain ⟨g, hg, small⟩ := good.2 j hj
      have here := at' j _ hg
      refine .cons ⟨g, ?_, ?_⟩ .nil
      · rw [find?_setAll_index _ xs ys nodup hy (List.getElem?_eq_some_iff.mp here).1]
        exact here
      · rw [gas]
        simp only [Gauge.size]
        omega
    · exact .nil
  · exact .nil

/-- The state after a call with typed results. -/
def State.called (S : State) (c : Sig) (args xs : List Nat) (ts : List Ty) (spare : Option Nat) :
    State :=
  ⟨(S.types.drop args).setAll xs ts, refunded c xs spare ++ after args xs S.facts, S.held⟩

private theorem Claim.success {vs rets : List Value} {held : Bool} {o : Outcome} {H : RunContext}
    (hp : P i = some (.call c.entry c.params args xs)) (he : V.get args = some vs)
    (callee : Family P H c.entry (Env.ofList c.params vs) (.success rets))
    (len : rets.length = xs.length)
    (resume : Claim P H (i+1) ((V.drop args).setAll xs rets) held p o) : Claim P H i V held p o := by
  refine ⟨.call hp he callee.allPaths ?_ ?_, fun out => Iff.trans ⟨?_, ?_⟩ (resume.2 out)⟩
  · intro _ r
    cases callee.success.mp r
    exact len
  · intro _ r
    cases callee.success.mp r
    exact resume.1
  · intro done
    cases done with
    | call step get ret _ rest =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans he)
      cases callee.success.mp ret
      exact rest
    | _ => simp [hp] at *
  · exact .call hp he (callee.success.mpr rfl) len

private theorem Claim.panic {vs : List Value} {ret o : Outcome} {H : RunContext}
    (hp : P i = some (.call c.entry c.params args xs)) (he : V.get args = some vs)
    (callee : Family P H c.entry (Env.ofList c.params vs) ret)
    (len : ∀ q, (ret.render q).length = xs.length)
    (resume : ∀ q, Claim P H (i+1) ((V.drop args).setAll xs (ret.render q)) true q o) :
    Claim P H i V false p o := by
  refine ⟨.call hp he callee.allPaths ?_ ?_, fun out => ⟨?_, ?_⟩⟩
  · intro _ r
    obtain ⟨q, rfl⟩ := (callee.exact _).mp r
    exact len q
  · intro _ r
    obtain ⟨q, rfl⟩ := (callee.exact _).mp r
    exact (resume q).1
  · intro done
    cases done with
    | call step get ret _ rest =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans he)
      obtain ⟨q, rfl⟩ := (callee.exact _).mp ret
      obtain ⟨x, _, eq⟩ := ((resume q).2 out).mp rest
      exact ⟨x, by simp, eq⟩
    | _ => simp [hp] at *
  · rintro ⟨q, _, rfl⟩
    exact .call hp he ((callee.exact _).mpr ⟨q, rfl⟩) (len q)
      (((resume q).2 _).mpr ⟨q, fun _ => rfl, rfl⟩)

/-- Everything a call site must check, except its continuations. -/
structure Site (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (s c : Sig) (i : Nat)
    (S : State) (args xs : List Nat) (spare : Option Nat) : Prop where
  /-- The statement calls the listed function. -/
  code : P i = some (.call c.entry c.params args xs)
  /-- The function is in the book. -/
  member : c ∈ book
  /-- Argument types. -/
  types : S.types.get args = some c.ins
  /-- No argument is unreadable. -/
  read : c.ins.all Ty.readable
  /-- The call is smaller. -/
  fund : Funded R s c args S.facts spare
  /-- Distinct results. -/
  nodup : xs.Nodup
  /-- As many results as the postcondition says. -/
  arity : c.post.arity = xs.length
  /-- The panic value is not an argument. -/
  outside : S.Apart args
  /-- The panic value is not overwritten. -/
  fresh : S.Apart xs

private theorem Site.enter {spare : Option Nat} (h : Site P book R s c i S args xs spare)
    (ready : Ready P book R s n F) (hv : S.Holds s.gauge n p V) :
    ∃ vs, V.get args = some vs ∧ Typed c.ins vs ∧ Correct P c vs (F c vs) := by
  obtain ⟨vs, he, hs⟩ := hv.fits.get h.types
  obtain ⟨room, less, _⟩ := h.fund.pay n V vs ready.room he hs hv.known
  exact ⟨vs, he, hs, ready.calls c h.member vs ⟨hs, room⟩ less⟩

private theorem Site.next {spare : Option Nat} (h : Site P book R s c i S args xs spare)
    (ready : Ready P book R s n F) (hv : S.Holds s.gauge n p V) {vs rets : List Value}
    (he : V.get args = some vs) (hs : Typed c.ins vs)
    (good : Ends c (c.cost vs + c.credit) (.success rets)) (typed : Typed ts rets) :
    (S.called c args xs ts spare).Holds s.gauge n p ((V.drop args).setAll xs rets) :=
  hv.next h.outside h.fresh typed
    (.append (refunded_known h.fund ready.room he hs hv.known good h.nodup fun _ _ e => e)
      (hv.known.after _ _ _))

/-- Call a function that returns ordinary data. -/
def Body.callOrdinary {spare : Option Nat} (site : Site P book R s c i S args xs spare)
    (post : c.post = .ordinary ts)
    (resume : Body P book R s (i+1) (S.called c args xs ts spare)) : Body P book R s i S where
  run F V :=
    match F c ((V.get args).getD []) with
    | .success ys => resume.run F ((V.drop args).setAll xs ys)
    | _ => .payload
  valid := by
    intro n F ready p V hv
    obtain ⟨vs, he, hs, good, runs⟩ := site.enter ready hv
    simp only [he, Option.getD_some]
    cases eq : F c vs with
    | success rets =>
      rw [eq] at good runs
      have typed : Typed ts rets := by have := good.1; rwa [post] at this
      obtain ⟨fine, go⟩ := resume.valid n F ready p _ (site.next ready hv he hs good typed)
      have len := (good.1.length 0).trans site.arity
      exact ⟨fine, fun H => .success site.code he (runs H) len (go H)⟩
    | _ => have := good.1; rw [eq, post] at this; contradiction
  blind := by
    intro n F ready p q V W hv hw same
    obtain ⟨vs, he, hs, good, _⟩ := site.enter ready hv
    have he' := (same.alike.get site.types site.read).symm.trans he
    simp only [he, he', Option.getD_some]
    cases eq : F c vs with
    | success rets =>
      rw [eq] at good
      have typed : Typed ts rets := by have := good.1; rwa [post] at this
      exact resume.blind n F ready (site.next ready hv he hs good typed)
        (site.next ready hw he' hs good typed)
        (same.next site.outside site.fresh typed.length typed.length .refl)
    | _ => rfl

/-- The state after a call that panicked. Its last result holds the array. -/
def State.failed (S : State) (c : Sig) (args l : List Nat) (y : Nat) (ts : List Ty)
    (spare : Option Nat) (k : Held) : State :=
  ⟨((S.types.drop args).setAll l ts).drop [y],
    refunded c (l ++ [y]) spare ++ after args (l ++ [y]) S.facts, some (y,k)⟩

private theorem setAll_snoc {α : Type} : ∀ (l : List Nat) (e : Env α) (vs : List α) (y : Nat)
    (v : α), vs.length = l.length → e.setAll (l ++ [y]) (vs ++ [v]) = (e.setAll l vs).set y v
  | [], _, vs, _, _, h => by cases vs <;> first | rfl | cases h
  | x :: l, e, w :: vs, y, v, h => setAll_snoc l (e.set x w) vs y v (by simpa using h)
  | _ :: _, _, [], _, _, h => by cases h

private theorem overwrite {T : Env Ty} (h : Fits T V) (y : Nat) (v : Value) :
    Fits (T.drop [y]) (V.set y v) := by
  intro z t ht
  rw [Env.find?_drop] at ht
  split at ht
  · cases ht
  · rename_i hz
    simp only [List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at hz
    rw [Env.find?_set, ite_eq_right hz]
    exact h z t ht

private theorem overwriteAlike {T : Env Ty} (h : Alike T V W) (y : Nat) (v w : Value) :
    Alike (T.drop [y]) (V.set y v) (W.set y w) := by
  intro z t ht read
  rw [Env.find?_drop] at ht
  split at ht
  · cases ht
  · rename_i hz
    simp only [List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at hz
    rw [Env.find?_set, Env.find?_set, ite_eq_right hz, ite_eq_right hz]
    exact h z t ht read

/-- What to do when a call panics. -/
structure Rescue (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (s c : Sig) (i : Nat)
    (S : State) (args xs : List Nat) (spare : Option Nat) (ts : List Ty) (pad : Option Nat) where
  /-- The ordinary results. -/
  l : List Nat
  /-- The result that holds the array. -/
  y : Nat
  /-- Its declared type. -/
  id : Nat
  /-- All results, in order. -/
  split : xs = l ++ [y]
  /-- There is only one panic value at a time. -/
  free : S.held = none
  /-- The continuation. -/
  body : Body P book R s (i+1) (S.failed c args l y ts spare ⟨id,pad⟩)

private theorem Rescue.next {spare : Option Nat} {pad : Option Nat}
    (r : Rescue P book R s c i S args xs spare ts pad)
    (site : Site P book R s c i S args xs spare) (ready : Ready P book R s n F)
    (hv : S.Holds s.gauge n p V) {vs rets : List Value} {z : Felt} (he : V.get args = some vs)
    (hs : Typed c.ins vs) (good : Ends c (c.cost vs + c.credit) (.panic rets pad z))
    (typed : Typed ts rets) (len : rets.length = r.l.length) (q : Felt) :
    (S.failed c args r.l r.y ts spare ⟨r.id,pad⟩).Holds s.gauge n q
      ((V.drop args).setAll xs ((Outcome.panic rets pad z).render q)) := by
  have eq : (V.drop args).setAll xs ((Outcome.panic rets pad z).render q) =
      ((V.drop args).setAll r.l rets).set r.y (errorCells pad q (q + z)) := by
    exact (congrArg (fun ys => (V.drop args).setAll ys _) r.split).trans
      (setAll_snoc r.l _ rets r.y _ len)
  refine ⟨?_, ?_, ?_⟩
  · rw [eq]
    exact overwrite ((hv.fits.drop args).setAll r.l typed) r.y _
  · refine .append ?_ ?_
    · rw [← r.split]
      refine refunded_known site.fund ready.room he hs hv.known good site.nodup ?_
      intro j v h
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h
    · rw [← r.split]
      exact hv.known.after _ _ _
  · intro x h e
    cases e
    exact ⟨z, by rw [eq, Env.find?_set, ite_eq_left rfl]⟩

private theorem Rescue.same {spare : Option Nat} {pad : Option Nat}
    (r : Rescue P book R s c i S args xs spare ts pad) (same : S.Same V W)
    {rets : List Value} {z : Felt} (typed : Typed ts rets) (len : rets.length = r.l.length)
    (a b : Felt) :
    (S.failed c args r.l r.y ts spare ⟨r.id,pad⟩).Same
      ((V.drop args).setAll xs ((Outcome.panic rets pad z).render a))
      ((W.drop args).setAll xs ((Outcome.panic rets pad z).render b)) := by
  have eq (V : Env Value) (q : Felt) :
      (V.drop args).setAll xs ((Outcome.panic rets pad z).render q) =
        ((V.drop args).setAll r.l rets).set r.y (errorCells pad q (q + z)) := by
    exact (congrArg (fun ys => (V.drop args).setAll ys _) r.split).trans
      (setAll_snoc r.l _ rets r.y _ len)
  rw [eq, eq]
  refine ⟨overwriteAlike ((same.alike.drop args).setAll r.l typed.length typed.length .refl) r.y _ _, ?_⟩
  intro x h e
  cases e
  exact ⟨a, b, z, by rw [Env.find?_set, ite_eq_left rfl], by rw [Env.find?_set, ite_eq_left rfl]⟩

/-- Run one of the two continuations of a call that can panic. -/
private def follow (ok : Env Value → Outcome) (bad : Env Value → Outcome) (V : Env Value)
    (xs : List Nat) : Outcome → Outcome
  | .success ys => ok (V.setAll xs ys)
  | .panic ys pad z => bad (V.setAll xs ((Outcome.panic ys pad z).render 0))
  | _ => .payload

/-- Call a function that can panic. Both continuations are checked. A callee that
returns the bare panic tuple has no successful return, so `ok` is not needed. -/
def Body.callPanic {spare : Option Nat} {r : Option (Nat × Ty)}
    (site : Site P book R s c i S args xs spare) (post : c.post = .panicking ts r)
    (ok : ∀ x, r = some x →
      Body P book R s (i+1) (S.called c args xs (ts ++ [successTy x.1 x.2]) spare))
    (bad : Rescue P book R s c i S args xs spare ts (r.map fun x => x.2.cells.length - 2)) :
    Body P book R s i S where
  run F V := follow
    (match r, ok with
      | some x, ok => (ok x rfl).run F
      | none, _ => fun _ => .payload)
    (bad.body.run F) (V.drop args) xs (F c ((V.get args).getD []))
  valid := by
    intro n F ready p V hv
    obtain ⟨vs, he, hs, good, runs⟩ := site.enter ready hv
    simp only [he, Option.getD_some]
    have admitted := good.1
    rw [post] at admitted
    cases eq : F c vs with
    | success rets =>
      rw [eq] at good runs admitted
      cases r with
      | none => contradiction
      | some x =>
        obtain ⟨fine, go⟩ := (ok x rfl).valid n F ready p _ (site.next ready hv he hs good admitted)
        have len := (good.1.length 0).trans site.arity
        exact ⟨fine, fun H => .success site.code he (runs H) len (go H)⟩
    | panic rets pad z =>
      rw [eq] at good runs admitted
      obtain ⟨typed, rfl⟩ : Typed ts rets ∧ pad = r.map fun x => x.2.cells.length - 2 := by
        cases r <;> exact admitted
      have width := fun q => (good.1.length q).trans site.arity
      have len : rets.length = bad.l.length := by
        have := width 0
        rw [bad.split] at this
        simpa [Outcome.render] using this
      have next := bad.next site ready hv he hs good typed len
      obtain ⟨fine, _⟩ := bad.body.valid n F ready 0 _ (next 0)
      refine ⟨fine, fun H => ?_⟩
      rw [bad.free]
      refine .panic site.code he (runs H) width fun q => ?_
      have go := (bad.body.valid n F ready q _ (next q)).2 H
      rw [bad.body.blind n F ready (next q) (next 0) (bad.same hv.same typed len q 0)] at go
      exact go
    | _ => rw [eq] at admitted; cases r <;> contradiction
  blind := by
    intro n F ready p q V W hv hw same
    obtain ⟨vs, he, hs, good, _⟩ := site.enter ready hv
    have he' := (same.alike.get site.types site.read).symm.trans he
    simp only [he, he', Option.getD_some]
    have admitted := good.1
    rw [post] at admitted
    cases eq : F c vs with
    | success rets =>
      rw [eq] at good admitted
      cases r with
      | none => contradiction
      | some x =>
        have typed : Typed (ts ++ [successTy x.1 x.2]) rets := admitted
        exact (ok x rfl).blind n F ready (site.next ready hv he hs good admitted)
          (site.next ready hw he' hs good admitted)
          (same.next site.outside site.fresh typed.length typed.length .refl)
    | panic rets pad z =>
      rw [eq] at good admitted
      obtain ⟨typed, rfl⟩ : Typed ts rets ∧ pad = r.map fun x => x.2.cells.length - 2 := by
        cases r <;> exact admitted
      have len : rets.length = bad.l.length := by
        have := (good.1.length 0).trans site.arity
        rw [bad.split] at this
        simpa [Outcome.render] using this
      exact bad.body.blind n F ready (bad.next site ready hv he hs good typed len 0)
        (bad.next site ready hw he' hs good typed len 0) (bad.same same typed len 0 0)
    | _ => rfl

/-! ## The induction -/

/-- The facts at an entry: the measured parameter and the prepaid credit. -/
def Sig.start (s : Sig) : List Fact :=
  match s.measure with
  | some (k,_) => match s.params[k]? with
    | some x => [.spare x s.credit]
    | none => []
  | none => []

/-- The state at an entry. -/
def Sig.state (s : Sig) : State := ⟨Env.ofList s.params s.ins, s.start, none⟩

/-- The measured parameter is one cell. -/
def Sig.Sound (s : Sig) : Prop :=
  s.params.Nodup ∧ s.ins.length = s.params.length ∧
    ∀ m ∈ s.measure, (s.ins[m.1]?.map fun t => t.cells.length) = some 1

instance (s : Sig) : Decidable s.Sound := by unfold Sig.Sound; infer_instance

theorem Sig.enter (s : Sig) (sound : s.Sound) {vs : List Value} (typed : Typed s.ins vs)
    (p : Felt) :
    s.state.Holds s.gauge (s.cost vs + s.credit) p (Env.ofList s.params vs) := by
  refine ⟨typed.env _, ?_, by intro _ _ h; cases h⟩
  show Known _ _ _ s.start
  unfold Sig.start
  split
  · rename_i k g hm
    split
    · rename_i x hx
      have one := sound.2.2 _ hm
      obtain ⟨t, ht, ht1⟩ := Option.map_eq_some_iff.mp one
      obtain ⟨v, hv, ok⟩ := Aligned.index typed ht
      have len := ok.good.length
      rw [ht1] at len
      match v, len with
      | [z], _ =>
        have small : k < vs.length := (List.getElem?_eq_some_iff.mp hv).1
        refine .cons ⟨z, ?_, ?_⟩ .nil
        · rw [Env.ofList, find?_setAll_index [] _ vs sound.1 hx small, hv]
        · simp [Sig.cost, Sig.gauge, hm, List.getD_eq_getElem?_getD, hv, part]
    · exact .nil
  · exact .nil

/-- Checked bodies for a list of functions, whose calls may refer to the whole book. -/
structure Bodies (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (xs : List Sig) where
  /-- Unfold every body once. -/
  step : Dispatch → Dispatch
  /-- One unfolding is correct one weight further. -/
  valid : ∀ N F, Below P book R N F → Below P xs R (N+1) (step F)

/-- No function. -/
def Bodies.nil : Bodies P book R [] where
  step _ _ _ := .payload
  valid := by intro _ _ _ _ h; cases h

/-- One function and the rest. -/
def Bodies.cons {rest : List Sig} (sound : s.Sound) (body : Body P book R s s.entry s.state)
    (tail : Bodies P book R rest) : Bodies P book R (s :: rest) where
  step F c vs := if c = s then body.run F (Env.ofList s.params vs) else tail.step F c vs
  valid := by
    intro N F below c hc vs legal small
    by_cases eq : c = s
    · subst eq
      simp only [ite_true]
      obtain ⟨good, go⟩ := body.valid _ F ⟨legal.2, below.mono (Nat.le_of_lt_succ small)⟩ 0 _
        (c.enter sound legal.1 0)
      exact ⟨good, fun H => (go H).family⟩
    · simp only [eq, ite_false]
      exact tail.valid N F below c ((List.mem_cons.mp hc).resolve_left eq) vs legal small

/-- Unfold the book a given number of times. -/
private def unfoldTimes (all : Bodies P book R book) : Nat → Dispatch
  | 0, _, _ => .payload
  | n+1, c, vs => all.step (unfoldTimes all n) c vs

private theorem unfoldTimes_below (all : Bodies P book R book) :
    ∀ N, Below P book R N (unfoldTimes all N)
  | 0 => fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | N+1 => all.valid N _ (unfoldTimes_below all N)

/-- The outcome of every function of the book, computed by its bodies. -/
def Bodies.program (all : Bodies P book R book) : Dispatch := fun c vs =>
  unfoldTimes all (c.weight R (c.cost vs + c.credit) + 1) c vs

/-- Every legal call of every function is correct, with no bound on the recursion. -/
theorem Bodies.correct (all : Bodies P book R book) (hc : c ∈ book) {vs : List Value}
    (legal : c.Legal vs) : Correct P c vs (all.program c vs) :=
  unfoldTimes_below all _ c hc vs legal (Nat.lt_succ_self _)

end HairyCairoSpec.Refine.TypedFlow.Book
