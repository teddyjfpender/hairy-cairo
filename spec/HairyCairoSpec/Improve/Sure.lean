import HairyCairoSpec.Improve.Operations

/-!
# Programs whose result does not depend on the prover

A prover may choose some values of an accepted run, such as the address of a new array. `Grips.runs_agree` says when
two finished runs of the same statements on the same arguments still end alike, whoever proves them, at any amount of
gas, against any host, and also if hash builtins and memory differ. Neither run shows an exchange with the host.

The check follows for each variable what two such runs have in common (`Grip`). It refuses gas tests, system calls and
the squash of a dictionary. An operation whose result a prover may choose can stand on a path if it has one branch, and
its results count as unknown. So a panic message in a new array is allowed, and a branch on an unknown value is not.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Lts Row Listing)

/-- What two runs have in common in one variable. -/
inductive Grip where
  /-- The same value. -/
  | same
  /-- Perhaps nothing. -/
  | any
  /-- The same variant of an enum. The payload of variant 0 is related as given, and that of another variant perhaps not
  at all. In a panic result variant 0 is the normal return. -/
  | tagged (g : Grip)
deriving DecidableEq, Repr, Inhabited

/-- Two values are related as the grip says. -/
def Grip.Rel : Grip → Val → Val → Prop
  | .same, v, w => v = w
  | .any, _, _ => True
  | .tagged g, v, w => v = w ∨ ∃ i a b, v = .variant i a ∧ w = .variant i b ∧ (i = 0 → g.Rel a b)

/-- The first grip says at least as much. -/
def Grip.le : Grip → Grip → Bool
  | .same, _ | _, .any => true
  | .tagged g, .tagged h => g.le h
  | _, _ => false

theorem Grip.rel_refl (v : Val) : ∀ g : Grip, g.Rel v v
  | .same => rfl
  | .any => trivial
  | .tagged _ => .inl rfl

theorem Grip.rel_le : ∀ {g h : Grip} {v w : Val}, g.le h = true → g.Rel v w → h.Rel v w
  | .same, h, v, _, _, rel => by cases rel; exact h.rel_refl v
  | .any, .any, _, _, _, _ | .tagged _, .any, _, _, _, _ => trivial
  | .tagged _, .tagged _, _, _, le, rel => by
    rcases rel with eq | ⟨i, a, b, e, e', rel⟩
    · exact .inl eq
    · exact .inr ⟨i, a, b, e, e', fun zero => rel_le (by simpa [Grip.le] using le) (rel zero)⟩
  | .any, .same, _, _, le, _ | .any, .tagged _, _, _, le, _ | .tagged _, .same, _, _, le, _ => by cases le

/-- The same for lists of equal length. -/
def AllRel : List Grip → List Val → List Val → Prop
  | [], [], [] => True
  | g :: gs, v :: vs, w :: ws => g.Rel v w ∧ AllRel gs vs ws
  | _, _, _ => False

theorem AllRel.refl : ∀ {gs : List Grip} {vs : List Val}, gs.length = vs.length → AllRel gs vs vs
  | [], [], _ => trivial
  | g :: _, v :: _, len => ⟨g.rel_refl v, AllRel.refl (by simpa using len)⟩

theorem AllRel.eq : ∀ {gs : List Grip} {vs ws : List Val}, gs.all (· == .same) = true → AllRel gs vs ws → vs = ws
  | [], [], [], _, _ => rfl
  | g :: gs, _ :: _, _ :: _, all, rel => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at all
    obtain ⟨rfl, all⟩ := all
    cases rel.1
    rw [AllRel.eq all rel.2]

theorem AllRel.any : ∀ {n : Nat} {vs ws : List Val}, vs.length = n → ws.length = n → AllRel (List.replicate n .any) vs ws
  | 0, [], [], _, _ => trivial
  | _ + 1, _ :: _, _ :: _, a, b => ⟨trivial, AllRel.any (by simpa using a) (by simpa using b)⟩

/-- Grips that say at least as much as others, one by one. -/
def allLe : List Grip → List Grip → Bool
  | [], [] => true
  | g :: gs, h :: hs => g.le h && allLe gs hs
  | _, _ => false

theorem AllRel.le : ∀ {gs hs : List Grip} {vs ws : List Val}, allLe gs hs = true → AllRel gs vs ws → AllRel hs vs ws
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, le, rel => by
    simp only [allLe, Bool.and_eq_true] at le
    exact ⟨Grip.rel_le le.1 rel.1, AllRel.le le.2 rel.2⟩

/-! ## Operations -/

/-- What is known about a declaration, in the two models of the two runs. -/
inductive Kind where
  /-- It is this operation in both. -/
  | op (o : Op)
  /-- Its operands fix the branch and the results, alike in both. -/
  | sure
  /-- It involves neither gas nor the host. -/
  | other
deriving DecidableEq, Repr

/-- No prover chooses a result of it. -/
def Op.certain : Op → Bool
  | .mulClaim | .wideDiv | .withdraw | .refund => false
  | _ => true

/-- The operands fix the results. -/
def Kind.certain : Kind → Bool
  | .op o => o.certain
  | .sure => true
  | .other => false

/-- The meanings of a declaration in the two models are of this kind. -/
def Kind.Fits : Kind → Act Val → Act Val → Prop
  | .op o, a, a' => a = o.act ∧ a' = o.act
  | .sure, a, a' => ∃ acc hon snd acc' hon' snd', a = .pure acc hon snd ∧ a' = .pure acc' hon' snd' ∧
      ∀ vs b outs b' outs', acc vs b outs → acc' vs b' outs' → b = b' ∧ outs = outs'
  | .other, a, a' => ∃ acc hon snd acc' hon' snd', a = .pure acc hon snd ∧ a' = .pure acc' hon' snd'

/-- What two runs have in common in the `n` results on branch `b`. `one` says that there is one branch. -/
def Kind.after (k : Kind) (one : Bool) (gs : List Grip) (b n : Nat) : Option (List Grip) :=
  let rest := if k.certain && gs.all (· == .same) then some (List.replicate n .same)
    else if one then some (List.replicate n .any) else none
  match k, gs with
  | .op .keep, [g] => some [g]
  | .op .store, [_, g] => some [g]
  | .op .dup, [g] => some [g, g]
  | .op .drop, [_] => some []
  | .op .refund, gs => some gs
  | .op .withdraw, _ => none
  | .op (.init i), [g] => some [if g = .same then .same else .tagged (if i = 0 then g else .same)]
  | .op (.pick _), [.tagged g] => some [if b = 0 then g else .any]
  | _, _ => rest

private theorem act_pure {o : Op} (h : o ≠ .withdraw) (h' : o ≠ .refund) :
    o.act = .pure o.accept o.run Op.run_accept := by cases o <;> first | rfl | contradiction

private theorem certain_run {o : Op} (h : o.certain = true) {vs outs : List Val} {b : Nat} (acc : o.accept vs b outs) :
    o.run vs = some (b, outs) := by cases o <;> first | exact acc | cases h

private theorem does_pure {m : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {site : Nat}
    {acc : List Val → Nat → List Val → Prop} {hon : List Val → Option (Nat × List Val)}
    {snd : ∀ {vs b outs}, hon vs = some (b, outs) → acc vs b outs} {w w' : Wallet} {vs outs : List Val} {e : List Mark} {b : Nat}
    (h : Does m host price site (.pure acc hon snd) w vs e b outs w') : e = [] ∧ acc vs b outs := by
  cases h with
  | pure h =>
    refine ⟨rfl, ?_⟩
    split at h
    · exact snd h
    · exact h

private theorem one_rel {g : Grip} {vs ws : List Val} (h : AllRel [g] vs ws) : ∃ v w, vs = [v] ∧ ws = [w] ∧ g.Rel v w := by
  match vs, ws, h with
  | [v], [w], h => exact ⟨v, w, rfl, rfl, h.1⟩
  | [], _, h | _ :: _ :: _, [], h | [_], [], h => exact h.elim
  | [_], _ :: _ :: _, h | _ :: _ :: _, _ :: _ :: _, h | _ :: _ :: _, [_], h => exact h.2.elim

private theorem two_rel {g h : Grip} {vs ws : List Val} (r : AllRel [g, h] vs ws) :
    ∃ v v' w w', vs = [v, v'] ∧ ws = [w, w'] ∧ g.Rel v w ∧ h.Rel v' w' := by
  match vs, ws, r with
  | [v, v'], [w, w'], r => exact ⟨v, v', w, w', rfl, rfl, r.1, r.2.1⟩
  | [], _, r | _ :: _, [], r => exact r.elim
  | [_], _ :: _, r | _ :: _ :: _, [_], r => exact r.2.elim
  | _ :: _ :: _ :: _, _ :: _ :: _, r | [_, _], _ :: _ :: _ :: _, r => exact r.2.2.elim

/-- **One operation in two runs.** -/
theorem Kind.after_sound {k : Kind} {a a' : Act Val} (fits : k.Fits a a') {m m' : Mode}
    {host host' : EndToEnd.Env Request Reply} {price price' : Nat → Nat} {site : Nat} {w w' u u' : Wallet}
    {vs vs' outs outs' : List Val} {e e' : List Mark} {b b' n : Nat} {one : Bool} {gs hs : List Grip}
    (h : Does m host price site a w vs e b outs u) (h' : Does m' host' price' site a' w' vs' e' b' outs' u')
    (rel : AllRel gs vs vs') (single : one = true → b = 0 ∧ b' = 0) (after : k.after one gs b n = some hs)
    (len : outs.length = n) : e = [] ∧ e' = [] ∧ b = b' ∧ (outs'.length = n → AllRel hs outs outs') := by
  -- The general rule.
  have rest {acc hon snd acc' hon' snd'} (e₁ : a = .pure acc hon snd) (e₂ : a' = .pure acc' hon' snd')
      (sure : k.certain = true → ∀ vs b outs b' outs', acc vs b outs → acc' vs b' outs' → b = b' ∧ outs = outs')
      (r : (if k.certain && gs.all (· == .same) then some (List.replicate n .same)
        else if one then some (List.replicate n .any) else none) = some hs) :
      e = [] ∧ e' = [] ∧ b = b' ∧ (outs'.length = n → AllRel hs outs outs') := by
    subst e₁; subst e₂
    obtain ⟨m₁, a₁⟩ := does_pure (snd := @snd) h
    obtain ⟨m₂, a₂⟩ := does_pure (snd := @snd') h'
    refine ⟨m₁, m₂, ?_⟩
    split at r
    · rename_i c
      simp only [Bool.and_eq_true] at c
      cases rel.eq c.2
      obtain ⟨rfl, rfl⟩ := sure c.1 _ _ _ _ _ a₁ a₂
      cases r
      exact ⟨rfl, fun _ => .refl (by simp [len])⟩
    · split at r
      · obtain ⟨rfl, rfl⟩ := single ‹_›
        cases r
        exact ⟨rfl, fun len' => .any len len'⟩
      · cases r
  cases k with
  | sure =>
    obtain ⟨_, _, _, _, _, _, e₁, e₂, fn⟩ := fits
    exact rest e₁ e₂ (fun _ => fn) (by simpa only [Kind.after] using after)
  | other =>
    obtain ⟨_, _, _, _, _, _, e₁, e₂⟩ := fits
    exact rest e₁ e₂ nofun (by simpa only [Kind.after] using after)
  | op o =>
    obtain ⟨rfl, rfl⟩ := fits
    by_cases gas : o = .withdraw
    · subst gas; simp [Kind.after] at after
    by_cases back : o = .refund
    · subst back
      cases h; cases h'
      simp only [Kind.after, Option.some.injEq] at after
      subst after
      exact ⟨rfl, rfl, rfl, fun _ => rel⟩
    have eq := act_pure gas back
    have general := rest eq eq fun c vs b outs b' outs' x y => by
      have := (certain_run c x).symm.trans (certain_run c y)
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this
    rw [eq] at h h'
    obtain ⟨m₁, a₁⟩ := does_pure (snd := @Op.run_accept _) h
    obtain ⟨m₂, a₂⟩ := does_pure (snd := @Op.run_accept _) h'
    unfold Kind.after at after
    simp only at after
    split at after
    · rename_i kind; cases kind
      obtain ⟨v, w, rfl, rfl, r⟩ := one_rel rel
      cases a₁; cases a₂; cases after
      exact ⟨m₁, m₂, rfl, fun _ => ⟨r, trivial⟩⟩
    · rename_i kind; cases kind
      obtain ⟨v, v', w, w', rfl, rfl, -, r⟩ := two_rel rel
      cases a₁; cases a₂; cases after
      exact ⟨m₁, m₂, rfl, fun _ => ⟨r, trivial⟩⟩
    · rename_i kind; cases kind
      obtain ⟨v, w, rfl, rfl, r⟩ := one_rel rel
      cases a₁; cases a₂; cases after
      exact ⟨m₁, m₂, rfl, fun _ => ⟨r, r, trivial⟩⟩
    · rename_i kind; cases kind
      obtain ⟨v, w, rfl, rfl, r⟩ := one_rel rel
      cases a₁; cases a₂; cases after
      exact ⟨m₁, m₂, rfl, fun _ => trivial⟩
    · rename_i kind; cases kind; exact absurd rfl back
    · rename_i kind; cases kind; exact absurd rfl gas
    · rename_i i g kind; cases kind
      obtain ⟨v, w, rfl, rfl, r⟩ := one_rel rel
      cases a₁; cases a₂; cases after
      refine ⟨m₁, m₂, rfl, fun _ => ⟨?_, trivial⟩⟩
      split
      · rename_i eq; subst eq; cases r; rfl
      · refine .inr ⟨i, v, w, rfl, rfl, fun zero => ?_⟩
        simpa [zero] using r
    · rename_i c g kind; cases kind
      obtain ⟨v, w, rfl, rfl, r⟩ := one_rel rel
      cases after
      have open_ : ∀ {x : Val} {b outs}, (Op.pick c).accept [x] b outs → ∃ y, x = .variant b y ∧ outs = [y] := by
        intro x b outs acc
        cases x with
        | variant i y =>
          simp only [Op.accept, Op.run] at acc
          split at acc <;> cases acc
          exact ⟨_, rfl, rfl⟩
        | _ => cases acc
      obtain ⟨y, rfl, rfl⟩ := open_ a₁
      obtain ⟨y', rfl, rfl⟩ := open_ a₂
      refine ⟨m₁, m₂, ?_⟩
      rcases r with r | ⟨i, p, q, r, r', deep⟩
      · cases r
        exact ⟨rfl, fun _ => ⟨Grip.rel_refl _ _, trivial⟩⟩
      · cases r; cases r'
        refine ⟨rfl, fun _ => ⟨?_, trivial⟩⟩
        split
        · exact deep ‹_›
        · trivial
    · exact general after

/-! ## The table -/

/-- For each reachable statement its function and what two runs have in common in the variables there, and for each
function the same about its results. Nothing about it is trusted. -/
structure Grips where
  /-- By statement. -/
  here : Array (Option (Nat × Refine.Env Grip))
  /-- By function. -/
  rets : Array (List Grip)

namespace Grips

variable (T : Grips)

/-- The results of a function. -/
def result (f : Nat) : List Grip := T.rets.getD f []

/-- The variables `G` say at least as much as the table does at statement `t`. -/
def lands (f : Nat) (G : Refine.Env Grip) (t : Nat) : Bool :=
  match T.here[t]? with
  | some (some (g, H)) => g == f && H.all fun p => (G.find? p.1).any (·.le p.2)
  | _ => false

/-- One statement. -/
def row (kinds : Nat → Option Kind) (i : Nat) : Row → Nat × Refine.Env Grip → Bool
  | .op lib _ args brs, (f, G) => match kinds lib, G.get args with
    | some k, some gs => brs.zipIdx.all fun ((t, xs), b) => match k.after (brs.length == 1) gs b xs.length with
      | some hs => T.lands f ((G.drop args).setAll xs hs) t
      | none => false
    | _, _ => false
  | .call entry ps args xs, (f, G) => match G.get args, T.here[entry]? with
    | some gs, some (some (g, _)) => T.lands g (.ofList ps gs) entry && T.lands f ((G.drop args).setAll xs (T.result g)) (i + 1)
    | _, _ => false
  | .ret args, (f, G) => (G.get args).any (allLe · (T.result f))
  | .skip t, (f, G) => T.lands f G t

/-- **The check**, for the function that starts at `entry`. -/
def ok (kinds : Nat → Option Kind) (p : Listing) (entry : Nat) (params : List Nat) : Bool :=
  ((List.range p.rows.size).all fun i => match T.here[i]?, p.rows[i]? with
    | some (some x), some r => T.row kinds i r x
    | _, _ => true) &&
  match T.here[entry]? with
  | some (some (f, _)) => T.lands f (.ofList params (params.map fun _ => .same)) entry
  | _ => false

/-- The variables of two runs are related as the table says. -/
def EnvRel (G : Refine.Env Grip) (V W : Refine.Env Val) : Prop :=
  ∀ x g, G.find? x = some g → ∃ v w, V.find? x = some v ∧ W.find? x = some w ∧ g.Rel v w

private theorem env_get {G : Refine.Env Grip} {V W : Refine.Env Val} (h : EnvRel G V W) :
    ∀ {args : List Nat} {gs : List Grip} {vs ws : List Val}, G.get args = some gs → V.get args = some vs →
      W.get args = some ws → AllRel gs vs ws
  | [], gs, vs, ws, a, b, c => by
    cases (show gs = [] by simpa [Refine.Env.get] using a.symm)
    cases (show vs = [] by simpa [Refine.Env.get] using b.symm)
    cases (show ws = [] by simpa [Refine.Env.get] using c.symm)
    trivial
  | x :: args, gs, vs, ws, a, b, c => by
    simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at a b c
    obtain ⟨g, a, gs, a', rfl⟩ := a
    obtain ⟨v, b, vs, b', rfl⟩ := b
    obtain ⟨w, c, ws, c', rfl⟩ := c
    obtain ⟨v', w', b₂, c₂, rel⟩ := h _ _ a
    cases b.symm.trans b₂; cases c.symm.trans c₂
    exact ⟨rel, env_get h a' b' c'⟩

private theorem env_set : ∀ {xs : List Nat} {gs : List Grip} {vs ws : List Val} {G : Refine.Env Grip} {V W : Refine.Env Val},
    EnvRel G V W → AllRel gs vs ws → EnvRel (G.setAll xs gs) (V.setAll xs vs) (W.setAll xs ws)
  | [], _, _, _, _, _, _, h, _ => h
  | _ :: _, [], [], [], _, _, _, h, _ => h
  | x :: xs, g :: gs, v :: vs, w :: ws, G, V, W, h, all => by
    refine env_set (xs := xs) (fun y u look => ?_) all.2
    simp only [Refine.Env.find?_set] at look ⊢
    split at look
    · cases look; rename_i eq; exact ⟨v, w, by simp [eq], by simp [eq], all.1⟩
    · rename_i ne; simp only [ne, ite_false]; exact h y u look

private theorem env_drop {G : Refine.Env Grip} {V W : Refine.Env Val} (h : EnvRel G V W) (xs : List Nat) :
    EnvRel (G.drop xs) (V.drop xs) (W.drop xs) := by
  intro y t look
  rw [Refine.Env.find?_drop] at look
  split at look
  · cases look
  · rename_i no
    obtain ⟨v, w, a, b, rel⟩ := h y t look
    exact ⟨v, w, by rw [Refine.Env.find?_drop]; simp only [no]; exact a,
      by rw [Refine.Env.find?_drop]; simp only [no]; exact b, rel⟩

private theorem find_mem {α : Type} {x : Nat} {a : α} : ∀ {e : Refine.Env α}, e.find? x = some a → (x, a) ∈ e
  | [], h => by cases h
  | (y, b) :: e, h => by
    simp only [Refine.Env.find?] at h
    split at h
    · rename_i eq; cases h; subst eq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (find_mem h)

variable {T}

private theorem lands_sound {f t : Nat} {G : Refine.Env Grip} (h : T.lands f G t = true) {V W : Refine.Env Val}
    (rel : EnvRel G V W) : ∃ H, T.here[t]? = some (some (f, H)) ∧ EnvRel H V W := by
  unfold lands at h
  split at h
  · rename_i g H at_
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.any_eq_true] at h
    obtain ⟨rfl, all⟩ := h
    refine ⟨H, at_, fun x k look => ?_⟩
    obtain ⟨g', found, le⟩ := all _ (find_mem look)
    obtain ⟨v, w, a, b, r⟩ := rel x g' found
    exact ⟨v, w, a, b, Grip.rel_le le r⟩
  · cases h

/-- Suspended callers of two runs. `f` is the function that runs now, and `root` the one that was called first. -/
def StackRel (T : Grips) (root : Nat) : Nat → List (Frame Val) → List (Frame Val) → Prop
  | f, [], [] => f = root
  | f, a :: as, b :: bs => a.pc = b.pc ∧ a.results = b.results ∧
      ∃ g G, EnvRel G a.saved b.saved ∧ T.lands g (G.setAll a.results (T.result f)) a.pc = true ∧ StackRel T root g as bs
  | _, _, _ => False

/-- Two runs are at the same place, in related states. -/
structure Near (T : Grips) (root : Nat) (s s' : State Val) : Prop where
  /-- The statement. -/
  pc : s.pc = s'.pc
  /-- The variables and the callers. -/
  rest : ∃ f G, T.here[s.pc]? = some (some (f, G)) ∧ EnvRel G s.env s'.env ∧ StackRel T root f s.stack s'.stack

variable {M M' : Model Val} {kinds : Nat → Option Kind} {p : Listing} {root : Nat}

private theorem get_length {α : Type} {e : Refine.Env α} : ∀ {xs : List Nat} {vs : List α}, e.get xs = some vs →
    vs.length = xs.length
  | [], vs, h => by cases (show vs = [] by simpa [Refine.Env.get] using h.symm); rfl
  | x :: xs, vs, h => by
    simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, ws, h, rfl⟩ := h
    simp [get_length (e := e) h]

/-- One move of each run. -/
private theorem step_near (rows : ∀ i x r, T.here[i]? = some (some x) → p.rows[i]? = some r → T.row kinds i r x = true)
    (fits : ∀ lib k a a', kinds lib = some k → M lib = some a → M' lib = some a' → k.Fits a a')
    {m m' : Mode} {host host' : EndToEnd.Env Request Reply} {price price' : Nat → Nat} {s s' t t' : State Val}
    {e e' : List Mark} (near : Near T root s s') (h : Step M m host price p s e t)
    (h' : Step M' m' host' price' p s' e' t') : e = [] ∧ e' = [] ∧ Near T root t t' := by
  obtain ⟨pc, f, G, at_, env, stack⟩ := near
  cases h with
  | @op lib site args brs act vs e b outs w t xs r act_ get does br len =>
    have good := rows _ _ _ at_ r
    rw [pc] at r
    cases h' with
    | @op _ _ _ _ act' vs' e' b' outs' w' t' xs' r' act' get' does' br' len' =>
      cases r.symm.trans r'
      simp only [row] at good
      split at good
      · rename_i k gs kind look
        simp only [List.all_eq_true] at good
        have here := good ((t, xs), b) (List.mem_zipIdx_iff_getElem?.mpr br)
        simp only at here
        split at here
        · rename_i hs after
          have single : (brs.length == 1) = true → b = 0 ∧ b' = 0 := fun one => by
            have := (List.getElem?_eq_some_iff.mp br).1
            have := (List.getElem?_eq_some_iff.mp br').1
            simp only [beq_iff_eq] at one
            omega
          obtain ⟨e₁, e₂, rfl, rel⟩ := Kind.after_sound (fits _ _ _ _ kind act_ act') does does'
            (env_get env look get get') single after len
          cases br.symm.trans br'
          obtain ⟨H, there, env⟩ := lands_sound here (env_set (xs := xs) (env_drop env args) (rel len'))
          exact ⟨e₁, e₂, rfl, f, H, there, env, stack⟩
        · cases here
      · cases good
    | call r' | ret r' | skip r' => cases r.symm.trans r'
  | @call entry ps args xs vs r get len =>
    have good := rows _ _ _ at_ r
    rw [pc] at r
    cases h' with
    | @call _ _ _ _ vs' r' get' len' =>
      cases r.symm.trans r'
      simp only [row] at good
      split at good
      · rename_i gs g _ look at_e
        simp only [Bool.and_eq_true] at good
        obtain ⟨H, there, env'⟩ := lands_sound good.1 (env_set (xs := ps) (V := []) (W := []) (G := [])
          (fun _ _ h => by cases h) (env_get env look get get'))
        exact ⟨rfl, rfl, rfl, g, H, there, env', by simp [pc], rfl, f, _, env_drop env args, good.2, stack⟩
      · cases good
    | op r' | ret r' | skip r' => cases r.symm.trans r'
  | @ret args vs c k r get st len =>
    have good := rows _ _ _ at_ r
    rw [pc] at r
    cases h' with
    | @ret _ vs' c' k' r' get' st' len' =>
      cases r.symm.trans r'
      simp only [row, Option.any_eq_true] at good
      obtain ⟨gs, look, le⟩ := good
      rw [st, st'] at stack
      obtain ⟨e₁, e₂, g, H, saved, lands, stack⟩ := stack
      obtain ⟨H', there, env'⟩ := lands_sound lands (env_set (xs := c.results) saved ((env_get env look get get').le le))
      exact ⟨rfl, rfl, e₁, g, H', there, by rw [← e₂]; exact env', stack⟩
    | op r' | call r' | skip r' => cases r.symm.trans r'
  | @skip to r =>
    have good := rows _ _ _ at_ r
    rw [pc] at r
    cases h' with
    | skip r' =>
      cases r.symm.trans r'
      obtain ⟨H, there, env'⟩ := lands_sound good env
      exact ⟨rfl, rfl, rfl, f, H, there, env', stack⟩
    | op r' | call r' | ret r' => cases r.symm.trans r'

/-- **Two finished runs of the same function on the same arguments end alike**, and neither shows an exchange with the
host or a failed gas test. The two runs may have other provers, hosts, prices and budgets, and other models `M` and `M'`,
as long as each declaration is of its kind in both. `decode` must not look at what the two runs do not have in common. -/
theorem runs_agree {entry : Nat} {params : List Nat} (ok : T.ok kinds p entry params = true)
    (fits : ∀ lib k a a', kinds lib = some k → M lib = some a → M' lib = some a' → k.Fits a a')
    {decode : List Val → Ending} {m m' : Mode} {host host' : EndToEnd.Env Request Reply} {price price' : Nat → Nat}
    {args : List Val} {gas gas' : Nat}
    (reads : ∀ f G, T.here[entry]? = some (some (f, G)) → ∀ vs ws, AllRel (T.result f) vs ws → decode vs = decode ws)
    (len : args.length = params.length)
    {n n' : Nat} {es es' : List Mark} {t t' : State Val} {o o' : Outcome}
    (run : (values M decode m host price p).Steps n ⟨entry, .ofList params args, [], ⟨gas, []⟩⟩ es t)
    (last : (values M decode m host price p).final t o)
    (run' : (values M' decode m' host' price' p).Steps n' ⟨entry, .ofList params args, [], ⟨gas', []⟩⟩ es' t')
    (last' : (values M' decode m' host' price' p).final t' o') : es = [] ∧ es' = [] ∧ o.ending = o'.ending := by
  simp only [Grips.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  obtain ⟨all, start⟩ := ok
  have rows : ∀ i x r, T.here[i]? = some (some x) → p.rows[i]? = some r → T.row kinds i r x = true := by
    intro i x r a b
    have := all i (Array.getElem?_eq_some_iff.mp b).1
    simpa [a, b] using this
  split at start
  · rename_i root G at_
    obtain ⟨H, there, env⟩ := lands_sound start (V := .ofList params args) (W := .ofList params args)
      (env_set (V := []) (W := []) (G := []) (fun _ _ h => by cases h) (.refl (by simp [len])))
    have near : Near T root ⟨entry, .ofList params args, [], ⟨gas, []⟩⟩ ⟨entry, .ofList params args, [], ⟨gas', []⟩⟩ :=
      ⟨rfl, root, H, there, env, rfl⟩
    have reads := reads root G at_
    clear start env there at_ all
    generalize (⟨entry, .ofList params args, [], ⟨gas, []⟩⟩ : State Val) = s at run near
    generalize (⟨entry, .ofList params args, [], ⟨gas', []⟩⟩ : State Val) = s' at run' near
    induction run generalizing n' s' es' with
    | refl s =>
      cases run' with
      | refl =>
        obtain ⟨as, vs, r, get, none_, rfl⟩ := last
        obtain ⟨as', vs', r', get', none_', rfl⟩ := last'
        obtain ⟨pc, f, G, at_, env, stack⟩ := near
        have good := rows _ _ _ at_ r
        rw [pc] at r
        cases r.symm.trans r'
        simp only [row, Option.any_eq_true] at good
        obtain ⟨gs, look, le⟩ := good
        rw [none_, none_'] at stack
        cases (show f = root from stack)
        exact ⟨rfl, rfl, reads _ _ ((env_get env look get get').le le)⟩
      | cons h _ =>
        exfalso
        obtain ⟨as, vs, r, get, none_, rfl⟩ := last
        obtain ⟨pc, f, G, at_, env, stack⟩ := near
        rw [pc] at r
        rw [none_] at stack
        cases h with
        | op r' | call r' | skip r' => cases r.symm.trans r'
        | ret r' _ st => rw [st] at stack; exact stack
    | cons h _ ih =>
      cases run' with
      | refl =>
        exfalso
        obtain ⟨as, vs, r, get, none_, rfl⟩ := last'
        obtain ⟨pc, f, G, at_, env, stack⟩ := near
        rw [← pc] at r
        rw [none_] at stack
        cases h with
        | op r' | call r' | skip r' => cases r.symm.trans r'
        | ret r' _ st => rw [st] at stack; exact stack
      | cons h' rest' =>
        obtain ⟨rfl, rfl, near⟩ := step_near rows fits near h h'
        exact ih last _ rest' near
  · cases start

end Grips

end HairyCairoSpec.Improve
