import HairyCairoSpec.Refine.ContentsRun

/-! # From rules to every declared input

`Refine/ContentsRun.lean` needs an evaluation of the address-free program for each
input. For a loop that would be one induction per program. This file replaces it
by an induction over the Sierra run, which is finite because it returned or got
stuck. So nothing about termination has to be proved.

* `Flow` is a type discipline: one declared type per variable and statement, one
  list of result types per function. It is checked statement by statement.
* `Past`: the address-free program reaches an operation outside its stated limits.
  `lim` names these limits, and they are not about types: an array or a builtin
  segment past `cap`, `2^32` elements, a gas balance from `2^128` on.
* `follow`: in every admitted memory, a run that returns or gets stuck is `Past`,
  or it returns what the address-free program evaluates to.
* `selects_of_flow`: the sound half for the domain of **all** declared inputs that
  some call can hold and that do not run into a limit.
* `exec` evaluates the address-free program, and `exec_sound` puts the input it
  ran on in the domain.
-/

namespace HairyCairoSpec.Refine.Contents

open HairyCairoSpec.Sierra

/-! ## Limits -/

/-- Statement `i` refuses these values because of a stated limit. -/
abbrev Limits := Nat → List TVal → Bool

/-- **The address-free program runs into a limit.** -/
inductive Past (Q : Nat → Option AStmt) (lim : Limits) : Nat → Env TVal → Prop where
  /-- At this operation. -/
  | here {i V f args brs vals} : Q i = some (.invoke f args brs) → V.get args = some vals → lim i vals = true →
      Past Q lim i V
  /-- After this operation. -/
  | invoke {i V f args brs vals b outs t xs} : Q i = some (.invoke f args brs) → V.get args = some vals →
      f vals = some (b, outs) → brs[b]? = some (t, xs) → outs.length = xs.length →
      Past Q lim t ((V.drop args).setAll xs outs) → Past Q lim i V
  /-- In a callee. -/
  | callIn {i V entry ps args xs vals} : Q i = some (.call entry ps args xs) → V.get args = some vals →
      Past Q lim entry (Env.ofList ps vals) → Past Q lim i V
  /-- After a call. -/
  | callRet {i V entry ps args xs vals rets} : Q i = some (.call entry ps args xs) → V.get args = some vals →
      Eval Q entry (Env.ofList ps vals) rets → rets.length = xs.length →
      Past Q lim (i + 1) ((V.drop args).setAll xs rets) → Past Q lim i V

/-! ## The type discipline -/

/-- The types of the variables before a statement. -/
abbrev TEnv := Env Nat

/-- Every variable that `G'` lists has the same type in `G`. -/
def Covers (G G' : TEnv) : Prop := ∀ x t, G'.find? x = some t → G.find? x = some t

/-- The check of `Covers`. -/
def covers (G G' : TEnv) : Bool := G'.all fun (x, t) => G.find? x == some t

/-- What an operation needs to take part: a rule for every premise on memory, the
result types of each branch, and a proof that only a limit can stop it. -/
structure Op (D : Decls) (cap : Nat) (sem : ExecSem) where
  /-- The argument types. -/
  ins : List Nat
  /-- The result types of each branch. -/
  outs : List (List Nat)
  /-- The meaning on values. -/
  f : Step
  /-- The limit. -/
  lim : List TVal → Bool
  /-- The meaning is right. -/
  rule : ∀ hold, Rule ⟨D, cap, hold⟩ sem f
  /-- The results have the stated types. -/
  shape : ∀ {W as vals b bs}, W.decls = D → W.cap = cap → Carries W as vals → as.map Prod.fst = ins →
    f as = some (b, bs) → outs[b]? = some (bs.map Prod.fst)
  /-- Declared inputs within the limit have a result. -/
  total : ∀ {W as vals}, W.decls = D → W.cap = cap → Carries W as vals → as.map Prod.fst = ins → lim as = false →
    (f as).isSome = true

/-- One checked statement. `types i` are the variable types before statement `i`, and `rets i` are the
result types of the function it belongs to. -/
inductive Good (D : Decls) (cap : Nat) (P : Nat → Option PStmt) (lim : Limits) (types : Nat → Option TEnv)
    (rets : Nat → List Nat) (i : Nat) (G : TEnv) : AStmt → Prop where
  /-- An operation with a rule, whose branches agree with the types at their targets. -/
  | invoke {sem args brs} (op : Op D cap sem) : P i = some (.invoke sem args brs) → lim i = op.lim →
      G.get args = some op.ins → (∀ (b : Nat) ts t xs, op.outs[b]? = some ts → brs[b]? = some (t, xs) →
        ∃ G', types t = some G' ∧ Covers ((G.drop args).setAll xs ts) G' ∧ rets t = rets i) →
      Good D cap P lim types rets i G (.invoke op.f args brs)
  /-- A return of the declared types. -/
  | ret {args} : P i = some (.ret args) → G.get args = some (rets i) → Good D cap P lim types rets i G (.ret args)
  /-- A call whose arguments agree with the types at the entry. -/
  | call {entry ps args xs ins Ge Gn} : P i = some (.call entry ps args xs) → G.get args = some ins →
      types entry = some Ge → Covers (Env.ofList ps ins) Ge → types (i + 1) = some Gn →
      Covers ((G.drop args).setAll xs (rets entry)) Gn → rets (i + 1) = rets i →
      Good D cap P lim types rets i G (.call entry ps args xs)

/-- **Every statement with types is checked.** -/
def Flow (D : Decls) (cap : Nat) (P : Nat → Option PStmt) (Q : Nat → Option AStmt) (lim : Limits)
    (types : Nat → Option TEnv) (rets : Nat → List Nat) : Prop :=
  ∀ i G, types i = some G → ∃ st, Q i = some st ∧ Good D cap P lim types rets i G st

/-- The values of an environment have the listed types. -/
def Typed (G : TEnv) (E : Env TVal) : Prop := ∀ x t, G.find? x = some t → ∃ v, E.find? x = some (t, v)

variable {D : Decls} {cap : Nat} {S : Frame} {W : View} {P : Nat → Option PStmt} {Q : Nat → Option AStmt} {lim : Limits}
  {types : Nat → Option TEnv} {rets : Nat → List Nat} {G G' : TEnv} {E : Env TVal} {i : Nat} {V : Env Value}

private theorem find_mem {β : Type} : ∀ {G : Env β} {x : Nat} {t : β}, G.find? x = some t → (x, t) ∈ G
  | [], _, _, h => by cases h
  | (y, u) :: G, x, t, h => by
    simp only [Env.find?] at h
    split at h
    · next e => cases h; rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (find_mem h)

theorem covers_sound (h : covers G G' = true) : Covers G G' := fun x t e =>
  eq_of_beq (List.all_eq_true.mp h (x, t) (find_mem e))

theorem Typed.nil : Typed [] E := fun _ _ e => by cases e

theorem Typed.weaken (h : Typed G E) (c : Covers G G') : Typed G' E := fun x t e => h x t (c x t e)

theorem Typed.get (h : Typed G E) : ∀ {xs : List Nat} {ts : List Nat}, G.get xs = some ts →
    ∃ as, E.get xs = some as ∧ as.map Prod.fst = ts
  | [], _, e => by cases e; exact ⟨[], rfl, rfl⟩
  | x :: xs, ts, e => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at e
    obtain ⟨t, ht, us, hu, rfl⟩ := e
    obtain ⟨v, hv⟩ := h x t ht
    obtain ⟨as, ha, rfl⟩ := Typed.get h (xs := xs) hu
    refine ⟨(t, v) :: as, ?_, rfl⟩
    simp only [Env.get] at ha ⊢
    simp [hv, ha]

theorem Typed.drop (h : Typed G E) (xs : List Nat) : Typed (G.drop xs) (E.drop xs) := by
  intro x t
  rw [Env.find?_drop, Env.find?_drop]
  split
  · intro e; cases e
  · exact h x t

theorem Typed.setAll : ∀ {xs : List Nat} {G : TEnv} {E : Env TVal} {as : List TVal}, Typed G E →
    Typed (G.setAll xs (as.map Prod.fst)) (E.setAll xs as)
  | [], _, _, _, h => h
  | _ :: _, _, _, [], h => h
  | x :: xs, G, E, a :: as, h => by
    refine Typed.setAll (xs := xs) (G := G.set x a.1) (E := E.set x a) (as := as) fun y t => ?_
    rw [Env.find?_set, Env.find?_set]
    split
    · intro e; cases e; exact ⟨_, rfl⟩
    · exact h y t

/-! ## Following a run -/

/-- **A run that returns.** The address-free program evaluates to what it returns, or it hits a limit. -/
theorem follow (flow : Flow S.decls S.cap P Q lim types rets) {H : RunContext} {start : Nat → Option Felt}
    (ok : S.Admits H) {vs : List Value} (run : Returns P H i V vs) : ∀ {G E}, types i = some G → Typed G E →
      Alike (S.view start H) V E → Past Q lim i E ∨
        ∃ rs, Eval Q i E rs ∧ rs.map Prod.fst = rets i ∧ Carries (S.view start H) rs vs := by
  induction run with
  | ret p g =>
    intro G E known typed alike
    obtain ⟨_, q, good⟩ := flow _ _ known
    cases good with
    | invoke _ p' => cases p.symm.trans p'
    | call p' => cases p.symm.trans p'
    | ret p' tys =>
      cases p.symm.trans p'
      obtain ⟨as, ha, same⟩ := typed.get tys
      obtain ⟨ws, hw, r⟩ := alike.get ha
      cases g.symm.trans hw
      exact .inr ⟨as, .ret q ha, same, r⟩
  | invoke p g _ rel br len _ ih =>
    intro G E known typed alike
    obtain ⟨_, q, good⟩ := flow _ _ known
    cases good with
    | ret p' => cases p.symm.trans p'
    | call p' => cases p.symm.trans p'
    | invoke op p' hl tys next =>
      cases p.symm.trans p'
      obtain ⟨as, ha, same⟩ := typed.get tys
      obtain ⟨ws, hw, r⟩ := alike.get ha
      cases g.symm.trans hw
      cases limit : op.lim as with
      | true => exact .inl (.here q ha (hl ▸ limit))
      | false =>
        obtain ⟨⟨b, bs⟩, fx⟩ := Option.isSome_iff_exists.mp (op.total rfl rfl r same limit)
        obtain ⟨rfl, r'⟩ := (op.rule S.hold H start ok _ _ r _ _ fx).2 _ _ rel
        obtain ⟨G', known', cov, eqr⟩ := next _ _ _ _ (op.shape rfl rfl r same fx) br
        have len' := r'.length.symm.trans len
        rcases ih known' ((typed.drop _).setAll.weaken cov) ((alike.drop _).setAll r') with bad | ⟨rs, ev, tr, c⟩
        · exact .inl (.invoke q ha fx br len' bad)
        · exact .inr ⟨rs, .invoke q ha fx br len' ev, tr.trans eqr, c⟩
  | call p g _ len _ ihc ihr =>
    intro G E known typed alike
    obtain ⟨_, q, good⟩ := flow _ _ known
    cases good with
    | ret p' => cases p.symm.trans p'
    | invoke _ p' => cases p.symm.trans p'
    | call p' tys knownE covE knownN covN eqr =>
      cases p.symm.trans p'
      obtain ⟨as, ha, rfl⟩ := typed.get tys
      obtain ⟨ws, hw, r⟩ := alike.get ha
      cases g.symm.trans hw
      rcases ihc knownE (Typed.nil.setAll.weaken covE) (Alike.nil.setAll r) with bad | ⟨rs, ev, tr, c⟩
      · exact .inl (.callIn q ha bad)
      have len' := c.length.symm.trans len
      rcases ihr knownN (Typed.weaken (tr ▸ (typed.drop _).setAll) covN) ((alike.drop _).setAll c) with
        bad | ⟨rs', ev', tr', c'⟩
      · exact .inl (.callRet q ha ev len' bad)
      · exact .inr ⟨rs', .call q ha ev len' ev', tr'.trans eqr, c'⟩

/-- **A run that gets stuck** means that the address-free program hits a limit. -/
theorem follow_stuck (flow : Flow S.decls S.cap P Q lim types rets) {H : RunContext} {start : Nat → Option Felt}
    (ok : S.Admits H) (run : IllTyped P H i V) : ∀ {G E}, types i = some G → Typed G E →
      Alike (S.view start H) V E → Past Q lim i E := by
  induction run with
  | here p g no =>
    intro G E known typed alike
    obtain ⟨_, q, good⟩ := flow _ _ known
    cases good with
    | ret p' => cases p.symm.trans p'
    | call p' => cases p.symm.trans p'
    | invoke op p' hl tys next =>
      cases p.symm.trans p'
      obtain ⟨as, ha, same⟩ := typed.get tys
      obtain ⟨ws, hw, r⟩ := alike.get ha
      cases g.symm.trans hw
      cases limit : op.lim as with
      | true => exact .here q ha (hl ▸ limit)
      | false =>
        obtain ⟨⟨b, bs⟩, fx⟩ := Option.isSome_iff_exists.mp (op.total rfl rfl r same limit)
        exact absurd (op.rule S.hold H start ok _ _ r _ _ fx).1 no
  | invoke p g _ rel br len _ ih =>
    intro G E known typed alike
    obtain ⟨_, q, good⟩ := flow _ _ known
    cases good with
    | ret p' => cases p.symm.trans p'
    | call p' => cases p.symm.trans p'
    | invoke op p' hl tys next =>
      cases p.symm.trans p'
      obtain ⟨as, ha, same⟩ := typed.get tys
      obtain ⟨ws, hw, r⟩ := alike.get ha
      cases g.symm.trans hw
      cases limit : op.lim as with
      | true => exact .here q ha (hl ▸ limit)
      | false =>
        obtain ⟨⟨b, bs⟩, fx⟩ := Option.isSome_iff_exists.mp (op.total rfl rfl r same limit)
        obtain ⟨rfl, r'⟩ := (op.rule S.hold H start ok _ _ r _ _ fx).2 _ _ rel
        obtain ⟨G', known', cov, -⟩ := next _ _ _ _ (op.shape rfl rfl r same fx) br
        exact .invoke q ha fx br (r'.length.symm.trans len)
          (ih known' ((typed.drop _).setAll.weaken cov) ((alike.drop _).setAll r'))
  | callIn p g _ ih =>
    intro G E known typed alike
    obtain ⟨_, q, good⟩ := flow _ _ known
    cases good with
    | ret p' => cases p.symm.trans p'
    | invoke _ p' => cases p.symm.trans p'
    | call p' tys knownE covE =>
      cases p.symm.trans p'
      obtain ⟨as, ha, rfl⟩ := typed.get tys
      obtain ⟨ws, hw, r⟩ := alike.get ha
      cases g.symm.trans hw
      exact .callIn q ha (ih knownE (Typed.nil.setAll.weaken covE) (Alike.nil.setAll r))
  | callRet p g ret len _ ih =>
    intro G E known typed alike
    obtain ⟨_, q, good⟩ := flow _ _ known
    cases good with
    | ret p' => cases p.symm.trans p'
    | invoke _ p' => cases p.symm.trans p'
    | call p' tys knownE covE knownN covN =>
      cases p.symm.trans p'
      obtain ⟨as, ha, rfl⟩ := typed.get tys
      obtain ⟨ws, hw, r⟩ := alike.get ha
      cases g.symm.trans hw
      rcases follow flow ok ret knownE (Typed.nil.setAll.weaken covE) (Alike.nil.setAll r) with
        bad | ⟨rs, ev, tr, c⟩
      · exact .callIn q ha bad
      exact .callRet q ha ev (c.length.symm.trans len)
        (ih knownN (Typed.weaken (tr ▸ (typed.drop _).setAll) covN) ((alike.drop _).setAll c))

/-! ## A function -/

/-- The variables of a function at its entry. -/
def Face.env (F : Face) (xs : List AVal) : Env TVal := Env.ofList F.params (typed F.ins xs)

open Classical in
/-- **The result of the address-free program**, if it has one. -/
noncomputable def outcome (Q : Nat → Option AStmt) (F : Face) (xs : List AVal) : List AVal :=
  if h : ∃ rs, Eval Q F.entry (F.env xs) rs then h.choose.map Prod.snd else []

theorem outcome_eq {F : Face} {xs : List AVal} {rs : List TVal} (e : Eval Q F.entry (F.env xs) rs) :
    outcome Q F xs = rs.map Prod.snd := by
  have h : ∃ rs, Eval Q F.entry (F.env xs) rs := ⟨rs, e⟩
  rw [outcome, dite_eq_left h, h.choose_spec.unique e]

/-- **The sound half for every declared input that does not run into a limit.** -/
theorem selects_of_flow {hold : List Value → RunContext → Prop} {start : List Value → Nat → Option Felt} {F : Face}
    {Ge : TEnv} (flow : Flow D cap P Q lim types rets) (entry : types F.entry = some Ge)
    (cov : Covers (Env.ofList F.params F.ins) Ge) (out : rets F.entry = F.outs) {dom : List AVal → Prop}
    (inside : ∀ xs, dom xs → ¬Past Q lim F.entry (F.env xs)) :
    Selects D cap hold start P F dom (outcome Q F) := by
  intro xs d H args ok shown
  have r := (carries_typed shown.lengths.1).mpr shown
  have tys : (typed F.ins xs).map Prod.fst = F.ins := List.map_fst_zip (Nat.le_of_eq shown.lengths.1.symm)
  have env : Typed Ge (F.env xs) := by
    have := Typed.nil (E := []).setAll (xs := F.params) (as := typed F.ins xs)
    rw [tys] at this
    exact this.weaken cov
  constructor
  · exact fun bad => inside xs d (follow_stuck (S := ⟨D, cap, hold args⟩) (start := start args) flow ok bad entry env
      (Alike.nil.setAll r))
  · intro ys run
    rcases follow (S := ⟨D, cap, hold args⟩) (start := start args) flow ok run entry env (Alike.nil.setAll r) with
      bad | ⟨rs, ev, tr, c⟩
    · exact absurd bad (inside xs d)
    · rw [outcome_eq ev, ← out, ← tr]
      exact c

/-! ## Evaluation -/

/-- Evaluate with a bound on the number of steps, and stop at a limit. -/
def exec (Q : Nat → Option AStmt) (lim : Limits) : Nat → Nat → Env TVal → Option (List TVal)
  | 0, _, _ => none
  | fuel + 1, i, V =>
    match Q i with
    | none => none
    | some (.ret args) => V.get args
    | some (.invoke f args brs) =>
      match V.get args with
      | none => none
      | some vals =>
        if lim i vals then none else
        match f vals with
        | none => none
        | some (b, outs) =>
          match brs[b]? with
          | none => none
          | some (t, xs) => if outs.length = xs.length then exec Q lim fuel t ((V.drop args).setAll xs outs) else none
    | some (.call entry ps args xs) =>
      match V.get args with
      | none => none
      | some vals =>
        match exec Q lim fuel entry (Env.ofList ps vals) with
        | none => none
        | some rs => if rs.length = xs.length then exec Q lim fuel (i + 1) ((V.drop args).setAll xs rs) else none

/-- **What it returns is the result, and no limit was hit.** -/
theorem exec_sound : ∀ {fuel i : Nat} {V : Env TVal} {rs : List TVal}, exec Q lim fuel i V = some rs →
    Eval Q i V rs ∧ ¬Past Q lim i V
  | 0, _, _, _, h => by cases h
  | fuel + 1, i, V, rs, h => by
    unfold exec at h
    split at h
    · cases h
    · next args q =>
      refine ⟨.ret q h, fun bad => ?_⟩
      cases bad with
      | here q' => cases q.symm.trans q'
      | invoke q' => cases q.symm.trans q'
      | callIn q' => cases q.symm.trans q'
      | callRet q' => cases q.symm.trans q'
    · next f args brs q =>
      split at h
      · cases h
      next vals g =>
      split at h
      · cases h
      next limit =>
      split at h
      · cases h
      next b outs fx =>
      split at h
      · cases h
      next t xs br =>
      split at h
      case isFalse => cases h
      next len =>
      obtain ⟨ev, inside⟩ := exec_sound h
      refine ⟨.invoke q g fx br len ev, fun bad => ?_⟩
      cases bad with
      | here q' g' l =>
        cases q.symm.trans q'; cases g.symm.trans g'
        exact limit l
      | invoke q' g' fx' br' _ rest =>
        cases q.symm.trans q'; cases g.symm.trans g'; cases fx.symm.trans fx'; cases br.symm.trans br'
        exact inside rest
      | callIn q' => cases q.symm.trans q'
      | callRet q' => cases q.symm.trans q'
    · next entry ps args xs q =>
      split at h
      · cases h
      next vals g =>
      split at h
      · cases h
      next os callee =>
      split at h
      case isFalse => cases h
      next len =>
      obtain ⟨evc, insidec⟩ := exec_sound callee
      obtain ⟨ev, inside⟩ := exec_sound h
      refine ⟨.call q g evc len ev, fun bad => ?_⟩
      cases bad with
      | here q' => cases q.symm.trans q'
      | invoke q' => cases q.symm.trans q'
      | callIn q' g' rest =>
        cases q.symm.trans q'; cases g.symm.trans g'
        exact insidec rest
      | callRet q' g' ev' _ rest =>
        cases q.symm.trans q'; cases g.symm.trans g'; cases evc.unique ev'
        exact inside rest

end HairyCairoSpec.Refine.Contents
