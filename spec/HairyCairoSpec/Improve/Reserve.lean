import HairyCairoSpec.Improve.Lockstep

/-!
# The gas reserve

`Reserve.here c` is an amount by which the new wallet is ahead of the old one at node `c`. It may
be negative between observations, so a later saving can pay for an earlier loss. It has to be
nonnegative at each request and at the return of an entry point. Each activation also has an
amount at its return, which keeps the check local while the claim covers calls, recursion and
loops. The amounts are data from an untrusted producer.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Lts Row Listing)

variable {V : Type} {M : Model V} {decode : List V → Ending}

/-! ## The premise on the host -/

/-- The same exchanges with at least as much gas. -/
inductive Ahead : Trace Request Reply → Trace Request Reply → Prop
  /-- Nothing yet. -/
  | nil : Ahead [] []
  /-- One exchange. -/
  | cons {q q' r r' h h'} : Request.Le q q' → Reply.Le r r' → Ahead h h' →
      Ahead (⟨q, r⟩ :: h) (⟨q', r'⟩ :: h')

theorem Ahead.push {h h' : Trace Request Reply} {q q' : Request} {r r' : Reply} (a : Ahead h h')
    (b : Request.Le q q') (c : Reply.Le r r') : Ahead (h ++ [⟨q, r⟩]) (h' ++ [⟨q', r'⟩]) := by
  induction a with
  | nil => exact .cons b c .nil
  | cons x y _ ih => exact .cons x y ih

/-- OPT-IN premise on the host, including the contracts it runs. When a call gets more gas, the
extra gas comes back and the answer is the same, unless the poorer call was starved. A callee that
spends all it is given, or that reads its remaining gas, breaks it. -/
def Lossless (σ : Starved) (e : EndToEnd.Env Request Reply) : Prop :=
  ∀ h h' q q', Ahead h h' → Request.Le q q' →
    (σ (e h q).answer = true ∧ (e h q).answer ≠ .garbled) ∨
      ((e h q).answer = (e h' q').answer ∧ (e h q).gas + (q'.gas - q.gas) ≤ (e h' q').gas)

/-! ## The local conditions -/

/-- Amounts by node. -/
structure Reserve where
  /-- The new wallet is ahead by at least this at the node. -/
  here : Nat → Int
  /-- It is ahead by at least this when the activation of the node returns, if it was ahead by
  `here entry` on entry. -/
  exit : Nat → Int

/-- What an operation asks of the reserve `r` before and `r'` after branch `b`, at the old price
`k` and the new price `k'`. -/
def Act.Pays (k k' : Nat) (r : Int) (b : Nat) (r' : Int) : Act V → Prop
  | .pure .. | .earn .. => r' ≤ r
  | .withdraw => (k' : Int) ≤ k + r ∧ r' ≤ if b = 0 then r + k - k' else r
  | .refund => r' ≤ r + k' - k
  | .ask .. => 0 ≤ r ∧ r' ≤ r

/-- The reserve is enough for a move between two nodes. `k` and `k'` are the solved amounts of the
old and the new program by statement. -/
def Reserve.Pays (v : Reserve) (k k' : Nat → Nat) : Arrow V → Nat → Nat → Prop
  | .op act s s' b, c, m => v.exit c ≤ v.exit m ∧ act.Pays (k s) (k' s') (v.here c) b (v.here m)
  | .call m, c, a => v.here a ≤ v.here c ∧ v.here m ≤ v.here c - v.here a + v.exit a ∧
      v.exit c ≤ v.exit m
  | .free, c, m => v.here m ≤ v.here c ∧ v.exit c ≤ v.exit m
  | .regain true s, c, m => v.here m ≤ v.here c + k' s ∧ v.exit c ≤ v.exit m
  | .regain false s, c, m => v.here m ≤ v.here c - k s ∧ v.exit c ≤ v.exit m
  | .ret, c, _ => v.exit c ≤ v.here c

variable (M decode) in
/-- The new program `q` improves the old one `p`, by evidence at each pair of configurations. -/
structure Matched (p q : Listing) (k k' : Nat → Nat) (S : Paired V) (v : Reserve)
    (rank rank' : Nat → Nat) : Prop where
  /-- The same number of entry points. -/
  size : p.funcs.size = q.funcs.size
  /-- An entry point starts with equal wallets, must not end behind and knows nothing about its
  arguments. -/
  entry : ∀ (j : Nat) (f f' : Nat × List Nat), p.funcs[j]? = some f → q.funcs[j]? = some f' →
    f.2.length = f'.2.length ∧ ∃ c, v.here c ≤ 0 ∧ 0 ≤ v.exit c ∧
      ∀ args : List V, args.length = f.2.length →
        S c f.1 (.ofList f.2 args) [] f'.1 (.ofList f'.2 args) [] [] []
  /-- Every pair has a move that the reserve covers. All activations return the same. -/
  steps : Steps M decode p q S (v.Pays k k') (fun _ x y => x = y) rank rank'

/-- Returning to these callers while ahead by `x` keeps every later amount. -/
def Held (v : Reserve) (x : Int) : List Nat → Prop
  | [] => 0 ≤ x
  | m :: ms => v.here m ≤ x ∧ Held v (x - v.here m + v.exit m) ms

theorem Held.mono {v : Reserve} : ∀ {ms : List Nat} {x y : Int}, x ≤ y → Held v x ms → Held v y ms
  | [], _, _, le, h => Int.le_trans h le
  | _ :: _, _, _, le, h => ⟨Int.le_trans h.1 le, Held.mono (by omega) h.2⟩

/-- The invariant on the two wallets, old one first. `spare` is what the caller had beyond the
amount that the function needs. -/
def Owes (v : Reserve) (c : Nat) (ms : List Nat) (w w' : Wallet) : Prop :=
  ∃ spare : Int, 0 ≤ spare ∧ (w.gas : Int) + v.here c + spare ≤ w'.gas ∧
    Held v (v.exit c + spare) ms ∧ Ahead w.history w'.history

section Gas

variable {p q : Listing} {k k' : Nat → Nat} {v : Reserve} {hon : Bool}
  {host : EndToEnd.Env Request Reply} {σ : Starved}

theorem get_length {α : Type} {env : Refine.Env α} : ∀ {xs : List Nat} {vs : List α},
    env.get xs = some vs → vs.length = xs.length
  | [], vs, h => by cases h; rfl
  | x :: xs, vs, h => by
    simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, as, rest, eq⟩ := h
    cases eq
    simpa using get_length (xs := xs) rest

theorem Owes.call {c a m : Nat} {ms : List Nat} {w w' : Wallet}
    (ar : v.Pays k k' (.call m : Arrow V) c a) (h : Owes v c ms w w') : Owes v a (m :: ms) w w' := by
  obtain ⟨s, h, le, held, ahead⟩ := h
  obtain ⟨a1, a2, a3⟩ := ar
  exact ⟨v.here c - v.here a + s, by omega, by omega, ⟨by omega, held.mono (by omega)⟩, ahead⟩

theorem Owes.free {c m : Nat} {ms : List Nat} {w w' : Wallet}
    (ar : v.Pays k k' (.free : Arrow V) c m) (h : Owes v c ms w w') : Owes v m ms w w' := by
  obtain ⟨s, h, le, held, ahead⟩ := h
  obtain ⟨a1, a2⟩ := ar
  exact ⟨s, h, by omega, held.mono (by omega), ahead⟩

theorem Owes.regain {c m site : Nat} {ms : List Nat} {w w' : Wallet}
    (ar : v.Pays k k' (.regain true site : Arrow V) c m) (h : Owes v c ms w w') :
    Owes v m ms w (w'.regain k' site) := by
  obtain ⟨s, h, le, held, ahead⟩ := h
  obtain ⟨a1, a2⟩ := ar
  exact ⟨s, h, by simp only [Wallet.regain]; omega, held.mono (by omega), ahead⟩

theorem Owes.regain_old {c m site : Nat} {ms : List Nat} {w w' : Wallet}
    (ar : v.Pays k k' (.regain false site : Arrow V) c m) (h : Owes v c ms w w') :
    Owes v m ms (w.regain k site) w' := by
  obtain ⟨s, h, le, held, ahead⟩ := h
  obtain ⟨a1, a2⟩ := ar
  exact ⟨s, h, by simp only [Wallet.regain]; omega, held.mono (by omega), ahead⟩

theorem Owes.ret {c m : Nat} {ms : List Nat} {w w' : Wallet}
    (ar : v.Pays k k' (.ret : Arrow V) c c) (h : Owes v c (m :: ms) w w') : Owes v m ms w w' := by
  obtain ⟨s, h, le, ⟨held, rest⟩, ahead⟩ := h
  have ar : v.exit c ≤ v.here c := ar
  exact ⟨v.exit c + s - v.here m, by omega, by omega, rest.mono (by omega), ahead⟩

theorem Owes.stop {c : Nat} {w w' : Wallet} (ar : v.Pays k k' (.ret : Arrow V) c c)
    (h : Owes v c [] w w') : w.gas ≤ w'.gas := by
  obtain ⟨s, h, le, held, _⟩ := h
  have ar : v.exit c ≤ v.here c := ar
  simp only [Held] at held
  omega

/-- The old run follows the new one until it lacks gas. -/
theorem carries_back (good : Lossless σ host) :
    Carries (M := M) (values M decode ⟨hon, false⟩ host k p) ⟨hon, false⟩ ⟨hon, false⟩ host k' k p
      (fun a => v.Pays k k' a.flip) (fun c ms w' w => Owes v c ms w w') (Upto σ) where
  cut := .cut
  stop ar h := .stop ⟨rfl, h.stop (V := V) ar⟩
  op {c m ms i env fs lib site' site args brs act vs e b outs w' w1' w} := by
    rintro row hact ready get ⟨s, h, le, held, ahead⟩ does ⟨ex, pay⟩
    have held' : Held v (v.exit m + s) ms := held.mono (by omega)
    cases does with
    | pure g =>
      exact .inl ⟨[], w, .pure g, ⟨s, h, by simp only [Act.Pays] at pay; omega, held', ahead⟩,
        fun _ _ => id⟩
    | earn g =>
      simp only [Act.Pays] at pay
      exact .inl ⟨[], _, .earn g, ⟨s, h, by simp only; omega, held', ahead⟩, fun _ _ => id⟩
    | paid g =>
      simp only [Bool.false_eq_true, false_or, Act.Pays, ite_true] at g pay
      by_cases c : k site ≤ w.gas
      · refine .inl ⟨[], _, .paid (.inr c), ⟨s, h, ?_, held', ahead⟩, fun _ _ => id⟩
        simp only; omega
      · obtain ⟨u, ys, row1, width⟩ := ready 1 (by decide)
        refine .inr ⟨([.short], none), ⟨1, _, .one (m := values M decode ⟨hon, false⟩ host k p)
          (.op row hact get (.short (.inr (by simp only; omega))) row1 (width _ (get_length get))), nofun⟩,
          fun _ => .lacked⟩
    | short g =>
      simp only [Bool.false_eq_true, false_or, Act.Pays] at g pay
      refine .inl ⟨[.short], w, .short (.inr (by omega)), ⟨s, h, ?_, held', ahead⟩,
        fun _ _ => .short⟩
      have := pay.2; simp only [Nat.one_ne_zero, ite_false] at this; omega
    | refund =>
      simp only [Act.Pays] at pay
      refine .inl ⟨[], _, .refund, ⟨s, h, ?_, held', ahead⟩, fun _ _ => id⟩
      simp only; omega
    | @ask request reply _ _ _ _ hist q0 asked told answered =>
      simp only [Act.Pays] at pay
      obtain ⟨gas, rfl⟩ := told.resolve_right (by simp)
      let q1 : Request := { q0 with gas := w.gas }
      have less : Request.Le q1 q0 := ⟨rfl, rfl, by simp only [q1, gas]; omega⟩
      rcases good w.history w'.history q1 q0 ahead less with ⟨starved, clear⟩ | ⟨same, more⟩
      · obtain ⟨b1, outs1, t1, ys, r1, row1, width⟩ := ready vs _ (by simp [asked]) clear
        exact .inr ⟨([.ask q1 (host w.history q1)], none),
          ⟨1, _, .one (m := values M decode ⟨hon, false⟩ host k p)
            (.op row hact get (.ask (q := q1) asked (.inl ⟨rfl, rfl⟩) r1) row1 width), nofun⟩,
          fun _ => .starved less starved⟩
      · have le' : Reply.Le (host w.history q1) (host w'.history q0) := ⟨same, by omega⟩
        refine .inl ⟨[.ask q1 (host w.history q1)], _,
          .ask (q := q1) asked (.inl ⟨rfl, rfl⟩) (same ▸ answered),
          ⟨s, h, ?_, held', ahead.push less le'⟩, fun _ _ => .ask less le'⟩
        have : q1.gas = w.gas := rfl
        simp only; omega
  call ar h := h.call (V := V) ar
  free ar h := h.free (V := V) ar
  regainLeft ar h := h.regain (V := V) ar
  regainRight ar h := h.regain_old (V := V) ar
  ret ar h := h.ret (V := V) ar

/-- The new run follows the old one while that does not lack gas. -/
theorem carries_on (good : Lossless σ host) :
    Carries (M := M) (values M decode ⟨hon, false⟩ host k' q) ⟨hon, false⟩ ⟨hon, false⟩ host k k' q
      (v.Pays k k') (fun c ms w w' => Owes v c ms w w') (fun x y => Solvent σ y.1 → Upto σ y x) where
  cut _ := .cut
  stop ar h _ := .stop ⟨rfl, h.stop (V := V) ar⟩
  op {c m ms j env fs lib site site' args brs act vs e b outs w w1 w'} := by
    rintro row hact _ get ⟨s, h, le, held, ahead⟩ does ⟨ex, pay⟩
    have held' : Held v (v.exit m + s) ms := held.mono (by omega)
    have lost {m : Mark} (bad : ¬ Solvent σ [m]) : ∃ x, Shows (values M decode ⟨hon, false⟩ host k' q)
        ⟨j, env, fs, w'⟩ x ∧ ∀ y : Seen, Solvent σ ([m] ++ y.1) → Upto σ ([m] ++ y.1, y.2) x :=
      ⟨([], none), ⟨0, _, .refl _, nofun⟩, fun y sol => (bad fun m' mem => by
        rw [List.mem_singleton.mp mem]; exact sol _ (by simp)).elim⟩
    cases does with
    | pure g =>
      exact .inl ⟨[], w', .pure g, ⟨s, h, by simp only [Act.Pays] at pay; omega, held', ahead⟩,
        fun _ _ => id⟩
    | earn g =>
      simp only [Act.Pays] at pay
      exact .inl ⟨[], _, .earn g, ⟨s, h, by simp only; omega, held', ahead⟩, fun _ _ => id⟩
    | paid g =>
      simp only [Bool.false_eq_true, false_or, Act.Pays, ite_true] at g pay
      refine .inl ⟨[], _, .paid (.inr (by omega)), ⟨s, h, ?_, held', ahead⟩, fun _ _ => id⟩
      simp only; omega
    | short g => exact .inr (lost fun sol => sol _ (List.mem_cons_self ..))
    | refund =>
      simp only [Act.Pays] at pay
      refine .inl ⟨[], _, .refund, ⟨s, h, ?_, held', ahead⟩, fun _ _ => id⟩
      simp only; omega
    | @ask request reply _ _ _ _ hist q0 asked told answered =>
      simp only [Act.Pays] at pay
      obtain ⟨gas, rfl⟩ := told.resolve_right (by simp)
      let q1 : Request := { q0 with gas := w'.gas }
      have less : Request.Le q0 q1 := ⟨rfl, rfl, by simp only [q1, gas]; omega⟩
      rcases good w.history w'.history q0 q1 ahead less with ⟨starved, _⟩ | ⟨same, more⟩
      · refine .inr (lost fun sol => ?_)
        have := sol _ (List.mem_cons_self ..)
        simp only [starved] at this
        cases this
      · have le' : Reply.Le (host w.history q0) (host w'.history q1) := ⟨same, by omega⟩
        refine .inl ⟨[.ask q1 (host w'.history q1)], _,
          .ask (q := q1) asked (.inl ⟨rfl, rfl⟩) (same ▸ answered),
          ⟨s, h, ?_, held', ahead.push less le'⟩, fun x y r sol => .ask less le' (r fun m mem =>
            sol m (List.mem_cons_of_mem _ mem))⟩
        have : q1.gas = w'.gas := rfl
        simp only; omega
  call ar h := h.call (V := V) ar
  free ar h := h.free (V := V) ar
  regainLeft ar h := h.regain_old (V := V) ar
  regainRight ar h := h.regain (V := V) ar
  ret ar h := h.ret (V := V) ar

theorem Echo.push {h h' : Trace Request Reply} {x : Event Request Reply} (e : Echo h h') :
    Echo (h ++ [x]) (h' ++ [x]) := by
  unfold Echo at e ⊢
  simp only [List.map_append, e]

/-- In open runs either program can do what the other does, whatever the prices. -/
theorem Does.other {act : Act V} {site site' : Nat} {pd pf : Nat → Nat} {vs outs : List V}
    {e : List Mark} {b : Nat} {w w1 w' : Wallet}
    (does : Does ⟨hon, true⟩ host pd site act w vs e b outs w1) (rel : Echo w.history w'.history) :
    ∃ e' w1', Does ⟨hon, true⟩ host pf site' act w' vs e' b outs w1' ∧
      Echo w1.history w1'.history ∧ ∀ x y : Seen, Same x y → Same (e' ++ x.1, x.2) (e ++ y.1, y.2) := by
  cases does with
  | pure g => exact ⟨[], w', .pure g, rel, fun _ _ => id⟩
  | earn g => exact ⟨[], _, .earn g, rel, fun _ _ => id⟩
  | paid _ => exact ⟨[], _, .paid (.inl rfl), rel, fun _ _ => id⟩
  | short _ => exact ⟨[.short], w', .short (.inl rfl), rel, fun _ _ => .short⟩
  | refund => exact ⟨[], _, .refund, rel, fun _ _ => id⟩
  | ask asked told answered =>
    refine ⟨_, _, .ask asked (.inr ⟨rfl, ?_⟩) answered, rel.push, fun _ _ => .ask rfl rfl rfl⟩
    rcases told with ⟨_, rfl⟩ | ⟨_, e⟩
    · exact rel
    · exact Eq.trans e rel

theorem carries_open {pd pf : Nat → Nat} {Q : Listing} {L : Lts (State V) Mark Outcome}
    {A : Arrow V → Nat → Nat → Prop} :
    Carries (M := M) L ⟨hon, true⟩ ⟨hon, true⟩ host pd pf Q A
      (fun _ _ w w' => Echo w.history w'.history) Same where
  cut := .cut
  stop _ _ := .stop
  op _ _ _ _ rel does _ := .inl (does.other rel)
  call _ r := r
  free _ r := r
  regainLeft _ r := r
  regainRight _ r := r
  ret _ r := r

end Gas

/-! ## The theorem -/

variable {D : Input V → Prop} {p q : Listing} {S : Paired V} {k k' : Nat → Nat}
  {v : Reserve} {rank rank' : Nat → Nat} {σ : Starved}

theorem Matched.start (h : Matched M decode p q k k' S v rank rank') {i : Input V} {s : State V}
    (st : Starts p i s) : ∃ (c : Nat) (s' : State V), Starts q i s' ∧ v.here c ≤ 0 ∧ 0 ≤ v.exit c ∧
      s.wallet = ⟨i.gas, []⟩ ∧ s'.wallet = ⟨i.gas, []⟩ ∧
      S c s.pc s.env s.stack s'.pc s'.env s'.stack [] [] := by
  obtain ⟨f, e, len, rfl⟩ := st
  have lt : i.entry < q.funcs.size := h.size ▸ (Array.getElem?_eq_some_iff.mp e).1
  obtain ⟨same, c, a, b, s⟩ := h.entry _ _ _ e (Array.getElem?_eq_getElem lt)
  exact ⟨c, _, ⟨_, Array.getElem?_eq_getElem lt, len.trans same, rfl⟩, a, b, rfl, rfl, s _ len⟩

theorem Matched.started (h : Matched M decode p q k k' S v rank rank') {i : Input V} {s' : State V}
    (st : Starts q i s') : ∃ (c : Nat) (s : State V), Starts p i s ∧ v.here c ≤ 0 ∧ 0 ≤ v.exit c ∧
      s.wallet = ⟨i.gas, []⟩ ∧ s'.wallet = ⟨i.gas, []⟩ ∧
      S c s.pc s.env s.stack s'.pc s'.env s'.stack [] [] := by
  obtain ⟨f, e, len, rfl⟩ := st
  have lt : i.entry < p.funcs.size := h.size ▸ (Array.getElem?_eq_some_iff.mp e).1
  obtain ⟨same, c, a, b, s⟩ := h.entry _ _ _ (Array.getElem?_eq_getElem lt) e
  exact ⟨c, _, ⟨_, Array.getElem?_eq_getElem lt, len.trans same.symm, rfl⟩, a, b, rfl, rfl,
    s _ (len.trans same.symm)⟩

theorem Owes.start {c : Nat} {w : Wallet} (a : v.here c ≤ 0) (b : 0 ≤ v.exit c)
    (none : w.history = []) : Owes v c [] w w :=
  ⟨-v.here c, by omega, by omega, by simp only [Held]; omega, by rw [none]; exact .nil⟩

/-- **The adversarial half.** Evidence at each pair of configurations gives an improvement of the
whole program, for every admitted input, budget, host and prover. -/
theorem Matched.cheaper (h : Matched M decode p q k k' S v rank rank') :
    Cheaper σ (fun i => Lossless σ i.1.host) (level M decode D k) (level M decode D k') p q where
  legal a i := let ⟨_, st⟩ := a i; let ⟨_, s', st', _⟩ := h.start st; ⟨s', st'⟩
  reflect := by
    rintro i good y ⟨w, s', st, len, t, run, fin⟩
    obtain ⟨c, s, st', a, b, w1, w2, rel⟩ := h.started st
    obtain ⟨x, sx, r⟩ := simulate (Steps.flip h.steps) (carries_back good)
      (.entry rel (fun _ _ h => congrArg decode h.symm)
        (by rw [w1, w2]; exact .start a b rfl)) run fin
    exact ⟨x, ⟨w, _, st', sx⟩, r⟩
  follow := by
    rintro i y ⟨w, s', st, len, t, run, fin⟩
    obtain ⟨c, s, st', a, b, w1, w2, rel⟩ := h.started st
    obtain ⟨x, sx, r⟩ := simulate (pf := k) (Steps.flip h.steps) carries_open
      (.entry rel (fun _ _ h => congrArg decode h.symm) (by rw [w1, w2]; rfl)) run fin
    exact ⟨x, ⟨w, _, st', sx⟩, r⟩

/-- In open runs, while the second program cannot get stuck, neither can the first one. -/
theorem unstuck {P Q : Listing} {A : Arrow V → Nat → Nat → Prop} {T : Yields V} {pd pf : Nat → Nat}
    {host : EndToEnd.Env Request Reply} (st : Steps M decode P Q S A T rank rank') {c len : Nat} {s s' t : State V}
    {es : List Mark} (meets : Meets decode S A T (fun _ _ w w' => Echo w.history w'.history) c s s')
    (safe : (values M decode ⟨true, true⟩ host pf Q).Safe s')
    (run : (values M decode ⟨true, true⟩ host pd P).Steps len s es t) :
    ¬ (values M decode ⟨true, true⟩ host pd P).Stuck t := by
  rcases meets.advance st carries_open run with
    ⟨_, _, live⟩ | ⟨x, _, ok⟩ | ⟨_, _, _, _, _, _, _, _, less, next, run', go, _, _⟩
  · exact live rfl (fun rel does => let ⟨_, _, d, _⟩ := does.other (Eq.symm rel); ⟨_, _, d⟩) safe
  · cases (ok none).ended.symm.trans (ok (some ⟨.exhausted, 0⟩)).ended
  · exact unstuck st next (safe.after go) run'
termination_by (len, rank' c)
decreasing_by simp only [Prod.lex_def]; omega

/-- **The honest half.** -/
theorem Matched.realizes (h : Matched M decode p q k k' S v rank rank') :
    Realizes σ (fun i => Lossless σ i.1.host) (level M decode D k) (level M decode D k') p q where
  realize := by
    rintro i good y ⟨w, s, len, rfl, st, t, run, fin⟩ solvent
    obtain ⟨c, s', st', a, b, w1, w2, rel⟩ := h.start st
    obtain ⟨⟨es, o⟩, sx, r⟩ := simulate h.steps (carries_on good)
      (.entry rel (fun _ _ => congrArg decode)
        (by rw [w1, w2]; exact .start a b rfl))
      run (o := some y.2) (by rintro _ ⟨⟩; exact fin)
    have r := r solvent
    obtain ⟨_, ⟨no, _⟩ | ⟨_, o', _, e', _⟩⟩ := r.solvent solvent
    · cases no
    · simp only at e'
      subst e'
      obtain ⟨m, u, run', fin'⟩ := sx
      exact ⟨(es, o'), ⟨true, _, m, rfl, st', u, run', fin' _ rfl⟩, r⟩
  steady := by
    rintro i steady s' st len es t run
    obtain ⟨c, s, st', a, b, w1, w2, rel⟩ := h.started st
    exact unstuck (Steps.flip h.steps)
      (.entry rel (fun _ _ h => congrArg decode h.symm) (by rw [w1, w2]; rfl))
      (steady _ st') run

variable (M) in
/-- Every operation of `p` can go on whether gas suffices or not. -/
def Whole (p : Listing) : Prop := ∀ (i lib site : Nat) (args : List Nat)
    (brs : List (Nat × List Nat)) (act : Act V),
  p.rows[i]? = some (.op lib site args brs) → M lib = some act → act.Ready args brs

/-- A steady program is `Defined` when its honest runs end and the host gives readable replies.
Ending is a separate premise: the old program may loop after a withdrawal that it cannot pay. -/
theorem defined_of_steady {price : Nat → Nat} (inhabited : Nonempty {i // D i})
    (legal : (level M decode D price).real.admissible q) (whole : Whole M q)
    (clear : ∀ (i : {i // D i}) h r, (i.1.host h r).answer ≠ .garbled)
    (steady : ∀ i, (level M decode D price).steady q i)
    (ends : ∀ (i : {i // D i}) s, Starts q i.1 s →
      (values M decode ⟨true, false⟩ i.1.host price q).Terminates s) :
    Source.Defined (level M decode D price).real q := by
  refine Simulation.Machine.defined_of_ok inhabited legal (fun _ => ⟨true, rfl⟩)
    (fun i _ _ => legal i) ?_
  rintro i w s rfl st
  refine ⟨fun len es t run stuck => ?_, ends i s st⟩
  refine steady i s st _ _ _ (steps_open run) ⟨stuck.1, fun e u a => ?_⟩
  cases a with
  | call a b c => exact stuck.2 _ _ (.call a b c)
  | ret a b c d => exact stuck.2 _ _ (.ret a b c d)
  | skip a => exact stuck.2 _ _ (.skip a)
  | @op lib site args brs act vs _ b outs w tgt xs row hact get does br hlen =>
    have ready := whole _ _ _ _ _ _ row hact
    cases does with
    | pure h => exact stuck.2 _ _ (.op row hact get (.pure h) br hlen)
    | earn h => exact stuck.2 _ _ (.op row hact get (.earn h) br hlen)
    | refund => exact stuck.2 _ _ (.op row hact get .refund br hlen)
    | paid _ | short _ =>
      by_cases c : price site ≤ t.wallet.gas
      · obtain ⟨_, _, br, width⟩ := ready 0 (by decide)
        exact stuck.2 _ _ (.op row hact get (.paid (.inr c)) br (width _ (get_length get)))
      · obtain ⟨_, _, br, width⟩ := ready 1 (by decide)
        exact stuck.2 _ _ (.op row hact get (.short (.inr (Nat.lt_of_not_le c))) br
          (width _ (get_length get)))
    | @ask request reply _ _ _ _ _ q asked _ _ =>
      obtain ⟨_, _, _, _, r, br, width⟩ := ready vs (i.1.host t.wallet.history { q with gas := t.wallet.gas }).answer
        (by simp [asked]) (clear _ _ _)
      exact stuck.2 _ _ (.op row hact get
        (.ask (q := { q with gas := t.wallet.gas }) asked (.inl ⟨rfl, rfl⟩) r) br width)

end HairyCairoSpec.Improve
