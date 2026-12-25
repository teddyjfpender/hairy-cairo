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
    obtain ⟨pc, env, fs, wal⟩ := s
    obtain ⟨pc', env', fs', wal'⟩ := s'
    simp only at w1 w2 rel; subst w1 w2
    obtain ⟨x, sx, r⟩ := simulate (Steps.flip h.steps) (carries_back (hon := w) (decode := decode) good)
      len c [] _ _ _ _ _ _ _ _ _ _ _ rel (.nil fun _ _ h => congrArg decode h.symm) (fun _ _ => id)
      (.start a b rfl) y t run fin
    exact ⟨x, ⟨w, _, st', sx⟩, r⟩
  follow := by
    rintro i y ⟨w, s', st, len, t, run, fin⟩
    obtain ⟨c, s, st', a, b, w1, w2, rel⟩ := h.started st
    obtain ⟨pc, env, fs, wal⟩ := s
    obtain ⟨pc', env', fs', wal'⟩ := s'
    simp only at w1 w2 rel; subst w1 w2
    obtain ⟨x, sx, r⟩ := simulate (pf := k) (Steps.flip h.steps) (carries_open (hon := w))
      len c [] _ _ _ _ _ _ _ _ _ _ _ rel (.nil fun _ _ h => congrArg decode h.symm) (fun _ _ => id) rfl y t run fin
    exact ⟨x, ⟨w, _, st', sx⟩, r⟩

/-- While the old program cannot get stuck in open runs, neither can the new one. Here `P` is the
new program. -/
theorem unstuck {P Q : Listing} {A : Arrow V → Nat → Nat → Prop} {T : Yields V} {pd pf : Nat → Nat}
    {host : EndToEnd.Env Request Reply} (st : Steps M decode P Q S A T rank rank') :
    ∀ (len c : Nat) (ms : List Nat) (i : Nat) (e : Refine.Env V) (fs : List (Frame V)) (j : Nat)
      (e' : Refine.Env V) (fs' r r' : List (Frame V)) (w w' : Wallet) (R : List V → List V → Prop),
      S c i e fs j e' fs' r r' → Under decode S A T R ms r r' → (∀ x y, T c x y → R x y) → Echo w.history w'.history →
      (values M decode ⟨true, true⟩ host pf Q).Safe ⟨j, e', fs', w'⟩ → ∀ (es : List Mark) (t : State V),
      (values M decode ⟨true, true⟩ host pd P).Steps len ⟨i, e, fs, w⟩ es t →
      ¬ (values M decode ⟨true, true⟩ host pd P).Stuck t := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
  intro c
  induction hr : rank' c using Nat.strongRecOn generalizing c with
  | ind n ih' =>
  subst hr
  intro ms i e fs j e' fs' r r' w w' R s under gives rel safe es t run
  rcases st s with ⟨rowP, rowQ, same, get, get', next⟩ |
    ⟨rowP, rowQ, get, get', arity, arity', ar, start, next⟩ |
    ⟨rowP, rowQ, get, get', arity, arity', width, ar, cp, cq, size, next⟩ | ⟨cp, cq, ar, next⟩ |
    ⟨rowP, rowQ, get, get', rfl, rfl, yields, ar⟩ | ⟨glide, less, ar, next⟩ | ⟨glide, less, ar, next⟩ |
    ⟨glide, less, ar, next⟩ | ⟨glide, less, ar, next⟩
  case right =>
    exact ih' _ less _ rfl ms _ _ _ _ _ _ _ _ w w' _ next under (fun x y => gives x y ∘ ar.2 x y) rel
      (safe.after (.one (glide.step (m := ⟨true, true⟩)))) es t run
  case regainRight site _ _ _ =>
    exact ih' _ less _ rfl ms _ _ _ _ _ _ _ _ w (w'.regain pf site) _ next under (fun x y => gives x y ∘ ar.2 x y) rel
      (safe.after (.one (glide.step (m := ⟨true, true⟩)))) es t run
  case line ok _ _ _ =>
    cases ok with
    | false =>
      obtain ⟨_, _, go, bad⟩ := cq.fails rfl ⟨true, true⟩ host pf fs' w' rfl
      exact (safe _ _ _ go bad).elim
    | true =>
      rcases cp.leave run with ⟨_, _, live⟩ | ⟨env, l, _, x, lt, rest⟩
      · exact live rfl rfl
      · obtain ⟨env', _, x', go⟩ := cq.arrive (free := true) (host := host) (price := pf) (k := fs') (w := w')
        exact ih l lt _ ms _ _ _ _ _ _ _ _ w w' _ (next _ _ x x') under (fun x y => gives x y ∘ ar.2 x y) rel
          (safe.after go) _ _ rest
  case op =>
    cases run with
    | refl =>
      intro stuck
      refine safe 0 [] _ (.refl _) ⟨?_, ?_⟩
      · rintro o ⟨_, _, row, _⟩; cases rowQ.symm.trans row
      · intro _ _ a
        cases a with
        | op row hact got does br hlen =>
          cases Option.some.inj (rowQ.symm.trans row)
          cases Option.some.inj (get'.symm.trans got)
          obtain ⟨_, _, d, _⟩ := does.other (pf := pd) (w' := w) (Eq.symm rel)
          obtain ⟨_, _, next⟩ := next _ (same.symm.trans hact)
          rcases next _ _ ⟨_, _, _, _, _, _, _, does⟩ with ⟨_, no⟩ | ⟨_, _, _, _, m, br1, br2, wide, _⟩
          · cases no.symm.trans br
          cases Option.some.inj (br2.symm.trans br)
          exact stuck.2 _ _ (.op rowP (same.symm.trans hact) get d br1 (hlen.trans wide.symm))
        | call row | ret row | skip row => cases rowQ.symm.trans row
    | cons a run =>
      cases a with
      | op row hact got does br hlen =>
        cases Option.some.inj (rowP.symm.trans row)
        cases Option.some.inj (get.symm.trans got)
        obtain ⟨_, _, next⟩ := next _ hact
        rcases next _ _ ⟨_, _, _, _, _, _, _, does⟩ with ⟨no, _⟩ | ⟨_, _, _, _, m, br1, br2, wide, ar, next⟩
        · cases no.symm.trans br
        cases Option.some.inj (br1.symm.trans br)
        obtain ⟨_, w1, d, rel', _⟩ := does.other (pf := pf) (w' := w') rel
        have one : (values M decode ⟨true, true⟩ host pf Q).step ⟨j, e', fs', w'⟩ _ _ :=
          .op rowQ (same.trans hact) get' d br2 (hlen.trans wide)
        exact ih _ (Nat.lt_succ_self _) _ ms _ _ _ _ _ _ _ _ _ w1 _ (next hlen) under (fun x y => gives x y ∘ ar.2 x y) rel'
          (safe.after (.one one)) _ _ run
      | call row | ret row | skip row => cases rowP.symm.trans row
  case call =>
    cases run with
    | refl => exact not_stuck (L := values M decode ⟨true, true⟩ host pd P) (.call rowP get arity)
    | cons a run =>
      cases a with
      | call row got hlen =>
        cases Option.some.inj (rowP.symm.trans row)
        cases Option.some.inj (get.symm.trans got)
        have one : (values M decode ⟨true, true⟩ host pf Q).step ⟨j, e', fs', w'⟩ _ _ :=
          .call rowQ get' arity'
        exact ih _ (Nat.lt_succ_self _) _ (_ :: ms) _ _ _ _ _ _ _ _ _ w' _ (start _ _)
          (.cons (R' := R) (f' := ⟨j + 1, e'.drop _, _⟩) (l' := fs') (fun outs outs' t =>
            let ⟨len, next⟩ := next outs outs' t
            ⟨len, fun h => let ⟨m', ar, keeps, s⟩ := next h
              ⟨m', ar, fun x y => gives x y ∘ keeps x y, s⟩⟩) under) (fun _ _ => id) rel
          (safe.after (.one one)) _ _ run
      | op row | ret row | skip row => cases rowP.symm.trans row
  case swap res =>
    cases run with
    | refl => exact not_stuck (L := values M decode ⟨true, true⟩ host pd P) (.call rowP get arity)
    | cons a run =>
      cases a with
      | call row got hlen =>
        cases Option.some.inj (rowP.symm.trans row)
        cases Option.some.inj (get.symm.trans got)
        have one : (values M decode ⟨true, true⟩ host pf Q).step ⟨j, e', fs', w'⟩ _ _ :=
          .call rowQ get' arity'
        have safe' := safe.after (.one one)
        cases res with
        | none =>
          obtain ⟨m, u, go, bad⟩ := (cq.never rfl ⟨true, true⟩ host pf _ _ _).2 rfl
          exact (safe' _ _ _ go bad).elim
        | some outs =>
          obtain ⟨_, m, rfl, go⟩ := (cq.returns _ rfl ⟨true, true⟩ host pf ⟨j + 1, _, _⟩ fs' w').arrive
            rfl rfl (by rintro _ rfl; exact (size _ rfl).trans width)
          rcases (cp.returns _ rfl ⟨true, true⟩ host pd _ _ _).split rfl rfl run with
            ⟨_, _, live⟩ | ⟨_, l, rfl, le, rest⟩
          · exact live rfl (by rintro _ rfl; exact size _ rfl)
          · exact ih l (Nat.lt_succ_of_le le) _ ms _ _ _ _ _ _ _ _ _ w' _ (next _ (size _ rfl)) under
              (fun x y => gives x y ∘ ar.2 x y) rel (safe'.after go) _ _ rest
      | op row | ret row | skip row => cases rowP.symm.trans row
  case ret =>
    cases run with
    | refl =>
      cases under with
      | nil => exact fun stuck => stuck.1 _ ⟨_, _, rowP, get, rfl, rfl⟩
      | cons next under =>
        intro stuck
        have width := (next _ _ (gives _ _ yields)).1
        refine safe 0 [] _ (.refl _) ⟨?_, ?_⟩
        · rintro o ⟨_, _, _, _, no, _⟩; cases no
        · intro _ _ a
          cases a with
          | ret row got top hlen =>
            cases Option.some.inj (rowQ.symm.trans row)
            cases Option.some.inj (get'.symm.trans got)
            cases top
            exact stuck.2 _ _ (.ret rowP get rfl (width.mpr hlen))
          | op row | call row | skip row => cases rowQ.symm.trans row
    | cons a run =>
      cases a with
      | ret row got top hlen =>
        cases Option.some.inj (rowP.symm.trans row)
        cases Option.some.inj (get.symm.trans got)
        simp only at top
        subst top
        cases under with
        | @cons _ R' _ _ _ f' _ l' _ _ next under =>
          obtain ⟨width, next⟩ := next _ _ (gives _ _ yields)
          obtain ⟨m', _, gives', next⟩ := next hlen
          have one : (values M decode ⟨true, true⟩ host pf Q).step ⟨j, e', f' :: l', w'⟩ _ _ :=
            .ret rowQ get' rfl (width.mp hlen)
          exact ih _ (Nat.lt_succ_self _) _ _ _ _ _ _ _ _ _ _ _ w' R' next under gives' rel
            (safe.after (.one one)) _ _ run
      | op row | call row | skip row => cases rowP.symm.trans row
  case left =>
    cases run with
    | refl => exact not_stuck (glide.step (m := ⟨true, true⟩))
    | cons a run =>
      obtain ⟨rfl, rfl⟩ := glide.only a
      exact ih _ (Nat.lt_succ_self _) _ ms _ _ _ _ _ _ _ _ _ w' _ next under
        (fun x y => gives x y ∘ ar.2 x y) rel safe _ _ run
  case regainLeft =>
    cases run with
    | refl => exact not_stuck (glide.step (m := ⟨true, true⟩))
    | cons a run =>
      obtain ⟨rfl, rfl⟩ := glide.only a
      exact ih _ (Nat.lt_succ_self _) _ ms _ _ _ _ _ _ _ _ (w.regain pd _) w' _ next under
        (fun x y => gives x y ∘ ar.2 x y) rel safe _ _ run

/-- **The honest half.** -/
theorem Matched.realizes (h : Matched M decode p q k k' S v rank rank') :
    Realizes σ (fun i => Lossless σ i.1.host) (level M decode D k) (level M decode D k') p q where
  realize := by
    rintro i good y ⟨w, s, len, rfl, st, t, run, fin⟩ solvent
    obtain ⟨c, s', st', a, b, w1, w2, rel⟩ := h.start st
    obtain ⟨pc, env, fs, wal⟩ := s
    obtain ⟨pc', env', fs', wal'⟩ := s'
    simp only at w1 w2 rel; subst w1 w2
    obtain ⟨⟨es, o⟩, sx, r⟩ := simulate h.steps (carries_on (hon := true) (decode := decode) good)
      len c [] _ _ _ _ _ _ _ _ _ _ _ rel (.nil fun _ _ => congrArg decode) (fun _ _ => id)
      (.start a b rfl)
      (y.1, some y.2) t run (by rintro _ ⟨⟩; exact fin)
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
    obtain ⟨pc, env, fs, wal⟩ := s
    obtain ⟨pc', env', fs', wal'⟩ := s'
    simp only at w1 w2 rel; subst w1 w2
    exact unstuck (Steps.flip h.steps) len c [] _ _ _ _ _ _ _ _ _ _ _ rel (.nil fun _ _ h => congrArg decode h.symm)
      (fun _ _ => id) rfl (steady _ st') _ _ run

variable (M) in
/-- Every operation of `p` can go on whether gas suffices or not. -/
def Whole (p : Listing) : Prop := ∀ (i lib site : Nat) (args : List Nat)
    (brs : List (Nat × List Nat)) (act : Act V),
  p.rows[i]? = some (.op lib site args brs) → M lib = some act → act.Ready args brs

/-- A real run is an open run. -/
theorem steps_open {hon : Bool} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {len s es t}
    (run : (values M decode ⟨hon, false⟩ host price p).Steps len s es t) :
    (values M decode ⟨hon, true⟩ host price p).Steps len s es t := by
  induction run with
  | refl => exact .refl _
  | cons a _ ih =>
    refine .cons ?_ ih
    cases a with
    | op a b c d e f =>
      refine .op a b c ?_ e f
      cases d with
      | pure h => exact .pure h
      | earn h => exact .earn h
      | paid h => exact .paid (.inl rfl)
      | short h => exact .short (.inl rfl)
      | refund => exact .refund
      | ask h g r => exact .ask h (.inl (g.resolve_right (by simp))) r
    | call a b c => exact .call a b c
    | ret a b c d => exact .ret a b c d
    | skip a => exact .skip a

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
