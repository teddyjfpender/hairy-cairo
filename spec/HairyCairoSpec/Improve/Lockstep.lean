import HairyCairoSpec.Improve.Values

/-!
# Two programs in step

`Paired` relates a configuration of one program to a configuration of the other: statement,
variables and activations. `Move` lists what the two may do next. They run the same operation, call
or return, or one of them makes a silent move or gets a refund alone. A silent move may open a call that the other
program has inlined, or close it. They may also call different functions that compute the same
results. `simulate` is the induction over runs through operations, calls at any depth, recursion
and loops. It leaves open what is said about gas. Everything here is symmetric, so one induction
serves both directions.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Lts Row Listing)

variable {V : Type} {M : Model V} {decode : List V → Ending}

/-! ## Functions without gas and host -/

/-- From `s`, inside one activation, no move shows anything, touches the wallet or leaves the
activation, until it returns results in `R`. If `live`, no path stops before. -/
inductive Quiet (L : Lts (State V) Mark Outcome) (p : Listing) (live : Bool)
    (R : List V → Prop) : State V → Prop
  /-- At the return. -/
  | ret {s args vs} : p.rows[s.pc]? = some (.ret args) → s.env.get args = some vs → R vs →
      Quiet L p live R s
  /-- Before it. -/
  | move {s} : (live = true → ∃ e t, L.step s e t) →
      (∀ e t, L.step s e t → e = [] ∧ t.stack = s.stack ∧ t.wallet = s.wallet) →
      (∀ e t, L.step s e t → Quiet L p live R t) → Quiet L p live R s

/-- The caller `f` after the results `outs`. -/
def back (f : Frame V) (k : List (Frame V)) (w : Wallet) (outs : List V) : State V :=
  ⟨f.pc, f.saved.setAll f.results outs, k, w⟩

/-- A state that can move is not stuck. -/
theorem not_stuck {L : Lts (State V) Mark Outcome} {s e t} (h : L.step s e t) : ¬ L.Stuck s :=
  fun st => st.2 _ _ h

section Quiet

variable {m : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {p : Listing}
  {live : Bool} {R : List V → Prop} {f : Frame V} {k : List (Frame V)} {w : Wallet}

/-- A run from a quiet state is still inside, or has passed the return. -/
theorem Quiet.split {s : State V} (h : Quiet (values M decode m host price p) p live R s)
    (top : s.stack = f :: k) (same : s.wallet = w) {n es t}
    (run : (values M decode m host price p).Steps n s es t) :
    (es = [] ∧ t.stack ≠ [] ∧ (live = true → (∀ outs, R outs → outs.length = f.results.length) →
      ¬ (values M decode m host price p).Stuck t)) ∨
    ∃ outs j, R outs ∧ j ≤ n ∧ (values M decode m host price p).Steps j (back f k w outs) es t := by
  induction h generalizing n es with
  | @ret s args vs row get r =>
    cases run with
    | refl =>
      refine .inl ⟨rfl, by rw [top]; nofun, fun _ len => ?_⟩
      exact not_stuck (L := values M decode m host price p) (.ret row get top (len _ r))
    | cons a run =>
      cases a with
      | ret row' get' top' len =>
        cases Option.some.inj (row.symm.trans row')
        cases Option.some.inj (get.symm.trans get')
        cases top.symm.trans top'
        subst same
        exact .inr ⟨vs, _, r, Nat.le_succ _, by rw [List.nil_append]; exact run⟩
      | _ => simp_all
  | @move s go silent _ ih =>
    cases run with
    | refl =>
      refine .inl ⟨rfl, by rw [top]; nofun, fun l _ => ?_⟩
      obtain ⟨_, _, a⟩ := go l
      exact not_stuck a
    | cons a run =>
      obtain ⟨rfl, st, wal⟩ := silent _ _ a
      rcases ih _ _ a (st.trans top) (wal.trans same) run with x | ⟨outs, j, r, le, run⟩
      · exact .inl (by simpa using x)
      · exact .inr ⟨outs, j, r, Nat.le_succ_of_le le, by simpa using run⟩

/-- A live quiet state reaches the caller. -/
theorem Quiet.arrive {s : State V} (h : Quiet (values M decode m host price p) p true R s)
    (top : s.stack = f :: k) (same : s.wallet = w)
    (len : ∀ outs, R outs → outs.length = f.results.length) :
    ∃ outs n, R outs ∧ (values M decode m host price p).Steps n s [] (back f k w outs) := by
  induction h with
  | @ret s args vs row get r =>
    subst same
    exact ⟨vs, 1, r, .one (m := values M decode m host price p) (.ret row get top (len _ r))⟩
  | @move s go silent _ ih =>
    obtain ⟨e, t, a⟩ := go rfl
    obtain ⟨rfl, st, wal⟩ := silent _ _ a
    obtain ⟨outs, n, r, run⟩ := ih _ _ a (st.trans top) (wal.trans same)
    exact ⟨outs, n + 1, r, by simpa using Lts.Steps.cons a run⟩

end Quiet

variable (M decode) in
/-- The function at `entry` maps the arguments `vs` to `r`, whoever calls it, at every price and
against every host. With `none` no accepted run returns and the reference prover gets stuck. -/
structure Computes (p : Listing) (entry : Nat) (params : List Nat) (vs : List V)
    (r : Option (List V)) : Prop where
  /-- Every accepted run returns `outs`, and the reference run does return. -/
  returns : ∀ outs, r = some outs → ∀ (m : Mode) (host : EndToEnd.Env Request Reply)
    (price : Nat → Nat) (f : Frame V) (k : List (Frame V)) (w : Wallet),
    Quiet (values M decode m host price p) p m.honest (· = outs)
      ⟨entry, .ofList params vs, f :: k, w⟩
  /-- Nothing returns. -/
  never : r = none → ∀ (m : Mode) (host : EndToEnd.Env Request Reply) (price : Nat → Nat)
    (f : Frame V) (k : List (Frame V)) (w : Wallet),
    Quiet (values M decode m host price p) p false (fun _ => False)
      ⟨entry, .ofList params vs, f :: k, w⟩ ∧
    (m.honest = true → ∃ n t, (values M decode m host price p).Steps n
      ⟨entry, .ofList params vs, f :: k, w⟩ [] t ∧ (values M decode m host price p).Stuck t)

/-! ## Matching statements -/

/-- The results that some run can bind on branch `b`. -/
def May (act : Act V) (vs : List V) (b : Nat) (outs : List V) : Prop :=
  ∃ m host price site w e w', Does m host price site act w vs e b outs w'

/-- An operation without gas and host binds only what it accepts. -/
theorem May.accepted {accept : List V → Nat → List V → Prop} {honest : List V → Option (Nat × List V)}
    {sound : ∀ {vs b outs}, honest vs = some (b, outs) → accept vs b outs} {vs : List V} {b : Nat} {outs : List V}
    (may : May (.pure accept honest sound) vs b outs) : accept vs b outs := by
  obtain ⟨m, _, _, _, _, _, _, does⟩ := may
  cases does with
  | pure g =>
    split at g
    · exact sound g
    · exact g

/-- An operation without gas and host that succeeds on `vs` and leaves the prover no choice. -/
def Act.Gives (vs : List V) (b : Nat) (outs : List V) : Act V → Prop
  | .pure accept honest _ => honest vs = some (b, outs) ∧
      ∀ b' outs', accept vs b' outs' → b' = b ∧ outs' = outs
  | _ => False

/-- An operation that accepts only what `run` says leaves no choice. -/
theorem Act.Gives.of_run {run : List V → Option (Nat × List V)} {vs : List V} {b : Nat} {outs : List V}
    (h : run vs = some (b, outs)) :
    Act.Gives vs b outs (.pure (fun vs b outs => run vs = some (b, outs)) run id) :=
  ⟨h, fun _ _ g => by cases h.symm.trans g; exact ⟨rfl, rfl⟩⟩

/-- The program can go on whether gas suffices or not: a withdrawal has both branches, and every
reply has a branch of its shape. -/
def Act.Ready (args : List Nat) (brs : List (Nat × List Nat)) : Act V → Prop
  | .withdraw => ∀ b, b < 2 → ∃ t xs, brs[b]? = some (t, xs) ∧
      ∀ vs : List V, vs.length = args.length → (vs.take 2).length = xs.length
  | .ask request reply => ∀ vs a, (request vs).isSome → a ≠ .garbled →
      ∃ b outs t xs, reply vs a = some (b, outs) ∧ brs[b]? = some (t, xs) ∧ outs.length = xs.length
  | _ => True

variable (M) in
/-- A silent move with one outcome: statement, variables and activations before and after. -/
inductive Glide (p : Listing) : Nat → Refine.Env V → List (Frame V) →
    Nat → Refine.Env V → List (Frame V) → Prop
  /-- A jump. -/
  | skip {i to env k} : p.rows[i]? = some (.skip to) → Glide p i env k to env k
  /-- An operation with a known result, such as `store_temp`. -/
  | pass {i env k lib site args brs b to xs act vs outs} : p.rows[i]? = some (.op lib site args brs) →
      M lib = some act → env.get args = some vs → act.Gives vs b outs → brs[b]? = some (to, xs) →
      outs.length = xs.length → Glide p i env k to ((env.drop args).setAll xs outs) k
  /-- Entering a function. -/
  | call {i env k entry ps args xs vs} : p.rows[i]? = some (.call entry ps args xs) →
      env.get args = some vs → vs.length = ps.length →
      Glide p i env k entry (.ofList ps vs) (⟨i + 1, env.drop args, xs⟩ :: k)
  /-- Returning. -/
  | ret {i env f k args vs} : p.rows[i]? = some (.ret args) → env.get args = some vs →
      vs.length = f.results.length → Glide p i env (f :: k) f.pc (f.saved.setAll f.results vs) k

theorem Glide.step {p : Listing} {i env k j env' k'} (g : Glide M p i env k j env' k') {m : Mode}
    {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {w : Wallet} :
    (values M decode m host price p).step ⟨i, env, k, w⟩ [] ⟨j, env', k', w⟩ := by
  cases g with
  | skip row => exact .skip row
  | pass row hact get gives br len =>
    rename_i act _ _
    cases act with
    | pure accept honest sound =>
      refine .op row hact get (.pure ?_) br len
      split
      · exact gives.1
      · exact sound gives.1
    | _ => exact gives.elim
  | call row get len => exact .call row get len
  | ret row get len => exact .ret row get rfl len

theorem Glide.only {p : Listing} {i env k j env' k'} (g : Glide M p i env k j env' k') {m : Mode}
    {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {w : Wallet} {e t}
    (a : (values M decode m host price p).step ⟨i, env, k, w⟩ e t) :
    e = [] ∧ t = ⟨j, env', k', w⟩ := by
  cases g with
  | skip row => exact a.at_skip row
  | pass row hact get gives br len =>
    rename_i act _ _
    cases act with
    | pure accept honest sound =>
      obtain ⟨rfl, _, _, _, _, ok, _, br', _, rfl⟩ := a.at_pure (sound := sound) row get hact
      obtain ⟨rfl, rfl⟩ := gives.2 _ _ ok
      cases br.symm.trans br'
      exact ⟨rfl, rfl⟩
    | _ => exact gives.elim
  | call row get len => exact a.at_call row get
  | ret row get len =>
    obtain ⟨_, _, top, _, rfl, rfl⟩ := a.at_ret row get
    cases top
    exact ⟨rfl, rfl⟩

theorem Glide.live {p : Listing} {i env k j env' k'} (g : Glide M p i env k j env' k') {m : Mode}
    {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {w : Wallet} {o : Outcome} :
    ¬ (values M decode m host price p).final ⟨i, env, k, w⟩ o :=
  fun fin => (values M decode m host price p).halted fin g.step

variable (M) in
/-- A refund that only one program makes: before, its site, and after. -/
inductive Regain (p : Listing) (i : Nat) (env : Refine.Env V) : Nat → Nat → Refine.Env V → Prop
  /-- The price of the site comes back, and the operands stay. -/
  | mk {lib site args to xs vs} : p.rows[i]? = some (.op lib site args [(to, xs)]) →
      M lib = some .refund → env.get args = some vs → vs.length = xs.length →
      Regain p i env site to ((env.drop args).setAll xs vs)

/-- The wallet after a refund at `site`. -/
def Wallet.regain (w : Wallet) (price : Nat → Nat) (site : Nat) : Wallet :=
  { w with gas := w.gas + price site }

theorem Regain.step {p : Listing} {i env site j env'} (g : Regain M p i env site j env') {m : Mode}
    {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {k : List (Frame V)} {w : Wallet} :
    (values M decode m host price p).step ⟨i, env, k, w⟩ [] ⟨j, env', k, w.regain price site⟩ := by
  obtain ⟨row, act, get, len⟩ := g
  exact .op (b := 0) row act get .refund rfl len

theorem Regain.only {p : Listing} {i env site j env'} (g : Regain M p i env site j env') {m : Mode}
    {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {k : List (Frame V)} {w : Wallet} {e t}
    (a : (values M decode m host price p).step ⟨i, env, k, w⟩ e t) :
    e = [] ∧ t = ⟨j, env', k, w.regain price site⟩ := by
  obtain ⟨row, act, get, len⟩ := g
  obtain ⟨_, _, _, _, _, _, act', does, br, _, rfl⟩ := a.at_op row get
  cases act.symm.trans act'
  cases does; cases br
  exact ⟨rfl, rfl⟩

/-! ## Several silent moves -/

/-- Silent moves until a state in `E`. If `live`, nothing stops them before. -/
inductive Span (L : Lts (State V) Mark Outcome) (live : Bool) (E : State V → Prop) : State V → Prop
  /-- Arrived. -/
  | here {s} : E s → Span L live E s
  /-- Not yet. -/
  | move {s} : (∀ o, ¬ L.final s o) → (live = true → ∃ e t, L.step s e t) →
      (∀ e t, L.step s e t → e = []) → (∀ e t, L.step s e t → Span L live E t) → Span L live E s

section Span

variable {L : Lts (State V) Mark Outcome} {live : Bool} {E : State V → Prop}

/-- A run is still on the way, or has arrived before. -/
theorem Span.split {s : State V} (h : Span L live E s) {n es t} (run : L.Steps n s es t) :
    (es = [] ∧ (∀ o, ¬ L.final t o) ∧ (live = true → ¬ L.Stuck t)) ∨
      ∃ u j, E u ∧ j ≤ n ∧ L.Steps j u es t := by
  induction h generalizing n es with
  | here e => exact .inr ⟨_, n, e, Nat.le_refl _, run⟩
  | move stay go silent _ ih =>
    cases run with
    | refl => exact .inl ⟨rfl, stay, fun l => let ⟨_, _, a⟩ := go l; not_stuck a⟩
    | cons a run =>
      obtain rfl := silent _ _ a
      rcases ih _ _ a run with x | ⟨u, j, e, le, run⟩
      · exact .inl (by simpa using x)
      · exact .inr ⟨u, j, e, Nat.le_succ_of_le le, by simpa using run⟩

/-- The same from a state that has not arrived, so the rest is shorter. -/
theorem Span.leave {s : State V} (h : Span L live E s) (no : ¬ E s) {n es t} (run : L.Steps n s es t) :
    (es = [] ∧ (∀ o, ¬ L.final t o) ∧ (live = true → ¬ L.Stuck t)) ∨
      ∃ u j, E u ∧ j < n ∧ L.Steps j u es t := by
  cases h with
  | here e => exact (no e).elim
  | move stay go silent next =>
    cases run with
    | refl => exact .inl ⟨rfl, stay, fun l => let ⟨_, _, a⟩ := go l; not_stuck a⟩
    | cons a run =>
      obtain rfl := silent _ _ a
      rcases (next _ _ a).split run with x | ⟨u, j, e, le, run⟩
      · exact .inl (by simpa using x)
      · exact .inr ⟨u, j, e, Nat.lt_succ_of_le le, by simpa using run⟩

/-- A live span arrives. -/
theorem Span.arrive {s : State V} (h : Span L true E s) : ∃ u n, E u ∧ L.Steps n s [] u := by
  induction h with
  | here e => exact ⟨_, 0, e, .refl _⟩
  | move _ go silent _ ih =>
    obtain ⟨e, t, a⟩ := go rfl
    obtain rfl := silent _ _ a
    obtain ⟨u, n, e, run⟩ := ih _ _ a
    exact ⟨u, n + 1, e, by simpa using Lts.Steps.cons a run⟩

end Span

variable (M decode) in
/-- From statement `i` with the variables `e`, `p` goes to statement `to` in silence and has
variables in `T` there. If not `ok`, it never arrives and the reference prover gets stuck. -/
structure Crosses (p : Listing) (i : Nat) (e : Refine.Env V) (ok : Bool) (to : Nat)
    (T : Refine.Env V → Prop) : Prop where
  /-- There is at least one move. -/
  moves : i ≠ to
  /-- Every run stays on the way. -/
  span : ∀ (m : Mode) (host : EndToEnd.Env Request Reply) (price : Nat → Nat) (k : List (Frame V))
    (w : Wallet), Span (values M decode m host price p) (m.honest && ok)
      (fun t => ok = true ∧ t.pc = to ∧ t.stack = k ∧ t.wallet = w ∧ T t.env) ⟨i, e, k, w⟩
  /-- Without `ok` the reference prover fails. -/
  fails : ok = false → ∀ (m : Mode) (host : EndToEnd.Env Request Reply) (price : Nat → Nat)
    (k : List (Frame V)) (w : Wallet), m.honest = true → ∃ n t,
      (values M decode m host price p).Steps n ⟨i, e, k, w⟩ [] t ∧
        (values M decode m host price p).Stuck t

theorem Crosses.leave {p : Listing} {i : Nat} {e : Refine.Env V} {ok : Bool} {to : Nat}
    {T : Refine.Env V → Prop} (h : Crosses M decode p i e ok to T) {m : Mode}
    {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {k : List (Frame V)} {w : Wallet} {n es t}
    (run : (values M decode m host price p).Steps n ⟨i, e, k, w⟩ es t) :
    (es = [] ∧ (∀ o, ¬ (values M decode m host price p).final t o) ∧
      (m.honest = true → ok = true → ¬ (values M decode m host price p).Stuck t)) ∨
    ∃ env j, ok = true ∧ T env ∧ j < n ∧
      (values M decode m host price p).Steps j ⟨to, env, k, w⟩ es t := by
  rcases (h.span m host price k w).leave (fun x => h.moves x.2.1) run with ⟨a, b, c⟩ |
    ⟨⟨_, env, _, _⟩, j, ⟨ok, rfl, rfl, rfl, x⟩, lt, run⟩
  · exact .inl ⟨a, b, fun x y => c (by simp [x, y])⟩
  · exact .inr ⟨env, j, ok, x, lt, run⟩

theorem Crosses.arrive {p : Listing} {i : Nat} {e : Refine.Env V} {to : Nat}
    {T : Refine.Env V → Prop} (h : Crosses M decode p i e true to T) {free : Bool}
    {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {k : List (Frame V)} {w : Wallet} :
    ∃ env n, T env ∧ (values M decode ⟨true, free⟩ host price p).Steps n ⟨i, e, k, w⟩ []
      ⟨to, env, k, w⟩ := by
  obtain ⟨⟨_, env, _, _⟩, n, ⟨_, rfl, rfl, rfl, x⟩, run⟩ := (h.span ⟨true, free⟩ host price k w).arrive
  exact ⟨env, n, x, run⟩

/-- `S c i env k j env' k' r r'`: at node `c`, one program stands at `i` and the other at `j`. The
activations below the shared part are `r` and `r'`. What lies above them in `k` and `k'` belongs to
calls that only one side has opened. -/
abbrev Paired (V : Type) := Nat → Nat → Refine.Env V → List (Frame V) →
  Nat → Refine.Env V → List (Frame V) → List (Frame V) → List (Frame V) → Prop

/-- What a move between two nodes asks of an accounting of gas. -/
inductive Arrow (V : Type) where
  /-- The same operation at these two sites, on branch `b`. -/
  | op (act : Act V) (site site' b : Nat)
  /-- The same call. It resumes at this node. -/
  | call (resume : Nat)
  /-- Nothing is paid or earned. -/
  | free
  /-- A refund at this site by the second program alone, or by the first. -/
  | regain (second : Bool) (site : Nat)
  /-- A return of both programs. -/
  | ret

/-- Another pair seen from the other side. -/
def Paired.flip (S : Paired V) : Paired V := fun c i e k j e' k' r r' => S c j e' k' i e k r' r

/-- The same arrow seen from the other side. -/
def Arrow.flip : Arrow V → Arrow V
  | .op act s s' b => .op act s' s b
  | .regain second s => .regain (!second) s
  | a => a

/-- What the two programs may return from the activation of a node. -/
abbrev Yields (V : Type) := Nat → List V → List V → Prop

/-- `A` allows the move, and the activation returns nothing new after it. -/
def Along (A : Arrow V → Nat → Nat → Prop) (T : Yields V) (a : Arrow V) (c m : Nat) : Prop :=
  A a c m ∧ ∀ vs vs', T m vs vs' → T c vs vs'

variable (M decode) in
/-- What the two programs may do next from paired configurations. `A` holds of every move. `T`
says which results the activation of a node can return. `rank` and `rank'` count how long either side
can still move alone. -/
inductive Move (P Q : Listing) (S : Paired V) (A : Arrow V → Nat → Nat → Prop) (T : Yields V)
    (rank rank' : Nat → Nat) (c i : Nat) (e : Refine.Env V) (k : List (Frame V)) (j : Nat)
    (e' : Refine.Env V) (k' r r' : List (Frame V)) : Prop
  /-- Operations with the same meaning on the same values. -/
  | op {lib lib' site site' args args' brs brs' vs} : P.rows[i]? = some (.op lib site args brs) →
      Q.rows[j]? = some (.op lib' site' args' brs') → M lib' = M lib →
      e.get args = some vs → e'.get args' = some vs →
      (∀ act, M lib = some act → act.Ready args brs ∧ act.Ready args' brs' ∧
        ∀ b outs, May act vs b outs → (brs[b]? = none ∧ brs'[b]? = none) ∨
          ∃ t xs t' xs' m, brs[b]? = some (t, xs) ∧ brs'[b]? = some (t', xs') ∧
            xs.length = xs'.length ∧ Along A T (.op act site site' b) c m ∧
            (outs.length = xs.length → S m t ((e.drop args).setAll xs outs) k
              t' ((e'.drop args').setAll xs' outs) k' r r')) →
      Move P Q S A T rank rank' c i e k j e' k' r r'
  /-- A call of each program. The functions start in a pair of configurations. For all results
  that they can return, the callers go on in a pair. -/
  | call {entry entry' ps ps' args args' xs xs' vs vs' a m} :
      P.rows[i]? = some (.call entry ps args xs) → Q.rows[j]? = some (.call entry' ps' args' xs') →
      e.get args = some vs → e'.get args' = some vs' → vs.length = ps.length →
      vs'.length = ps'.length → A (.call m) c a →
      (∀ K K', S a entry (.ofList ps vs) K entry' (.ofList ps' vs') K' K K') →
      (∀ outs outs', T a outs outs' → (outs.length = xs.length ↔ outs'.length = xs'.length) ∧
        (outs.length = xs.length → ∃ m', A .free m m' ∧ (∀ x y, T m' x y → T c x y) ∧
          S m' (i + 1) ((e.drop args).setAll xs outs) k
            (j + 1) ((e'.drop args').setAll xs' outs') k' r r')) →
      Move P Q S A T rank rank' c i e k j e' k' r r'
  /-- Calls of functions with the same results on these arguments. -/
  | swap {entry entry' ps ps' args args' xs xs' vs m res} :
      P.rows[i]? = some (.call entry ps args xs) → Q.rows[j]? = some (.call entry' ps' args' xs') →
      e.get args = some vs → e'.get args' = some vs → vs.length = ps.length → vs.length = ps'.length →
      xs.length = xs'.length → Along A T .free c m →
      Computes M decode P entry ps vs res → Computes M decode Q entry' ps' vs res →
      (∀ outs, res = some outs → outs.length = xs.length) →
      (∀ outs, outs.length = xs.length → S m (i + 1) ((e.drop args).setAll xs outs) k
        (j + 1) ((e'.drop args').setAll xs' outs) k' r r') →
      Move P Q S A T rank rank' c i e k j e' k' r r'
  /-- Straight lines with the same outcome. -/
  | line {i2 j2 ok E E' m} : Crosses M decode P i e ok i2 E → Crosses M decode Q j e' ok j2 E' →
      Along A T .free c m → (∀ e2 e2', E e2 → E' e2' → S m i2 e2 k j2 e2' k' r r') →
      Move P Q S A T rank rank' c i e k j e' k' r r'
  /-- Both return to callers that both programs have. -/
  | ret {args args' vs vs'} : P.rows[i]? = some (.ret args) → Q.rows[j]? = some (.ret args') →
      e.get args = some vs → e'.get args' = some vs' → k = r → k' = r' → T c vs vs' → A .ret c c →
      Move P Q S A T rank rank' c i e k j e' k' r r'
  /-- The first program moves alone. -/
  | left {i2 e2 k2 m} : Glide M P i e k i2 e2 k2 → rank m < rank c → Along A T .free c m →
      S m i2 e2 k2 j e' k' r r' → Move P Q S A T rank rank' c i e k j e' k' r r'
  /-- The second program moves alone. -/
  | right {j2 e2 k2 m} : Glide M Q j e' k' j2 e2 k2 → rank' m < rank' c → Along A T .free c m →
      S m i e k j2 e2 k2 r r' → Move P Q S A T rank rank' c i e k j e' k' r r'
  /-- The first program gets a refund alone. -/
  | regainLeft {site i2 e2 m} : Regain M P i e site i2 e2 → rank m < rank c →
      Along A T (.regain false site) c m → S m i2 e2 k j e' k' r r' →
      Move P Q S A T rank rank' c i e k j e' k' r r'
  /-- The second program gets a refund alone. -/
  | regainRight {site j2 e2 m} : Regain M Q j e' site j2 e2 → rank' m < rank' c →
      Along A T (.regain true site) c m → S m i e k j2 e2 k' r r' →
      Move P Q S A T rank rank' c i e k j e' k' r r'

variable (M decode) in
/-- Every paired configuration has a move. -/
def Steps (P Q : Listing) (S : Paired V) (A : Arrow V → Nat → Nat → Prop) (T : Yields V)
    (rank rank' : Nat → Nat) : Prop := ∀ {c i e k j e' k' r r'}, S c i e k j e' k' r r' →
  Move M decode P Q S A T rank rank' c i e k j e' k' r r'

theorem Steps.flip {P Q : Listing} {S : Paired V} {A : Arrow V → Nat → Nat → Prop} {T : Yields V}
    {rank rank' : Nat → Nat} (h : Steps M decode P Q S A T rank rank') :
    Steps M decode Q P S.flip (fun a => A a.flip) (fun c x y => T c y x) rank' rank := by
  intro c i e k j e' k' r r' s
  cases h (show S c j e' k' i e k r' r from s) with
  | op a b same g g' f =>
    refine .op b a same.symm g' g fun act hact => ?_
    obtain ⟨x, y, z⟩ := f act (same ▸ hact)
    refine ⟨y, x, fun b outs may => ?_⟩
    rcases z b outs may with ⟨n, n'⟩ | ⟨t, xs, t', xs', m, br, br', len, ar, f⟩
    · exact .inl ⟨n', n⟩
    · exact .inr ⟨t', xs', t, xs, m, br', br, len.symm, ⟨ar.1, fun x y => ar.2 y x⟩,
        fun h => f (h.trans len.symm)⟩
  | call a b g g' l l' ar f f' =>
    refine .call b a g' g l' l ar (fun K K' => f K' K) fun outs outs' t => ?_
    obtain ⟨len, next⟩ := f' outs' outs t
    exact ⟨len.symm, fun h => let ⟨m', ar, keeps, s⟩ := next (len.mpr h)
      ⟨m', ar, fun x y => keeps y x, s⟩⟩
  | swap a b g g' l l' x ar p q len f =>
    exact .swap b a g' g l' l x.symm ⟨ar.1, fun x y => ar.2 y x⟩ q p (fun o h => (len o h).trans x) fun outs h =>
      f outs (h.trans x.symm)
  | line a b ar f => exact .line b a ⟨ar.1, fun x y => ar.2 y x⟩ fun x y h g => f y x g h
  | ret a b g g' x y t ar => exact .ret b a g' g y x t ar
  | left a b ar f => exact .right a b ⟨ar.1, fun x y => ar.2 y x⟩ f
  | right a b ar f => exact .left a b ⟨ar.1, fun x y => ar.2 y x⟩ f
  | regainLeft a b ar f => exact .regainRight a b ⟨ar.1, fun x y => ar.2 y x⟩ f
  | regainRight a b ar f => exact .regainLeft a b ⟨ar.1, fun x y => ar.2 y x⟩ f

/-- The suspended callers that both programs have, with the nodes where they resume. `R` is what the
running activation can return to them. -/
inductive Under (decode : List V → Ending) (S : Paired V) (A : Arrow V → Nat → Nat → Prop) (T : Yields V) :
    (List V → List V → Prop) → List Nat → List (Frame V) → List (Frame V) → Prop
  /-- None. Entry points end in the same way. -/
  | nil {R} : (∀ x y, R x y → decode x = decode y) → Under decode S A T R [] [] []
  /-- One caller, with the calls that only one side has opened below it. -/
  | cons {R R' m ms f f' l l' r r'} : (∀ outs outs', R outs outs' →
      (outs.length = f.results.length ↔ outs'.length = f'.results.length) ∧
        (outs.length = f.results.length → ∃ m', A .free m m' ∧ (∀ x y, T m' x y → R' x y) ∧
          S m' f.pc (f.saved.setAll f.results outs) l f'.pc (f'.saved.setAll f'.results outs') l' r r')) →
      Under decode S A T R' ms r r' → Under decode S A T R (m :: ms) (f :: l) (f' :: l')

/-! ## The induction -/

/-- `W c ms wd wf` relates the wallets of the driver, whose run is given, and the follower, whose
run is built, at node `c` under callers that resume at `ms`. `Rel follower driver` relates what
they show. -/
structure Carries (F : Lts (State V) Mark Outcome) (md mf : Mode)
    (host : EndToEnd.Env Request Reply) (pd pf : Nat → Nat) (Q : Listing)
    (A : Arrow V → Nat → Nat → Prop) (W : Nat → List Nat → Wallet → Wallet → Prop)
    (Rel : Seen → Seen → Prop) : Prop where
  /-- Unfinished runs without marks. -/
  cut : Rel ([], none) ([], none)
  /-- Finished runs. -/
  stop {c e wd wf} : A .ret c c → W c [] wd wf → Rel ([], some ⟨e, wf.gas⟩) ([], some ⟨e, wd.gas⟩)
  /-- An operation of the driver: the follower does the same, or its run already explains
  whatever the driver goes on to show. -/
  op {c m ms j env k lib site site' args brs act vs e b outs wd wd' wf} :
    Q.rows[j]? = some (.op lib site' args brs) → M lib = some act → act.Ready args brs →
    env.get args = some vs → W c ms wd wf → Does md host pd site act wd vs e b outs wd' →
    A (.op act site site' b) c m →
    (∃ e' wf', Does mf host pf site' act wf vs e' b outs wf' ∧ W m ms wd' wf' ∧
      ∀ x y : Seen, Rel x y → Rel (e' ++ x.1, x.2) (e ++ y.1, y.2)) ∨
    ∃ x, Shows F ⟨j, env, k, wf⟩ x ∧ ∀ y : Seen, Rel x (e ++ y.1, y.2)
  /-- Entering a function. -/
  call {c a m ms wd wf} : A (.call m) c a → W c ms wd wf → W a (m :: ms) wd wf
  /-- Moves that neither pay nor earn. -/
  free {c m ms wd wf} : A .free c m → W c ms wd wf → W m ms wd wf
  /-- A refund of the driver alone. -/
  regainLeft {c m ms wd wf site} : A (.regain false site) c m → W c ms wd wf →
    W m ms (wd.regain pd site) wf
  /-- A refund of the follower alone. -/
  regainRight {c m ms wd wf site} : A (.regain true site) c m → W c ms wd wf →
    W m ms wd (wf.regain pf site)
  /-- Returning. -/
  ret {c m ms wd wf} : A .ret c c → W c (m :: ms) wd wf → W m ms wd wf

theorem Shows.after {L : Lts (State V) Mark Outcome} {n s e t} {x : Seen} (run : L.Steps n s e t)
    (h : Shows L t x) : Shows L s (e ++ x.1, x.2) :=
  let ⟨m, u, run', fin⟩ := h
  ⟨n + m, u, run.trans run', fin⟩

variable {P Q : Listing} {S : Paired V} {A : Arrow V → Nat → Nat → Prop} {T : Yields V}
  {rank rank' : Nat → Nat} {hon fd ff : Bool} {host : EndToEnd.Env Request Reply} {pd pf : Nat → Nat}
  {W : Nat → List Nat → Wallet → Wallet → Prop} {Rel : Seen → Seen → Prop}

variable (decode S A T W) in
/-- Two configurations that are paired at node `c`, under callers that are paired too, with wallets that `W` relates. -/
inductive Meets (c : Nat) : State V → State V → Prop
  /-- `R` is what the activation of `c` may return to the callers. -/
  | mk {ms i e k j e' k' r r' wd wf} {R : List V → List V → Prop} : S c i e k j e' k' r r' →
      Under decode S A T R ms r r' → (∀ x y, T c x y → R x y) → W c ms wd wf → Meets c ⟨i, e, k, wd⟩ ⟨j, e', k', wf⟩

/-- Two entry points have no callers. -/
theorem Meets.entry {c : Nat} {s s' : State V} (rel : S c s.pc s.env s.stack s'.pc s'.env s'.stack [] [])
    (ends : ∀ x y, T c x y → decode x = decode y) (w : W c [] s.wallet s'.wallet) : Meets decode S A T W c s s' :=
  .mk rel (.nil ends) (fun _ _ => id) w

variable (V hon fd ff host pd pf W) in
/-- Whatever the follower does at an operation, the driver can do something with the same results. -/
def Answers : Prop := ∀ {act : Act V} {site site' vs b outs c ms wd wf e wf'}, W c ms wd wf →
  Does ⟨hon, ff⟩ host pf site' act wf vs e b outs wf' → ∃ e' wd', Does ⟨hon, fd⟩ host pd site act wd vs e' b outs wd'

/-- **The next move of a pair.** A run of the driver may still be inside the move. Or some run of the follower explains
all that the driver can go on to show. Otherwise both programs come to a pair again, and either the rest of the run is
shorter, or only the follower has moved, which its rank bounds. -/
theorem Meets.advance (st : Steps M decode P Q S A T rank rank')
    (h : Carries (M := M) (values M decode ⟨hon, ff⟩ host pf Q) ⟨hon, fd⟩ ⟨hon, ff⟩ host pd pf Q A W Rel)
    {c len : Nat} {s s' t : State V} {es : List Mark} (meets : Meets decode S A T W c s s')
    (run : (values M decode ⟨hon, fd⟩ host pd P).Steps len s es t) :
    (es = [] ∧
      (∀ o, (values M decode ⟨hon, fd⟩ host pd P).final t o →
        ∃ o', (values M decode ⟨hon, ff⟩ host pf Q).final s' o' ∧ Rel ([], some o') ([], some o)) ∧
      (hon = true → Answers V hon fd ff host pd pf W → (values M decode ⟨hon, ff⟩ host pf Q).Safe s' →
        ¬ (values M decode ⟨hon, fd⟩ host pd P).Stuck t)) ∨
    (∃ x, Shows (values M decode ⟨hon, ff⟩ host pf Q) s' x ∧ ∀ o, Rel x (es, o)) ∨
    ∃ c' u u' l n e e' es', (l < len ∨ l = len ∧ rank' c' < rank' c) ∧ Meets decode S A T W c' u u' ∧
      (values M decode ⟨hon, fd⟩ host pd P).Steps l u es' t ∧ (values M decode ⟨hon, ff⟩ host pf Q).Steps n s' e' u' ∧
      es = e ++ es' ∧ ∀ x y : Seen, Rel x y → Rel (e' ++ x.1, x.2) (e ++ y.1, y.2) := by
  obtain ⟨s, under, gives, rel⟩ := meets
  rcases st s with ⟨rowP, rowQ, same, get, get', next⟩ |
    ⟨rowP, rowQ, get, get', arity, arity', ar, start, next⟩ |
    ⟨rowP, rowQ, get, get', arity, arity', width, ar, cp, cq, size, next⟩ | ⟨cp, cq, ar, next⟩ |
    ⟨rowP, rowQ, get, get', rfl, rfl, yields, ar⟩ | ⟨glide, less, ar, next⟩ | ⟨glide, less, ar, next⟩ |
    ⟨glide, less, ar, next⟩ | ⟨glide, less, ar, next⟩
  -- A silent move of the follower uses nothing of the given run.
  case right =>
    exact .inr (.inr ⟨_, _, _, _, _, [], _, _, .inr ⟨rfl, less⟩, .mk next under (fun x y => gives x y ∘ ar.2 x y)
      (h.free ar.1 rel), run, .one glide.step, rfl, fun _ _ => id⟩)
  case regainRight =>
    exact .inr (.inr ⟨_, _, _, _, _, [], _, _, .inr ⟨rfl, less⟩, .mk next under (fun x y => gives x y ∘ ar.2 x y)
      (h.regainRight ar.1 rel), run, .one glide.step, rfl, fun _ _ => id⟩)
  case line ok _ _ _ =>
    rcases cp.leave run with ⟨rfl, no, live⟩ | ⟨env, l, rfl, x, lt, rest⟩
    · refine .inl ⟨rfl, fun o fin => (no o fin).elim, fun yes _ safe => live yes ?_⟩
      cases ok with
      | true => rfl
      | false =>
        obtain ⟨_, _, go, bad⟩ := cq.fails rfl ⟨hon, ff⟩ host pf _ _ yes
        exact (safe _ _ _ go bad).elim
    · obtain ⟨env', n, x', go⟩ := cq.arrive (free := ff) (host := host) (price := pf)
      exact .inr (.inr ⟨_, _, _, _, _, [], _, _, .inl lt, .mk (next _ _ x x') under (fun x y => gives x y ∘ ar.2 x y)
        (h.free ar.1 rel), rest, steps_any go, rfl, fun _ _ => id⟩)
  all_goals cases run with
    | refl => ?_
    | @cons len _ m u es _ a run => ?_
  case op.refl =>
    refine .inl ⟨rfl, fun o ⟨_, _, row, _⟩ => (by cases rowP.symm.trans row), fun _ answers safe stuck => ?_⟩
    refine safe 0 [] _ (.refl _) ⟨fun o ⟨_, _, row, _⟩ => (by cases rowQ.symm.trans row), fun _ _ a => ?_⟩
    obtain ⟨_, _, _, _, _, _, hact, does, br, hlen, rfl⟩ := Step.at_op a rowQ get'
    obtain ⟨_, _, d⟩ := answers rel does
    obtain ⟨_, _, next⟩ := next _ (same.symm.trans hact)
    rcases next _ _ ⟨_, _, _, _, _, _, _, does⟩ with ⟨_, no⟩ | ⟨_, _, _, _, m, br1, br2, wide, _⟩
    · cases no.symm.trans br
    cases br2.symm.trans br
    exact stuck.2 _ _ (.op rowP (same.symm.trans hact) get d br1 (hlen.trans wide.symm))
  case op.cons =>
    obtain ⟨_, _, _, _, _, _, hact, does, br, hlen, rfl⟩ := Step.at_op a rowP get
    obtain ⟨_, ready, next⟩ := next _ hact
    rcases next _ _ ⟨_, _, _, _, _, _, _, does⟩ with ⟨no, _⟩ | ⟨_, _, _, _, m, br1, br2, width, ar, next⟩
    · cases no.symm.trans br
    cases br1.symm.trans br
    rcases h.op rowQ (same.trans hact) ready get' rel does ar.1 with ⟨_, wf', does', rel', ok⟩ | ⟨x, sx, ok⟩
    · exact .inr (.inr ⟨_, _, _, _, _, _, _, _, .inl (Nat.lt_succ_self _),
        .mk (next hlen) under (fun x y => gives x y ∘ ar.2 x y) rel', run,
        .one (.op rowQ (same.trans hact) get' does' br2 (hlen.trans width)), rfl, ok⟩)
    · exact .inr (.inl ⟨x, sx, fun o => ok (_, o)⟩)
  case call.refl | swap.refl =>
    exact .inl ⟨rfl, fun _ fin => ((values ..).halted fin (.call rowP get arity)).elim, fun _ _ _ =>
      not_stuck (L := values ..) (.call rowP get arity)⟩
  case call.cons =>
    obtain ⟨rfl, rfl⟩ := Step.at_call a rowP get
    exact .inr (.inr ⟨_, _, _, _, _, [], _, _, .inl (Nat.lt_succ_self _), .mk (start _ _)
      (.cons (fun outs outs' t => let ⟨len, next⟩ := next outs outs' t
        ⟨len, fun h => let ⟨m', ar, keeps, s⟩ := next h
          ⟨m', ar, fun x y => gives x y ∘ keeps x y, s⟩⟩) under) (fun _ _ => id) (h.call ar rel), run,
      .one (.call rowQ get' arity'), rfl, fun _ _ => id⟩)
  case swap.cons res =>
    obtain ⟨rfl, rfl⟩ := Step.at_call a rowP get
    have enter {k w} : (values M decode ⟨hon, ff⟩ host pf Q).step ⟨_, _, k, w⟩ _ _ := .call rowQ get' arity'
    have busy {t : State V} (no : t.stack ≠ []) o : ¬ (values M decode ⟨hon, fd⟩ host pd P).final t o :=
      fun ⟨_, _, _, _, empty, _⟩ => no empty
    cases res with
    | none =>
      rcases (cp.never rfl _ _ _ _ _ _).1.split rfl rfl run with ⟨rfl, inside, _⟩ | ⟨_, _, no, _⟩
      · refine .inl ⟨rfl, fun o fin => (busy inside o fin).elim, fun yes _ safe => ?_⟩
        obtain ⟨_, _, go, bad⟩ := (cq.never rfl ⟨hon, ff⟩ host pf _ _ _).2 yes
        exact (safe.after (.one enter) _ _ _ go bad).elim
      · exact no.elim
    | some outs =>
      rcases (cp.returns outs rfl _ _ _ _ _ _).split rfl rfl run with ⟨rfl, inside, live⟩ | ⟨_, l, rfl, le, rest⟩
      · exact .inl ⟨rfl, fun o fin => (busy inside o fin).elim, fun yes _ _ =>
          live yes (by rintro _ rfl; exact size _ rfl)⟩
      · obtain ⟨_, m, rfl, go⟩ := (cq.returns _ rfl ⟨true, ff⟩ host pf ⟨_, _, _⟩ _ _).arrive
          rfl rfl (by rintro _ rfl; exact (size _ rfl).trans width)
        exact .inr (.inr ⟨_, _, _, _, _, [], _, _, .inl (Nat.lt_succ_of_le le),
          .mk (next _ (size _ rfl)) under (fun x y => gives x y ∘ ar.2 x y) (h.free ar.1 rel), rest,
          .cons enter (steps_any go), rfl, fun _ _ => id⟩)
  case ret.refl =>
    refine .inl ⟨rfl, ?_, fun _ _ safe stuck => ?_⟩
    · rintro o ⟨_, _, row, got, none, rfl⟩
      cases rowP.symm.trans row; cases get.symm.trans got
      cases none
      cases under with
      | nil same => exact ⟨_, ⟨_, _, rowQ, get', rfl, rfl⟩, same _ _ (gives _ _ yields) ▸ h.stop ar rel⟩
    · cases under with
      | nil => exact stuck.1 _ ⟨_, _, rowP, get, rfl, rfl⟩
      | cons next =>
        have width := (next _ _ (gives _ _ yields)).1
        refine safe 0 [] _ (.refl _) ⟨fun o ⟨_, _, _, _, no, _⟩ => (by cases no), fun _ _ a => ?_⟩
        obtain ⟨_, _, top, hlen, _⟩ := Step.at_ret a rowQ get'
        cases top
        exact stuck.2 _ _ (.ret rowP get rfl (width.mpr hlen))
  case ret.cons =>
    obtain ⟨_, _, rfl, hlen, rfl, rfl⟩ := Step.at_ret a rowP get
    cases under with
    | cons next under =>
      obtain ⟨width, next⟩ := next _ _ (gives _ _ yields)
      obtain ⟨m', free, gives', next⟩ := next hlen
      exact .inr (.inr ⟨_, _, _, _, _, [], _, _, .inl (Nat.lt_succ_self _),
        .mk next under gives' (h.free free (h.ret ar rel)), run, .one (.ret rowQ get' rfl (width.mp hlen)), rfl,
        fun _ _ => id⟩)
  case left.refl | regainLeft.refl =>
    exact .inl ⟨rfl, fun _ fin => ((values ..).halted fin glide.step).elim, fun _ _ _ => not_stuck glide.step⟩
  case left.cons =>
    obtain ⟨rfl, rfl⟩ := glide.only a
    exact .inr (.inr ⟨_, _, _, _, _, [], _, _, .inl (Nat.lt_succ_self _), .mk next under
      (fun x y => gives x y ∘ ar.2 x y) (h.free ar.1 rel), run, .refl _, rfl, fun _ _ => id⟩)
  case regainLeft.cons =>
    obtain ⟨rfl, rfl⟩ := glide.only a
    exact .inr (.inr ⟨_, _, _, _, _, [], _, _, .inl (Nat.lt_succ_self _), .mk next under
      (fun x y => gives x y ∘ ar.2 x y) (h.regainLeft ar.1 rel), run, .refl _, rfl, fun _ _ => id⟩)

/-- **Every run of the driver is explained by a run of the follower.** Neither program needs to
make progress, and the driver may use any witness its mode allows. -/
theorem simulate (st : Steps M decode P Q S A T rank rank')
    (h : Carries (M := M) (values M decode ⟨hon, ff⟩ host pf Q) ⟨hon, fd⟩ ⟨hon, ff⟩ host pd pf Q A W Rel)
    {c len : Nat} {s s' t : State V} {es : List Mark} {o : Option Outcome} (meets : Meets decode S A T W c s s')
    (run : (values M decode ⟨hon, fd⟩ host pd P).Steps len s es t)
    (fin : ∀ x, o = some x → (values M decode ⟨hon, fd⟩ host pd P).final t x) :
    ∃ x, Shows (values M decode ⟨hon, ff⟩ host pf Q) s' x ∧ Rel x (es, o) := by
  rcases meets.advance st h run with ⟨rfl, ends, _⟩ | ⟨x, sx, ok⟩ | ⟨_, _, _, _, _, _, _, _, less, next, run', go, rfl, ok⟩
  · cases o with
    | none => exact ⟨([], none), ⟨0, _, .refl _, nofun⟩, h.cut⟩
    | some o =>
      obtain ⟨o', fin', r⟩ := ends o (fin o rfl)
      exact ⟨([], some o'), ⟨0, _, .refl _, by rintro _ ⟨⟩; exact fin'⟩, r⟩
  · exact ⟨x, sx, ok o⟩
  · obtain ⟨x, sx, r⟩ := simulate st h next run' fin
    exact ⟨_, .after go sx, ok _ _ r⟩
termination_by (len, rank' c)
decreasing_by simp only [Prod.lex_def]; omega

end HairyCairoSpec.Improve
