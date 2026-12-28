import HairyCairoSpec.Improve.Relation
import HairyCairoSpec.Simulation.Relocate

/-!
# Metered Sierra on values

The statements are those of `Simulation.Listing`. A value holds its contents, so an array is its
elements and not two pointers. Builtin cursors, the system pointer and the gas counter are tokens
without content, and the wallet is part of the state. So no operation can read the gas that is
left. A program with an operation that does so has no meaning here and must be refused.

A theorem about this level says nothing about CASM by itself. `Improve.joined` of the checker connects
the two, under premises about the run. See docs/spec/25-improvement.md, section 25.6.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.Source HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Lts Row Listing Next)

variable {V : Type}

/-! ## Operations -/

/-- What a declaration does. `none` and an empty relation both mean stuck. -/
inductive Act (V : Type) where
  /-- An operation without gas or host. `accept` gives every result that some prover can have
  accepted. `honest` is the result of the reference prover. -/
  | pure (accept : List V → Nat → List V → Prop) (honest : List V → Option (Nat × List V))
      (sound : ∀ {vs b outs}, honest vs = some (b, outs) → accept vs b outs)
  /-- The same for an operation that also returns gas, by an amount that its operands fix. -/
  | earn (accept : List V → Nat → List V → Prop) (honest : List V → Option (Nat × List V))
      (sound : ∀ {vs b outs}, honest vs = some (b, outs) → accept vs b outs) (gain : List V → Nat)
  /-- Pay the price of the site and take branch 0, or take branch 1 unpaid. -/
  | withdraw
  /-- Get back the price of the site. -/
  | refund
  /-- Ask the host. The whole wallet goes with the request. -/
  | ask (request : List V → Option (Felt × List (List Felt)))
      (reply : List V → Answer → Option (Nat × List V))

/-- The meaning of every declaration. Both programs of a comparison use the same one. -/
abbrev Model (V : Type) := Nat → Option (Act V)

/-- Gas left, and the exchanges so far. -/
structure Wallet where
  /-- The gas counter. -/
  gas : Nat
  /-- What the host has seen. -/
  history : Trace Request Reply

/-- A suspended caller. -/
structure Frame (V : Type) where
  /-- Where to resume. -/
  pc : Nat
  /-- Its other variables. -/
  saved : Refine.Env V
  /-- Where to put the results. -/
  results : List Nat

/-- A configuration. -/
structure State (V : Type) where
  /-- Next statement. -/
  pc : Nat
  /-- Live variables. -/
  env : Refine.Env V
  /-- Suspended callers, innermost first. -/
  stack : List (Frame V)
  /-- Gas and history. -/
  wallet : Wallet

/-- Which runs are meant. -/
structure Mode where
  /-- HONEST ONLY. Operations give the results of the reference prover. -/
  honest : Bool
  /-- Gas tests are open: a withdrawal may succeed or fail, and a reply may be the one the host
  gives to the same request at another gas level. -/
  free : Bool

/-- Same requests and answers. Gas is ignored. -/
def Echo (h h' : Trace Request Reply) : Prop :=
  h.map (fun x => (x.request.selector, x.request.args, x.response.answer)) =
    h'.map fun x => (x.request.selector, x.request.args, x.response.answer)

/-- What the host may be told: the wallet and history of the run. In an open run also any other
gas level and any history of the same content. -/
def Told (m : Mode) (w : Wallet) (gas : Nat) (h : Trace Request Reply) : Prop :=
  (gas = w.gas ∧ h = w.history) ∨ (m.free = true ∧ Echo h w.history)

/-- One operation at `site` on the inputs `vs`: its marks, branch, results and wallet. -/
inductive Does (m : Mode) (host : EndToEnd.Env Request Reply) (price : Nat → Nat) (site : Nat) :
    Act V → Wallet → List V → List Mark → Nat → List V → Wallet → Prop
  /-- Neither gas nor host. -/
  | pure {accept honest sound w vs b outs} :
      (if m.honest then honest vs = some (b, outs) else accept vs b outs) →
      Does m host price site (.pure accept honest sound) w vs [] b outs w
  /-- No host, and gas only comes back. -/
  | earn {accept honest sound gain w vs b outs} :
      (if m.honest then honest vs = some (b, outs) else accept vs b outs) →
      Does m host price site (.earn accept honest sound gain) w vs [] b outs
        { w with gas := w.gas + gain vs }
  /-- Enough gas. The two tokens come back. -/
  | paid {w vs} : m.free = true ∨ price site ≤ w.gas →
      Does m host price site .withdraw w vs [] 0 (vs.take 2) { w with gas := w.gas - price site }
  /-- Too little gas. -/
  | short {w vs} : m.free = true ∨ w.gas < price site →
      Does m host price site .withdraw w vs [.short] 1 (vs.take 2) w
  /-- A refund. -/
  | refund {w vs} :
      Does m host price site .refund w vs [] 0 vs { w with gas := w.gas + price site }
  /-- An exchange with the host. -/
  | ask {request reply w vs b outs h} {q : Request} : request vs = some (q.selector, q.args) →
      Told m w q.gas h → reply vs (host h q).answer = some (b, outs) →
      Does m host price site (.ask request reply) w vs [.ask q (host h q)] b outs
        ⟨(host h q).gas, w.history ++ [⟨q, host h q⟩]⟩

/-! ## The machine -/

section Machine

variable (M : Model V) (decode : List V → Ending)

/-- One move of `p`. -/
inductive Step (m : Mode) (host : EndToEnd.Env Request Reply) (price : Nat → Nat) (p : Listing) :
    State V → List Mark → State V → Prop
  /-- An operation. -/
  | op {s lib site args brs act vs e b outs w t xs} : p.rows[s.pc]? = some (.op lib site args brs) →
      M lib = some act → s.env.get args = some vs →
      Does m host price site act s.wallet vs e b outs w → brs[b]? = some (t, xs) →
      outs.length = xs.length →
      Step m host price p s e ⟨t, (s.env.drop args).setAll xs outs, s.stack, w⟩
  /-- A direct call. -/
  | call {s entry ps args xs vs} : p.rows[s.pc]? = some (.call entry ps args xs) →
      s.env.get args = some vs → vs.length = ps.length →
      Step m host price p s []
        ⟨entry, .ofList ps vs, ⟨s.pc + 1, s.env.drop args, xs⟩ :: s.stack, s.wallet⟩
  /-- A return to a suspended caller. -/
  | ret {s args vs f k} : p.rows[s.pc]? = some (.ret args) → s.env.get args = some vs →
      s.stack = f :: k → vs.length = f.results.length →
      Step m host price p s [] ⟨f.pc, f.saved.setAll f.results vs, k, s.wallet⟩
  /-- A silent move. -/
  | skip {s to} : p.rows[s.pc]? = some (.skip to) → Step m host price p s [] { s with pc := to }

/-- The transition system of `p`. A run finishes at a return without a caller. `decode` splits the
results into return, panic and malformed data. -/
def values (m : Mode) (host : EndToEnd.Env Request Reply) (price : Nat → Nat) (p : Listing) :
    Lts (State V) Mark Outcome where
  step := Step M m host price p
  final s o := ∃ args vs, p.rows[s.pc]? = some (.ret args) ∧ s.env.get args = some vs ∧
    s.stack = [] ∧ o = ⟨decode vs, s.wallet.gas⟩
  halted := by
    rintro s o e t ⟨args, vs, row, _, none, _⟩ h
    cases h <;> simp_all

end Machine

/-! ## A move, read off the statement -/

section Moves

variable {M : Model V} {decode : List V → Ending} {m m' : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {p : Listing}
  {s u : State V} {e : List Mark} {vs : List V}

/-- An operation moves only if its arguments have values. -/
theorem Step.reads (a : Step M m host price p s e u) {lib site : Nat} {args : List Nat} {brs : List (Nat × List Nat)}
    (row : p.rows[s.pc]? = some (.op lib site args brs)) : ∃ vs, s.env.get args = some vs := by
  cases a with
  | op row' _ get => cases row.symm.trans row'; exact ⟨_, get⟩
  | call row' | ret row' | skip row' => cases row.symm.trans row'

/-- What a move does at an operation. -/
theorem Step.at_op (a : Step M m host price p s e u) {lib site : Nat} {args : List Nat} {brs : List (Nat × List Nat)}
    (row : p.rows[s.pc]? = some (.op lib site args brs)) (get : s.env.get args = some vs) :
    ∃ act b outs w t xs, M lib = some act ∧ Does m host price site act s.wallet vs e b outs w ∧
      brs[b]? = some (t, xs) ∧ outs.length = xs.length ∧ u = ⟨t, (s.env.drop args).setAll xs outs, s.stack, w⟩ := by
  cases a with
  | op row' act get' does br len =>
    cases row.symm.trans row'; cases get.symm.trans get'
    exact ⟨_, _, _, _, _, _, act, does, br, len, rfl⟩
  | call row' | ret row' | skip row' => cases row.symm.trans row'

/-- An operation without gas and host shows nothing and leaves the wallet as it is. -/
theorem Step.at_pure (a : Step M m host price p s e u) {lib site : Nat} {args : List Nat} {brs : List (Nat × List Nat)}
    (row : p.rows[s.pc]? = some (.op lib site args brs)) (get : s.env.get args = some vs)
    {accept : List V → Nat → List V → Prop} {honest : List V → Option (Nat × List V)}
    {sound : ∀ {vs b outs}, honest vs = some (b, outs) → accept vs b outs}
    (act : M lib = some (.pure accept honest sound)) :
    e = [] ∧ ∃ b outs t xs, accept vs b outs ∧ (m.honest = true → honest vs = some (b, outs)) ∧
      brs[b]? = some (t, xs) ∧ outs.length = xs.length ∧ u = ⟨t, (s.env.drop args).setAll xs outs, s.stack, s.wallet⟩ := by
  obtain ⟨_, b, outs, w, t, xs, act', does, br, len, rfl⟩ := a.at_op row get
  cases act.symm.trans act'
  cases does with
  | pure h =>
    split at h
    · exact ⟨rfl, _, _, _, _, sound h, fun _ => h, br, len, rfl⟩
    · rename_i no; exact ⟨rfl, _, _, _, _, h, fun yes => (no yes).elim, br, len, rfl⟩

theorem Step.at_call (a : Step M m host price p s e u) {entry : Nat} {ps args xs : List Nat}
    (row : p.rows[s.pc]? = some (.call entry ps args xs)) (get : s.env.get args = some vs) :
    e = [] ∧ u = ⟨entry, .ofList ps vs, ⟨s.pc + 1, s.env.drop args, xs⟩ :: s.stack, s.wallet⟩ := by
  cases a with
  | call row' get' => cases row.symm.trans row'; cases get.symm.trans get'; exact ⟨rfl, rfl⟩
  | op row' | ret row' | skip row' => cases row.symm.trans row'

theorem Step.at_ret (a : Step M m host price p s e u) {args : List Nat}
    (row : p.rows[s.pc]? = some (.ret args)) (get : s.env.get args = some vs) :
    ∃ f k, s.stack = f :: k ∧ vs.length = f.results.length ∧ e = [] ∧
      u = ⟨f.pc, f.saved.setAll f.results vs, k, s.wallet⟩ := by
  cases a with
  | ret row' get' top len => cases row.symm.trans row'; cases get.symm.trans get'; exact ⟨_, _, top, len, rfl, rfl⟩
  | op row' | call row' | skip row' => cases row.symm.trans row'

theorem Step.at_skip (a : Step M m host price p s e u) {to : Nat} (row : p.rows[s.pc]? = some (.skip to)) :
    e = [] ∧ u = { s with pc := to } := by
  cases a with
  | skip row' => cases row.symm.trans row'; exact ⟨rfl, rfl⟩
  | op row' | call row' | ret row' => cases row.symm.trans row'

/-- An operation gives more freedom to a mode that allows more, and so does a move. -/
theorem Step.mode (f : ∀ {act : Act V} {site w vs e b outs w'}, Does m host price site act w vs e b outs w' →
    Does m' host price site act w vs e b outs w') (a : Step M m host price p s e u) : Step M m' host price p s e u := by
  cases a with
  | op row act get does br len => exact .op row act get (f does) br len
  | call row get len => exact .call row get len
  | ret row get top len => exact .ret row get top len
  | skip row => exact .skip row

theorem steps_mode (f : ∀ {s e u}, Step M m host price p s e u → Step M m' host price p s e u) {n es t}
    (run : (values M decode m host price p).Steps n s es t) : (values M decode m' host price p).Steps n s es t := by
  induction run with
  | refl => exact .refl _
  | cons a _ ih => exact .cons (f a) ih

/-- What the reference prover does, any prover can do. -/
theorem Step.any {free h : Bool} {host : EndToEnd.Env Request Reply} {price : Nat → Nat}
    {p : Listing} {s e t} (a : Step M ⟨true, free⟩ host price p s e t) :
    Step M ⟨h, free⟩ host price p s e t := by
  refine a.mode fun does => ?_
  cases does with
  | @pure accept honest sound _ _ _ _ g =>
    simp only [ite_true] at g
    exact .pure (by split <;> first | exact g | exact sound g)
  | @earn accept honest sound _ _ _ _ _ g =>
    simp only [ite_true] at g
    exact .earn (by split <;> first | exact g | exact sound g)
  | paid g => exact .paid g
  | short g => exact .short g
  | refund => exact .refund
  | ask a g r => exact .ask a g r

theorem steps_any {free h : Bool} {host : EndToEnd.Env Request Reply} {price : Nat → Nat}
    {p : Listing} {n s e t} (a : (values M decode ⟨true, free⟩ host price p).Steps n s e t) :
    (values M decode ⟨h, free⟩ host price p).Steps n s e t := steps_mode Step.any a

/-- A real run is an open run. -/
theorem steps_open {hon : Bool} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {len s es t}
    (run : (values M decode ⟨hon, false⟩ host price p).Steps len s es t) :
    (values M decode ⟨hon, true⟩ host price p).Steps len s es t := by
  refine steps_mode (fun a => a.mode fun does => ?_) run
  cases does with
  | pure h => exact .pure h
  | earn h => exact .earn h
  | paid _ => exact .paid (.inl rfl)
  | short _ => exact .short (.inl rfl)
  | refund => exact .refund
  | ask h g r => exact .ask h (.inl (g.resolve_right (by simp))) r

end Moves

/-! ## The level -/

/-- One invocation: which function, on what, with how much gas, against which host. -/
structure Input (V : Type) where
  /-- Position in the table of entry points. -/
  entry : Nat
  /-- Arguments. -/
  args : List V
  /-- Gas after the entry charge. -/
  gas : Nat
  /-- The host strategy. -/
  host : EndToEnd.Env Request Reply

/-- The first configuration. There is none for an unknown entry or a wrong number of arguments. -/
def Starts (p : Listing) (i : Input V) (s : State V) : Prop :=
  ∃ f, p.funcs[i.entry]? = some f ∧ i.args.length = f.2.length ∧
    s = ⟨f.1, .ofList f.2 i.args, [], ⟨i.gas, []⟩⟩

/-- `x` is shown by some run from `s`, finished if `x` has an outcome. -/
def Shows (L : Lts (State V) Mark Outcome) (s : State V) (x : Seen) : Prop :=
  ∃ n t, L.Steps n s x.1 t ∧ ∀ o, x.2 = some o → L.final t o

variable (M : Model V) (decode : List V → Ending) (D : Input V → Prop)

/-- The machine at the prices `price`. The choice `true` is the reference prover. `D` is the set
of admissible inputs. `funcs` lists the entry points only. -/
def machine (price : Nat → Nat) : Simulation.Machine Listing {i // D i} Mark Outcome where
  State := State V
  Choice := Bool
  admissible p := ∀ i : {i // D i}, ∃ s, Starts p i.1 s
  accepts _ _ _ := True
  honest _ _ w := w = true
  honest_accepts _ := trivial
  start p i _ := Starts p i.1
  sys p i w := values M decode ⟨w, false⟩ i.1.host price p

/-- Value-level Sierra as a level of `Cheaper`. -/
def level (price : Nat → Nat) : Level Listing {i // D i} where
  real := (machine M decode D price).semantics
  runs p i x := ∃ w s, Starts p i.1 s ∧ Shows (values M decode ⟨w, false⟩ i.1.host price p) s x
  free p i x := ∃ w s, Starts p i.1 s ∧ Shows (values M decode ⟨w, true⟩ i.1.host price p) s x
  steady p i := ∀ s, Starts p i.1 s → (values M decode ⟨true, true⟩ i.1.host price p).Safe s
  finished {p i t o} := by
    constructor
    · rintro ⟨w, s, n, _, st, u, run, fin⟩
      exact ⟨w, s, st, n, u, run, by rintro _ ⟨⟩; exact fin⟩
    · rintro ⟨w, s, st, n, u, run, fin⟩
      exact ⟨w, s, n, trivial, st, u, run, fin _ rfl⟩
  runs_free := fun ⟨w, s, st, n, t, run, fin⟩ => ⟨w, s, st, n, t, steps_open run, fin⟩

/-- Every prefix of a run is a run, so `runs` hides no unfinished run. -/
theorem level_prefix {price : Nat → Nat} {p : Listing} {i : {i // D i}} {w s n es t}
    (st : Starts p i.1 s) (run : (values M decode ⟨w, false⟩ i.1.host price p).Steps n s es t) :
    (level M decode D price).runs p i (es, none) :=
  ⟨w, s, st, n, t, run, nofun⟩

/-- Marks come one move at a time, so a run can be cut after any mark. -/
theorem level_closed (price : Nat → Nat) : (level M decode D price).Closed := by
  rintro p i t u o ⟨w, s, st, n, z, run, _⟩
  suffices ∀ {n s es z}, (values M decode ⟨w, false⟩ i.1.host price p).Steps n s es z →
      ∀ {t u}, es = t ++ u → ∃ k y, (values M decode ⟨w, false⟩ i.1.host price p).Steps k s t y by
    obtain ⟨k, y, run⟩ := this run rfl
    exact ⟨w, s, st, k, y, run, nofun⟩
  intro n s es z run
  induction run with
  | refl s =>
    intro t u h
    obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨0, s, .refl s⟩
  | @cons n s e y es z a _ ih =>
    intro t u h
    have one : e.length ≤ 1 := by
      cases a with
      | op _ _ _ d _ _ => cases d <;> simp
      | _ => simp
    rcases e with _ | ⟨m, _ | ⟨_, _⟩⟩
    · obtain ⟨k, y, run⟩ := ih (by simpa using h)
      exact ⟨k + 1, y, .cons a run⟩
    · cases t with
      | nil => exact ⟨0, s, .refl s⟩
      | cons m' t =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨k, y, run⟩ := ih h
        exact ⟨k + 1, y, .cons a run⟩
    · simp at one

/-! ## The reference run -/

/-- What an operation of the reference prover does, as a function. -/
def Act.eval (host : EndToEnd.Env Request Reply) (price : Nat → Nat) (site : Nat) (w : Wallet)
    (vs : List V) : Act V → Option (List Mark × Nat × List V × Wallet)
  | .pure _ honest _ => (honest vs).map fun r => ([], r.1, r.2, w)
  | .earn _ honest _ gain =>
    (honest vs).map fun r => ([], r.1, r.2, { w with gas := w.gas + gain vs })
  | .withdraw => some <| if price site ≤ w.gas
      then ([], 0, vs.take 2, { w with gas := w.gas - price site }) else ([.short], 1, vs.take 2, w)
  | .refund => some ([], 0, vs, { w with gas := w.gas + price site })
  | .ask request reply => do
    let (sel, xs) ← request vs
    let q : Request := ⟨sel, w.gas, xs⟩
    let r := host w.history q
    let (b, outs) ← reply vs r.answer
    return ([.ask q r], b, outs, ⟨r.gas, w.history ++ [⟨q, r⟩]⟩)

theorem Act.eval_iff {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {site : Nat}
    {act : Act V} {w vs e b outs w'} : act.eval host price site w vs = some (e, b, outs, w') ↔
      Does ⟨true, false⟩ host price site act w vs e b outs w' := by
  constructor
  · intro h
    cases act with
    | pure accept honest sound =>
      obtain ⟨⟨b, outs⟩, r, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq; exact .pure (by simpa using r)
    | earn accept honest sound gain =>
      obtain ⟨⟨b, outs⟩, r, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq; exact .earn (by simpa using r)
    | withdraw =>
      simp only [eval, Option.some.injEq] at h
      split at h <;> cases h
      · exact .paid (.inr ‹_›)
      · exact .short (.inr (by omega))
    | refund => cases h; exact .refund
    | ask request reply =>
      simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨sel, xs⟩, a, ⟨b, outs⟩, r, h⟩ := h
      cases h
      exact .ask (q := ⟨sel, w.gas, xs⟩) a (.inl ⟨rfl, rfl⟩) r
  · intro h
    cases h with
    | pure h | earn h => simp only [ite_true] at h; simp [eval, h]
    | paid h => simp only [Bool.false_eq_true, false_or] at h; simp [eval, h]
    | short h =>
      simp only [Bool.false_eq_true, false_or] at h
      simp [eval, Nat.not_le.mpr h]
    | refund => rfl
    | @ask request reply w vs b outs h q a g r =>
      rcases g with ⟨g, rfl⟩ | ⟨g, _⟩
      · obtain ⟨sel, gas, xs⟩ := q
        simp only at g; subst g
        simp [eval, a, r]
      · cases g

/-- The reference machine, for running programs. -/
def next (host : EndToEnd.Env Request Reply) (price : Nat → Nat) (p : Listing) (s : State V) :
    Next (State V) Mark Outcome :=
  match p.rows[s.pc]? with
  | none => .stuck
  | some (.skip to) => .go [] { s with pc := to }
  | some (.op lib site args brs) =>
    match (M lib).bind fun act => (s.env.get args).bind (act.eval host price site s.wallet) with
    | none => .stuck
    | some (e, b, outs, w) => match brs[b]? with
      | none => .stuck
      | some (t, xs) => if outs.length = xs.length
          then .go e ⟨t, (s.env.drop args).setAll xs outs, s.stack, w⟩ else .stuck
  | some (.call entry ps args xs) => match s.env.get args with
    | none => .stuck
    | some vs => if vs.length = ps.length
        then .go [] ⟨entry, .ofList ps vs, ⟨s.pc + 1, s.env.drop args, xs⟩ :: s.stack, s.wallet⟩
        else .stuck
  | some (.ret args) => match s.env.get args, s.stack with
    | none, _ => .stuck
    | some vs, [] => .done ⟨decode vs, s.wallet.gas⟩
    | some vs, f :: k => if vs.length = f.results.length
        then .go [] ⟨f.pc, f.saved.setAll f.results vs, k, s.wallet⟩ else .stuck

/-- The interpreter is the machine of the reference prover. -/
theorem next_iff {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {p : Listing} :
    Lts.ofNext (next M decode host price p) = values M decode ⟨true, false⟩ host price p := by
  have stepped : ∀ s e t, next M decode host price p s = .go e t ↔
      Step M ⟨true, false⟩ host price p s e t := by
    intro s e t
    constructor
    · intro h
      unfold next at h
      split at h
      · cases h
      · cases h; exact .skip ‹_›
      · rename_i lib site args brs row
        split at h
        · cases h
        · rename_i e' b outs w does
          obtain ⟨act, hact, does⟩ := Option.bind_eq_some_iff.mp does
          obtain ⟨vs, hvs, does⟩ := Option.bind_eq_some_iff.mp does
          split at h
          · cases h
          · split at h
            · cases h; exact .op row hact hvs (Act.eval_iff.mp does) ‹_› ‹_›
            · cases h
      · split at h
        · cases h
        · split at h
          · cases h; exact .call ‹_› ‹_› ‹_›
          · cases h
      · split at h
        · cases h
        · cases h
        · split at h
          · cases h; exact .ret ‹_› ‹_› ‹_› ‹_›
          · cases h
    · intro h
      cases h with
      | op row act vs does br len =>
        simp [next, row, act, vs, Act.eval_iff.mpr does, br, len]
      | call row vs len => simp [next, row, vs, len]
      | ret row vs st len => simp [next, row, vs, st, len]
      | skip row => simp [next, row]
  have ended : ∀ s o, next M decode host price p s = .done o ↔
      (values M decode ⟨true, false⟩ host price p).final s o := by
    intro s o
    constructor
    · intro h
      unfold next at h
      split at h
      · cases h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
      · split at h
        · cases h
        · split at h <;> cases h
      · split at h
        · cases h
        · cases h; exact ⟨_, _, ‹_›, ‹_›, ‹_›, rfl⟩
        · split at h <;> cases h
    · rintro ⟨args, vs, row, get, none, rfl⟩
      simp [next, row, get, none]
  unfold Lts.ofNext values
  congr
  · funext s e t; exact propext (stepped s e t)
  · funext s o; exact propext (ended s o)

/-- What the interpreter prints is an honest observation. -/
theorem run_sound {price : Nat → Nat} {p : Listing} {i : {i // D i}} {s : State V} {fuel : Nat}
    {y : Shown} (st : Starts p i.1 s)
    (h : Simulation.runNext (next M decode i.1.host price p) fuel s = some y) :
    (level M decode D price).real.honest p i (some y) := by
  obtain ⟨n, run⟩ := Simulation.runNext_sound h
  rw [next_iff] at run
  exact ⟨true, s, n, rfl, st, run⟩

/-- The reference prover has one run. -/
theorem honest_determinate {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {p : Listing} :
    (values M decode ⟨true, false⟩ host price p).Determinate :=
  next_iff M decode (V := V) ▸ Lts.ofNext_determinate _

end HairyCairoSpec.Improve
