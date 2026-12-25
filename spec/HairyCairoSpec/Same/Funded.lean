import HairyCairoSpec.Same.GraphSound

/-!
# Runs that never lack gas

`Alike` pairs each withdrawal of gas of one program with a withdrawal of the other. A program that asks for gas at
other places has no such pairs, although it may do the same whenever gas suffices. `AlikeFunded` leaves the
runs out in which a withdrawal fails, and compares all others.

The proof compares two programs whose withdrawals always succeed (`Paid`), and shows that these programs have
exactly the runs of the real ones in which no withdrawal fails. So there is no premise about gas.
-/

namespace HairyCairoSpec.Same

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Improve
open HairyCairoSpec.Simulation (Lts Row Listing)

variable {V : Type} {M M' : Model V} {decode : List V → Ending}

/-- **The same behaviour as long as gas suffices.** Like `Alike`, for the runs that fail no withdrawal. The runs that
answer them fail none either, because `Same` compares failed withdrawals too. -/
structure AlikeFunded (decode : List V → Ending) (a b : Entry V) : Prop where
  /-- Both take as many arguments. -/
  arity : a.params.length = b.params.length
  /-- Whatever `a` can do without lack of gas, `b` can do. -/
  there : ∀ honest host args price gas price' gas' x, args.length = a.params.length →
    a.Acts decode honest host args price gas x → Funded x.1 →
      ∃ y, b.Acts decode honest host args price' gas' y ∧ Same x y
  /-- Whatever `b` can do without lack of gas, `a` can do. -/
  back : ∀ honest host args price gas price' gas' y, args.length = a.params.length →
    b.Acts decode honest host args price gas y → Funded y.1 →
      ∃ x, a.Acts decode honest host args price' gas' x ∧ Same x y

/-- The operation always takes branch 0 and gives its first two operands back, like a withdrawal that succeeds. -/
def Paid : Act V → Prop
  | .pure accept honest _ => (∀ vs, honest vs = some (0, vs.take 2)) ∧
      ∀ vs b outs, accept vs b outs → b = 0 ∧ outs = vs.take 2
  | _ => False

/-- `M'` is `M` with withdrawals that always succeed. -/
def Covered (M M' : Model V) : Prop := ∀ lib, (M lib ≠ some .withdraw ∧ M' lib = M lib) ∨
  (M lib = some .withdraw ∧ ∃ act, M' lib = some act ∧ Paid act)

/-- The same configuration, apart from the gas that is left. -/
private def Near (s t : State V) : Prop :=
  s.pc = t.pc ∧ s.env = t.env ∧ s.stack = t.stack ∧ s.wallet.history = t.wallet.history

private theorem Near.symm {s t : State V} (h : Near s t) : Near t s :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

private theorem Told.near {m : Mode} {w w' : Wallet} {g : Nat} {h : Trace Request Reply} (open_ : m.free = true)
    (same : w.history = w'.history) (t : Told m w g h) : Told m w' g h := by
  refine .inr ⟨open_, ?_⟩
  rcases t with ⟨_, rfl⟩ | ⟨_, e⟩
  · rw [same]; rfl
  · rw [← same]; exact e

/-- An operation that is no withdrawal does the same with another amount of gas. -/
private theorem Does.near {m : Mode} {host : EndToEnd.Env Request Reply} {k k' : Nat → Nat} {site : Nat} {act : Act V}
    {w w' : Wallet} {vs e b outs u} (open_ : m.free = true) (no : act ≠ .withdraw) (same : w.history = w'.history)
    (d : Does m host k site act w vs e b outs u) :
    ∃ u', Does m host k' site act w' vs e b outs u' ∧ u.history = u'.history ∧ Funded e := by
  cases d with
  | pure g => exact ⟨_, .pure g, same, nofun⟩
  | earn g => exact ⟨_, .earn g, same, nofun⟩
  | paid _ | short _ => exact (no rfl).elim
  | refund => exact ⟨_, .refund, same, nofun⟩
  | ask a t r =>
    refine ⟨_, .ask a (Told.near open_ same t) r, by rw [same], fun m => ?_⟩
    rcases List.mem_singleton.mp m with ⟨⟩

/-- A step without lack of gas is a step of the program whose withdrawals succeed. -/
private theorem step_paid (cover : Covered M M') {h : Bool} {host : EndToEnd.Env Request Reply} {k k' : Nat → Nat}
    {p : Listing} {s s' t : State V} {e : List Mark} (near : Near s s')
    (a : Step M ⟨h, true⟩ host k p s e t) (enough : Funded e) :
    ∃ t', Step M' ⟨h, true⟩ host k' p s' e t' ∧ Near t t' := by
  obtain ⟨pc, env, stack, w⟩ := s
  obtain ⟨pc', env', stack', w'⟩ := s'
  obtain ⟨rfl, rfl, rfl, echo⟩ := near
  cases a with
  | skip row => exact ⟨_, .skip row, rfl, rfl, rfl, echo⟩
  | call row get len => exact ⟨_, .call row get len, rfl, rfl, rfl, echo⟩
  | ret row get top len => exact ⟨_, .ret row get top len, rfl, rfl, rfl, echo⟩
  | @op lib _ _ _ _ _ _ _ _ _ _ _ row hact get does br len =>
    rcases cover lib with ⟨no, same⟩ | ⟨withdraw, act', hact', paid⟩
    · obtain ⟨u, does, echo, _⟩ := Does.near (m := ⟨h, true⟩) (k' := k') rfl (fun x => no (x ▸ hact)) echo does
      exact ⟨_, .op row (same.trans hact) get does br len, rfl, rfl, rfl, echo⟩
    · cases withdraw.symm.trans hact
      cases does with
      | short _ => exact (enough (List.mem_cons_self ..)).elim
      | paid _ =>
        cases act' with
        | pure accept honest sound =>
          refine ⟨_, .op row hact' get (.pure ?_) br len, rfl, rfl, rfl, echo⟩
          split
          · exact paid.1 _
          · exact sound (paid.1 _)
        | _ => exact paid.elim

/-- A step of the program whose withdrawals succeed is a step of the real one, without lack of gas. -/
private theorem step_real (cover : Covered M M') {h : Bool} {host : EndToEnd.Env Request Reply} {k k' : Nat → Nat}
    {p : Listing} {s s' t : State V} {e : List Mark} (near : Near s s') (a : Step M' ⟨h, true⟩ host k p s e t) :
    ∃ t', Step M ⟨h, true⟩ host k' p s' e t' ∧ Near t t' ∧ Funded e := by
  obtain ⟨pc, env, stack, w⟩ := s
  obtain ⟨pc', env', stack', w'⟩ := s'
  obtain ⟨rfl, rfl, rfl, echo⟩ := near
  cases a with
  | skip row => exact ⟨_, .skip row, ⟨rfl, rfl, rfl, echo⟩, nofun⟩
  | call row get len => exact ⟨_, .call row get len, ⟨rfl, rfl, rfl, echo⟩, nofun⟩
  | ret row get top len => exact ⟨_, .ret row get top len, ⟨rfl, rfl, rfl, echo⟩, nofun⟩
  | @op lib _ _ _ _ _ _ _ _ _ _ _ row hact get does br len =>
    rcases cover lib with ⟨no, same⟩ | ⟨withdraw, act', hact', paid⟩
    · obtain ⟨u, does, echo, enough⟩ := Does.near (m := ⟨h, true⟩) (k' := k') rfl (fun x => no (x ▸ same.symm.trans hact)) echo does
      exact ⟨_, .op row (same.symm.trans hact) get does br len, ⟨rfl, rfl, rfl, echo⟩, enough⟩
    · cases hact'.symm.trans hact
      cases does with
      | @pure accept honest sound _ _ _ _ g =>
        obtain ⟨rfl, rfl⟩ := paid.2 _ _ _ (by
          split at g
          · exact sound g
          · exact g)
        exact ⟨_, .op row withdraw get (.paid (.inl rfl)) br len, ⟨rfl, rfl, rfl, echo⟩, nofun⟩
      | _ => exact paid.elim

private theorem Funded.append {x y : List Mark} : Funded (x ++ y) ↔ Funded x ∧ Funded y :=
  ⟨fun f => ⟨fun m => f (List.mem_append_left _ m), fun m => f (List.mem_append_right _ m)⟩,
    fun f m => (List.mem_append.mp m).elim f.1 f.2⟩

private theorem final_near {m : Mode} {host : EndToEnd.Env Request Reply} {k k' : Nat → Nat} {p : Listing}
    {s s' : State V} {o : Outcome} (near : Near s s') (f : (values M decode m host k p).final s o) :
    (values M' decode m host k' p).final s' ⟨o.ending, s'.wallet.gas⟩ := by
  obtain ⟨args, vs, row, get, top, rfl⟩ := f
  obtain ⟨h1, h2, h3, _⟩ := near
  exact ⟨args, vs, h1 ▸ row, h2 ▸ get, h3 ▸ top, rfl⟩

private theorem steps_paid (cover : Covered M M') {h : Bool} {host : EndToEnd.Env Request Reply} {k k' : Nat → Nat}
    {p : Listing} {n : Nat} {s t : State V} {es : List Mark}
    (run : (values M decode ⟨h, true⟩ host k p).Steps n s es t) : ∀ {s'}, Near s s' → Funded es →
      ∃ t', (values M' decode ⟨h, true⟩ host k' p).Steps n s' es t' ∧ Near t t' := by
  induction run with
  | refl => exact fun near _ => ⟨_, .refl _, near⟩
  | cons a _ ih =>
    intro s' near enough
    obtain ⟨f, g⟩ := Funded.append.mp enough
    obtain ⟨u, b, near⟩ := step_paid (k' := k') cover near a f
    obtain ⟨t', run, near⟩ := ih near g
    exact ⟨t', .cons b run, near⟩

private theorem steps_real (cover : Covered M M') {h : Bool} {host : EndToEnd.Env Request Reply} {k k' : Nat → Nat}
    {p : Listing} {n : Nat} {s t : State V} {es : List Mark}
    (run : (values M' decode ⟨h, true⟩ host k p).Steps n s es t) : ∀ {s'}, Near s s' →
      ∃ t', (values M decode ⟨h, true⟩ host k' p).Steps n s' es t' ∧ Near t t' := by
  induction run with
  | refl => exact fun near => ⟨_, .refl _, near⟩
  | cons a _ ih =>
    intro s' near
    obtain ⟨u, b, near, _⟩ := step_real (k' := k') cover near a
    obtain ⟨t', run, near⟩ := ih near
    exact ⟨t', .cons b run, near⟩

private theorem same_gas (es : List Mark) (o : Option Outcome) (g : Nat) :
    Same (es, o) (es, o.map fun o => ⟨o.ending, g⟩) := by
  induction es with
  | nil => cases o with
    | none => exact .cut
    | some o => exact .stop
  | cons e es ih => cases e with
    | short => exact .short ih
    | ask q r => exact .ask rfl rfl rfl ih

/-- A run without lack of gas, with withdrawals that always succeed. -/
private theorem acts_paid (cover : Covered M M') {p : Listing} {i : Nat} {ps : List Nat} {h : Bool}
    {host : EndToEnd.Env Request Reply} {args : List V} {k k' : Nat → Nat} {g g' : Nat} {x : Seen}
    (a : Entry.Acts decode ⟨M, p, i, ps⟩ h host args k g x) (enough : Funded x.1) :
    ∃ y, Entry.Acts decode ⟨M', p, i, ps⟩ h host args k' g' y ∧ Same x y := by
  obtain ⟨es, o⟩ := x
  obtain ⟨n, t, run, fin⟩ := a
  obtain ⟨t', run', near⟩ := steps_paid (k' := k') cover run
    (s' := Entry.init ⟨M', p, i, ps⟩ args g') ⟨rfl, rfl, rfl, rfl⟩ enough
  refine ⟨(es, o.map fun o => ⟨o.ending, t'.wallet.gas⟩), ⟨n, t', run', ?_⟩, same_gas ..⟩
  intro o' eq
  obtain ⟨o, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact final_near near (fin o rfl)

/-- A run with withdrawals that always succeed is a run of the real program. -/
private theorem acts_real (cover : Covered M M') {p : Listing} {i : Nat} {ps : List Nat} {h : Bool}
    {host : EndToEnd.Env Request Reply} {args : List V} {k k' : Nat → Nat} {g g' : Nat} {x : Seen}
    (a : Entry.Acts decode ⟨M', p, i, ps⟩ h host args k g x) :
    ∃ y, Entry.Acts decode ⟨M, p, i, ps⟩ h host args k' g' y ∧ Same x y := by
  obtain ⟨es, o⟩ := x
  obtain ⟨n, t, run, fin⟩ := a
  obtain ⟨t', run', near⟩ := steps_real (k' := k') cover run
    (s' := Entry.init ⟨M, p, i, ps⟩ args g') ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨(es, o.map fun o => ⟨o.ending, t'.wallet.gas⟩), ⟨n, t', run', ?_⟩, same_gas ..⟩
  intro o' eq
  obtain ⟨o, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact final_near near (fin o rfl)

/-- **Programs that do the same if every withdrawal succeeds do the same as long as gas suffices.** -/
theorem Alike.funded {N N' : Model V} (cover : Covered M M') (cover' : Covered N N') {p q : Listing} {i j : Nat}
    {ps qs : List Nat} (h : Alike decode ⟨M', p, i, ps⟩ ⟨N', q, j, qs⟩) :
    AlikeFunded decode ⟨M, p, i, ps⟩ ⟨N, q, j, qs⟩ where
  arity := h.arity
  there o host args k g k' g' _ len a enough :=
    let ⟨_, b, s⟩ := acts_paid (k' := k) (g' := g) cover a enough
    let ⟨_, c, s'⟩ := h.there o host args k g k' g' _ len b
    let ⟨z, d, s''⟩ := acts_real (k' := k') (g' := g') cover' c
    ⟨z, d, (s.trans s').trans s''⟩
  back o host args k g k' g' _ len a enough :=
    let ⟨_, b, s⟩ := acts_paid (k' := k) (g' := g) cover' a enough
    let ⟨_, c, s'⟩ := h.back o host args k g k' g' _ len b
    let ⟨z, d, s''⟩ := acts_real (k' := k') (g' := g') cover c
    ⟨z, d, (s''.symm.trans s').trans s.symm⟩

/-- **Two real calls of the reference prover.** Each has its own prices and budget. If both end and neither runs out
of gas, they showed the same: `Alike.agree` for this claim. -/
theorem AlikeFunded.agree {a b : Entry V} (h : AlikeFunded decode a b) {host : EndToEnd.Env Request Reply}
    (blind : Blind host) {args : List V} (len : args.length = a.params.length) {price price' : Nat → Nat}
    {gas gas' : Nat} {x y : Shown}
    (runs : Shows (a.lts decode ⟨true, false⟩ host price) (a.init args gas) (x.1, some x.2))
    (runs' : Shows (b.lts decode ⟨true, false⟩ host price') (b.init args gas') (y.1, some y.2))
    (enough : Funded x.1) (enough' : Funded y.1) : Same (x.1, some x.2) (y.1, some y.2) :=
  let ⟨n, t, run, fin⟩ := runs
  let ⟨_, acts, same⟩ := h.there true host args price gas price' gas' (x.1, some x.2) len ⟨n, t, steps_open run, fin⟩ enough
  agree_of blind acts same runs' enough enough'

end HairyCairoSpec.Same
