import HairyCairoSpec.Improve.GraphSound

/-!
# When two programs do the same

`Alike` compares two entry points without their gas. Each run of one has a run of the other with
the same system calls, replies, ending and data, in both directions, whoever proves the runs. The
one exception is named in the statement: running out of gas.

* **Open runs.** A withdrawal may succeed or fail whatever the wallet holds, and the host may be
  told any amount of gas. So no price occurs in the claim. A failed withdrawal is a mark, and the
  other program has a run that fails the matching one.
* **Real runs.** `Alike.agree` reads the claim for two real runs of the reference prover, each with
  its own prices and budget, against a host whose answers do not depend on gas. If neither runs
  out of gas, they show the same.

Every other difference in gas is ignored: the amounts that a run hands to a contract it calls, that it gets
back, and that it leaves.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Lts Row Listing)

variable {V : Type} {decode : List V → Ending}

/-! ## The claim -/

/-- One function of a program, with the meaning of the declarations of that program. -/
structure Entry (V : Type) where
  /-- What the declarations do. -/
  model : Model V
  /-- The statements. -/
  code : Listing
  /-- Where the function starts. -/
  start : Nat
  /-- Its parameters. -/
  params : List Nat

/-- The first configuration. -/
def Entry.init (a : Entry V) (args : List V) (gas : Nat) : State V :=
  ⟨a.start, .ofList a.params args, [], ⟨gas, []⟩⟩

variable (decode) in
/-- The machine of `a`. -/
def Entry.lts (a : Entry V) (m : Mode) (host : EndToEnd.Env Request Reply) (price : Nat → Nat) :
    Lts (State V) Mark Outcome := values a.model decode m host price a.code

variable (decode) in
/-- `x` is what some open run shows, finished if `x` has an outcome. `honest` runs are those of the
reference prover. The others are all runs that a verifier accepts. -/
def Entry.Acts (a : Entry V) (honest : Bool) (host : EndToEnd.Env Request Reply) (args : List V)
    (price : Nat → Nat) (gas : Nat) (x : Seen) : Prop :=
  Shows (a.lts decode ⟨honest, true⟩ host price) (a.init args gas) x

variable (decode) in
/-- No open run of the reference prover gets stuck. -/
def Entry.Goes (a : Entry V) (host : EndToEnd.Env Request Reply) (args : List V)
    (price : Nat → Nat) (gas : Nat) : Prop :=
  (a.lts decode ⟨true, true⟩ host price).Safe (a.init args gas)

variable (decode) in
/-- **Same behaviour.** The prices and the gas of the two runs have nothing to do with each other.
`Same` asks for the same requests, answers, failed withdrawals, ending and data in the same order. -/
structure Alike (a b : Entry V) : Prop where
  /-- Both take as many arguments. -/
  arity : a.params.length = b.params.length
  /-- Whatever `a` can do, `b` can do. -/
  there : ∀ honest host args price gas price' gas' x, args.length = a.params.length →
    a.Acts decode honest host args price gas x →
      ∃ y, b.Acts decode honest host args price' gas' y ∧ Same x y
  /-- Whatever `b` can do, `a` can do. -/
  back : ∀ honest host args price gas price' gas' y, args.length = a.params.length →
    b.Acts decode honest host args price gas y →
      ∃ x, a.Acts decode honest host args price' gas' x ∧ Same x y
  /-- The reference prover gets stuck in both or in neither. -/
  goes : ∀ host args price gas price' gas', args.length = a.params.length →
    (a.Goes decode host args price gas ↔ b.Goes decode host args price' gas')

theorem Same.symm {x y : Seen} (h : Same x y) : Same y x := by
  induction h with
  | cut => exact .cut
  | stop => exact .stop
  | short _ ih => exact .short ih
  | ask a b c _ ih => exact .ask a.symm b.symm c.symm ih

theorem Alike.symm {a b : Entry V} (h : Alike decode a b) : Alike decode b a where
  arity := h.arity.symm
  there o host args k g k' g' x len r :=
    let ⟨y, s, e⟩ := h.back o host args k g k' g' x (len.trans h.arity.symm) r
    ⟨y, s, e.symm⟩
  back o host args k g k' g' x len r :=
    let ⟨y, s, e⟩ := h.there o host args k g k' g' x (len.trans h.arity.symm) r
    ⟨y, s, e.symm⟩
  goes host args k g k' g' len := (h.goes host args k' g' k g (len.trans h.arity.symm)).symm

theorem Alike.trans {a b c : Entry V} (h : Alike decode a b) (g : Alike decode b c) :
    Alike decode a c where
  arity := h.arity.trans g.arity
  there o host args k w k' w' x len r :=
    let ⟨_, s, e⟩ := h.there o host args k w k w x len r
    let ⟨z, t, e'⟩ := g.there o host args k w k' w' _ (len.trans h.arity) s
    ⟨z, t, e.trans e'⟩
  back o host args k w k' w' x len r :=
    let ⟨_, s, e⟩ := g.back o host args k w k w x (len.trans h.arity) r
    let ⟨z, t, e'⟩ := h.back o host args k w k' w' _ len s
    ⟨z, t, e'.trans e⟩
  goes host args k w k' w' len :=
    (h.goes host args k w k w len).trans (g.goes host args k w k' w' (len.trans h.arity))

/-! ## Two real runs -/

/-- PREMISE on the host. What it answers depends on the requests and earlier exchanges, but not on
the gas in them. A called contract that runs out of gas or reads its gas breaks it. -/
def Blind (host : EndToEnd.Env Request Reply) : Prop :=
  ∀ h h' q q', Echo h h' → q.selector = q'.selector → q.args = q'.args →
    (host h q).answer = (host h' q').answer

/-- The run fails no withdrawal. -/
def Funded (t : List Mark) : Prop := Mark.short ∉ t

/-- The same configuration, apart from gas. -/
private def Twin (s s' : State V) : Prop :=
  s.pc = s'.pc ∧ s.env = s'.env ∧ s.stack = s'.stack ∧ Echo s.wallet.history s'.wallet.history

private theorem Echo.push₂ {h h' : Trace Request Reply} {q q' : Request} {r r' : Reply}
    (e : Echo h h') (a : q.selector = q'.selector) (b : q.args = q'.args) (c : r.answer = r'.answer) :
    Echo (h ++ [⟨q, r⟩]) (h' ++ [⟨q', r'⟩]) := by
  unfold Echo at e ⊢
  simp only [List.map_append, e, List.map_cons, List.map_nil, a, b, c]

/-- One step of the reference prover is fixed, apart from gas. -/
private theorem twin_step {M : Model V} {host : EndToEnd.Env Request Reply} (blind : Blind host)
    {k k' : Nat → Nat} {p : Listing} {s s' t t' : State V} {e e' : List Mark} (tw : Twin s s')
    (a : Step M ⟨true, true⟩ host k p s e t) (b : Step M ⟨true, true⟩ host k' p s' e' t')
    (fe : Funded e) (fe' : Funded e') :
    Twin t t' ∧ ∀ x y : Seen, Same x y → Same (e ++ x.1, x.2) (e' ++ y.1, y.2) := by
  obtain ⟨pc, env, stack, w⟩ := s
  obtain ⟨pc', env', stack', w'⟩ := s'
  obtain ⟨h1, h2, h3, echo⟩ := tw
  simp only at h1 h2 h3 echo
  subst h1 h2 h3
  cases a with
  | skip row =>
    cases b with
    | skip row' => cases Option.some.inj (row.symm.trans row'); exact ⟨⟨rfl, rfl, rfl, echo⟩, fun _ _ => id⟩
    | op row' | call row' | ret row' => cases row.symm.trans row'
  | call row get len =>
    cases b with
    | call row' get' =>
      cases Option.some.inj (row.symm.trans row')
      cases Option.some.inj (get.symm.trans get')
      exact ⟨⟨rfl, rfl, rfl, echo⟩, fun _ _ => id⟩
    | op row' | skip row' | ret row' => cases row.symm.trans row'
  | ret row get top len =>
    cases b with
    | ret row' get' top' =>
      cases Option.some.inj (row.symm.trans row')
      cases Option.some.inj (get.symm.trans get')
      cases top.symm.trans top'
      exact ⟨⟨rfl, rfl, rfl, echo⟩, fun _ _ => id⟩
    | op row' | skip row' | call row' => cases row.symm.trans row'
  | op row act get does br len =>
    cases b with
    | op row' act' get' does' br' len' =>
      cases Option.some.inj (row.symm.trans row')
      cases Option.some.inj (act.symm.trans act')
      cases Option.some.inj (get.symm.trans get')
      cases does with
      | pure g =>
        cases does' with
        | pure g' =>
          simp only [ite_true] at g g'
          cases g.symm.trans g'
          cases br.symm.trans br'
          exact ⟨⟨rfl, rfl, rfl, echo⟩, fun _ _ => id⟩
      | earn g =>
        cases does' with
        | earn g' =>
          simp only [ite_true] at g g'
          cases g.symm.trans g'
          cases br.symm.trans br'
          exact ⟨⟨rfl, rfl, rfl, echo⟩, fun _ _ => id⟩
      | paid _ =>
        cases does' with
        | paid _ => cases br.symm.trans br'; exact ⟨⟨rfl, rfl, rfl, echo⟩, fun _ _ => id⟩
        | short _ => exact (fe' (List.mem_cons_self ..)).elim
      | short _ => exact (fe (List.mem_cons_self ..)).elim
      | refund =>
        cases does' with
        | refund => cases br.symm.trans br'; exact ⟨⟨rfl, rfl, rfl, echo⟩, fun _ _ => id⟩
      | @ask _ _ _ _ _ _ h q asked told answered =>
        cases does' with
        | @ask _ _ _ _ _ _ h' q' asked' told' answered' =>
          obtain ⟨sel, arg⟩ := Prod.mk.inj (Option.some.inj (asked.symm.trans asked'))
          have heard {w : Wallet} {g : Nat} {h : Trace Request Reply}
              (t : Told ⟨true, true⟩ w g h) : Echo h w.history := by
            rcases t with ⟨_, rfl⟩ | ⟨_, e⟩
            · rfl
            · exact e
          have same := blind h h' q q' (((heard told).trans echo).trans (heard told').symm) sel arg
          rw [same] at answered
          cases answered.symm.trans answered'
          cases br.symm.trans br'
          exact ⟨⟨rfl, rfl, rfl, echo.push₂ sel arg same⟩, fun _ _ => .ask sel arg same⟩
    | call row' | skip row' | ret row' => cases row.symm.trans row'

private theorem twin_final {M : Model V} {host : EndToEnd.Env Request Reply} {m : Mode}
    {k k' : Nat → Nat} {p : Listing} {s s' : State V} {o : Outcome} (tw : Twin s s')
    (h : (values M decode m host k p).final s o) :
    (values M decode m host k' p).final s' ⟨o.ending, s'.wallet.gas⟩ := by
  obtain ⟨args, vs, row, get, top, rfl⟩ := h
  obtain ⟨h1, h2, h3, _⟩ := tw
  exact ⟨args, vs, h1 ▸ row, h2 ▸ get, h3 ▸ top, rfl⟩

/-- The reference prover has one finished run, apart from gas, as long as gas suffices. -/
private theorem twin_run {M : Model V} {host : EndToEnd.Env Request Reply} (blind : Blind host)
    {k k' : Nat → Nat} {p : Listing} {n : Nat} {s t : State V} {es : List Mark}
    (run : (values M decode ⟨true, true⟩ host k p).Steps n s es t) :
    ∀ {n' : Nat} {s' t' : State V} {es' : List Mark} {o o' : Outcome}, Twin s s' →
      (values M decode ⟨true, true⟩ host k' p).Steps n' s' es' t' →
      (values M decode ⟨true, true⟩ host k p).final t o →
      (values M decode ⟨true, true⟩ host k' p).final t' o' → Funded es → Funded es' →
      Same (es, some o) (es', some o') := by
  induction run with
  | refl s =>
    intro n' s' t' es' o o' tw run' fin fin' _ _
    have fin2 := twin_final (k' := k') tw fin
    cases run' with
    | refl =>
      obtain ⟨args, vs, row, get, _, rfl⟩ := fin'
      obtain ⟨args2, vs2, row2, get2, _, e⟩ := fin2
      cases Option.some.inj (row.symm.trans row2)
      cases Option.some.inj (get.symm.trans get2)
      obtain ⟨_, _⟩ := o
      simp only [Outcome.mk.injEq] at e
      rw [e.1]
      exact .stop
    | cons a _ => exact ((values M decode ⟨true, true⟩ host k' p).halted fin2 a).elim
  | @cons n s e y es z a _ ih =>
    intro n' s' t' es' o o' tw run' fin fin' fe fe'
    cases run' with
    | refl =>
      have back : Twin s' s := ⟨tw.1.symm, tw.2.1.symm, tw.2.2.1.symm, tw.2.2.2.symm⟩
      exact ((values M decode ⟨true, true⟩ host k p).halted (twin_final (k' := k) back fin') a).elim
    | cons b run' =>
      have l {x : List Mark} {y : List Mark} (f : Funded (x ++ y)) : Funded x ∧ Funded y :=
        ⟨fun m => f (List.mem_append_left _ m), fun m => f (List.mem_append_right _ m)⟩
      obtain ⟨tw', join⟩ := twin_step blind tw a b (l fe).1 (l fe').1
      exact join (_, _) (_, _) (ih tw' run' fin fin' (l fe).2 (l fe').2)

theorem Same.funded {x y : Seen} (h : Same x y) (f : Funded x.1) : Funded y.1 := by
  induction h with
  | cut | stop => exact f
  | short _ _ => exact (f (List.mem_cons_self ..)).elim
  | ask _ _ _ _ ih =>
    intro m
    rcases List.mem_cons.mp m with m | m
    · cases m
    · exact ih (fun m => f (List.mem_cons_of_mem _ m)) m

/-- A finished open run of the reference prover shows the same as its real run, if neither lacks gas. `x` is a run of
another program that shows the same as the open one. -/
theorem agree_of {b : Entry V} {host : EndToEnd.Env Request Reply} (blind : Blind host) {args : List V}
    {price price' : Nat → Nat} {gas gas' : Nat} {x y : Shown} {z : Seen}
    (acts : b.Acts decode true host args price gas z) (same : Same (x.1, some x.2) z)
    (runs' : Shows (b.lts decode ⟨true, false⟩ host price') (b.init args gas') (y.1, some y.2))
    (enough : Funded x.1) (enough' : Funded y.1) : Same (x.1, some x.2) (y.1, some y.2) := by
  obtain ⟨n', t', run', fin'⟩ := runs'
  obtain ⟨zs, zo⟩ := z
  obtain ⟨m, u, rz, fz⟩ := acts
  have ended : ∃ o, zo = some o := by
    clear fz rz
    generalize hx : (x.1, some x.2) = w at same
    generalize hz : (zs, zo) = z at same
    have : (w.2.isSome) := by rw [← hx]; rfl
    have key : ∀ {p q : Seen}, Same p q → p.2.isSome → q.2.isSome := by
      intro p q s
      induction s with
      | cut => exact id
      | stop => exact fun _ => rfl
      | short _ ih | ask _ _ _ _ ih => exact ih
    have := key same this
    rw [← hz] at this
    exact Option.isSome_iff_exists.mp this
  obtain ⟨o, rfl⟩ := ended
  have twins : Twin (b.init args gas) (b.init args gas') := ⟨rfl, rfl, rfl, rfl⟩
  exact same.trans (twin_run (k' := price') blind rz twins (steps_open run') (fz _ rfl) (fin' _ rfl)
    (same.funded enough) enough')

/-- **Run both programs on the same arguments and host.** Each has its own prices and its own
budget. If both runs end and neither runs out of gas, they made the same requests in the same
order, got the same answers, and ended in the same way with the same data. -/
theorem Alike.agree {a b : Entry V} (h : Alike decode a b) {host : EndToEnd.Env Request Reply}
    (blind : Blind host) {args : List V} (len : args.length = a.params.length)
    {price price' : Nat → Nat} {gas gas' : Nat} {x y : Shown}
    (runs : Shows (a.lts decode ⟨true, false⟩ host price) (a.init args gas) (x.1, some x.2))
    (runs' : Shows (b.lts decode ⟨true, false⟩ host price') (b.init args gas') (y.1, some y.2))
    (enough : Funded x.1) (enough' : Funded y.1) : Same (x.1, some x.2) (y.1, some y.2) :=
  let ⟨n, t, run, fin⟩ := runs
  let ⟨_, acts, same⟩ := h.there true host args price gas price' gas' (x.1, some x.2) len ⟨n, t, steps_open run, fin⟩
  agree_of blind acts same runs' enough enough'

/-! ## What the checker gives -/

/-- No gas statement has a price. The claim holds for all prices, so the checker needs none. -/
def Tariff.none : Tariff := ⟨fun _ => 0, fun _ => []⟩

variable {M : Model V} {S : Paired V} {k k' : Nat → Nat} {v : Reserve} {rank rank' : Nat → Nat}

/-- **Functions that move in step do the same**, if they end in the same way. Whatever the
evidence says about gas plays no part. -/
theorem Steps.alike {p q : Listing} {A : Arrow V → Nat → Nat → Prop} {T : Yields V}
    (h : Steps M decode p q S A T rank rank') {f f' : Nat × List Nat}
    (arity : f.2.length = f'.2.length) {c : Nat} (same : ∀ x y, T c x y → decode x = decode y)
    (start : ∀ args : List V, args.length = f.2.length →
      S c f.1 (.ofList f.2 args) [] f'.1 (.ofList f'.2 args) [] [] []) :
    Alike decode ⟨M, p, f.1, f.2⟩ ⟨M, q, f'.1, f'.2⟩ := by
  refine ⟨arity, ?_, ?_, ?_⟩
  · rintro honest host args price gas price' gas' x len ⟨n, t, run, fin⟩
    obtain ⟨y, sy, r⟩ := simulate (pf := price') h
      (carries_open (hon := honest)) n c [] _ _ _ _ _ _ _ _ ⟨gas, []⟩ ⟨gas', []⟩ _
      (start args len) (.nil same) (fun _ _ => id) rfl x t run fin
    exact ⟨y, sy, r.symm⟩
  · rintro honest host args price gas price' gas' y len ⟨n, t, run, fin⟩
    exact simulate (pf := price') (Steps.flip h)
      (carries_open (hon := honest)) n c [] _ _ _ _ _ _ _ _ ⟨gas, []⟩ ⟨gas', []⟩ _
      (start args len) (.nil fun x y t => (same y x t).symm) (fun _ _ => id) rfl y t run fin
  · intro host args price gas price' gas' len
    constructor
    · intro safe n es t run
      exact unstuck (Steps.flip h) n c [] _ _ _ _ _ _ _ _ ⟨gas', []⟩ ⟨gas, []⟩ _ (start args len)
        (.nil fun x y t => (same y x t).symm) (fun _ _ => id) rfl safe es t run
    · intro safe n es t run
      exact unstuck h n c [] _ _ _ _ _ _ _ _ ⟨gas, []⟩ ⟨gas', []⟩ _ (start args len)
        (.nil same) (fun _ _ => id) rfl safe es t run

/-- Evidence for one pair of functions, whatever it says about gas, shows the same behaviour. -/
theorem Matched.alike {p q : Listing} (h : Matched M decode p q k k' S v rank rank') {j : Nat}
    {f f' : Nat × List Nat} (hf : p.funcs[j]? = some f) (hf' : q.funcs[j]? = some f') :
    Alike decode ⟨M, p, f.1, f.2⟩ ⟨M, q, f'.1, f'.2⟩ :=
  let ⟨arity, _, _, _, start⟩ := h.entry j f f' hf hf'
  Steps.alike h.steps arity (fun _ _ => congrArg decode) start

/-- **An accepted graph shows the same behaviour** for each pair of entry points, whatever the
declarations do that the verifier does not interpret. -/
theorem accepted_alike {eqs : List Equation} {o : Others} {decl : Nat → Option Decl} {p q : Listing}
    {t t' : Tariff} {laws : Array Law} {swaps : Array Swap} {nodes : Array Node} {fuel : Nat} {entries : List Nat}
    (h : accepts eqs decl p q t t' laws swaps nodes fuel entries = true) (shaped : o.Shaped decl)
    (decode : List Val → Ending) {j : Nat} {f f' : Nat × List Nat} (hf : p.funcs[j]? = some f)
    (hf' : q.funcs[j]? = some f') :
    Alike decode ⟨model o decl, p, f.1, f.2⟩ ⟨model o decl, q, f'.1, f'.2⟩ :=
  (accepted h shaped (fun _ => 0) decode).alike hf hf'

/-! ## Other numbers for the declarations -/

/-- The statement with other numbers for the declarations. -/
def renumber (f : Nat → Nat) : Row → Row
  | .op lib site args brs => .op (f lib) site args brs
  | r => r

/-- The same for a program. -/
def Listing.renumber (f : Nat → Nat) (p : Listing) : Listing :=
  { p with rows := p.rows.map (Improve.renumber f) }

/-- Only what the declarations do counts, not their numbers, and the table of functions does not
matter. -/
theorem values_renumber {M M' : Model V} {f : Nat → Nat} (same : ∀ lib, M lib = M' (f lib))
    {m : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {p q : Listing}
    (rows : q.rows = p.rows.map (renumber f)) :
    values M decode m host price p = values M' decode m host price q := by
  have at_ (i : Nat) : q.rows[i]? = (p.rows[i]?).map (renumber f) := by simp [rows]
  have stepped (s : State V) (e : List Mark) (t : State V) : Step M m host price p s e t ↔
      Step M' m host price q s e t := by
    constructor
    · intro h
      cases h with
      | op row act get does br len =>
        exact .op (by rw [at_, row]; rfl) (same _ ▸ act) get does br len
      | call row get len => exact .call (by rw [at_, row]; rfl) get len
      | ret row get top len => exact .ret (by rw [at_, row]; rfl) get top len
      | skip row => exact .skip (by rw [at_, row]; rfl)
    · intro h
      cases h with
      | op row act get does br len =>
        rw [at_] at row
        obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp row
        cases r <;> cases eq
        exact .op hr (same _ ▸ act) get does br len
      | call row get len =>
        rw [at_] at row
        obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp row
        cases r <;> cases eq
        exact .call hr get len
      | ret row get top len =>
        rw [at_] at row
        obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp row
        cases r <;> cases eq
        exact .ret hr get top len
      | skip row =>
        rw [at_] at row
        obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp row
        cases r <;> cases eq
        exact .skip hr
  have ended (s : State V) (o : Outcome) : (values M decode m host price p).final s o ↔
      (values M' decode m host price q).final s o := by
    constructor
    · rintro ⟨args, vs, row, rest⟩
      exact ⟨args, vs, by rw [at_, row]; rfl, rest⟩
    · rintro ⟨args, vs, row, rest⟩
      rw [at_] at row
      obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp row
      cases r <;> cases eq
      exact ⟨_, vs, hr, rest⟩
  have eq (L L' : Lts (State V) Mark Outcome) (a : L.step = L'.step) (b : L.final = L'.final) :
      L = L' := by
    cases L; cases L'; cases a; cases b; rfl
  exact eq _ _ (by funext s e t; exact propext (stepped s e t))
    (by funext s o; exact propext (ended s o))

/-- The claim carries over to programs with the same machines. -/
theorem Alike.carry {a b a' b' : Entry V} (h : Alike decode a' b') (sa : a.start = a'.start)
    (pa : a.params = a'.params) (la : ∀ m host price, a.lts decode m host price = a'.lts decode m host price)
    (sb : b.start = b'.start) (pb : b.params = b'.params)
    (lb : ∀ m host price, b.lts decode m host price = b'.lts decode m host price) :
    Alike decode a b := by
  have ia : a.init = a'.init := by funext x y; simp only [Entry.init, sa, pa]
  have ib : b.init = b'.init := by funext x y; simp only [Entry.init, sb, pb]
  constructor
  · rw [pa, pb]; exact h.arity
  · simpa only [Entry.Acts, ia, ib, la, lb, pa] using h.there
  · simpa only [Entry.Acts, ia, ib, la, lb, pa] using h.back
  · simpa only [Entry.Goes, ia, ib, la, lb, pa] using h.goes

end HairyCairoSpec.Improve
