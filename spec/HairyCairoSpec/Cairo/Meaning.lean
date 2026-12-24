import HairyCairoSpec.Cairo.Laws
import HairyCairoSpec.Source.Contract

/-!
# What a Cairo program may show

`Behaves` relates a program and an invocation to its ending. It mentions fuel only under a
quantifier. An ending is one of return, panic with data, out of gas, refusal and divergence, and a
stuck run is none of them. `Program.meaning` is the instance of `Source.Semantics` for one
program. The source has no witness and no prover, so its possible and honest observations agree;
the quantifier over witnesses belongs to the target side of `Source.Preserves`.

Gas is not predicted from the source. A `Tariff` is published with the artifact and says, for
each metered invocation, whether it is refused, which gas site fails first and what is left.
Unmetered mode ignores it. Trusted specification, except for the theorems; see
docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-! ## Runs -/

/-- `n` neighbouring slots from `base` on, as places. -/
def Place.slots : Nat → Nat → List Place
  | _, 0 => []
  | base, n + 1 => ⟨base, []⟩ :: slots (base + 1) n

/-- Calls the entry from a frame that holds the `ref` arguments. -/
def exec (P : Program) (cut : Option Nat) (fuel : Nat) (i : Invocation) : Res Opd :=
  eval P cut fuel (.call i.entry (i.args.map .lit) (Place.slots 0 i.refs.length)) ⟨i.refs, 0⟩

/-- How a run ended. No two cases stand for the same event. -/
inductive Ending where
  /-- A return value, with the final values of the `ref` arguments. -/
  | returned (v : Val) (refs : List Val)
  /-- A panic with exactly this data. -/
  | panicked (data : List Felt)
  /-- An automatic gas withdrawal failed. -/
  | outOfGas
  /-- The budget did not cover the entry, so nothing ran. -/
  | refused
  /-- The run does not end. -/
  | diverged
  deriving DecidableEq

/-- The ending a result shows. The outer `none` is a timeout, which shows nothing, and the inner
`none` is a stuck run. -/
def Res.ending? : Res Opd → Option (Option Ending)
  | .timeout => none
  | .stuck | .jump .. => some none
  | .halt (.panic d) _ => some (some (.panicked d))
  | .halt .outOfGas _ => some (some .outOfGas)
  | .ok o s => some ((o.force s.env).map (.returned · s.env))

/-- The gas behaviour of one compiled artifact. -/
structure Tariff where
  /-- The budget does not cover the entry. -/
  refuses : Invocation → Bool
  /-- `some k`: the withdrawal after `k` successful ones fails. -/
  cut : Invocation → Option Nat
  /-- The gas that the run reports at its end. -/
  left : Invocation → Nat

/-- Unlimited gas that nobody counts. -/
def Tariff.free : Tariff := ⟨fun _ => false, fun _ => none, fun _ => 0⟩

/-- Only metered mode has a tariff. -/
def Tariff.at (τ : Tariff) : Mode → Tariff
  | .metered => τ
  | .unmetered => .free

/-- The endings of an invocation. `none` is a stuck run. -/
inductive Behaves (P : Program) (τ : Tariff) (i : Invocation) : Option Ending → Prop
  /-- The entry is refused. -/
  | refused : τ.refuses i = true → Behaves P τ i (some .refused)
  /-- Some amount of fuel shows the ending. -/
  | done (n : Nat) (r : Option Ending) : τ.refuses i = false →
      (exec P (τ.cut i) n i).ending? = some r → Behaves P τ i r
  /-- No amount of fuel is enough. -/
  | diverged : τ.refuses i = false → (∀ n, exec P (τ.cut i) n i = .timeout) →
      Behaves P τ i (some .diverged)

/-! ## Determinism -/

variable {P : Program} {τ : Tariff} {i : Invocation}

theorem Res.ending?_eq_none {r : Res Opd} : r.ending? = none ↔ r = .timeout := by
  cases r with
  | halt h => cases h <;> simp [Res.ending?]
  | _ => simp [Res.ending?]

theorem Res.timeout_of_ending {r : Res Opd} {x : Option Ending} (h : r.ending? = some x) :
    r ≠ .timeout := fun t => by rw [t] at h; exact nomatch h

/-- A result that was computed never shows divergence. -/
theorem Res.ending?_ne_diverged {r : Res Opd} : r.ending? ≠ some (some .diverged) := by
  cases r with
  | halt h => cases h <;> simp [Res.ending?]
  | _ => simp [Res.ending?]

/-- More fuel does not change what a run shows. -/
theorem exec_mono {cut : Option Nat} {n m : Nat} (h : exec P cut n i ≠ .timeout) (le : n ≤ m) :
    exec P cut m i = exec P cut n i := eval_mono h le

/-- **The source is deterministic.** An invocation has at most one ending, and it cannot both
have an ending and be stuck. -/
theorem Behaves.unique {a b : Option Ending} (x : Behaves P τ i a) (y : Behaves P τ i b) :
    a = b := by
  cases x with
  | refused h => cases y <;> simp_all
  | diverged h d => cases y with
    | refused => simp_all
    | diverged => rfl
    | done n _ _ e => exact absurd (d n) (Res.timeout_of_ending e)
  | done n _ h e => cases y with
    | refused => simp_all
    | diverged _ d => exact absurd (d n) (Res.timeout_of_ending e)
    | done m _ _ e' =>
      have same : exec P (τ.cut i) n i = exec P (τ.cut i) m i :=
        eval_agree (Res.timeout_of_ending e) (Res.timeout_of_ending e')
      rw [same, e'] at e
      exact (Option.some.inj e).symm

/-- Every invocation has an ending or is stuck. -/
theorem Behaves.exists (P : Program) (τ : Tariff) (i : Invocation) : ∃ r, Behaves P τ i r := by
  cases h : τ.refuses i with
  | true => exact ⟨_, .refused h⟩
  | false =>
    by_cases d : ∀ n, exec P (τ.cut i) n i = .timeout
    · exact ⟨_, .diverged h d⟩
    · obtain ⟨n, d⟩ := Classical.not_forall.mp d
      cases e : (exec P (τ.cut i) n i).ending? with
      | none => exact absurd (Res.ending?_eq_none.mp e) d
      | some r => exact ⟨r, .done n r h e⟩

/-- One computed run settles the behaviour. -/
theorem Behaves.iff_of_run {n : Nat} {r : Option Ending} (h : τ.refuses i = false)
    (e : (exec P (τ.cut i) n i).ending? = some r) (x : Option Ending) :
    Behaves P τ i x ↔ x = r :=
  ⟨fun b => b.unique (.done n r h e), fun q => q ▸ .done n r h e⟩

/-! ## Gas -/

/-- A run with a gas counter is the run without one, or it is out of gas. -/
theorem gas_only_stops (P : Program) (k n : Nat) (i : Invocation) :
    exec P (some k) n i = exec P none n i ∨ ∃ v, exec P (some k) n i = .halt .outOfGas v :=
  (((eval_cut P k n _) _).2.2 (Nat.zero_le k)).imp And.left And.left

/-- A run that passes `v` gas sites is unchanged exactly when at least `v` withdrawals succeed. -/
theorem gas_boundary (P : Program) (k n : Nat) (i : Invocation) {v : Nat}
    (h : (exec P none n i).visits = some v) :
    exec P (some k) n i = exec P none n i ↔ v ≤ k := by
  obtain ⟨_, no, cut⟩ := (eval_cut P k n _) ⟨i.refs, 0⟩
  rcases cut (Nat.zero_le k) with ⟨e, b⟩ | ⟨⟨w, e⟩, b⟩
  · exact ⟨fun _ => b v h, fun _ => e⟩
  · have := b v h
    exact ⟨fun g => absurd (g.symm.trans e) (no w), fun le => by omega⟩

theorem exec_uncut (P : Program) (n : Nat) (i : Invocation) (v : Nat) :
    exec P none n i ≠ .halt .outOfGas v := ((eval_cut P 0 n _) ⟨i.refs, 0⟩).2.1 v

/-- Without a gas counter no run is refused or out of gas. -/
theorem Behaves.free {r : Ending} (h : Behaves P .free i (some r)) :
    r ≠ .refused ∧ r ≠ .outOfGas := by
  cases h with
  | refused h => exact nomatch h
  | diverged => exact ⟨nofun, nofun⟩
  | done n _ _ e =>
    revert e
    simp only [Tariff.free]
    cases q : exec P none n i with
    | halt h v => cases h with
      | panic d => intro e; cases e; exact ⟨nofun, nofun⟩
      | outOfGas => exact absurd q (exec_uncut P n i v)
    | ok o s =>
      simp only [Res.ending?, Option.some.injEq, Option.map_eq_some_iff]
      rintro ⟨v, _, rfl⟩; exact ⟨nofun, nofun⟩
    | _ => simp [Res.ending?]

/-! ## Results have the declared types -/

section Typed

variable {α β : Type}

theorem M.bind_ok {m : M α} {k : α → M β} {s t : St} {b : β} (h : (m >>= k) s = .ok b t) :
    ∃ a u, m s = .ok a u ∧ k a u = .ok b t := by
  simp only [bind, M.seq] at h
  cases r : m s with
  | ok a u => rw [r] at h; exact ⟨a, u, rfl, h⟩
  | _ => rw [r] at h; exact nomatch h

theorem lift_ok {o : Option α} {a : α} {s t : St} (h : lift o s = .ok a t) :
    o = some a ∧ t = s := by
  cases o with
  | none => exact nomatch h
  | some b => cases h; exact ⟨rfl, rfl⟩

theorem require_ok {b : Bool} {s t : St} {u : Unit} (h : require b s = .ok u t) :
    b = true ∧ t = s := by
  cases b with
  | false => exact nomatch h
  | true => cases h; exact ⟨rfl, rfl⟩

theorem Place.readAll_slots : ∀ (old pre : List Val),
    Place.readAll (pre ++ old) (Place.slots pre.length old.length) = some old
  | [], _ => rfl
  | v :: old, pre => by
    have rest := Place.readAll_slots old (pre ++ [v])
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at rest
    simp [Place.slots, Place.readAll, Place.read, Val.get, rest]

/-- Writing every slot of a frame replaces the frame. -/
theorem writeAll_slots : ∀ (old new pre : List Val) (v : Nat), old.length = new.length →
    writeAll ((Place.slots pre.length old.length).zip new) ⟨pre ++ old, v⟩ =
      .ok () ⟨pre ++ new, v⟩
  | [], [], _, _, _ => rfl
  | o :: old, w :: new, pre, v, h => by
    have rest := writeAll_slots old new (pre ++ [w]) v (by simpa using h)
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at rest
    simp [Place.slots, writeAll, writePlace, bind, M.seq, getEnv, setEnv, lift, pure, Val.set, rest]

theorem values_lits {cut : Option Nat} {n : Nat} : ∀ {vs ws : List Val} {s t : St},
    values (eval P cut n) (vs.map .lit) s = .ok ws t → ws = vs ∧ t = s
  | [], _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | v :: vs, _, s, t, h => by
    obtain ⟨a, u, h₁, h⟩ := M.bind_ok h
    obtain ⟨b, w, h₂, h₃⟩ := M.bind_ok h
    cases n with
    | zero => exact nomatch h₁
    | succ n =>
      cases h₁
      obtain ⟨rfl, rfl⟩ := values_lits h₂
      cases h₃; exact ⟨rfl, rfl⟩

/-- A run that ends normally returns a value of the declared type and leaves values of the
declared types in the `ref` arguments. This holds for every program, checked or not. -/
theorem exec_typed {cut : Option Nat} {n : Nat} {o : Opd} {t : St}
    (h : exec P cut n i = .ok o t) : ∃ d v, P[i.entry]? = some d ∧ o = .val v ∧
      d.out.has v = true ∧ Ty.hasAll d.refs t.env = true := by
  cases n with
  | zero => exact nomatch h
  | succ n =>
    obtain ⟨d, _, h₁, h⟩ := M.bind_ok h
    obtain ⟨found, rfl⟩ := lift_ok h₁
    obtain ⟨vs, _, h₂, h⟩ := M.bind_ok h
    obtain ⟨-, rfl⟩ := values_lits h₂
    obtain ⟨caller, _, h₃, h⟩ := M.bind_ok h
    cases h₃
    obtain ⟨ws, _, h₄, h⟩ := M.bind_ok h
    obtain ⟨read, rfl⟩ := lift_ok h₄
    obtain ⟨_, _, h₅, h⟩ := M.bind_ok h
    obtain ⟨typed, rfl⟩ := require_ok h₅
    obtain ⟨_, _, _, h⟩ := M.bind_ok h
    obtain ⟨_, _, _, h⟩ := M.bind_ok h
    obtain ⟨out, _, _, h⟩ := M.bind_ok h
    obtain ⟨env, _, h₆, h⟩ := M.bind_ok h
    cases h₆
    obtain ⟨_, _, h₇, h⟩ := M.bind_ok h
    obtain ⟨results, rfl⟩ := require_ok h₇
    obtain ⟨_, _, h₈, h⟩ := M.bind_ok h
    cases h₈
    obtain ⟨_, _, h₉, h⟩ := M.bind_ok h
    cases h
    simp only [Bool.and_eq_true] at typed results
    have same := Place.readAll_slots i.refs []
    simp only [List.nil_append, List.length_nil] at same
    obtain rfl : i.refs = ws := Option.some.inj (same.symm.trans read)
    have written := fun v => writeAll_slots i.refs _ [] v
      ((Ty.hasAll_length typed.2).trans (Ty.hasAll_length results.2).symm)
    simp only [List.nil_append, List.length_nil] at written
    rw [written] at h₉
    cases h₉
    exact ⟨d, out, found, rfl, results.1, results.2⟩

/-- `exec_typed` for behaviours. -/
theorem Behaves.typed {v : Val} {rs : List Val} (h : Behaves P τ i (some (.returned v rs))) :
    ∃ d, P[i.entry]? = some d ∧ d.out.has v = true ∧ Ty.hasAll d.refs rs = true := by
  cases h with
  | done n _ _ e =>
    revert e
    cases q : exec P (τ.cut i) n i with
    | halt h => cases h <;> simp [Res.ending?]
    | ok o t =>
      obtain ⟨d, w, found, rfl, a, b⟩ := exec_typed q
      simp only [Res.ending?, Opd.force, Option.map_some, Option.some.injEq, Ending.returned.injEq]
      rintro ⟨rfl, rfl⟩; exact ⟨d, found, a, b⟩
    | _ => simp [Res.ending?]

end Typed

/-! ## The contract instance -/

/-- What an invocation shows. -/
structure Observation where
  /-- How the run ended. -/
  ending : Ending
  /-- The gas reported at the end. It is 0 in unmetered mode. -/
  gas : Nat
  deriving DecidableEq

/-- The admitted invocations of a program. Nothing here depends on how a run ends. -/
abbrev Program.Input (P : Program) (m : Mode) := { i : Invocation // P.admits m i = true }

/-- The meaning of the one program `P`. The observation type has no stuck case, so a stuck run
appears only as `honest _ _ none`, which `Source.Defined` forbids. Divergence is an observation;
a claim that a program ends has to exclude it. -/
def Program.meaning (P : Program) (m : Mode) (τ : Tariff) :
    Source.Semantics Program (P.Input m) Observation where
  admissible Q := Q = P
  possible Q i o := Q = P ∧ o.gas = (τ.at m).left i.1 ∧ Behaves P (τ.at m) i.1 (some o.ending)
  honest Q i r := Q = P ∧ match r with
    | some o => o.gas = (τ.at m).left i.1 ∧ Behaves P (τ.at m) i.1 (some o.ending)
    | none => Behaves P (τ.at m) i.1 none
  honest_possible h := h

/-- Unmetered mode ignores the tariff, so no published data can refuse or stop such a run. -/
theorem Program.meaning_unmetered (P : Program) (τ : Tariff) :
    P.meaning .unmetered τ = P.meaning .unmetered .free := rfl

/-- `Source.Defined` is exactly a nonempty domain without stuck runs. -/
theorem Program.defined_iff {P : Program} {m : Mode} {τ : Tariff} :
    Source.Defined (P.meaning m τ) P ↔
      Nonempty (P.Input m) ∧ ∀ i : P.Input m, ¬ Behaves P (τ.at m) i.1 none := by
  constructor
  · exact fun h => ⟨h.inhabited, fun i b => h.safe i ⟨rfl, b⟩⟩
  · rintro ⟨inhabited, safe⟩
    refine ⟨inhabited, rfl, fun i => ?_, fun i h => safe i h.2⟩
    obtain ⟨r, b⟩ := Behaves.exists P (τ.at m) i.1
    cases r with
    | none => exact absurd b (safe i)
    | some e => exact ⟨⟨e, (τ.at m).left i.1⟩, rfl, rfl, b⟩

/-- One admitted invocation has at most one observation. With `Source.Preserves.unique` this
makes every accepted target run agree, whatever its witness. -/
theorem Program.possible_unique {P Q : Program} {m : Mode} {τ : Tariff} {i : P.Input m}
    {x y : Observation} (hx : (P.meaning m τ).possible Q i x)
    (hy : (P.meaning m τ).possible Q i y) : x = y := by
  obtain ⟨_, g, a⟩ := hx
  obtain ⟨_, g', b⟩ := hy
  have e := Option.some.inj (a.unique b)
  cases x; cases y; simp_all

end HairyCairoSpec.Cairo
