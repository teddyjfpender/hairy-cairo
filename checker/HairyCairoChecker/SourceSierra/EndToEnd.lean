import HairyCairoChecker.SourceSierra.Claim
import HairyCairoChecker.Target.Words

/-!
# From source bytes to accepted CASM runs

An accepted source check and an accepted Sierra-to-CASM pass compose. The result is the end-to-end
statement of docs/spec/19-end-to-end.md with the bytes of the Cairo file on the source side.

| Theorem | Outcomes | Needs |
| --- | --- | --- |
| `Validated.endToEnd` | equal | Sierra types without panics |
| `Validated.exactWords` | equal, with the words of a panic in memory | `appendsPlaced` |
| `Validated.upToPanicData` | equal up to the words of a panic | |

These three hold at an honest placement of memory, and they say that a run exists. The next three hold at **every**
placement that a verifier accepts. They need no advice for a prover, and they do not say that a run exists.

| Theorem | Every accepted run | Needs |
| --- | --- | --- |
| `Validated.everyRun` | has the outcome of the source | Sierra types without panics |
| `Validated.everyRunWords` | has the outcome of the source, with the words of a panic in memory | `appendsPlaced` |
| `Validated.everyRunBlurred` | has the outcome of the source up to the words of a panic | |

The program can be compiled with or without gas, but it has no gas counter. So the source has no limit on its gas, and
a run cannot stop with `Out of gas` in place of a result. `Link.eq` joins the two groups: both speak about the same calls.

`exactWords` uses `Follows True`, the claim about runs that have their appends in memory. That is no
premise here: each accepted run of the machine gives such a run (`accepted_recorded`), because the
code of `array_append` is proved to write its element. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.EndToEnd HairyCairoSpec.Target
open HairyCairoChecker.V1.Target

variable {P S I J O Q R : Type}

/-! ## Calls from another index -/

/-- The calling convention for calls that `g` translates. -/
def acomap (a : Abi P I) (g : J → I) : Abi P J where
  legal := a.legal
  code := a.code
  entry b j := a.entry b (g j)
  args j := a.args (g j)
  width j := a.width (g j)
  base j := a.base (g j)
  slot j := a.slot (g j)

/-- Reading the artifact at another index is the same semantics. -/
theorem casm_comap (a : Abi P I) (view : View I O) (π : Prover P) (g : J → I) :
    (casm a view π).comap g = casm (acomap a g) (fun j => view (g j)) π := by
  refine Semantics.ext (fun _ => Iff.rfl) ?_ ?_ ?_
  · intro b j o
    constructor
    · rintro ⟨l, m, t, e, n, z, en, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
      exact ⟨l, m, t, e, n, z, en, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
    · rintro ⟨l, m, t, e, n, z, en, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
      exact ⟨l, m, t, e, n, z, en, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
  · intro b j o
    constructor
    · rintro ⟨l, e, hon, en, n, σ, c, pl, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
      exact ⟨l, e, hon, en, n, σ, c, pl, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
    · rintro ⟨l, e, hon, en, n, σ, c, pl, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
      exact ⟨l, e, hon, en, n, σ, c, pl, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
  · intro b j
    constructor
    · rintro ⟨l, hon, no | ⟨e, en, no⟩⟩
      · exact ⟨l, hon, .inl no⟩
      · refine ⟨l, hon, .inr ⟨e, en, fun o => ?_⟩⟩
        rintro ⟨n, σ, c, pl, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
        exact no o ⟨n, σ, c, pl, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
    · rintro ⟨l, hon, no | ⟨e, en, no⟩⟩
      · exact ⟨l, hon, .inl no⟩
      · refine ⟨l, hon, .inr ⟨e, en, fun o => ?_⟩⟩
        rintro ⟨n, σ, c, pl, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩
        exact no o ⟨n, σ, c, pl, ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩, r⟩

/-- One common observation for each input is enough when each side has only one. -/
theorem of_one {s : Semantics S J O} {t : Semantics P J O} {a : S} {b : P}
    (d : Defined s a) (e : Defined t b)
    (hs : ∀ j x y, s.possible a j x → s.possible a j y → x = y)
    (ht : ∀ j x y, t.possible b j x → t.possible b j y → x = y)
    (one : ∀ j, ∃ o, s.possible a j o ∧ t.possible b j o) : Preserves s t a b := by
  refine ⟨d, e.legal, e.safe, fun j o run => ?_, fun j o run => ?_⟩
  · obtain ⟨x, p, q⟩ := one j; cases ht j _ _ run q; exact p
  · obtain ⟨x, p, q⟩ := one j; cases hs j _ _ run p
    obtain ⟨y, r⟩ := e.total j
    cases ht j _ _ (t.honest_possible r) q; exact r

/-- **A pass from the source composes with the CASM pass**, under a reader `read` that may depend on
the source call. Each outcome of the source must be what the reader makes of some Sierra run. Then it is
what the reader makes of a result of the class, and the printed bound holds for every accepted run. -/
theorem source_whole {p : Sierra} {table} {A : Target.Artifact} {ns : Array Nat} {mode :
    Semantic.Mode}
    (h : Passes p table A mode ns) {s : Semantics S J O} {a : S} (g : J → Input p)
    (read : J → Seen → O)
    (d : Defined s a) (hs : ∀ j x y, s.possible a j x → s.possible a j y → x = y)
    (one : ∀ j, ∃ o, s.possible a j o ∧ ∃ H vs, Returns
      ((Target.meaning p).code table) H (g j).f.entry
      (Refine.Env.ofList ((g j).f.params.map Prod.fst) (g j).args) vs ∧
        o = read j (readout p mode (g j) (some vs.flatten))) :
    Preserves s (casm (acomap (abi p) g) (fun j c => read j (readout p mode (g j) c)) (prover p)) a A ∧
    (∀ j o, s.possible a j o → ∃ x, Typing.Allowed p (g j).f x mode ∧ o = read j (.outcome x)) ∧
    Paced (acomap (abi p) g) A fun j => price p A ns (g j) := by
  have low := ((h.covered.whole h.planned).comap g d.inhabited).through read
  have only : ∀ j, ∃ x, Typing.Allowed p (g j).f x mode ∧ ∀ o,
      (((sierra (Target.meaning p) (readout p mode)).comap g).through read).possible table j o →
        o = read j (.outcome x) := by
    intro j
    obtain ⟨x, allowed, only⟩ := h.covered.admitted.answer (g j)
    refine ⟨x, allowed, ?_⟩
    rintro _ ⟨seen, run, rfl⟩
    rw [(only seen).mp run]
  have up := of_one d low.source hs (fun j x y hx hy => by
    obtain ⟨_, _, only⟩ := only j
    exact (only x hx).trans (only y hy).symm) fun j => by
      obtain ⟨o, possible, G, vs, run, eq⟩ := one j
      exact ⟨o, possible, _, ⟨G, vs, run, rfl⟩, eq.symm⟩
  have both := up.trans low
  rw [casm_comap, casm_through] at both
  refine ⟨both, fun j o run => ?_, fun {i l e m n z} total en acc => ?_⟩
  · obtain ⟨x, allowed, only⟩ := only j
    exact ⟨x, allowed, only o ((up.possible_iff j o).mpr run)⟩
  · obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := acc
    exact h.covered.contained.bounded h.paced total en ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩

/-! ## The source side is defined -/

/-- A file with a call is inside the reviewed domain, and every call has an outcome. -/
theorem source_defined {src : ByteArray} (one : Nonempty (Call src)) : Defined (source src) src :=
    by
  have d := (Cairo.source_defined_iff (src := src) (m := .unmetered) (τ := .free)).mpr
    (one.elim fun x => ⟨x.1⟩)
  refine ⟨one, d.legal, fun j => ?_, fun j => d.safe j.1⟩
  obtain ⟨o, run⟩ := d.total j.1
  exact ⟨_, o, run, rfl⟩

/-- A call has one outcome. -/
theorem source_unique {src : ByteArray} (j : Call src) (x y : EndToEnd.Outcome)
    (hx : (source src).possible src j x) (hy : (source src).possible src j y) : x = y := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Cairo.meaning_unique ha hb]

/-! ## From cells to views -/

variable {p : V1.Sierra} {costs : Gas.Costs} {A : Target.Artifact} {mode : Semantic.Mode}
  {src : ByteArray} {table : List (Nat × Nat)} {ns : Array Nat}

/-- What the canonical view reads has the declared sizes. -/
theorem readout_render_eq {i : Input p} {vs : List Sierra.Value} {o : TypedFlow.Outcome}
    (sizes : vs.map List.length = widths p i.f)
    (h : readout p mode i (some vs.flatten) = .outcome o) : ∃ x, o.render x = vs := by
  unfold readout Target.decode at h
  dsimp only at h
  split at h
  · next found =>
    cases h
    have ok := List.find?_some found
    simp only [explains, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨_, same_groups (ok.1.2.trans sizes.symm) ok.2⟩
  · cases h

/-- The class of the CASM pass has one reader. -/
theorem size_covered {f : SFunc} (h : mode = .family → Typing.declaredPost p f ≠ none)
    (t : Nat) : valueSize p mode f t = wrapped p mode f t := by
  cases mode with
  | deterministic => rfl
  | family =>
    simp only [valueSize]
    split
    · rfl
    · next no => exact absurd no (h rfl)

theorem results_covered {f : SFunc}
    (h : mode = .family → Typing.declaredPost p f ≠ none) (vs : List Sierra.Value) :
    results p mode f vs = returned p mode f vs := by
  unfold results returned
  simp only [size_covered h]

/-- The last value of a panic result begins with its selector. -/
theorem selector_result {f : SFunc} {id : Nat} {data : TypedFlow.Ty} {rc : Bool}
    (post : Typing.declaredPost p f = some (.result id data rc))
    (last : f.rets.getLast? = some id) (core : panics p id = true) {vs : List Sierra.Value}
    {v : Sierra.Value} (tail : vs.getLast? = some v) : selector p .family f vs = v.headD 0 := by
  simp only [panics] at core
  simp only [selector, last, tail, valueSize, wrapped, post, core, ite_true, Option.isSome_some]

/-- The same next to leading results, such as the gas counter. -/
theorem selector_panicking {f : SFunc} {id : Nat} {data : TypedFlow.Ty} {ts : List TypedFlow.Ty}
    (post : Typing.declaredPost p f = some (.panicking ts (some (id, data))))
    (last : f.rets.getLast? = some id) (core : panics p id = true) {vs : List Sierra.Value}
    {v : Sierra.Value} (tail : vs.getLast? = some v) : selector p .family f vs = v.headD 0 := by
  simp only [panics] at core
  simp only [selector, last, tail, valueSize, wrapped, post, core, ite_true, Option.isSome_some]

/-- One size for each result, if the types have sizes at all. -/
theorem widths_length {f : SFunc} (some_ : widths p f ≠ []) : (widths p f).length = f.rets.length := by
  have go : ∀ (ts ns : List Nat), p.sizesOf ts = .ok ns → ns.length = ts.length := by
    intro ts
    induction ts with
    | nil => intro ns h; cases h; rfl
    | cons t ts ih =>
      intro ns h
      simp only [Sierra.sizesOf, List.mapM_cons] at h
      cases e : p.typeSize t with
      | none => rw [e] at h; cases h
      | some n =>
        rw [e] at h
        change (p.sizesOf ts >>= fun ms => pure (n :: ms)) = Except.ok ns at h
        cases r : p.sizesOf ts with
        | error => rw [r] at h; cases h
        | ok ms => rw [r] at h; cases h; simp [ih ms r]
  unfold widths at some_ ⊢
  split
  · next ns e => exact go _ _ e
  · next e => rw [e] at some_; exact absurd rfl some_

/-- The gas counter is one of the leading results. -/
theorem gasLeft_front {f : SFunc} {id : Nat} (last : f.rets.getLast? = some id)
    (plain : isGas p id = false) {vs : List Sierra.Value} {v : Sierra.Value}
    (long : (vs ++ [v]).length = f.rets.length) : gasLeft p f (vs ++ [v]) = gasLeft p f vs := by
  obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.mp last
  have same : front.length = vs.length := by
    rw [eq] at long; simpa using long.symm
  unfold gasLeft
  rw [eq, List.zip_append same, List.find?_append]
  have : (front ++ [id]).zip vs = front.zip vs := by
    have := List.zip_append (l₁ := front) (r₁ := [id]) (l₂ := vs) (r₂ := ([] : List Sierra.Value)) same
    simpa using this
  rw [this]
  cases (front.zip vs).find? fun x => isGas p x.1 <;> simp [plain]

/-- A success result has the selector 0. -/
theorem success_selector {id : Nat} {data : TypedFlow.Ty} {rc : Bool} {vs : List Sierra.Value}
    (h : TypedFlow.Typed (TypedFlow.successPost id data rc) vs) :
    ∃ v, vs.getLast? = some v ∧ v.headD 0 = 0 := by
  have one : ∀ {v}, (TypedFlow.successTy id data).Valid v → v.headD 0 = 0 := by
    intro v h
    cases (show TypedFlow.Good _ v from h) with
    | cons z _ => exact z
  cases rc with
  | false => cases h with | cons a b => cases b; exact ⟨_, rfl, one a⟩
  | true => cases h with | cons _ b => cases b with | cons a b => cases b; exact ⟨_, rfl, one a⟩

/-- The same after leading results. -/
theorem panicking_selector {id : Nat} {data : TypedFlow.Ty} {vs : List Sierra.Value} :
    ∀ {ts : List TypedFlow.Ty}, TypedFlow.Typed (ts ++ [TypedFlow.successTy id data]) vs →
    ∃ v, vs.getLast? = some v ∧ v.headD 0 = 0
  | [], h => success_selector (rc := false) h
  | _ :: ts, h => by
    cases h with
    | cons _ rest =>
      obtain ⟨v, tail, zero⟩ := panicking_selector (ts := ts) rest
      exact ⟨v, by rw [List.getLast?_cons, tail]; rfl, zero⟩

/-- **The comparison of cells gives the comparison of views**, for a covered artifact. -/
theorem Reads.blurred {i : Input p} {vs : List Sierra.Value} {o : EndToEnd.Outcome}
    {seen : TypedFlow.Outcome} {full : Prop} {heap : Sierra.Heap} (plain : readable p mode i.f = true)
    (allowed : Typing.Allowed p i.f seen mode) (sizes : vs.map List.length = widths p i.f)
    (h : readout p mode i (some vs.flatten) = .outcome seen)
    (reads : Reads full p mode i.f heap vs o) : blur o = blurredView p mode i (some vs.flatten)
      := by
  obtain ⟨x, same⟩ := readout_render_eq sizes h
  show _ = Target.blurred p mode i (readout p mode i (some vs.flatten))
  rw [h]
  cases mode with
  | deterministic =>
    cases seen with
    | success us =>
      cases show us = vs from same
      cases reads with
      | returned => rfl
      | panicked no => cases no
    | _ => exact absurd allowed (by simp [Typing.Allowed])
  | family =>
    obtain ⟨goal, post, allows⟩ := allowed
    have plain := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp plain).2).2
    simp only [post] at plain
    have same_ := results_covered (p := p) (mode := .family) (f := i.f) (fun _ => by
      rw [post]; nofun) vs
    cases goal with
    | payload | contract => cases plain
    | ordinary data =>
      have zero : selector p .family i.f vs = 0 := by
        simp only [selector, valueSize, wrapped, post, ite_self, Option.isSome_none, Bool.false_eq_true,
          ite_false]
        split <;> rfl
      cases seen with
      | success us =>
        cases show us = vs from same
        cases reads with
        | returned => rw [same_]; rfl
        | panicked _ one => exact absurd (zero.symm.trans one) (by decide +kernel)
      | _ => exact absurd allows id
    | result id data rc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at plain
      obtain ⟨⟨last, core⟩, dry⟩ := plain
      cases seen with
      | payload | emptySpan => exact allows.elim
      | panic => exact allows.elim
      | success us =>
        cases show us = vs from same
        obtain ⟨v, tail, zero⟩ := success_selector allows
        cases reads with
        | returned => rw [same_]; rfl
        | panicked _ one =>
          rw [selector_result post last core tail, zero] at one
          exact absurd one (by decide +kernel)
      | failure r n =>
        have one : selector p .family i.f vs = 1 := by
          have tail : vs.getLast? = some (1 :: (List.replicate n 0 ++ [x, x + 1])) := by
            rw [← same]; exact List.getLast?_concat
          exact (selector_result post last core tail).trans rfl
        cases reads with
        | returned zero => exact absurd (zero.symm.trans one) (by decide +kernel)
        | panicked => show Blurred.panicked _ = _; rw [gasLeft_none dry]; rfl
    | panicking ts r =>
      cases r with
      | none => cases plain
      | some y =>
      obtain ⟨id, data⟩ := y
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at plain
      obtain ⟨⟨last, core⟩, dry⟩ := plain
      cases seen with
      | payload | emptySpan => exact allows.elim
      | failure => exact allows.elim
      | success us =>
        cases show us = vs from same
        obtain ⟨v, tail, zero⟩ := panicking_selector allows
        cases reads with
        | returned => rw [same_]; rfl
        | panicked _ one =>
          rw [selector_panicking post last core tail, zero] at one
          exact absurd one (by decide +kernel)
      | panic front pad size =>
        obtain ⟨_, rfl⟩ := (show TypedFlow.Typed ts front ∧ pad = _ from allows)
        subst same
        have one : selector p .family i.f (front ++ [TypedFlow.errorCells
            (some (data.cells.length - 2)) x (x + size)]) = 1 :=
          (selector_panicking post last core List.getLast?_concat).trans rfl
        have long : (front ++ [TypedFlow.errorCells (some (data.cells.length - 2)) x
            (x + size)]).length = i.f.rets.length := by
          have := congrArg List.length sizes
          rw [List.length_map] at this
          refine this.trans (widths_length fun none => ?_)
          rw [none] at this
          simp [TypedFlow.Outcome.render] at this
        cases reads with
        | returned zero => exact absurd (zero.symm.trans one) (by decide +kernel)
        | panicked => exact congrArg Blurred.panicked (gasLeft_front last dry long)

/-- **What `Follows` says through the canonical view of a covered artifact.** -/
theorem Follows.simulates {L : Link p src table} (h : Covered p costs A mode)
    (f : Follows False p A.md mode src L) (plain : ∀ j, readable p mode (L.place j).f = true)
    (j : Call src) {H : Sierra.RunContext} {vs : List Sierra.Value}
    (run : Returns ((Target.meaning p).code costs) H (L.place j).f.entry
      (Refine.Env.ofList ((L.place j).f.params.map Prod.fst) (L.place j).args) vs) :
    ∃ o, (source src).possible src j o ∧ blur o = blurredView p mode (L.place j) (some vs.flatten)
      := by
  obtain ⟨seen, allowed, only⟩ := h.reads (fun _ s => s) (L.place j)
  have saw := (only _).mp ⟨H, vs, run, rfl⟩
  rw [h.admitted.priced.code] at run
  obtain ⟨sizes, o, possible, reads⟩ := f j H vs (recorded_runs run)
  exact ⟨o, possible, reads.blurred (plain j) allowed sizes saw⟩

theorem blur_exactly {o x : EndToEnd.Outcome} (h : blur o = .exactly x) : o = x := by
  unfold blur at h
  split at h <;> cases h
  rfl

/-! ## Words in memory -/

/-- The words that the two pointers of a panic enclose are those that `lastWords` reads. -/
theorem PanicWords.last {m : Memory} {cells words : List Felt} (h : PanicWords m cells words) :
    lastWords m cells = some words := by
  obtain ⟨few, front, a, b, rfl, rfl, holds⟩ := h
  rw [lastWords_append]
  unfold payload
  have far : (a + Felt.ofNat' words.length - a).val = words.length := by
    have := a.isLt
    rw [Felt.val_sub, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt few,
      Nat.add_mod_mod, show PRIME - a.val + (a.val + words.length) = PRIME + words.length by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt few]
  rw [far]
  have at_ : ∀ k, m (a + Felt.ofNat' k).val = m ((a.val + k) % PRIME) := fun k => by
    rw [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod]
  simp only [at_]
  clear few far at_
  suffices ∀ (xs : List Felt) (n : Nat), (∀ (k : Nat) x, xs[k]? = some x → m ((a.val + (n + k)) % PRIME) = some x) →
      (List.range xs.length).mapM (fun k => m ((a.val + (n + k)) % PRIME)) = some xs by
    simpa using this words 0 (by simpa using holds)
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro n holds
    have rest := ih (n + 1) fun k y h => by
      rw [Nat.add_assoc, Nat.add_comm 1 k]; exact holds (k + 1) y (by simpa using h)
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, holds 0 x rfl, List.mapM_map]
    have shift : ((fun k => m ((a.val + (n + k)) % PRIME)) ∘ Nat.succ) =
        fun k => m ((a.val + (n + 1 + k)) % PRIME) := by
      funext k
      simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 k]
    rw [shift, rest]
    rfl

/-- **One memory shows one message**, so a run cannot stand for two sources with different messages. -/
theorem PanicWords.unique {m : Memory} {cells a b : List Felt} (h : PanicWords m cells a)
    (g : PanicWords m cells b) : a = b := Option.some.inj (h.last.symm.trans g.last)

/-- The words of an outcome. Any other ending has none. -/
def wordsIn (o : EndToEnd.Outcome) : List Felt :=
  match o.ending with
  | .panicked ws => ws
  | _ => []

/-- Gives a panic these words. -/
def withWords (ws : List Felt) : Blurred → EndToEnd.Outcome
  | .exactly o => o
  | .panicked g => ⟨.panicked ws, g⟩

theorem withWords_blur (o : EndToEnd.Outcome) : withWords (wordsIn o) (blur o) = o := by
  obtain ⟨e, g⟩ := o
  cases e <;> rfl

/-- **`spoken` reads what `blurredView` reads, and the words from the memory.** -/
theorem spoken_withWords {i : Input p} {m : Memory} {cells ws : List Felt}
    (h : ∀ g, blurredView p mode i (some cells) = .panicked g → lastWords m cells = some ws) :
    spoken p mode i m (some cells) = withWords ws (blurredView p mode i (some cells)) := by
  unfold spoken blurredView at *
  simp only [Option.bind_some]
  generalize readout p mode i (some cells) = seen at *
  cases seen with
  | outcome o =>
    cases o with
    | success | emptySpan => rfl
    | payload => rw [h _ rfl]; rfl
    | failure => rw [h _ rfl]; rfl
    | panic => rw [h _ rfl]; rfl
  | _ => rfl

/-- **An accepted run of the machine is a Sierra run that has its appends in memory.** This is what
`Follows True` speaks about. It rests on the checked code of `array_append` and on no assumption. -/
theorem accepted_recorded {i : Input p} {l : Layout} {e n : Nat} {m : Memory} {z : Registers}
    (h : Contained p A) (ok : appendsPlaced p A.md A.report.envs = true)
    {render : Felt → List Sierra.Value} (a : Answers p A.md i render)
    (total : ∀ a, (m a).isSome) (entry : (abi p).entry A i e) (acc : Accepts (abi p) A i l e m n z) :
    ∃ vs, Returns (recorded True p A.md) ⟨m, l.base + A.casm.bytecode.toList.length⟩ i.f.entry
        (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) vs ∧
      Returns (strictMeaning p A.md) ⟨m, l.base + A.casm.bytecode.toList.length⟩ i.f.entry
        (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) vs ∧
      result (abi p) i m z = some vs.flatten :=
  let ⟨vs, run, read⟩ := h.placed (Bool.and_eq_true_iff.mp ok).1 a acc entry total
  ⟨vs, placed_runs ok run, run.unrecorded, read⟩

/-! ## The end-to-end statements -/

/-- The platform for calls that are given in source values. -/
abbrev calls (p : V1.Sierra) (L : Link p src table) : Abi Target.Artifact (Call src) :=
  acomap (abi p) L.place

/-- Every call has a Sierra run, and it shows the outcome of the source up to panic data. -/
theorem Validated.runs (h : Passes p costs A mode ns) {L : Link p src table}
    (follows : ∀ full, Follows full p A.md mode src L)
    (plain : ∀ j, readable p mode (L.place j).f = true) (j : Call src) :
    ∃ o, (source src).possible src j o ∧ ∃ H vs, Returns ((Target.meaning p).code costs) H
      (L.place j).f.entry (Refine.Env.ofList ((L.place j).f.params.map Prod.fst) (L.place j).args) vs ∧
        blur o = blurredView p mode (L.place j) (some vs.flatten) := by
  obtain ⟨_, run⟩ := (h.covered.admitted.defined (blurredView p mode)).total (L.place j)
  obtain ⟨G, vs, run, _⟩ := (sierra _ _).honest_possible run
  obtain ⟨o, possible, same⟩ := (follows False).simulates h.covered plain j run
  exact ⟨o, possible, G, vs, run, same⟩

/-- **From source bytes to every accepted CASM run at an honest placement of memory, with exact results.** For
programs whose Sierra types have no panic. A verifier accepts other placements too, and this does not cover them. -/
theorem Validated.endToEnd (h : Passes p costs A .deterministic ns)
    (v : Validated p A.md .deterministic src table) (H : Interface (Call src) Q R) :
    ∃ L : Link p src table, EndToEnd H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price p A ns (L.place j))
      (platform (calls p L) (fun j => exactView p (L.place j)) (calls p L).honestly) src A := by
  obtain ⟨L, follows, plain, _⟩ := v.follows
  obtain ⟨whole, shape, paced⟩ := source_whole h L.place (fun j => exactly p (L.place j))
    (source_defined v.inhabited) source_unique fun j => by
      obtain ⟨o, possible, G, vs, run, same⟩ := Validated.runs h follows plain j
      refine ⟨o, possible, G, vs, run, ?_⟩
      obtain ⟨seen, ⟨us, _, rfl, _⟩, only⟩ := h.covered.reads (fun _ s => s) (L.place j)
      have saw : readout p .deterministic (L.place j) (some vs.flatten) = _ :=
        (only _).mp ⟨G, vs, run, rfl⟩
      rw [show blurredView p .deterministic (L.place j) (some vs.flatten) =
        Target.blurred p .deterministic (L.place j)
          (readout p .deterministic (L.place j) (some vs.flatten)) from rfl, saw] at same
      rw [saw]
      exact blur_exactly same
  refine ⟨L, HairyCairoSpec.Target.endToEnd whole paced (fun j o run => ?_) H⟩
  obtain ⟨_, ⟨_, _, rfl, _⟩, rfl⟩ := shape j o run
  trivial

/-- **From source bytes to every accepted CASM run at an honest placement of memory, with exact results and the
words of each panic.** A verifier accepts other placements too, and this does not cover them.
The words are read from the memory of the accepted run, between the two pointers that the panic result
returns (`spoken`). `placed` is a check on the artifact. -/
theorem Validated.exactWords (h : Passes p costs A mode ns)
    (placed : appendsPlaced p A.md A.report.envs = true)
    (v : Validated p A.md mode src table) (H : Interface (Call src) Q R) :
    ∃ L : Link p src table, EndToEnd H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price p A ns (L.place j))
      (platformWith (calls p L) (fun j => spoken p mode (L.place j)) (calls p L).honestly) src A := by
  obtain ⟨L, follows, plain, _⟩ := v.follows
  have d := source_defined v.inhabited
  -- The source has one outcome for each call. Its words stand in for the memory until `reread`.
  have some_ : ∀ j, ∃ o, (source src).possible src j o := fun j =>
    (d.total j).imp fun _ run => (source src).honest_possible run
  let said := fun j => wordsIn (some_ j).choose
  have own : ∀ {j o}, (source src).possible src j o → o = withWords (said j) (blur o) := fun {j o} run => by
    rw [source_unique j o _ run (some_ j).choose_spec]
    exact (withWords_blur _).symm
  obtain ⟨whole, shape, paced⟩ := source_whole h L.place
    (fun j seen => withWords (said j) (Target.blurred p mode (L.place j) seen)) d source_unique fun j => by
      obtain ⟨o, possible, G, vs, run, same⟩ := Validated.runs h follows plain j
      exact ⟨o, possible, G, vs, run, (own possible).trans (congrArg _ same)⟩
  refine ⟨L, (HairyCairoSpec.Target.endToEnd whole paced (fun j o run => ?_) H).reread ?_⟩
  · obtain ⟨x, _, rfl⟩ := shape j o run
    cases x <;> trivial
  · intro j l e m n z total entry ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
    obtain ⟨seen, allowed, a⟩ := h.covered.admitted.answers (L.place j)
    obtain ⟨vs, run, ret, read⟩ := accepted_recorded h.covered.contained placed a total entry
      ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
    obtain ⟨sizes, o, possible, reads⟩ := follows True j _ vs run
    obtain ⟨x, rfl⟩ := (a.exact _ _).mp ret
    have same := reads.blurred (plain j) allowed sizes (readout_render allowed x (a.shape x))
    show spoken p mode (L.place j) m (result (abi p) (L.place j) m z) =
      withWords (said j) (blurredView p mode (L.place j) (result (abi p) (L.place j) m z))
    rw [read]
    refine spoken_withWords fun g saw => ?_
    have words : said j = wordsIn o := congrArg wordsIn
      (source_unique j _ _ (some_ j).choose_spec possible)
    rw [words]
    cases reads with
    | returned => rw [← same] at saw; cases saw
    | panicked _ _ told => exact (told trivial).last

/-- **The same up to the data of a panic**, for an artifact without the check of its appends. -/
theorem Validated.upToPanicData (h : Passes p costs A mode ns)
    (v : Validated p A.md mode src table) (H : Interface (Call src) Q R) :
    ∃ L : Link p src table, UpToPanicData H atMost
      (tariff ((source src).map blur) fun j _ => price p A ns (L.place j))
      (platform (calls p L) (fun j => blurredView p mode (L.place j)) (calls p L).honestly) src A
        := by
  obtain ⟨L, follows, plain, _⟩ := v.follows
  have d := source_defined v.inhabited
  obtain ⟨whole, shape, paced⟩ := source_whole h (s := (source src).map blur) (a := src) L.place
    (fun j => Target.blurred p mode (L.place j))
    ⟨v.inhabited, d.legal, fun j => (d.total j).elim fun o run => ⟨_, o, run, rfl⟩, d.safe⟩
    (by
      rintro j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      rw [source_unique j a b ha hb])
    fun j => by
      obtain ⟨o, possible, G, vs, run, same⟩ := Validated.runs h follows plain j
      exact ⟨_, ⟨o, possible, rfl⟩, G, vs, run, same⟩
  refine ⟨L, HairyCairoSpec.Target.endToEnd whole paced (fun j o run => ?_) H⟩
  obtain ⟨x, _, rfl⟩ := shape j o run
  cases x <;> trivial

/-! ## Every placement -/

/-- **There is at most one link** (`Link.only`). So two claims about links of one table speak about the same calls. -/
theorem Link.eq (L M : Link p src table) :
    L = M := by
  have same : ∀ {i j : Input p}, i.f = j.f → i.args = j.args → i.rc = j.rc → i = j := by
    rintro ⟨⟩ ⟨⟩ f a r
    cases f; cases a; cases r; rfl
  have place : L.place = M.place := funext fun j =>
    same (L.only M j).1 (L.only M j).2 ((L.base j).trans (M.base j).symm)
  cases L; cases M; cases place; rfl

/-- A bound on the steps of the calls of `p` is one for the calls of the source. -/
theorem paced_calls {price : Input p → Nat} (paced : Paced (abi p) A price) (L : Link p src table) :
    Paced (calls p L) A fun j => price (L.place j) :=
  fun total entry ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ => paced total entry ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩

/-- The source returns or panics for every call of a covered program, because the Sierra program has a run. -/
theorem Follows.settled (h : Covered p costs A mode) {L : Link p src table}
    (follows : Follows False p A.md mode src L) {j : Call src} {o : EndToEnd.Outcome}
    (possible : (source src).possible src j o) : o.Settled := by
  obtain ⟨_, run⟩ := (h.admitted.defined (blurredView p mode)).total (L.place j)
  obtain ⟨G, vs, ran, _⟩ := (sierra _ _).honest_possible run
  rw [h.admitted.priced.code] at ran
  obtain ⟨_, x, shows, reads⟩ := follows j G vs (recorded_runs ran)
  rw [source_unique j o x possible shows]
  cases reads <;> trivial

theorem blur_settled {o : EndToEnd.Outcome} (h : o.Settled) : (blur o).Settled := by
  obtain ⟨e, g⟩ := o
  cases e <;> first | exact trivial | exact ⟨h, rfl⟩

/-- **Every accepted run at every placement of memory has the outcome of the source.** For programs whose Sierra
types have no panic. It does not say that a run exists. -/
theorem Validated.everyRun (h : Covered p costs A .deterministic)
    (v : Validated p A.md .deterministic src table) {price : Input p → Nat}
    (paced : Paced (abi p) A price) (H : Interface (Call src) Q R) :
    ∃ L : Link p src table, SoundOnly H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price (L.place j))
      (platform (calls p L) (fun j => exactView p (L.place j)) anywhere) (fun _ => True) src A := by
  obtain ⟨L, follows, plain, _⟩ := v.follows
  have d := source_defined v.inhabited
  refine ⟨L, sound_everywhere (π := prover p) d.legal (checkComplete_ok h.admitted.gate.complete.1)
    (v.inhabited.elim fun j => ⟨j, trivial⟩)
    (fun j _ => (d.total j).imp fun _ run => (source src).honest_possible run) (fun j o _ run => ?_)
    (paced_calls paced L) (fun _ _ _ run => (follows False).settled h run) H⟩
  rw [← casm_comap (abi p) (exactView p) (prover p) L.place] at run
  obtain ⟨G, vs, ran, rfl⟩ := h.reflect (exactView p) (prover p) (L.place j) o run
  obtain ⟨o, possible, same⟩ := (follows False).simulates h plain j ran
  obtain ⟨seen, ⟨us, _, rfl, _⟩, only⟩ := h.reads (fun _ s => s) (L.place j)
  have saw : readout p .deterministic (L.place j) (some vs.flatten) = _ := (only _).mp ⟨G, vs, ran, rfl⟩
  rw [show blurredView p .deterministic (L.place j) (some vs.flatten) =
    Target.blurred p .deterministic (L.place j)
      (readout p .deterministic (L.place j) (some vs.flatten)) from rfl, saw] at same
  show (source src).possible src j
    (exactly p (L.place j) (readout p .deterministic (L.place j) (some vs.flatten)))
  have eq : o = exactly p (L.place j) (.outcome (.success us)) := blur_exactly same
  rw [saw, ← eq]
  exact possible

/-- **Every accepted run at every placement of memory has the outcome of the source, with the words of a panic.** The
words are read from the memory of the run. `placed` is a check on the artifact. It does not say that a run exists. -/
theorem Validated.everyRunWords (h : Covered p costs A mode)
    (placed : appendsPlaced p A.md A.report.envs = true)
    (v : Validated p A.md mode src table) {price : Input p → Nat} (paced : Paced (abi p) A price)
    (H : Interface (Call src) Q R) :
    ∃ L : Link p src table, SoundOnly H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price (L.place j))
      (platformWith (calls p L) (fun j => spoken p mode (L.place j)) anywhere) (fun _ => True) src A := by
  obtain ⟨L, follows, plain, _⟩ := v.follows
  have d := source_defined v.inhabited
  refine ⟨L, sound_looking (s := source src) d.legal (checkComplete_ok h.admitted.gate.complete.1)
    (v.inhabited.elim fun j => ⟨j, trivial⟩)
    (fun j _ => (d.total j).imp fun _ run => (source src).honest_possible run)
    (fun {j l e m n z} _ total entry acc => ?_)
    (paced_calls paced L) (fun _ _ _ run => (follows False).settled h run) H⟩
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := acc
  obtain ⟨seen, allowed, a⟩ := h.admitted.answers (L.place j)
  obtain ⟨vs, run, ret, read⟩ := accepted_recorded h.contained placed a total entry
    ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
  obtain ⟨sizes, o, possible, reads⟩ := follows True j _ vs run
  obtain ⟨x, rfl⟩ := (a.exact _ _).mp ret
  have same := reads.blurred (plain j) allowed sizes (readout_render allowed x (a.shape x))
  show (source src).possible src j (spoken p mode (L.place j) m (result (abi p) (L.place j) m z))
  rw [read, spoken_withWords (ws := wordsIn o) fun g saw => ?_, ← same, withWords_blur]
  · exact possible
  · cases reads with
    | returned => rw [← same] at saw; cases saw
    | panicked _ _ told => exact (told trivial).last

/-- **The same up to the words of a panic**, for an artifact without the check of its appends. -/
theorem Validated.everyRunBlurred (h : Covered p costs A mode) (v : Validated p A.md mode src table)
    {price : Input p → Nat} (paced : Paced (abi p) A price) (H : Interface (Call src) Q R) :
    ∃ L : Link p src table, SoundOnly H atMost Blurred.Settled
      (tariff ((source src).map blur) fun j _ => price (L.place j))
      (platform (calls p L) (fun j => blurredView p mode (L.place j)) anywhere) (fun _ => True) src A := by
  obtain ⟨L, follows, plain, _⟩ := v.follows
  have d := source_defined v.inhabited
  refine ⟨L, sound_everywhere (π := prover p) (s := (source src).map blur) d.legal
    (checkComplete_ok h.admitted.gate.complete.1) (v.inhabited.elim fun j => ⟨j, trivial⟩)
    (fun j _ => (d.total j).elim fun o run => ⟨_, o, (source src).honest_possible run, rfl⟩)
    (fun j o _ run => ?_) (paced_calls paced L) ?_ H⟩
  · rw [← casm_comap (abi p) (blurredView p mode) (prover p) L.place] at run
    obtain ⟨G, vs, ran, rfl⟩ := h.reflect (blurredView p mode) (prover p) (L.place j) o run
    obtain ⟨o, possible, same⟩ := (follows False).simulates h plain j ran
    exact ⟨o, possible, same⟩
  · rintro j _ _ ⟨o, possible, rfl⟩
    exact blur_settled ((follows False).settled h possible)

end HairyCairoChecker.V1.SourceSierra
