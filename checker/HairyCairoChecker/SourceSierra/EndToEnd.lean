import HairyCairoChecker.SourceSierra.Claim

/-!
# From source bytes to accepted CASM runs

An accepted source check and an accepted Sierra-to-CASM pass compose. The result is the end-to-end
statement of docs/spec/19-end-to-end.md with the bytes of the Cairo file on the source side. Two
statements exist. `Validated.endToEnd` compares every outcome and needs a program that never panics.
`Validated.upToPanicData` covers panics as well and hides their data, because the CASM pass does not
yet say what the words of a panic are. See docs/spec/24-source-to-sierra.md.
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

/-- **A pass from the source composes with the exact CASM pass.** -/
theorem source_exact {p : Sierra} {table} {A : Target.Artifact} {ns : Array Nat}
    (h : Passes p table A .deterministic ns) {s : Semantics S J EndToEnd.Outcome} {a : S} (g : J →
      Input p)
    (d : Defined s a) (hs : ∀ j x y, s.possible a j x → s.possible a j y → x = y)
    (one : ∀ j, ∃ o, s.possible a j o ∧ ∃ H vs, Returns
      ((Target.meaning p).code table) H (g j).f.entry
      (Refine.Env.ofList ((g j).f.params.map Prod.fst) (g j).args) vs ∧
        o = exactView p (g j) (some vs.flatten))
    (H : Interface J Q R) :
    EndToEnd H atMost Outcome.Settled (tariff s fun j _ => price p A ns (g j))
      (platform (acomap (abi p) g) (fun j => exactView p (g j)) (acomap (abi p) g).honestly) a A
        := by
  have dn := h.covered.admitted.defined (exactView p)
  have nonempty := d.inhabited
  have det : ∀ j x y, ((sierra (Target.meaning p) (exactView p)).comap g).possible table j x →
      ((sierra (Target.meaning p) (exactView p)).comap g).possible table j y → x = y := by
    intro j x y hx hy
    obtain ⟨o, _, only⟩ := h.covered.reads (exactly p) (g j)
    exact ((only x).mp hx).trans ((only y).mp hy).symm
  have up : Preserves s ((sierra (Target.meaning p) (exactView p)).comap g) a table :=
    of_one d ⟨nonempty, dn.legal, fun j => dn.total (g j), fun j => dn.safe (g j)⟩ hs det one
  have low := ((h.covered.whole h.planned).read (exactly p)).comap g nonempty
  have both := up.trans low
  rw [casm_comap] at both
  refine endToEnd both (fun {i l e m n z} total en acc => ?_) (fun j o run => ?_) H
  · obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := acc
    exact h.covered.contained.bounded h.paced total en ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
  · obtain ⟨x, _, only⟩ := h.covered.reads (exactly p) (g j)
    have := ((up.possible_iff j o).mpr run)
    exact (h.exact (Q := Unit) (R := Unit) ⟨fun _ _ _ _ => True, fun _ _ _ => (),
      fun _ _ _ => trivial⟩).settles (i := g j) (tr := []) (o := o) trivial ⟨rfl, this⟩

/-- **A pass from the source composes with the pass for panic results.** -/
theorem source_blurred {p : Sierra} {table} {A : Target.Artifact} {ns : Array Nat} {mode :
    Semantic.Mode}
    (h : Passes p table A mode ns) {s : Semantics S J Blurred} {a : S} (g : J → Input p)
    (d : Defined s a) (hs : ∀ j x y, s.possible a j x → s.possible a j y → x = y)
    (one : ∀ j, ∃ o, s.possible a j o ∧ ∃ H vs, Returns
      ((Target.meaning p).code table) H (g j).f.entry
      (Refine.Env.ofList ((g j).f.params.map Prod.fst) (g j).args) vs ∧
        o = blurredView p mode (g j) (some vs.flatten))
    (H : Interface J Q R) :
    UpToPanicData H atMost (tariff s fun j _ => price p A ns (g j))
      (platform (acomap (abi p) g) (fun j => blurredView p mode (g j)) (acomap (abi p)
        g).honestly) a A := by
  have dn := h.covered.admitted.defined (blurredView p mode)
  have nonempty := d.inhabited
  have det : ∀ j x y, ((sierra (Target.meaning p) (blurredView p mode)).comap g).possible table j
    x →
      ((sierra (Target.meaning p) (blurredView p mode)).comap g).possible table j y → x = y := by
    intro j x y hx hy
    obtain ⟨o, _, only⟩ := h.covered.reads (blurred p mode) (g j)
    exact ((only x).mp hx).trans ((only y).mp hy).symm
  have up : Preserves s ((sierra (Target.meaning p) (blurredView p mode)).comap g) a table :=
    of_one d ⟨nonempty, dn.legal, fun j => dn.total (g j), fun j => dn.safe (g j)⟩ hs det one
  have low := ((h.covered.whole h.planned).read (blurred p mode)).comap g nonempty
  have both := up.trans low
  rw [casm_comap] at both
  refine endToEnd both (fun {i l e m n z} total en acc => ?_) (fun j o run => ?_) H
  · obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := acc
    exact h.covered.contained.bounded h.paced total en ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
  · obtain ⟨x, _, only⟩ := h.covered.reads (blurred p mode) (g j)
    have := ((up.possible_iff j o).mpr run)
    exact (h.upToPanicData (Q := Unit) (R := Unit) ⟨fun _ _ _ _ => True, fun _ _ _ => (),
      fun _ _ _ => trivial⟩).settles (i := g j) (tr := []) (o := o) trivial ⟨rfl, this⟩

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
    {seen : TypedFlow.Outcome} {heap : Sierra.Heap} (plain : readable p mode i.f = true)
    (allowed : Typing.Allowed p i.f seen mode) (sizes : vs.map List.length = widths p i.f)
    (h : readout p mode i (some vs.flatten) = .outcome seen)
    (reads : Reads False p mode i.f heap vs o) : blur o = blurredView p mode i (some vs.flatten)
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
    | payload => cases plain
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
      | payload => exact allows.elim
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
      | payload => exact allows.elim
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

/-! ## The two end-to-end statements -/

/-- The platform for calls that are given in source values. -/
abbrev calls (p : V1.Sierra) (L : Link p src table) : Abi Target.Artifact (Call src) :=
  acomap (abi p) L.place

/-- **From source bytes to every accepted CASM run, with exact results.** For programs whose Sierra
types have no panic. -/
theorem Validated.endToEnd (h : Passes p costs A .deterministic ns)
    (v : Validated p A.md .deterministic src table) (H : Interface (Call src) Q R) :
    ∃ L : Link p src table, EndToEnd H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price p A ns (L.place j))
      (platform (calls p L) (fun j => exactView p (L.place j)) (calls p L).honestly) src A := by
  obtain ⟨L, follows, plain, _⟩ := v.follows
  refine ⟨L, source_exact h L.place (source_defined v.inhabited) source_unique (fun j => ?_) H⟩
  obtain ⟨o, run⟩ := (h.covered.admitted.defined (exactView p)).total (L.place j)
  obtain ⟨G, vs, run, _⟩ := (sierra _ _).honest_possible run
  obtain ⟨o', possible, same⟩ := (follows False).simulates h.covered plain j run
  refine ⟨o', possible, G, vs, run, ?_⟩
  obtain ⟨seen, ⟨us, _, rfl, _⟩, only⟩ := h.covered.reads (fun _ s => s) (L.place j)
  have saw : readout p .deterministic (L.place j) (some vs.flatten) = _ :=
    (only _).mp ⟨G, vs, run, rfl⟩
  show o' = exactly p _ _
  rw [show blurredView p .deterministic (L.place j) (some vs.flatten) =
    Target.blurred p .deterministic (L.place j)
      (readout p .deterministic (L.place j) (some vs.flatten)) from rfl, saw] at same
  rw [saw]
  exact blur_exactly same

/-- **The same for programs that can panic, up to the data of a panic.** -/
theorem Validated.upToPanicData (h : Passes p costs A mode ns)
    (v : Validated p A.md mode src table) (H : Interface (Call src) Q R) :
    ∃ L : Link p src table, UpToPanicData H atMost
      (tariff ((source src).map blur) fun j _ => price p A ns (L.place j))
      (platform (calls p L) (fun j => blurredView p mode (L.place j)) (calls p L).honestly) src A
        := by
  obtain ⟨L, follows, plain, _⟩ := v.follows
  have d := source_defined v.inhabited
  refine ⟨L, source_blurred h L.place ⟨v.inhabited, d.legal, fun j => ?_, d.safe⟩ ?_ (fun j =>
    ?_) H⟩
  · obtain ⟨o, run⟩ := d.total j
    exact ⟨_, o, run, rfl⟩
  · rintro j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [source_unique j a b ha hb]
  · obtain ⟨o, run⟩ := (h.covered.admitted.defined (blurredView p mode)).total (L.place j)
    obtain ⟨G, vs, run, _⟩ := (sierra _ _).honest_possible run
    obtain ⟨o', possible, same⟩ := (follows False).simulates h.covered plain j run
    exact ⟨_, ⟨o', possible, rfl⟩, G, vs, run, same⟩

end HairyCairoChecker.V1.SourceSierra
