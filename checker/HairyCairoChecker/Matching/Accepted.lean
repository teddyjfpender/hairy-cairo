import HairyCairoChecker.Matching.Blocks
import HairyCairoChecker.SierraCasm.Progress

/-! # Programs whose meaning is known to be defined

`blocks_preserved` and `placed_preserves` ask that the source is `Defined` and `Settled`. For a
program that an existing analysis accepts, both hold for the Sierra side. The witness carries them
back to the blocks, so the results below have no premise about the meaning of the source.
-/

namespace HairyCairoChecker.Matching

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Simulation
open HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Source (Defined Preserves)

/-- On these arguments every path finishes, and the results are one outcome at any allocation
address. The outcome is the same in every context. -/
def Resolved (p : V1.Sierra) (md : Meta) (f : SFunc) (args : List Refine.Value) : Prop :=
  ∃ o : Outcome, ∀ H,
    AllPaths (strictMeaning p md) H f.entry (Env.ofList (f.params.map (·.1)) args) ∧
    ∀ ys, Refine.Returns (strictMeaning p md) H f.entry (Env.ofList (f.params.map (·.1)) args) ys ↔
      ∃ x, ys = o.render x

section Sources

variable {p : V1.Sierra} {md : Meta} {f : SFunc} {args : List Refine.Value}

/-- From the semantic gate. -/
theorem resolved_of_accepted {c : V1.Casm} {t : Cert} {r : V1.Report} {mode : Semantic.Mode}
    (h : Semantic.Accepted p c t md r mode) (hf : f ∈ p.funcs)
    (ha : Automatic.Admissible p f args) : Resolved p md f args := by
  obtain ⟨_, o, _, exact_, _⟩ := h.sound hf ha
  exact ⟨o, fun H => ⟨h.tree hf ha H, (exact_ H).2⟩⟩

/-- From one successful evaluation, without CASM. The analysis behind `evaluate` does not depend on
the arguments, so one sample covers every admissible tuple. -/
theorem resolved_of_evaluate {sample vs : List Refine.Value}
    (h : Automatic.evaluate p md f sample = .ok vs) (ha : Automatic.Admissible p f args) :
    Resolved p md f args := by
  unfold Automatic.evaluate at h
  split at h
  · rename_i a _
    obtain ⟨_, _, params, _, _, runner⟩ := a
    obtain ⟨ins, hi, typed⟩ := ha
    cases Option.some.inj (hi.symm.trans params)
    obtain ⟨_, runs⟩ := runner.valid _ (typed.env _)
    refine ⟨.success _, fun H => ⟨(runs H).allPaths, fun ys => ⟨fun r => ⟨0, (runs H).unique r⟩, ?_⟩⟩⟩
    rintro ⟨_, rfl⟩
    exact (runs H).returns
  · cases h

end Sources

variable {I E R : Type} {inv : I → Nat × List Refine.Value}
  {enforced reference : I → RunContext → Prop} {sub : ∀ i H, reference i H → enforced i H}
  {shown : Decl → Events E} {decode : List Refine.Value → R → Prop} {p : V1.Sierra} {md : Meta}
  {legal : V1.Sierra → Prop}

/-- Every invocation names a function and is resolved. -/
def Covers (p : V1.Sierra) (md : Meta) (inv : I → Nat × List Refine.Value) : Prop :=
  ∀ i, ∃ f, p.funcs[(inv i).1]? = some f ∧ Resolved p md f (inv i).2

/-- Every invocation names a function of an accepted program and has typed arguments. -/
theorem covers_of_accepted {c : V1.Casm} {t : Cert} {r : V1.Report} {mode : Semantic.Mode}
    (h : Semantic.Accepted p c t md r mode)
    (typed : ∀ i, ∃ f, p.funcs[(inv i).1]? = some f ∧ Automatic.Admissible p f (inv i).2) :
    Covers p md inv := fun i => by
  obtain ⟨f, hf, ha⟩ := typed i
  exact ⟨f, hf, resolved_of_accepted h (List.mem_of_getElem? hf) ha⟩

/-- **The Sierra program is defined**, if every input has an honest context and every returned
tuple can be decoded. -/
theorem target_defined [Nonempty I] (covers : Covers p md inv) (readable : legal p)
    (contexts : ∀ i, ∃ H, reference i H) (total : ∀ vs, ∃ r, decode vs r) :
    Defined (target legal md inv enforced reference sub shown decode).semantics p := by
  refine Machine.defined_of_ok ‹_› readable contexts ?_ ?_
  · intro i H _
    obtain ⟨f, hf, _⟩ := covers i
    exact ⟨_, _, by simp only [entry, hf]; rfl, rfl⟩
  · rintro i H _ _ ⟨e, he, rfl⟩
    obtain ⟨f, hf, _, all⟩ := covers i
    simp only [entry, hf] at he
    cases he
    exact sierra_settles (SierraSteps.finishes (all H).1 fun _ _ => trivial) fun vs _ => total vs

/-- **It is settled if it shows no events.** Any accepted context gives a result that an honest one
gives too, since the outcome does not depend on the context. -/
theorem target_settled (covers : Covers p md inv) (contexts : ∀ i, ∃ H, reference i H)
    (mute : ∀ d i ins b outs, shown d i ins b outs = []) :
    (target legal md inv enforced reference sub shown decode).Settled p := by
  have silent (s t) : (statementEvents shown p).sierra (strictMeaning p md) s t = [] := by
    have none i ins b outs : statementEvents shown p i ins b outs = [] := by
      unfold statementEvents Declarations.events
      cases p.stmts[i]? with
      | none => rfl
      | some st => cases st with
        | ret => rfl
        | invoke lf => cases h : (declarationsOf p).libfuncs.lookup lf <;> simp only [h, mute]
    unfold Events.sierra
    repeat' split
    all_goals first | rfl | exact none ..
  have quiet {i H n s es t} (h : ((target legal md inv enforced reference sub shown decode).sys p
      i H).Steps n s es t) : es = [] := by
    induction h with
    | refl => rfl
    | cons a _ ih => rw [a.1, ih, List.append_nil]; exact silent ..
  rintro i ⟨es, r⟩ ⟨H, _, n, _, ⟨e, he, rfl⟩, run⟩
  obtain ⟨f, hf, _, all⟩ := covers i
  obtain ⟨H', hH'⟩ := contexts i
  have he' := he
  simp only [entry, hf] at he'
  cases he'
  obtain ⟨_, steps, _⟩ := id run
  obtain rfl := quiet (i := i) steps
  obtain ⟨vs, ret, dec⟩ := (sierra_returns r).mp ⟨n, _, run⟩
  obtain ⟨n', _, run'⟩ := (sierra_returns r).mpr ⟨vs, ((all H').2 vs).mpr (((all H).2 vs).mp ret), dec⟩
  obtain ⟨_, steps', _⟩ := id run'
  obtain rfl := quiet (i := i) steps'
  exact ⟨H', _, n', hH', ⟨_, he, rfl⟩, run'⟩

/-- Either of these gives `Settled`: honest contexts are all the accepted ones, or no events. -/
def Plain (enforced reference : I → RunContext → Prop) (shown : Decl → Events E) : Prop :=
  (∀ i H, enforced i H → reference i H) ∨ ∀ d i ins b outs, shown d i ins b outs = []

private theorem plain_settled (covers : Covers p md inv) (contexts : ∀ i, ∃ H, reference i H)
    (plain : Plain enforced reference shown) :
    (target legal md inv enforced reference sub shown decode).Settled p :=
  plain.elim (fun h => Machine.settled_of_closed _ _ h) (target_settled covers contexts)

/-- **Blocks of a covered program are preserved.** No premise speaks about the meaning of the
blocks. -/
theorem covered_blocks [Nonempty I] {b : Blocks} {w : Witness Place}
    (ok : Relocate.checker.refusals b.code (listing p) w = []) (table : b.decls = declarationsOf p)
    (covers : Covers p md inv) (readable : legal p) (contexts : ∀ i, ∃ H, reference i H)
    (total : ∀ vs, ∃ r, decode vs r) (plain : Plain enforced reference shown)
    (quiet : ∀ d, silent d = true → ∀ i, shown d i [] 0 [] = []) :
    Preserves (blockMachine (sitesOf p md) inv enforced reference sub shown decode).semantics
      (target legal md inv enforced reference sub shown decode).semantics b p :=
  blocks_preserved_back ok table quiet (target_defined covers readable contexts total)
    (plain_settled covers contexts plain)

/-- The same for the blocks as `LirSierra` reconstructs them. -/
theorem covered_placed [Nonempty I] {lir sierra cert : Json} {lh sh : String}
    {v : LirSierra.Translation} (ok : LirSierra.check lir sierra cert lh sh = .ok v)
    (covers : Covers v.target md inv) (readable : legal v.target)
    (contexts : ∀ i, ∃ H, reference i H) (total : ∀ vs, ∃ r, decode vs r)
    (plain : Plain enforced reference shown) :
    Preserves (placed md inv enforced reference sub shown decode).semantics
      (target legal md inv enforced reference sub shown decode).semantics v v.target :=
  placed_preserves_back ok (target_defined covers readable contexts total)
    (plain_settled covers contexts plain)

/-! ## The check for one compiled program -/

/-- A call of a declared function with arguments of its types. -/
abbrev Call (p : V1.Sierra) :=
  {x : Nat × List Refine.Value // ∃ f, p.funcs[x.1]? = some f ∧ Automatic.Admissible p f x.2}

/-- What `certify` establishes. -/
structure Certified (p : V1.Sierra) (md : Meta) (code : Listing) : Prop where
  /-- The program was read from an artifact. -/
  readable : ∃ j, V1.Sierra.parse j = .ok p
  /-- The semantic gate accepts it. -/
  gate : ∃ c t r mode, Semantic.Accepted p c t md r mode
  /-- Some witness relates the blocks to it. -/
  related : ∃ w, Relocate.checker.refusals code (listing p) w = []

/-- **For a certified program the blocks are preserved at every typed call.** What remains is about
the level, not about the program: honest contexts exist, every tuple can be decoded, silent
statements show nothing, and `Plain`. -/
theorem Certified.preserves {code : Listing} (h : Certified p md code)
    {enforced reference : Call p → RunContext → Prop} {sub : ∀ i H, reference i H → enforced i H}
    (contexts : ∀ i, ∃ H, reference i H) (total : ∀ vs, ∃ r, decode vs r)
    (plain : Plain enforced reference shown)
    (quiet : ∀ d, silent d = true → ∀ i, shown d i [] 0 [] = []) :
    Preserves (blockMachine (sitesOf p md) (·.val) enforced reference sub shown decode).semantics
      (target (fun p => ∃ j, V1.Sierra.parse j = .ok p) md (·.val) enforced reference sub shown
        decode).semantics ⟨declarationsOf p, code⟩ p := by
  obtain ⟨readable, ⟨_, _, _, _, gate⟩, _, ok⟩ := h
  obtain ⟨_, some_, typed⟩ := gate.complete
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨xs, hx⟩ := typed f hf
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hf
  have : Nonempty (Call p) := ⟨⟨(k, xs), f, hk, hx⟩⟩
  exact covered_blocks ok rfl (covers_of_accepted gate fun i => i.property) readable contexts total
    plain quiet

/-- Read a Sierra document, run the semantic gate and check a witness for the blocks. -/
def certify (sierra : Json) (c : V1.Casm) (t : Cert) (md : Meta) (code : Listing)
    (w : Witness Place) : Except String {p : V1.Sierra // Certified p md code} :=
  match parsed : V1.Sierra.parse sierra with
  | .error e => .error e
  | .ok p => match Semantic.check p c t md with
    | .error e => .error e
    | .ok ⟨_, gate⟩ =>
      if ok : Relocate.checker.refusals code (listing p) w = [] then
        .ok ⟨p, ⟨_, parsed⟩, ⟨_, _, _, _, gate⟩, _, ok⟩
      else .error "OBL-MOVE: witness refused"

end HairyCairoChecker.Matching
