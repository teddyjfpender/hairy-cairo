import HairyCairoChecker.SierraCasm.Declared
import HairyCairoChecker.SierraCasm.Recorded
import HairyCairoChecker.Target.Contain
import HairyCairoSpec.Refine.ContentsRules

/-! # Exact contents: the contract for programs that allocate

For every declared input, every accepted run returns cells that, read through
that run's memory at the declared Sierra types, are the result of the address-free
program. And from every permitted start an accepted run exists.

* `Terms` is what the verifier chooses: the array bound, the premises on memory,
  the price table, the function, its input domain, the result, and the permitted
  starts. The compiler chooses none of it, and a receipt must print all of it.
* `SoundContents` is the first half. On its own it holds for an artifact that has
  no accepted run, so it is information and never counts.
* `ExactContents` adds the second half. Only this one may count.
* `sound_of_rules` proves the first half from checks on the artifact and one rule
  per Sierra operation. It covers loops, calls and any number of allocations.
  Neither it nor anything it uses assumes an honest allocator.

An accepted run is a run of `Casm.Step` that satisfies `Target.Accepts` in a
memory that satisfies the frame's `Admits`. That is not yet every proof the AIR
accepts. See docs/spec/23-exact-contents.md.

**Nothing here counts.** No program is proved to meet `ExactContents`. No label,
receipt or gate uses this file.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Target
open HairyCairoSpec.Refine.Contents

/-! ## The statement -/

/-- What is fixed before the run, by the caller and not by the prover: the raw
arguments, the placement, and the cells that already hold the argument contents. -/
structure Start (p : V1.Sierra) where
  /-- The function and its argument cells. -/
  call : Call p
  /-- Where the program and the stack are. -/
  place : Layout
  /-- The memory the caller wrote. -/
  mem : Memory

/-- **What the verifier chooses.** -/
structure Terms (p : V1.Sierra) where
  /-- The most cells of one array or builtin segment. -/
  cap : Nat
  /-- The premises on memory, given the argument cells. An allocation contract must not be one. -/
  hold : List Sierra.Value → RunContext → Prop
  /-- The price table. -/
  table : Gas.Costs
  /-- The function. -/
  F : SFunc
  /-- The inputs the claim speaks of. -/
  dom : List AVal → Prop
  /-- The result of the address-free program. -/
  spec : List AVal → List AVal
  /-- The permitted starts. -/
  fits : Start p → Prop

variable {p : V1.Sierra}

/-- The declared argument types. -/
abbrev Terms.ins (T : Terms p) : List Nat := T.F.params.map Prod.snd

/-- How argument and result cells are read. The types come from the Sierra declarations only. -/
def Terms.view (T : Terms p) (args : List Sierra.Value) (m : Memory) : View := Declared.view p T.F args T.cap m

/-- The premises on the memory of a run. -/
def Terms.frame (T : Terms p) (args : List Sierra.Value) : Frame := ⟨Declared.decls p, T.cap, T.hold args⟩

/-- The run context of a placement. -/
def context (A : Artifact) (l : Layout) (m : Memory) : RunContext := ⟨m, l.base + A.casm.bytecode.toList.length⟩

/-- **The sound half.** It does not say that any accepted run exists. -/
structure SoundContents (T : Terms p) (A : Artifact) : Prop where
  /-- Below the prime, cells have at most one value. -/
  field : T.cap < PRIME
  /-- The gas amounts are the ones the price table gives. -/
  priced : Priced p T.table A
  /-- Contents can be stated for every type in the declared signature. -/
  typed : (Declared.signature p T.F).isSome
  /-- There is an input, and every input has a permitted start that holds it at the declared types. -/
  real : (∃ xs, T.dom xs) ∧ ∀ xs, T.dom xs → ∃ s, T.fits s ∧ s.call.f = T.F ∧
    Shown (T.view s.call.args s.mem) xs T.ins s.call.args
  /-- Any prover: every accepted run returns cells that read as the result. -/
  sound : ∀ (i : Call p) l e m n z xs, i.f = T.F → T.dom xs → (callAbi p).entry A i e →
    Accepts (callAbi p) A i l e m n z → (T.frame i.args).Admits (context A l m) →
    Shown (T.view i.args m) xs T.ins i.args →
    ∃ ys, result (callAbi p) i m z = some ys.flatten ∧ Shown (T.view i.args m) (T.spec xs) T.F.rets ys

/-- **Exact contents.** Both halves. -/
structure ExactContents (T : Terms p) (A : Artifact) : Prop extends SoundContents T A where
  /-- An accepted run exists from every permitted start, in a memory that keeps what the caller wrote. -/
  provable : ∀ s xs, T.fits s → s.call.f = T.F → T.dom xs → Shown (T.view s.call.args s.mem) xs T.ins s.call.args →
    ∃ e m n z, s.mem.Le m ∧ (callAbi p).entry A s.call e ∧ Accepts (callAbi p) A s.call s.place e m n z ∧
      (T.frame s.call.args).Admits (context A s.place m)

variable {T : Terms p} {A : Artifact}

/-- **What the two halves say together.** From every permitted start there is an
accepted run, and it returns the result. -/
theorem ExactContents.returns (h : ExactContents T A) {s : Start p} {xs : List AVal} (fits : T.fits s)
    (hf : s.call.f = T.F) (d : T.dom xs) (shown : Shown (T.view s.call.args s.mem) xs T.ins s.call.args) :
    ∃ e m n z ys, Accepts (callAbi p) A s.call s.place e m n z ∧ result (callAbi p) s.call m z = some ys.flatten ∧
      Shown (T.view s.call.args m) (T.spec xs) T.F.rets ys := by
  obtain ⟨e, m, n, z, le, entry, acc, ok⟩ := h.provable s xs fits hf d shown
  obtain ⟨ys, read, out⟩ := h.sound _ _ _ _ _ _ xs hf d entry acc ok (shown.within le)
  exact ⟨e, m, n, z, ys, acc, read, out⟩

/-! ## What the contract refuses -/

/-- **An empty domain is refused**, in either half. -/
theorem empty_refused (none : ∀ xs, ¬T.dom xs) : ¬SoundContents T A := fun h =>
  h.real.1.elim fun xs d => none xs d

/-- **An address is refused as a number, in an argument.** If a parameter is
declared as anything but a number type, no input may give a number there. -/
theorem argument_number_refused {k t : Nat} {d : Decl} {xs : List AVal} {x : Int} (param : T.ins[k]? = some t)
    (declared : p.types.lookup t = some d) (plain : d.generic ≠ "Snapshot" ∧ d.generic ≠ "NonZero")
    (other : d.generic ∉ Declared.numbers) (claim : xs[k]? = some (.num x)) (dom : T.dom xs) : ¬SoundContents T A := by
  intro h
  obtain ⟨s, -, -, shown⟩ := h.real.2 xs dom
  obtain ⟨u, g, at_, -, r⟩ := shown.get claim
  cases param.symm.trans at_
  exact Declared.address_refused (W := T.view s.call.args s.mem) rfl declared plain other x g r

/-- **And in a result.** A function that returns a box cannot be described by the
number in its cell. The existence half is what makes this a refusal. -/
theorem result_number_refused {k t : Nat} {d : Decl} {xs : List AVal} {x : Int} (ret : T.F.rets[k]? = some t)
    (declared : p.types.lookup t = some d) (plain : d.generic ≠ "Snapshot" ∧ d.generic ≠ "NonZero")
    (other : d.generic ∉ Declared.numbers) (claim : (T.spec xs)[k]? = some (.num x)) (dom : T.dom xs) :
    ¬ExactContents T A := by
  intro h
  obtain ⟨s, fits, hf, shown⟩ := h.real.2 xs dom
  obtain ⟨_, m, _, _, _, _, _, out⟩ := h.returns fits hf dom shown
  obtain ⟨u, g, at_, -, r⟩ := out.get claim
  cases ret.symm.trans at_
  exact Declared.address_refused (W := T.view s.call.args m) rfl declared plain other x g r

/-- **Wrong gas amounts are refused.** The artifact cannot choose the constants that its own source returns. -/
theorem gas_refused {md : Meta} (solved : gasOf p T.table = .ok md) (other : A.md ≠ md) : ¬SoundContents T A := fun h =>
  other (Except.ok.inj (h.priced.symm.trans solved))

/-- **One result per input.** Two claims about one artifact that differ in the result agree on every input. -/
theorem ExactContents.unique (h : ExactContents T A) {spec : List AVal → List AVal}
    (h' : SoundContents { T with spec } A) {xs : List AVal} (d : T.dom xs) : T.spec xs = spec xs := by
  obtain ⟨s, fits, hf, shown⟩ := h.real.2 xs d
  obtain ⟨e, m, n, z, le, entry, acc, ok⟩ := h.provable s xs fits hf d shown
  have shown := shown.within le
  obtain ⟨ys, read, out⟩ := h.sound _ _ _ _ _ _ xs hf d entry acc ok shown
  obtain ⟨ys', read', out'⟩ := h'.sound _ _ _ _ _ _ xs hf d entry acc ok shown
  have same : ys = ys' := by
    have cut := split_flatten (gs := ys)
    have widths : ys'.map List.length = T.F.rets.map (T.view s.call.args m).decls.size := out'.lengths.2
    rw [out.lengths.2, Option.some.inj (read.symm.trans read'), ← widths] at cut
    exact cut.symm.trans split_flatten
  subst same
  exact out.unique h.field out'

/-- **So a wrong result is refused**, a wrong panic word among them. -/
theorem wrong_result_refused (h : ExactContents T A) {spec : List AVal → List AVal} {xs : List AVal} (d : T.dom xs)
    (wrong : spec xs ≠ T.spec xs) : ¬SoundContents { T with spec } A := fun h' => wrong (h.unique h' d).symm

/-- **Contradictory premises are refused**, because the existence half must meet them. -/
theorem contradiction_refused (never : ∀ args H, ¬T.hold args H) : ¬ExactContents T A := by
  intro h
  obtain ⟨⟨xs, d⟩, start⟩ := h.real
  obtain ⟨s, fits, hf, shown⟩ := start xs d
  obtain ⟨_, _, _, _, _, _, _, ok⟩ := h.provable s xs fits hf d shown
  exact never _ _ ok.hold

/-! ## The sound half from rules -/

/-- Cells that read at declared types have the declared sizes. -/
theorem sizes_of_shown {W : View} (from_ : W.decls = Declared.decls p) : ∀ {xs : List AVal} {ts : List Nat}
    {gs : List Sierra.Value}, Shown W xs ts gs → p.sizesOf ts = .ok (gs.map List.length)
  | [], _, _, h => by simp only [Shown] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | x :: xs, _, _, h => by
    simp only [Shown] at h
    obtain ⟨t, ts, g, gs, rfl, rfl, one, rest⟩ := h
    have known : p.typeSize t = some g.length := by
      have len := one.length
      have node : ∃ n, W.decls.node t = some n := by
        cases x <;> simp only [Reads] at one <;> grind
      obtain ⟨n, node⟩ := node
      rw [from_] at node len
      simp only [Declared.decls, Option.bind_eq_some_iff] at node
      obtain ⟨s, size, -⟩ := node
      rw [len]
      simp only [Declared.decls, size, Option.getD_some]
    have ih := sizes_of_shown from_ rest
    unfold V1.Sierra.sizesOf at ih ⊢
    simp only [List.mapM_cons, known, ih, List.map_cons]
    rfl

/-- The function as the Sierra side sees it. -/
def Terms.face (T : Terms p) : Face := ⟨T.F.entry, T.F.params.map Prod.fst, T.ins, T.F.rets⟩

/-- What has to be proved about Sierra: in every admitted memory nothing is ill
typed, and every return reads as the result. The meaning is the checker's strict
meaning, in which each append records what it stored. -/
def Terms.Selected (T : Terms p) (md : Meta) : Prop :=
  Selects (Declared.decls p) T.cap T.hold (Declared.starts T.F) (recordedStrict p md) T.face T.dom T.spec

/-- **From Sierra to every accepted run.** `Contained` is decided on the artifact.
The memory, its hints and its placement are the prover's. -/
theorem sound_of (h : Contained p A) (field : T.cap < PRIME) (priced : Priced p T.table A)
    (typed : (Declared.signature p T.F).isSome)
    (real : (∃ xs, T.dom xs) ∧ ∀ xs, T.dom xs → ∃ s, T.fits s ∧ s.call.f = T.F ∧
      Shown (T.view s.call.args s.mem) xs T.ins s.call.args) (selected : T.Selected A.md) : SoundContents T A where
  field := field
  priced := priced
  typed := typed
  real := real
  sound i l e m n z xs hf d entry acc ok shown := by
    obtain ⟨good, rets⟩ := selected xs d (context A l m) i.args ok shown
    have sizes := sizes_of_shown (p := p) rfl shown
    have sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length) := hf ▸ sizes
    obtain ⟨u, run, rfl⟩ := h.backend_call acc entry ok.total sizes
    obtain ⟨_, start, pc⟩ := run.entry
    obtain ⟨_, _, steps, ap, rc⟩ := run.trace
    rcases check_sound_recorded p A.casm A.cert A.md A.report h.checked h.complete i.f _ start i.args sizes m
        l.base _ u _ run.loaded run.bound ok.total pc run.frame run.params _ steps run.ret run.fp ap rc with
      ⟨ys, ret, stack, _⟩ | bad
    · rw [hf] at ret
      have out := rets ys ret
      refine ⟨ys, ?_, out⟩
      have width : (callAbi p).width i = ys.flatten.length := by
        have : p.sizesOf T.F.rets = .ok (ys.map List.length) := sizes_of_shown (p := p) rfl out
        simp only [callAbi, widths, hf, this, List.length_flatten]
      rw [result, width, stackRef_eval_ap (s := u) (t := ⟨l.fin, u.ap, l.old⟩) rfl]
      exact stack
    · rw [hf] at bad
      exact absurd bad good

/-- **The sound half of a whole program, from one rule per operation.** `Q` is
the address-free program. It has to match the Sierra program statement by
statement and to evaluate to the claimed result on every input of the domain. -/
theorem sound_of_rules {Q : Nat → Option AStmt} (h : Contained p A) (field : T.cap < PRIME)
    (priced : Priced p T.table A) (typed : (Declared.signature p T.F).isSome)
    (real : (∃ xs, T.dom xs) ∧ ∀ xs, T.dom xs → ∃ s, T.fits s ∧ s.call.f = T.F ∧
      Shown (T.view s.call.args s.mem) xs T.ins s.call.args)
    (rules : ∀ args, Matches (T.frame args) (recordedStrict p A.md) Q)
    (ev : ∀ xs, T.dom xs → (T.spec xs).length = T.F.rets.length ∧ Eval Q T.F.entry
      (Refine.Env.ofList (T.F.params.map Prod.fst) (Contents.typed T.ins xs)) (Contents.typed T.F.rets (T.spec xs))) :
    SoundContents T A :=
  sound_of h field priced typed real (selects_of_matches rules ev)

/-- **What an existing exact claim is worth here.** An outcome of the older
levels becomes contents once every return that the recorded meaning allows is
read. For a result without pointers that is one computation. -/
theorem Terms.Selected.of_exact {md : Meta} (h : ∀ xs, T.dom xs → ∀ H args, (T.frame args).Admits H →
    Shown (T.view args H.heap) xs T.ins args → ∃ o, Semantic.Exact p md T.F args o ∧
      ∀ x, Returns (recordedStrict p md) H T.F.entry (Refine.Env.ofList (T.F.params.map Prod.fst) args) (o.render x) →
        Shown (T.view args H.heap) (T.spec xs) T.F.rets (o.render x)) : T.Selected md := by
  intro xs d H args ok shown
  obtain ⟨o, exact, reads⟩ := h xs d H args ok shown
  refine ⟨fun bad => (exact H).1 (recorded_strict.2 bad), fun ys run => ?_⟩
  obtain ⟨x, rfl⟩ := ((exact H).2 ys).mp (recorded_strict.1 _ run)
  exact reads x run

end HairyCairoChecker.V1.Target
