import HairyCairoSpec.Simulation.Local
import HairyCairoSpec.Simulation.Pass

/-! # From local checks to a whole program

A pass supplies a `Checker`, which is a total function on data, and proves a `Justification`: an
accepted witness has a meaning, and at each node the meaning gives the local obligation, with the
target's run driving. `Justification.sound` is the one theorem about whole programs. It covers
every accepted prover choice, honest progress, and both directions of `Preserves`.
-/

namespace HairyCairoSpec.Simulation

open HairyCairoSpec.Source

/-- The executable part of a pass. An empty list means acceptance. -/
structure Checker (P Q A : Type) where
  /-- The accepted format, `hc-cert/<stage>/v<N>`. -/
  format : String
  /-- Checks on the witness as a whole, such as the entry points. -/
  whole : P → Q → Witness A → List String
  /-- Checks at one node, with the position of the edge where one is to blame. -/
  node : P → Q → Witness A → Nat → Node A → List (Option Nat × String)

namespace Checker

variable {P Q A : Type} (c : Checker P Q A)

/-- Every failed check. The witness is accepted if there is none. -/
def refusals (p : P) (q : Q) (w : Witness A) : List Refusal :=
  require (w.format = c.format) ⟨none, none, .format⟩ ++ (w.faults ++
  ((c.whole p q w).map (⟨none, none, .pass ·⟩) ++
  w.nodes.toList.zipIdx.flatMap fun (n, k) =>
    (c.node p q w k n).map fun (j, name) => ⟨some k, j, .pass name⟩))

variable {c} {p : P} {q : Q} {w : Witness A}

theorem format_ok (h : c.refusals p q w = []) : w.format = c.format :=
  require_nil.mp (List.append_eq_nil_iff.mp h).1

theorem graph_ok (h : c.refusals p q w = []) : w.faults = [] :=
  (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).1

theorem whole_ok (h : c.refusals p q w = []) : c.whole p q w = [] :=
  List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).2).1

theorem node_ok (h : c.refusals p q w = []) {k : Nat} {n : Node A} (hn : w.nodes[k]? = some n) :
    c.node p q w k n = [] := by
  have h := (List.append_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).2).2
  have hk : (n, k) ∈ w.nodes.toList.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hn
  exact List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h _ hk)

end Checker

variable {P Q I E R A : Type}

/-- What a pass proves once, for all programs and witnesses. The target drives, so its choice is
arbitrary wherever `honest` is not mentioned. -/
structure Justification (c : Checker P Q A) (S : Machine P I E R) (T : Machine Q I E R) where
  /-- The relation described by a witness, for one invocation and one choice on each side. -/
  meaning : P → Q → Witness A → I → S.Choice → T.Choice → Meaning T.State S.State
  /-- An accepted target program is legal. -/
  legal : ∀ {p q w}, c.refusals p q w = [] → T.admissible q
  /-- ADVERSARIAL. Every accepted start is related to an accepted source start. If the target
  choice is honest, so is the source choice. -/
  init : ∀ {p q w}, c.refusals p q w = [] → ∀ i t y, T.accepts q i t → T.start q i t y →
    ∃ v x, S.accepts p i v ∧ S.start p i v x ∧ (T.honest q i t → S.honest p i v) ∧
      (meaning p q w i v t).Starts w y x
  /-- HONEST. Every honest choice has a start, given that every honest source choice has one. An
  invocation of a function that does not exist has none on either side. -/
  starts : ∀ {p q w}, c.refusals p q w = [] → ∀ i, (∀ v, S.honest p i v → ∃ x, S.start p i v x) →
    ∀ t, T.honest q i t → ∃ y, T.start q i t y
  /-- HONEST. An honest target choice exists for each honest source start. -/
  prepare : ∀ {p q w}, c.refusals p q w = [] → ∀ i v x, S.honest p i v → S.start p i v x →
    ∃ t y, T.honest q i t ∧ T.start q i t y ∧ (meaning p q w i v t).Starts w y x
  /-- The local obligation at every node. Source safety may be used where the source choice is
  honest. Progress is required only where both choices are. -/
  step : ∀ {p q w}, c.refusals p q w = [] → ∀ i v t,
    (meaning p q w i v t).AllLocal (T.sys q i t) (S.sys p i v) .target
      (T.honest q i t ∧ S.honest p i v) w fun x => S.honest p i v → (S.sys p i v).Safe x

namespace Justification

variable {c : Checker P Q A} {S : Machine P I E R} {T : Machine Q I E R}
  (r : Justification c S T) {p : P} {q : Q} {w : Witness A}

/-- The relation at the start is the one kept along the run. -/
theorem _root_.HairyCairoSpec.Simulation.Meaning.Starts.related {X Y : Type} {m : Meaning X Y}
    {x : X} {y : Y} (ok : w.faults = []) (h : m.Starts w x y) : ∃ k, m.Related w k x y := by
  obtain ⟨k, hk, c, b, rel⟩ := h
  exact ⟨k, Witness.entry_checked ok hk, c, [], (by simp), b, rel⟩

include r in
/-- A finished target run is a finished source run. -/
theorem follow (ok : c.refusals p q w = []) (d : Defined S.semantics p) {i v t y x n b}
    (hx : S.start p i v x) (h : (r.meaning p q w i v t).Starts w y x)
    (run : (T.sys q i t).Completes n y b) : ∃ j, (S.sys p i v).Completes j x b := by
  obtain ⟨k, rel⟩ := h.related (Checker.graph_ok ok)
  exact ((r.step ok i v t).matches (Checker.graph_ok ok)
    fun g p h => (g h).after p).transfer (w.rank_wf .target) n k y x b
      ⟨rel, fun h => (Machine.honest_ok d h hx).1⟩ run

include r in
/-- **Every accepted run**, with any prover choice, shows a source behaviour. -/
theorem reflect (ok : c.refusals p q w = []) (d : Defined S.semantics p) (i : I)
    (b : Behaviour E R) (h : T.semantics.possible q i b) : S.semantics.possible p i b := by
  obtain ⟨t, y, n, hw, st, run⟩ := h
  obtain ⟨v, x, hv, sx, _, rel⟩ := r.init ok i t y hw st
  obtain ⟨j, run⟩ := r.follow ok d sx rel run
  exact ⟨v, x, j, hv, sx, run⟩

include r in
/-- Honest target runs related to an honest source start neither get stuck nor diverge. -/
theorem settles (ok : c.refusals p q w = []) (d : Defined S.semantics p) {i v t y x}
    (ht : T.honest q i t) (hv : S.honest p i v) (hx : S.start p i v x)
    (h : (r.meaning p q w i v t).Starts w y x) :
    (T.sys q i t).Safe y ∧ (T.sys q i t).Terminates y := by
  obtain ⟨k, rel⟩ := h.related (Checker.graph_ok ok)
  have good := Machine.honest_ok d hv hx
  exact (r.step ok i v t).settle (Checker.graph_ok ok) (fun g p h => (g h).after p) ⟨ht, hv⟩ rel
    (fun _ => good.1) good.2

include r in
/-- No honest target run fails. -/
theorem safe (ok : c.refusals p q w = []) (d : Defined S.semantics p) (i : I) :
    ¬ T.semantics.honest q i none := by
  rintro ⟨t, ht, none | ⟨y, st, bad⟩⟩
  · have source : ∀ v, S.honest p i v → ∃ x, S.start p i v x := fun v hv =>
      Classical.byContradiction fun h => d.safe i ⟨v, hv, .inl fun x hx => h ⟨x, hx⟩⟩
    obtain ⟨y, h⟩ := r.starts ok i source t ht; exact none y h
  · obtain ⟨v, x, _, sx, hon, rel⟩ := r.init ok i t y (T.honest_accepts ht) st
    exact bad (r.settles ok d ht (hon ht) sx rel)

include r in
/-- **Whole-program soundness.** One accepted witness, checked node by node, gives preservation
for all inputs and all accepted prover choices.

`det` is needed only for `realize`: a source that may answer differently under one choice has
behaviours that a target need not reproduce, and `reflect` does not notice. For such a source use
`Forward.sound`. -/
theorem sound (ok : c.refusals p q w = []) (d : Defined S.semantics p) (settled : S.Settled p)
    (det : ∀ i v, S.honest p i v → (S.sys p i v).Determinate) :
    Preserves S.semantics T.semantics p q := by
  refine ⟨d, r.legal ok, r.safe ok d, r.reflect ok d, fun i b h => ?_⟩
  obtain ⟨v, x, n, hv, sx, run⟩ := settled i b h
  obtain ⟨t, y, ht, st, rel⟩ := r.prepare ok i v x hv sx
  have good := r.settles ok d ht hv sx rel
  obtain ⟨n', b', run'⟩ := good.1.completes good.2
  obtain ⟨j, back⟩ := r.follow ok d sx rel run'
  obtain rfl := (det i v hv).unique run back
  exact ⟨t, y, n', ht, st, run'⟩

/-- Evidence with the source driving, for a source that is not deterministic under a fixed
choice. It uses the same witness and the same form of local obligation. -/
structure Forward (r : Justification c S T) where
  /-- The relation, with source states first. -/
  meaning : P → Q → Witness A → I → S.Choice → T.Choice → Meaning S.State T.State
  /-- HONEST. An honest target choice exists for each honest source start. -/
  prepare : ∀ {p q w}, c.refusals p q w = [] → ∀ i v x, S.honest p i v → S.start p i v x →
    ∃ t y, T.honest q i t ∧ T.start q i t y ∧ (meaning p q w i v t).Starts w x y
  /-- The local obligation. Progress of the source is not asked for. -/
  step : ∀ {p q w}, c.refusals p q w = [] → ∀ i v t,
    (meaning p q w i v t).AllLocal (S.sys p i v) (T.sys q i t) .source False w fun _ => True

/-- Whole-program soundness without a deterministic source. -/
theorem Forward.sound {r : Justification c S T} (f : r.Forward) (ok : c.refusals p q w = [])
    (d : Defined S.semantics p) (settled : S.Settled p) :
    Preserves S.semantics T.semantics p q := by
  refine ⟨d, r.legal ok, r.safe ok d, r.reflect ok d, fun i b h => ?_⟩
  obtain ⟨v, x, n, hv, sx, run⟩ := settled i b h
  obtain ⟨t, y, ht, st, rel⟩ := f.prepare ok i v x hv sx
  obtain ⟨k, rel⟩ := rel.related (Checker.graph_ok ok)
  obtain ⟨j, run⟩ := ((f.step ok i v t).matches (Checker.graph_ok ok)
    fun _ _ => trivial).transfer (w.rank_wf .source) n k x y b ⟨rel, trivial⟩ run
  exact ⟨t, y, j, ht, st, run⟩

end Justification

end HairyCairoSpec.Simulation
