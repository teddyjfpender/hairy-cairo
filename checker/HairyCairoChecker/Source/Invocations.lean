import HairyCairoChecker.Source.DirectCall
import HairyCairoChecker.SierraCasm.EntryRuns
import HairyCairoChecker.Source.Metered
import HairyCairoChecker.Math.Coverage

/-! # Whole-program invocation evidence for metered source checks

Every original statement is classified. A local site needs mathematical
evidence under its actual declaration and context. Every direct call must
occur in the designated source caller's execution with the source child's
own operands, result groups, and exact range pointer displacement. A call
to a different entry with equal output cells is insufficient.
-/

namespace HairyCairoChecker.Source.Invocations

open HairyCairoSpec HairyCairoSpec.Source HairyCairoChecker.V1
open ProgramProof Metered

/-- Source entry and source operands at a single call. The only permitted
relocation is the range pointer at validated nested range uses. -/
structure Site (k : Kind) where
  /-- Original Sierra statement. -/
  index : Nat
  /-- The callee and its complete mathematical input. -/
  input : k.Input
  /-- Difference from the isolated range-check base, in cells. -/
  shift : Nat := 0

/-- The closed caller in each exact-source policy. -/
def parent : (k : Kind) → k.Input
  | .field => CompiledField.Case.caller
  | .boolean => none
  | .bounded => none
  | .guarantees => GuaranteeSource.Call.caller
  | .constants => ()
  | .ap => ScalarPrograms.Keep.Input.main
  | .integers => ScalarPrograms.Integers.Input.main
  | .gas => (0 : HairyCairoSpec.Source.GasBalance.Input)
  | .conversions => HairyCairoSpec.Source.Conversions.Input.caller
  | .addresses => HairyCairoSpec.Source.Addresses.Input.caller
  | .derived .felt src => Core.anchor src
  | .derived .int src => Core.Int.anchor src

/-- Child inputs chosen by the source program. The bounded value 17 has
index 16 in [1,42]. The signed values 0, -3 and 4 have indices 5, 2 and
9 in [-5,5]. The second split starts after all eight checks of the first.
Address calls consume three cells each starting at the parent cursor. -/
def plan : (k : Kind) → List (Site k)
  | .field => [⟨26, CompiledField.Case.mix 1234567 89, 0⟩]
  | .boolean => [⟨20, some (false,true), 0⟩, ⟨24, some (true,true), 0⟩]
  | .bounded => [⟨7, some (16 : Fin 42), 0⟩]
  | .guarantees =>
    let first := GuaranteeSource.Call.split GuaranteeSource.sample
    let start := 118 - 82
    [⟨20, first, start⟩, ⟨23, GuaranteeSource.Call.split 0, start + first.rangeCells.length⟩,
     ⟨26, GuaranteeSource.Call.zero 5, 0⟩, ⟨29, GuaranteeSource.Call.zero 2, 0⟩,
     ⟨32, GuaranteeSource.Call.zero 9, 0⟩]
  | .constants => []
  | .ap => [⟨12, ScalarPrograms.Keep.Input.pair 14 6, 0⟩]
  | .integers =>
    [⟨54, ScalarPrograms.Integers.Input.unsignedSum, 0⟩, ⟨55, ScalarPrograms.Integers.Input.signedSum, 0⟩,
     ⟨58, ScalarPrograms.Integers.Input.openValue 12345, 0⟩]
  | .gas => []
  | .conversions =>
    [⟨44, HairyCairoSpec.Source.Conversions.Input.helper HairyCairoSpec.Source.Conversions.sample, 0⟩]
  | .addresses =>
    let first := 179 - 118
    let raw := HairyCairoSpec.Source.Addresses.raw
    let cast := HairyCairoSpec.Source.Addresses.Input.cast
    [⟨33,cast .address (raw 0x123),first⟩,⟨37,cast .address (raw (-1)),first+3⟩,
     ⟨41,cast .address (raw (2^251)),first+6⟩,⟨45,cast .hash (raw 0x456),first+9⟩,
     ⟨49,cast .hash (raw (-5)),first+12⟩,⟨50,HairyCairoSpec.Source.Addresses.Input.consts,0⟩]
  | .derived _ _ => []

/-- The caller's observable range pointer is translated at both boundaries.
The content and grouping of every ordinary cell are preserved. -/
def move (shift : Nat) (vs : List Sierra.Value) : List Sierra.Value :=
  if shift = 0 then vs else
  match vs with
  | [ptr] :: xs => [Felt.ofNat' (ptr.val + shift)] :: xs
  | _ => vs

/-- The child arguments use the same independent source ABI as a direct entry. -/
def Site.args {k : Kind} (e : Site k) : List Sierra.Value :=
  move e.shift (k.arguments e.input)

/-- The verified child result is the independently specified result at the
caller location, including every implicit cell. -/
def Site.outs {k : Kind} (e : Site k) : List Sierra.Value :=
  move e.shift (k.expected e.input)

/-- A closed specification of the range positions and input word, independent
of both producers and of the machine memory used for replay. -/
theorem split_positions :
    (plan .guarantees).map (fun e => (e.index, e.args, e.outs)) =
    [(20, [[118], [Felt.ofNat' GuaranteeSource.sample.val]], [[126]]),
     (23, [[126], [0]], [[134]]), (26, [[0]], [[1000]]),
     (29, [[Felt.ofInt (-3)]], [[Felt.ofInt (-3)]]), (32, [[4]], [[4]])] := by rfl

/-- The field-only clients select exactly these calls, in source order.
This pins the arguments to the independent source constants and makes
the result of each child observable in the exact return of the parent. -/
theorem scalar_positions :
    (plan .ap).map (fun e => (e.index, e.args, e.outs)) =
      [(12, [[Felt.ofNat' PlainField.operands.1], [Felt.ofNat' PlainField.operands.2]],
        Kind.ap.expected (parent .ap))] ∧
    (plan .integers).map (fun e => (e.index, e.args)) =
      [(54, []), (55, []), (58, [[Felt.ofNat' PlainField.argument]])] ∧
    Kind.integers.expected (parent .integers) =
      [((plan .integers).flatMap (fun e => e.outs.flatten))] := by
  exact ⟨rfl,rfl,rfl⟩

/-- A zero relocation still requires all three physical range checks.
Neither the helper's result tag nor any of its seven cells may be dropped. -/
theorem conversion_position :
    (plan .conversions).map (fun e => (e.index, e.args, e.outs)) =
      [(44, [[147], [Felt.ofNat' HairyCairoSpec.Source.Conversions.sample.val]],
        [[150], (HairyCairoSpec.Source.Conversions.narrow
          HairyCairoSpec.Source.Conversions.sample).cells.map Felt.ofNat'])] := by
  rfl

/-- The sixth child is nullary and uses no range cells. The other
five consume disjoint triples of cells and cover both exit arms. -/
theorem address_positions :
    (plan .addresses).map (fun e => (e.index, e.args, e.outs)) =
    [(33, [[179],[0x123]], [[182],[0x123]]),
     (37, [[182],[Felt.ofInt (-1)]], [[185],[1]]),
     (41, [[185],[Felt.ofNat' (2^251)]], [[188],[1]]),
     (45, [[188],[0x456]], [[191],[0x456]]),
     (49, [[191],[Felt.ofInt (-5)]], [[194],[2]]),
     (50, [], [[0xabc + 0xdef]])] := by
  rfl

/-- Relative movement is admitted only on these exact range-check
inputs. Every index is pinned to its own displacement. -/
theorem move_only {k : Kind} (e : Site k) (declared : e ∈ plan k)
    (changed : e.shift ≠ 0) :
    (k = .guarantees ∧ (e.index,e.shift) ∈ [(20,36),(23,44)]) ∨
    (k = .addresses ∧ (e.index,e.shift) ∈ [(33,61),(37,64),(41,67),(45,70),(49,73)]) := by
  cases k <;> simp [plan] at declared ⊢
  · subst e; exact False.elim (changed rfl)
  · rcases declared with rfl | rfl <;> exact False.elim (changed rfl)
  · subst e; exact False.elim (changed rfl)
  · rcases declared with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    all_goals exact False.elim (changed rfl)
  · subst e; exact False.elim (changed rfl)
  · rcases declared with rfl | rfl | rfl <;> exact False.elim (changed rfl)
  · subst e; exact False.elim (changed rfl)

  · rcases declared with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact False.elim (changed rfl) | decide

/-- Original Sierra call declarations, including unsupported call families. -/
def callsAt (p : V1.Sierra) (i : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => (p.libfuncs.lookup lf).any Decl.calls
  | _ => false

/-- Enumerate the entire program, including statements outside the replay path. -/
def calls (p : V1.Sierra) := (List.range p.stmts.size).filter (callsAt p)

/-- Local rows need positive rule evidence. A call is checked separately. -/
def localOK (p : V1.Sierra) (rows : List Math.Coverage.Row) (i : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.ret _) => true
  | some (.invoke _ _ _) =>
    callsAt p i || match rows[i]? with
      | some (.invoked _ _ (some _)) => true
      | _ => false
  | none => false

variable {v : Upstream} {raw : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

/-- The call plan of a checked program. A closed policy uses its fixed plan.
A derived program uses the plan found by `Derived.calls` or `IntDerived.sites`,
which is untrusted search: `verify` rechecks every site against the caller's real execution. -/
def sites (b : Metered.Checked v raw p c t md) : List (Site b.kind) :=
  match b with
  | ⟨.derived .felt _, _, _, d, _⟩ => (Derived.calls d).map fun (i, _, x) => ⟨i, x, 0⟩
  | ⟨.derived .int _, _, _, d, _⟩ => (IntDerived.sites d).map fun (i, _, x, k) => ⟨i, x, k⟩
  | ⟨k, _, _, _, _⟩ => plan k

/-- The caller input of a site. A closed policy has one closed caller. -/
def caller (b : Metered.Checked v raw p c t md) (e : Site b.kind) : b.kind.Input :=
  match b, e with
  | ⟨.derived .felt src, _, _, d, _⟩, e =>
    (((Derived.calls d).find? (·.1 == e.index)).map (·.2.1)).getD (Core.anchor src)
  | ⟨.derived .int src, _, _, d, _⟩, e =>
    (((IntDerived.sites d).find? (·.1 == e.index)).map (·.2.1)).getD (Core.Int.anchor src)
  | ⟨k, _, _, _, _⟩, _ => parent k

/-- Source inputs whose executions must reach every declared function. -/
def exercised (b : Metered.Checked v raw p c t md) : List b.kind.Input :=
  match b with
  | ⟨.derived .felt _, _, _, d, _⟩ => Derived.samples d
  | ⟨.derived .int _, _, _, d, _⟩ => IntDerived.samples d
  | ⟨k, _, _, _, _⟩ => parent k :: (plan k).map Site.input

/-- The child is selected by the same policy and layout as a top-level
source invocation. Neither the compiler nor the caller supplies an ID. -/
def Nested (b : Metered.Checked v raw p c t md) (e : Site b.kind) : Prop :=
  let r := report b.kind b.binding
  let l := layout b.kind b.binding
  let d := policy v p c t md r b.kind
  DirectCall.Checked d p c t md r l (caller b e) e.index (d.function l e.input) e.args e.outs

/-- A source input for the closed caller and every nested entry. The
list may repeat functions but must reach every declared entry. -/
def selectedEntries (b : Metered.Checked v raw p c t md) : List SFunc :=
  let r := report b.kind b.binding
  let l := layout b.kind b.binding
  let d := policy v p c t md r b.kind
  (exercised b).map (d.function l)

/-- No unmatched call and no unclassified local statement. -/
structure Complete (b : Metered.Checked v raw p c t md) : Prop where
  /-- Exact order and multiplicity, including all static calls. -/
  exactCalls : calls p = (sites b).map Site.index
  /-- Child proof embedded in the designated caller's actual execution. -/
  children : ∀ e ∈ sites b, Nested b e
  /-- The selected source inputs exercise every function at least once. -/
  allEntries : p.funcs.all (fun f => decide (f ∈ selectedEntries b)) = true
  /-- Independent coverage of every local specialization. -/
  locals : (List.range p.stmts.size).all (localOK p (Math.Coverage.rows p c t md
      (some ⟨_, b.accepted⟩) (pricing b.kind b.binding))) = true

/-- Closed admission policy. No caller-supplied subset or outcome is trusted. -/
def verify (b : Metered.Checked v raw p c t md) : Except String (PLift (Complete b)) := do
  let ⟨exact⟩ ← ProgramProof.verify (calls p = (sites b).map Site.index) "direct call sites"
  let ⟨entries⟩ ← ProgramProof.verify
    (p.funcs.all (fun f => decide (f ∈ selectedEntries b)) = true) "unexecuted function"
  let ⟨locals⟩ ← ProgramProof.verify
    ((List.range p.stmts.size).all (localOK p (Math.Coverage.rows p c t md
      (some ⟨_, b.accepted⟩) (pricing b.kind b.binding))) = true)
    "missing local specialization"
  let r := report b.kind b.binding
  let l := layout b.kind b.binding
  let d := policy v p c t md r b.kind
  let ⟨children⟩ ← ProgramProof.each (Nested b) (fun e =>
    DirectCall.verify d p c t md r l (caller b e) ((evidence b).execution _)
      e.index (d.function l e.input) e.args e.outs) (sites b)
  return ⟨exact,children,entries,locals⟩

/-- Every declared function is covered by an actual, admissible source
call. The source proof still quantifies over every legal source input. -/
theorem Complete.executions {b : Metered.Checked v raw p c t md} (h : Complete b) :
    EntryRuns.Covered p c t md (report b.kind b.binding) .deterministic := by
  intro f hf
  have mem : f ∈ selectedEntries b := List.all_eq_true.mp h.allEntries f hf |> of_decide_eq_true
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨stop,ran⟩ := (evidence b).execution i
  exact ⟨_,_,_,_,_,_,EntryRuns.deterministic ran⟩

/-- A call cannot be left off the plan, added twice, or replaced by a
different site while preserving the number of calls. -/
theorem Complete.call_iff {b : Metered.Checked v raw p c t md} (h : Complete b) (i : Nat) :
    i < p.stmts.size ∧ callsAt p i = true ↔ ∃ e ∈ sites b, e.index = i ∧ Nested b e := by
  have sites : i ∈ calls p ↔ i < p.stmts.size ∧ callsAt p i = true := by
    simp [calls]
  rw [← sites, h.exactCalls, List.mem_map]
  constructor
  · rintro ⟨e, he, hi⟩
    exact ⟨e, he, hi, h.children _ he⟩
  · rintro ⟨e, he, hi, _⟩
    exact ⟨e, he, hi⟩

/-- Every static invocation has the precise local proof or a real embedded
call of the source-selected child. This quantifies over unexecuted rows too. -/
theorem Complete.invocation {b : Metered.Checked v raw p c t md} (h : Complete b)
    {i lf args brs} (inv : p.stmts[i]? = some (.invoke lf args brs)) :
    (callsAt p i = false ∧ ∃ d version,
      p.libfuncs.lookup lf = some d ∧ Math.Coverage.Evidence p d (implCtx md c t i) version) ∨
    (callsAt p i = true ∧ ∃ e ∈ sites b, e.index = i ∧ Nested b e) := by
  have hi : i < p.stmts.size := (Array.getElem?_eq_some_iff.mp inv).choose
  cases hc : callsAt p i with
  | true => exact .inr ⟨rfl,(h.call_iff i).mp ⟨hi, hc⟩⟩
  | false =>
    refine .inl ⟨rfl,?_⟩
    have ok := List.all_eq_true.mp h.locals i (List.mem_range.mpr hi)
    simp only [localOK, inv, hc, Bool.false_or] at ok
    split at ok
    · next id name version row =>
      obtain ⟨_,_,d,actual,decl,_,rule⟩ := Math.Coverage.supported row
      rw [inv] at actual
      cases actual
      exact ⟨d, version, decl, rule⟩
    · contradiction

/-- One proof includes source preservation on all Sierra contexts and
admitted machine executions, and the checked obligations for every site. -/
theorem sound {b : Metered.Checked v raw p c t md} (h : Complete b) :
    let r := report b.kind b.binding
    let d := policy v p c t md r b.kind
    let l := layout b.kind b.binding
    (∀ H, Preserves (b.kind.specification v) (d.sierra p md H) raw l) ∧
      Preserves (b.kind.specification v) (d.machine p c t md r) raw l ∧
      obligationsFor p c t md r.envs = b.kind.required p (Metered.Route.of c) ∧
      EntryRuns.Covered p c t md r .deterministic ∧
      (∀ e ∈ sites b, Nested b e) ∧
      ∀ i lf args brs, p.stmts[i]? = some (.invoke lf args brs) →
        (callsAt p i = false ∧ ∃ decl version, p.libfuncs.lookup lf = some decl ∧
          Math.Coverage.Evidence p decl (implCtx md c t i) version) ∨
        (callsAt p i = true ∧ ∃ e ∈ sites b, e.index = i ∧ Nested b e) :=
  ⟨(Metered.sound b).1, (Metered.sound b).2, b.obligations.1, h.executions, h.children,
    fun _ _ _ _ inv => h.invocation inv⟩

/-- **Every input of every function has a returning run of the CASM.** So the claim of `sound` about returning runs
is never empty. -/
theorem runs (b : Metered.Checked v raw p c t md) (i : b.kind.Input) :
    let r := report b.kind b.binding
    let d := policy v p c t md r b.kind
    let l := layout b.kind b.binding
    ∃ mem base s u, Automatic.Run p c t md r (d.function l i) (d.args i) mem base s u ∧
      (Refine.stackRef (d.result i).flatten.length).eval mem u = some (d.result i).flatten := by
  obtain ⟨_, ran⟩ := (evidence b).execution i
  exact ⟨_, _, _, _, ran.machine, ran.result⟩

/-- A caller may change the entire machine witness. Every qualifying returning
child still delivers the same stack as the independent source expression. -/
theorem Nested.all_returns {b : Metered.Checked v raw p c t md} {e : Site b.kind} (h : Nested b e) :
    let r := report b.kind b.binding
    let d := policy v p c t md r b.kind
    let l := layout b.kind b.binding
    let child := d.function l e.input
    ∀ mem base s u, Automatic.Run p c t md r child e.args mem base s u →
      (Refine.stackRef e.outs.flatten.length).eval mem u = some e.outs.flatten := by
  obtain ⟨_,_,outer,localRun,_,_⟩ := h
  exact fun _ _ _ _ run => (Automatic.check_evaluated_sound outer.accepted localRun.result run).1

/-- Public coordinates are statement indices, so sharing a PC cannot
identify two different calls or two different callee entries. -/
def coordinates (b : Metered.Checked v raw p c t md) : List (Nat × Nat) :=
  let d := policy v p c t md (report b.kind b.binding) b.kind
  (sites b).map fun e => (e.index, (d.function (layout b.kind b.binding) e.input).entry)

/-- All reported targets are the actual direct callees in the checked Sierra. -/
theorem Complete.coordinates_exact {b : Metered.Checked v raw p c t md} (h : Complete b) :
    (coordinates b).map Prod.fst = calls p ∧
    ∀ i j, (i,j) ∈ coordinates b →
      ∃ f a r, directCallAt p md i = some (f,a,r) ∧ f.entry = j ∧
        strictMeaning p md i = some (.call j (f.params.map Prod.fst) a r) := by
  constructor
  · simp [coordinates, List.map_map, Function.comp_def, h.exactCalls]
  · intro i j mem
    obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨_,_,_,part,_,_⟩ := h.children _ he
    obtain ⟨a,r,_,selected,meaning,_⟩ := part.direct
    exact ⟨_,a,r,selected,rfl,meaning⟩

/-- Only a successful proof can supply the installed checker's call list. -/
def certify (b : Metered.Checked v raw p c t md) :
    Except String {xs // xs = coordinates b ∧ Complete b} := do
  let ⟨all⟩ ← verify b
  return ⟨coordinates b, rfl, all⟩

end HairyCairoChecker.Source.Invocations
