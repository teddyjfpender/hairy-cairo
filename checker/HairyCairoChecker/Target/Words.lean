import HairyCairoChecker.SierraCasm.ArrayContents
import HairyCairoChecker.Target.Pass
import HairyCairoSpec.Target.Words

/-! # Compiled programs with the words of their panics

`Passes.upToPanicData` leaves the words of a panic out. Here they are read from the memory of the
accepted run, between the two pointers that the panic result returns (`spoken`).

| Theorem | Claim |
| --- | --- |
| `Passes.exactWords` | `EndToEnd` with exact outcomes, for programs that can panic |
| `Passes.wordsSoundOnly` | Its soundness at every placement a verifier admits |
| `Covered.wordsSoundOnly` | The same without advice for a prover, so without existence of a run |
| `Covered.words` | Every accepted run shows exactly the words that `panicWord` computes |
| `Contained.arrayWords` | A returned array of any length is read as the list its run built |

**Source.** `sayings` is the Sierra program whose appends record where their element is
(`placedStrict`). It has only executions of `meaning`, and an accepted run gives one of them.

**Premises.** `Voiced` adds two checks to `Passes`: no append of the artifact has an offset in its end
pointer, and the word of every panic is known (`wordsKnown`). A program with loops, recursion or several
allocations has no such word: its proof (`AutomaticBook`) does not follow them. So `exactWords` has no premise
about memory, no bound on cells and no premise about an honest run. That a run exists for a call that
panics is part of the claim, since `Passes` has a prover that completes.

`arrayWords` covers payloads of several words, such as an assertion message. It rests on
`ArrayContents`, and keeps the two premises of that theorem in its statement: memory is indexed by
field elements, and the run puts fewer than `2 ^ 128` cells into arrays.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.EndToEnd HairyCairoSpec.Target

variable {p : V1.Sierra} {table : Gas.Costs} {A : Artifact} {mode : Semantic.Mode} {ns : Array Nat}
  {i : Input p} {l : Layout} {e n : Nat} {m : Memory} {z : Registers} {Q R : Type}

/-! ## Readers -/

/-- The outcome of chapter 19, with the words of a panic. A panic whose words cannot be read is
malformed. `.payload` and `.failure` have no gas cell (`Outcome.render`). A `.panic` keeps the leading
results, and the gas counter is read from them. -/
def spoken (p : V1.Sierra) (mode : Semantic.Mode) : Look (Input p) EndToEnd.Outcome := fun i m cells =>
  match readout p mode i cells, cells.bind (lastWords m) with
  | .outcome (.success vs), _ => ⟨.returned (returned p mode i.f vs), gasLeft p i.f vs⟩
  | .outcome (.emptySpan _ gas _), _ => ⟨.returned [], gas.val⟩
  | .outcome (.panic vs _ _), some ws => ⟨.panicked ws, gasLeft p i.f vs⟩
  | .outcome _, some ws => ⟨.panicked ws, 0⟩
  | _, _ => ⟨.malformed, 0⟩

/-- The same outcome, if the only word of a panic is `word`. -/
def told (p : V1.Sierra) (mode : Semantic.Mode) (i : Input p) (word : Felt) : Seen → EndToEnd.Outcome
  | .outcome (.success vs) => ⟨.returned (returned p mode i.f vs), gasLeft p i.f vs⟩
  | .outcome (.emptySpan _ gas _) => ⟨.returned [], gas.val⟩
  | .outcome (.panic vs _ _) => ⟨.panicked [word], gasLeft p i.f vs⟩
  | .outcome _ => ⟨.panicked [word], 0⟩
  | _ => ⟨.malformed, 0⟩

/-- **Nothing but the words is new.** Without them this is the outcome of `upToPanicData`. -/
theorem told_blurred (word : Felt) (o : TypedFlow.Outcome) :
    blur (told p mode i word (.outcome o)) = blurred p mode i (.outcome o) := by
  cases o <;> rfl

/-- The cells of an outcome, in a memory with its word, are read as that outcome. -/
theorem spoken_told {o : TypedFlow.Outcome} {word x : Felt} (allowed : Typing.Allowed p i.f o mode)
    (shape : (o.render x).map List.length = widths p i.f) (speaks : o.Speaks m (o.render x) word) :
    spoken p mode i m (some (o.render x).flatten) = told p mode i word (.outcome o) := by
  have words : ∀ cells : List Felt, m x.val = some word → lastWords m (cells ++ [x, x + 1]) = some [word] :=
    fun cells h => (lastWords_append ..).trans (payload_one h)
  unfold spoken
  rw [readout_render allowed x shape]
  cases o with
  | success vs => rfl
  | emptySpan => rfl
  | payload =>
    obtain ⟨y, same, own⟩ := speaks
    have : x = y := (List.cons.inj (congrArg List.flatten same)).1
    subst this
    simp only [Option.bind_some]
    rw [show (TypedFlow.Outcome.payload.render x).flatten = [] ++ [x, x + 1] from rfl, words _ own]
    rfl
  | failure rc pad =>
    obtain ⟨y, same, own⟩ := speaks
    have shape : ∀ q, ((TypedFlow.Outcome.failure rc pad).render q).flatten =
        (rc.toList ++ 1 :: List.replicate pad 0) ++ [q, q + 1] := by
      intro q; cases rc <;> simp [Outcome.render]
    have flat := congrArg List.flatten same
    rw [shape, shape] at flat
    have : x = y := (List.cons.inj (List.append_cancel_left flat)).1
    subst this
    simp only [Option.bind_some]
    rw [shape, words _ own]
    rfl
  | panic front pad size =>
    obtain ⟨rfl, y, same, own⟩ := speaks
    have shape : ∃ cells : List Felt, ∀ q, ((TypedFlow.Outcome.panic front pad 1).render q).flatten =
        cells ++ [q, q + 1] := by
      cases pad with
      | none => exact ⟨front.flatten, fun q => by simp [Outcome.render, errorCells]⟩
      | some n => exact ⟨front.flatten ++ 1 :: List.replicate n 0, fun q => by simp [Outcome.render, errorCells]⟩
    obtain ⟨cells, shape⟩ := shape
    have flat := congrArg List.flatten same
    rw [shape, shape] at flat
    have : x = y := (List.cons.inj (List.append_cancel_left flat)).1
    subst this
    simp only [Option.bind_some]
    rw [shape, words _ own]
    rfl

/-! ## The source with its appends recorded -/

/-- The Sierra program of `meaning`, with recorded appends. -/
def sayings (p : V1.Sierra) (table : Gas.Costs) : Nat → Option PStmt :=
  match gasOf p table with
  | .ok md => placedStrict p md
  | .error _ => fun _ => none

theorem Priced.sayings (h : Priced p table A) : sayings p table = placedStrict p A.md := by
  simp only [Target.sayings, show gasOf p table = .ok A.md from h]

/-- **A recorded execution is an execution of `meaning`.** -/
theorem sayings_meaning {H : RunContext} {k : Nat} {V : Refine.Env Sierra.Value} {vs : List Sierra.Value}
    (run : Returns (sayings p table) H k V vs) : Returns ((meaning p).code table) H k V vs := by
  unfold sayings at run
  unfold meaning
  dsimp only
  split at run
  · next md h => rw [h]; exact run.unrecorded
  · next h => rw [h]; exact run

/-- The checks on an artifact, beyond `Passes`. -/
structure Voiced (p : V1.Sierra) (A : Artifact) : Prop where
  /-- The end pointer of every append is a cell without an offset. -/
  fixed : fixedAppends p A.report.envs = true
  /-- Every function has its panic word, and a declared `array_append` writes it. -/
  known : AutomaticOutcome.wordsKnown p A.md true = true

/-- The word of the panic of this call, computed from the program and the arguments. It counts only if
the call panics. -/
def wordOf (p : V1.Sierra) (md : Meta) (i : Input p) : Felt :=
  (AutomaticOutcome.panicWord p md i.f i.args true).getD 0

/-- **Every recorded execution of a call has the one outcome and the one word.** -/
theorem Admitted.speaks (h : Admitted p table A mode) (known : AutomaticOutcome.wordsKnown p A.md true = true)
    (i : Input p) : ∃ o, Typing.Allowed p i.f o mode ∧ Answers p A.md i (o.render ·) ∧
      ∀ H vs, Returns (placedStrict p A.md) H i.f.entry (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) vs →
        ∃ x, vs = o.render x ∧ o.Speaks H.heap (o.render x) (wordOf p A.md i) := by
  obtain ⟨o, allowed, a⟩ := h.answers i
  refine ⟨o, allowed, a, fun H vs run => ?_⟩
  obtain ⟨x, rfl⟩ := (a.exact H _).mp run.unrecorded
  refine ⟨x, rfl, ?_⟩
  obtain ⟨_, gate, _⟩ := h
  cases gate with
  | deterministic =>
    obtain ⟨_, _, rfl, _⟩ := allowed
    trivial
  | family ok names =>
    obtain ⟨_, _, o', eval, ⟨goal, post, fits⟩, -⟩ :=
      AutomaticOutcome.progress ok i.declared i.typed ⟨fun _ => none, 0⟩
    have runs := (AutomaticOutcome.evaluate_sound eval H).2.2
    obtain ⟨y, same⟩ := (a.exact H _).mp ((runs.exact _).mpr ⟨0, rfl⟩)
    have own : Typing.Allowed p i.f o' .family := ⟨goal, by simp [Typing.declaredPost, names, post], fits⟩
    cases own.unique allowed same
    obtain ⟨w, word⟩ := AutomaticOutcome.wordsKnown_some known i.declared eval
    have := AutomaticOutcome.panicWord_told eval word run
    simpa [wordOf, word] using this

/-! ## Accepted runs -/

/-- **An accepted run is a recorded execution**, on any memory and at any placement. -/
theorem Contained.returns_placed (h : Contained p A) (fixed : fixedAppends p A.report.envs = true)
    (acc : Accepts (abi p) A i l e m n z) (entry : (abi p).entry A i e) (total : ∀ a, (m a).isSome)
    (sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length)) :
    let H : RunContext := ⟨m, l.base + A.casm.bytecode.toList.length⟩
    let env := Refine.Env.ofList (i.f.params.map Prod.fst) i.args
    (∃ vs, Returns (placedStrict p A.md) H i.f.entry env vs ∧
      (stackRef vs.flatten.length).eval m z = some vs.flatten) ∨
    IllTyped (strictMeaning p A.md) H i.f.entry env := by
  obtain ⟨u, run, rfl⟩ := h.backend acc entry total sizes
  obtain ⟨_, start, pc⟩ := run.entry
  obtain ⟨_, _, steps, ap, rc⟩ := run.trace
  rcases check_sound_placed h.checked h.complete fixed i.f _ start i.args sizes m
      l.base _ u _ run.loaded run.bound total pc run.frame run.params _ steps run.ret run.fp ap rc with
    ⟨vs, ret, stack, _⟩ | bad
  · exact .inl ⟨vs, ret, by rw [stackRef_eval_ap (s := u) (t := ⟨l.fin, u.ap, l.old⟩) rfl]; exact stack⟩
  · exact .inr bad.unrecorded

/-- The same for a call whose raw results are known, with the returned cells. -/
theorem Contained.placed (h : Contained p A) (fixed : fixedAppends p A.report.envs = true)
    {render : Felt → List Sierra.Value} (a : Answers p A.md i render)
    (acc : Accepts (abi p) A i l e m n z) (entry : (abi p).entry A i e) (total : ∀ a, (m a).isSome) :
    ∃ vs, Returns (placedStrict p A.md) ⟨m, l.base + A.casm.bytecode.toList.length⟩ i.f.entry
        (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) vs ∧
      result (abi p) i m z = some vs.flatten := by
  rcases h.returns_placed fixed acc entry total a.sizes with ⟨vs, ret, stack⟩ | bad
  · refine ⟨vs, ret, ?_⟩
    obtain ⟨x, rfl⟩ := (a.exact _ _).mp ret.unrecorded
    have width : (abi p).width i = (render x).flatten.length := by
      rw [List.length_flatten, a.shape x]; rfl
    rw [result, width]
    exact stack
  · exact absurd bad (a.paths _).safe

/-- The execution of an accepted run, for a covered program. -/
theorem Covered.placed (h : Covered p table A mode) (fixed : fixedAppends p A.report.envs = true)
    (acc : Accepts (abi p) A i l e m n z) (entry : (abi p).entry A i e) (total : ∀ a, (m a).isSome) :
    ∃ vs, Returns (placedStrict p A.md) ⟨m, l.base + A.casm.bytecode.toList.length⟩ i.f.entry
        (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) vs ∧
      result (abi p) i m z = some vs.flatten :=
  let ⟨_, _, a⟩ := h.admitted.answers i
  h.contained.placed fixed a acc entry total

/-- The view that `spoken` agrees with on every accepted run. -/
abbrev toldView (p : V1.Sierra) (md : Meta) (mode : Semantic.Mode) : View (Input p) EndToEnd.Outcome :=
  fun i c => told p mode i (wordOf p md i) (readout p mode i c)

/-- **Every accepted run shows the computed word**, whatever memory a prover chose. -/
theorem Covered.words (h : Covered p table A mode) (v : Voiced p A) :
    Rereads (abi p) (toldView p A.md mode) (spoken p mode) A := by
  intro i l e m n z total entry acc
  obtain ⟨o, allowed, a, speaks⟩ := h.admitted.speaks v.known i
  obtain ⟨vs, ret, read⟩ := h.placed v.fixed acc entry total
  obtain ⟨x, rfl, word⟩ := speaks _ _ ret
  rw [read, spoken_told allowed (a.shape x) word, toldView, readout_render allowed x (a.shape x)]

/-- The source with memory and the source with the computed word are the same. -/
theorem Passes.sayings (h : Passes p table A mode ns) (v : Voiced p A) :
    Source.Preserves (sierraWith (meaning p) (Target.sayings p) (spoken p mode))
      (sierra (meaning p) (toldView p A.md mode)) table table := by
  refine sierraWith_preserves (h.covered.admitted.defined _) (fun i => ?_) (fun i o => ?_) fun i x y hx hy => ?_
  · obtain ⟨o, _, a⟩ := h.covered.admitted.answers i
    obtain ⟨e, entry⟩ := entries_given
      (check_kernelC h.covered.contained.checked h.covered.contained.complete).2 i.declared
    obtain ⟨l, honest⟩ := planned_placed h.planned a.sizes
    obtain ⟨_, run⟩ := planned_completes h.covered.contained h.planned a (toldView p A.md mode) honest entry
    obtain ⟨l, m, total, e, n, z, entry, acc, _⟩ :=
      (casm (abi p) (toldView p A.md mode) (prover p)).honest_possible (p := A) (i := i) ⟨l, e, honest, entry, run⟩
    obtain ⟨vs, ret, _⟩ := h.covered.placed v.fixed acc entry total
    exact ⟨_, _, _, h.covered.admitted.priced.sayings ▸ ret, rfl⟩
  · rintro ⟨H, vs, run, rfl⟩
    refine ⟨H, vs, sayings_meaning run, ?_⟩
    obtain ⟨o, allowed, a, speaks⟩ := h.covered.admitted.speaks v.known i
    rw [h.covered.admitted.priced.sayings] at run
    obtain ⟨x, rfl, word⟩ := speaks _ _ run
    rw [spoken_told allowed (a.shape x) word, toldView, readout_render allowed x (a.shape x)]
  · obtain ⟨_, _, only⟩ := h.covered.reads (fun i => told p mode i (wordOf p A.md i)) i
    exact ((only x).mp hx).trans ((only y).mp hy).symm

private theorem settled_told (h : Covered p table A mode) (i : Input p) (o : EndToEnd.Outcome)
    (run : (sierra (meaning p) (toldView p A.md mode)).possible table i o) : o.Settled := by
  obtain ⟨x, _, only⟩ := h.reads (fun i => told p mode i (wordOf p A.md i)) i
  cases (only o).mp run
  cases x <;> trivial

/-- **Sierra to CASM for a program that can panic: the full relation.** Returned values, panics with
their exact words, and the steps are compared, against any host interface and at every honest
placement. -/
theorem Passes.exactWords (h : Passes p table A mode ns) (v : Voiced p A) (H : Interface (Input p) Q R) :
    EndToEnd H atMost EndToEnd.Outcome.Settled
      (tariff (sierraWith (meaning p) (Target.sayings p) (spoken p mode)) fun i _ => price p A ns i)
      (platformWith (abi p) (spoken p mode) (abi p).honestly) table A :=
  .compose atMost_trans (closed_pass H (h.sayings v) (fun _ _ => Nat.le_refl _) _)
    ((endToEnd ((h.covered.whole h.planned).read fun i => told p mode i (wordOf p A.md i))
      (h.covered.contained.bounded h.paced) (settled_told h.covered) H).reread (h.covered.words v))

/-- **An accepted run is a behaviour of the recorded source**, with the words it shows. This needs no
prover, so it also holds for a program without advice. -/
theorem Covered.recorded (h : Covered p table A mode) (v : Voiced p A)
    (acc : Accepts (abi p) A i l e m n z) (entry : (abi p).entry A i e) (total : ∀ a, (m a).isSome) :
    (sierraWith (meaning p) (Target.sayings p) (spoken p mode)).possible table i
      (spoken p mode i m (result (abi p) i m z)) := by
  obtain ⟨vs, ret, read⟩ := h.placed v.fixed acc entry total
  exact ⟨_, vs, h.admitted.priced.sayings ▸ ret, by rw [read]⟩

/-- **Soundness with panic words for every covered program**, at every placement that a verifier admits.
Without a prover nothing shows that a recorded execution exists, so the source here is the Sierra outcome
with the word that `wordOf` computes. `Covered.recorded` connects the run to the recorded source. -/
theorem Covered.wordsSoundOnly (h : Covered p table A mode) (v : Voiced p A) {price : Input p → Nat}
    (paced : Paced (abi p) A price) (H : Interface (Input p) Q R) :
    SoundOnly H atMost EndToEnd.Outcome.Settled
      (tariff (sierra (meaning p) (toldView p A.md mode)) fun i _ => price i)
      (platformWith (abi p) (spoken p mode) anywhere) (fun _ => True) table A :=
  have d := h.admitted.defined (toldView p A.md mode)
  (sound_everywhere (π := prover p) d.legal (checkComplete_ok h.admitted.gate.complete.1)
    (d.inhabited.elim fun i => ⟨i, trivial⟩)
    (fun i _ => (d.total i).imp fun _ run => (sierra (meaning p) _).honest_possible run)
    (fun i o _ => h.reflect _ _ i o) paced (fun i o _ => settled_told h i o) H).reread (h.words v)

/-- **Every accepted run is sound with its panic words**, at every placement that a verifier admits. -/
theorem Passes.wordsSoundOnly (h : Passes p table A mode ns) (v : Voiced p A) (H : Interface (Input p) Q R) :
    SoundOnly H atMost EndToEnd.Outcome.Settled
      (tariff (sierraWith (meaning p) (Target.sayings p) (spoken p mode)) fun i _ => price p A ns i)
      (platformWith (abi p) (spoken p mode) anywhere) (fun _ => True) table A :=
  .compose atMost_trans (closed_pass H (h.sayings v) (fun _ _ => Nat.le_refl _) _)
    (h.covered.wordsSoundOnly v (h.covered.contained.bounded h.paced) H)

/-- Decide `Voiced`. Acceptance carries the proof. -/
def voice (p : V1.Sierra) (A : Artifact) : Except String (PLift (Voiced p A)) :=
  if fixed : fixedAppends p A.report.envs = true then
    if known : AutomaticOutcome.wordsKnown p A.md true = true then .ok ⟨⟨fixed, known⟩⟩
    else .error "OBL-TARGET: the words of a panic are not known, or not written by a declared array_append"
  else .error "OBL-TARGET: an append has an offset in its end pointer"

/-! ## Arrays of any length -/

open HairyCairoSpec.Refine.ArrayFlow in
/-- The claim says that the last two cells of the value are an array of single cells. The claim for a
struct ends with one for no cells, which is skipped. -/
def endsInArray : Content → Sierra.Value → Bool
  | .array n _, _ => n == 1
  | .pair n a b, v => if v.length ≤ n then endsInArray a v else endsInArray b (v.drop n)
  | .variant sel pad a b, v => if v.head? = some sel then endsInArray a (v.drop (pad + 1)) else endsInArray b v
  | _, _ => false

open HairyCairoSpec.Refine.ArrayFlow in
theorem endsInArray_held {W : World} : ∀ {c : Content} {v : Sierra.Value}, c.Valid W v → endsInArray c v = true →
    ∃ front a b xs, v = front ++ [a, b] ∧ Held W 1 [a, b] xs
  | .array n _, v, ⟨xs, held, _⟩, h => by
    cases (beq_iff_eq.mp h : n = 1)
    obtain ⟨a, b, rfl, rest⟩ := held
    exact ⟨[], a, b, xs, rfl, a, b, rfl, rest⟩
  | .pair n c d, v, ⟨first, valid⟩, h => by
    unfold endsInArray at h
    split at h
    · next small => exact endsInArray_held (List.take_of_length_le small ▸ first) h
    · obtain ⟨front, a, b, xs, eq, held⟩ := endsInArray_held valid h
      exact ⟨v.take n ++ front, a, b, xs, by rw [List.append_assoc, ← eq, List.take_append_drop], held⟩
  | .variant sel pad c d, v, ⟨yes, no⟩, h => by
    unfold endsInArray at h
    split at h
    · next head =>
      obtain ⟨front, a, b, xs, eq, held⟩ := endsInArray_held (yes head) h
      exact ⟨v.take (pad + 1) ++ front, a, b, xs, by rw [List.append_assoc, ← eq, List.take_append_drop], held⟩
    · next head => exact endsInArray_held (no head) h
  | .plain, _, _, h => by cases h
  | .box .., _, _, h => by cases h

open HairyCairoSpec.Refine.ArrayFlow in
/-- The last of the returned values ends in such an array, according to the claims about them. -/
def returnsArray : List Slot → List Sierra.Value → Bool
  | [s], [v] => endsInArray s.2 v
  | _ :: ss, _ :: vs => returnsArray ss vs
  | _, _ => false

open HairyCairoSpec.Refine.ArrayFlow in
private theorem returnsArray_held {W : World} : ∀ {ss : List Slot} {vs : List Sierra.Value}, Slots W ss vs →
    returnsArray ss vs = true → ∃ front a b xs, vs.flatten = front ++ [a, b] ∧ Held W 1 [a, b] xs
  | [s], [v], ⟨⟨_, valid⟩, _⟩, h => by
    obtain ⟨front, a, b, xs, rfl, held⟩ := endsInArray_held valid h
    exact ⟨front, a, b, xs, by simp, held⟩
  | _ :: s :: ss, v :: w :: vs, ⟨_, valid⟩, h => by
    obtain ⟨front, a, b, xs, eq, held⟩ := returnsArray_held (ss := s :: ss) (vs := w :: vs) valid h
    exact ⟨v ++ front, a, b, xs, by rw [List.flatten_cons, eq, List.append_assoc], held⟩
  | [_], _ :: _ :: _, ⟨_, h⟩, _ => h.elim
  | _ :: _ :: _, [_], ⟨_, h⟩, _ => h.elim
  | [], _, _, h => by cases h
  | _ :: _, [], h, _ => h.elim

open HairyCairoSpec.Refine.ArrayFlow in
/-- **An accepted run of any contained program shows the list its returned array holds**, word for
word and at any length. A panic result ends in such an array, so these are the words of the panic.

`es` are the invocations of the run, and `Made` says that they built the list. The premises on
memory, on the arrays that the caller passed in and on the number of cells are those of
`ArrayContents.run_sound`. -/
theorem Contained.arrayWords (h : Contained p A)
    (ok : ArrayContents.verify p A.casm A.cert A.md A.report.envs = true) {render : Felt → List Sierra.Value}
    (a : Answers p A.md i render) (acc : Accepts (abi p) A i l e m n z) (entry : (abi p).entry A i e)
    (total : ∀ a, (m a).isSome) (field : FieldMemory m) :
    ∃ x es, Traced (ArrayContents.program p A.casm A.cert A.md A.report.envs)
        ⟨m, l.base + A.casm.bytecode.toList.length⟩ i.f.entry
        (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) (render x) es ∧
      result (abi p) i m z = some (render x).flatten ∧
      ∀ passed cells, let W := ArrayContents.before p A.casm A.cert A.md m passed cells
        let F := ArrayContents.propose p A.casm A.cert A.md A.report.envs
        Slots W (ArrayContents.parameters p F i.f) i.args → (W.after es).bound < 2 ^ 128 →
          returnsArray (F.ret i.f.entry) (render x) = true →
          ∃ a b xs, Made (W.after es) 1 [a, b] xs ∧ lastWords m (render x).flatten = some xs.flatten := by
  obtain ⟨u, run, rfl⟩ := h.backend acc entry total a.sizes
  rcases ArrayContents.run_sound h.checked ok i.declared a.sizes field run with
    ⟨vs, es, traced, ret, stack, holds⟩ | bad
  · obtain ⟨x, rfl⟩ := (a.exact _ _).mp ret
    have width : (abi p).width i = (render x).flatten.length := by
      rw [List.length_flatten, a.shape x]; rfl
    refine ⟨x, es, traced, ?_, fun passed cells args small claim => ?_⟩
    · rw [result, width, stackRef_eval_ap (s := u) (t := ⟨l.fin, u.ap, l.old⟩) rfl]
      exact stack
    · obtain ⟨front, a, b, xs, flat, _, _, eq, holds, len, made⟩ :=
        returnsArray_held (holds passed cells args small).2 claim
      cases eq
      refine ⟨a, b, xs, made, ?_⟩
      rw [flat, lastWords_append]
      have : 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide
      exact payload_holds holds (by omega)
  · exact absurd bad (a.paths _).safe

end HairyCairoChecker.V1.Target
