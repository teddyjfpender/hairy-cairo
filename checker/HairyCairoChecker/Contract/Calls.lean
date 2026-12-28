import HairyCairoChecker.Contract.Report
import HairyCairoChecker.Improve.Calls
import HairyCairoChecker.Starknet.Witness

/-! # From a property of the Cairo source to the compiled class

`Improve/Calls.lean` carries a property from the original Sierra to optimized CASM. Here it starts one step earlier: at the
source of the entry point. `Allows` is the source as a property of a call (`Calls/Call.lean` of the specification).

`Link.carry` is the result. If `contract-source` accepts an entry point of a class, then every property that the source
guarantees holds for every finished call of the CASM of **that class**. The class can be an optimized one. The proof compares the
optimized Sierra with the source itself, so it needs neither the original class nor a proof about the optimizer.
`carry_optimized` adds what a comparison with the original gives: never more gas.
See docs/spec/24-source-to-sierra.md, section 24.8.5.
-/

namespace HairyCairoChecker.V1.Contract

open HairyCairoSpec HairyCairoSpec.Contract HairyCairoSpec.Starknet
open HairyCairoSpec.Contract.Elab (Entry)
open HairyCairoSpec.EndToEnd (Trace Request Answer)
open HairyCairoChecker.V1.Starknet (Class Enters platform Seat)
open HairyCairoChecker.V1.Target (Artifact)
open HairyCairoChecker.Improve (hashes wordsOf codeOf requestOf endedAs words_small request_small ended_small)

/-! ## How a call is read -/

/-- An answer as a person reads it. The host of chapter 26 answers `get_execution_info` with eleven lists. The last one has the caller,
the contract and the selector, and a `Call` shows only these. -/
def answerIn (request : Calls.Request) : Answer → Option Calls.Answer
  | .done data => some (.done (if request = .info then [wordsOf (data.getD 10 [])] else data.map wordsOf))
  | .failed reason => some (.failed (wordsOf reason))
  | .garbled => none

/-- The exchanges, or nothing if one of the replies is no reply. -/
def exchangesIn : Trace Request EndToEnd.Reply → Option (List Calls.Exchange)
  | [] => some []
  | e :: rest =>
    let request := requestOf e.request.selector e.request.args
    match answerIn request e.response.answer, exchangesIn rest with
    | some answer, some more => some (⟨request, answer⟩ :: more)
    | _, _ => none

/-- **A finished call as a person reads it.** It has no gas. A frame that Starknet turns away is no call. -/
def readCall (calldata : List Felt) (t : Trace Request EndToEnd.Reply) (e : EndToEnd.Ending) : Option Calls.Call :=
  match exchangesIn t, endedAs e with
  | some exchanges, some ending => some ⟨wordsOf calldata, exchanges, ending⟩
  | _, _ => none

/-- The hash of storage addresses, on field elements. -/
def hashIn (H : Calls.Hashes) : HairyCairoSpec.Contract.Hash := fun x y => Felt.ofNat' (H.pedersen x.val y.val)

/-- What the hash gives is a word. This holds for the hash of every run (`hashes_small`). -/
def Small (H : Calls.Hashes) : Prop := ∀ x y, H.pedersen x y < Calls.prime

theorem hashes_small (F : Trust.AirFns) : Small (hashes F) := fun _ _ => Fin.isLt _

/-- **What the source of an entry point allows**, as a property of a call. The call is one that `Act.Shows` describes, or it ran out
of gas before its first request. A call does not show its gas, so `Allows` does not say when that happens. `Follows` does. -/
def Allows (P : Cairo.Program) (a : Act) : Calls.Property := fun H call =>
  (call.exchanges = [] ∧ call.ending = .panicked [Calls.outOfGasText]) ∨
  ∃ calldata t r, a.Shows (hashIn H) P [] calldata t r ∧ readCall calldata t r.ending = some call

/-- **Every finished call of the compiled class at this entry point has the property.** The premises are those of `Follows`: any
frame that enters there, any placement and any memory of the platform, if the replies in it keep the contract of the host. A frame that
cannot pay the entry charge is turned away, and then there is no call. It is not said that a run exists. -/
def Keeps (p : V1.Sierra) (b : Class Artifact) (make : Bool) (s : Felt) (φ : Calls.Property) : Prop :=
  ∀ (cap : Nat) (i : Frame cap), Enters make s i → ∀ (F : Trust.AirFns) (seat : Seat) (m : Casm.Memory)
    (t : Trace Request EndToEnd.Reply) (o : EndToEnd.Outcome) (c : Nat), (starknet cap).Conforms i [] t →
    (platform F p cap).fits b i seat → EndToEnd.Shows (platform F p cap) b i seat m t o c →
    if i.gas.val < entryCost then t = [] ∧ o.ending = .refused [text "Out of gas"]
    else ∃ call, readCall i.calldata.val t o.ending = some call ∧ call.WellFormed ∧ φ (hashes F) call

/-! ## Every call that keeps the contract of the host can be read -/

private theorem hashIn_hashes (F : Trust.AirFns) : hashIn (hashes F) = pedersen F := by
  funext x y
  simp only [hashIn, hashes, pedersen, Felt.ofNat'_val]

private theorem codes : codeOf "GetExecutionInfo" = text "GetExecutionInfo" ∧ codeOf "StorageRead" = text "StorageRead" ∧
    codeOf "StorageWrite" = text "StorageWrite" ∧ codeOf "EmitEvent" = text "EmitEvent" := by decide +kernel

/-- The word of a panic without gas. -/
private theorem short : (text "Out of gas").val = Calls.outOfGasText := by decide +kernel

/-- A successful reply of the host has the form that belongs to the request as a person reads it. -/
private theorem answer_shaped {cap : Nat} {i : Frame cap} {h : Trace Request EndToEnd.Reply} {q : Request} {data : List (List Felt)}
    {answer : Calls.Answer} (ok : shape i h q data)
    (is : answerIn (requestOf q.selector q.args) (.done data) = some answer) :
    (Calls.Exchange.mk (requestOf q.selector q.args) answer).Shaped := by
  obtain ⟨info, read, write, emit⟩ := codes
  simp only [answerIn, Option.some.injEq] at is
  subst is
  unfold shape decode at ok
  dsimp only at ok
  unfold requestOf
  simp only [info, read, write, emit]
  split
  · rename_i eq
    simp only [eq.1, eq.2] at ok
    have no : (text "GetExecutionInfo" = text "StorageRead") = False ∧ (text "GetExecutionInfo" = text "StorageWrite") = False ∧
        (text "GetExecutionInfo" = text "EmitEvent") = False ∧ (text "GetExecutionInfo" = text "SendMessageToL1") = False := by
      decide +kernel
    simp only [no, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true] at ok
    subst ok
    simp [Calls.Exchange.Shaped, Calls.Request.sizes, Frame.info, wordsOf]
  split
  · rename_i eq
    simp only [eq, decide_true, ite_true] at ok
    split
    · rename_i args
      simp only [args] at ok
      split
      · obtain ⟨v, rfl⟩ := ok
        simp [Calls.Exchange.Shaped, Calls.Request.sizes, wordsOf]
      · trivial
    · trivial
  split
  · rename_i eq
    have no : (text "StorageWrite" = text "StorageRead") = False := by decide +kernel
    simp only [eq, no, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true] at ok
    split
    · rename_i args
      simp only [args] at ok
      split
      · subst ok; simp [Calls.Exchange.Shaped, Calls.Request.sizes]
      · trivial
    · trivial
  split
  · rename_i eq
    have no : (text "EmitEvent" = text "StorageRead") = False ∧ (text "EmitEvent" = text "StorageWrite") = False := by
      decide +kernel
    simp only [eq, no, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true] at ok
    split
    · rename_i args
      simp only [args] at ok
      subst ok; simp [Calls.Exchange.Shaped, Calls.Request.sizes]
    · trivial
  · trivial

/-- The exchanges of a run whose replies keep the contract of the host. -/
private theorem exchanges_good {cap : Nat} {i : Frame cap} : ∀ {t h : Trace Request EndToEnd.Reply}, (starknet cap).Conforms i h t →
    ∃ xs, exchangesIn t = some xs ∧
      ∀ x ∈ xs, (∀ w ∈ x.request.words, w < Calls.prime) ∧ (∀ w ∈ x.answer.words, w < Calls.prime) ∧ x.Shaped
  | [], _, _ => ⟨[], rfl, nofun⟩
  | e :: t, h, ok => by
    obtain ⟨xs, read, good⟩ := exchanges_good ok.2
    have here := ok.1.2
    have one : ∃ answer, answerIn (requestOf e.request.selector e.request.args) e.response.answer = some answer ∧
        (∀ w ∈ answer.words, w < Calls.prime) ∧
        (Calls.Exchange.mk (requestOf e.request.selector e.request.args) answer).Shaped := by
      cases a : e.response.answer with
      | garbled => rw [a] at here; exact here.elim
      | failed reason => exact ⟨_, rfl, words_small, trivial⟩
      | done data =>
        rw [a] at here
        refine ⟨_, rfl, fun w mem => ?_, answer_shaped here rfl⟩
        split at mem
        · exact words_small w (by simpa [Calls.Answer.words] using mem)
        · obtain ⟨_, there, mem⟩ := List.mem_flatten.mp mem
          obtain ⟨v, -, rfl⟩ := List.mem_map.mp there
          exact words_small w mem
    obtain ⟨answer, is, small, shaped⟩ := one
    refine ⟨⟨requestOf e.request.selector e.request.args, answer⟩ :: xs, by simp only [exchangesIn, is, read], fun x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨request_small, small, shaped⟩
    · exact good x mem

/-! ## The bridge -/

variable {p : V1.Sierra} {b : Class Artifact} {P : Cairo.Program} {a : Act} {price : Nat} {make : Bool} {s : Felt}

/-- **A property that the source guarantees holds for every finished call of the compiled class.** -/
theorem Follows.keeps (h : Follows p b P a price make s) {φ : Calls.Property}
    (proved : ∀ H, Small H → ∀ call, call.WellFormed → Allows P a H call → φ H call) : Keeps p b make s φ := by
  intro cap i enters F seat m t o c conforms fits shown
  have runs := h cap i enters F seat m t o c conforms fits shown
  split
  · next lt => rwa [ite_eq_left lt] at runs
  · next lt =>
    rw [ite_eq_right lt] at runs
    obtain ⟨xs, read, good⟩ := exchanges_good conforms
    have finish : ∀ e, endedAs o.ending = some e → Allows P a (hashes F) ⟨wordsOf i.calldata.val, xs, e⟩ →
        ∃ call, readCall i.calldata.val t o.ending = some call ∧ call.WellFormed ∧ φ (hashes F) call := fun e ended allowed => by
      have whole : Calls.Call.WellFormed ⟨wordsOf i.calldata.val, xs, e⟩ := ⟨words_small, fun x mem => (good x mem).1,
        fun x mem => (good x mem).2.1, ended_small ended, fun x mem => (good x mem).2.2⟩
      exact ⟨_, by simp only [readCall, read, ended], whole, proved _ (hashes_small F) _ whole allowed⟩
    unfold HairyCairoSpec.Contract.Runs at runs
    split at runs
    · obtain ⟨rfl, ended⟩ := runs
      cases read
      exact finish _ (by rw [ended]; rfl) (.inl ⟨rfl, by simp only [wordsOf, List.map_cons, List.map_nil, short]⟩)
    · obtain ⟨r, shows, ended⟩ := runs
      obtain ⟨e, is⟩ : ∃ e, endedAs r.ending = some e := by cases r <;> exact ⟨_, rfl⟩
      exact finish e (ended ▸ is) (.inr ⟨_, _, r, hashIn_hashes F ▸ shows, by simp only [readCall, read, is]⟩)

/-- What follows for well-formed calls holds as well. -/
theorem Keeps.mono {φ ψ : Calls.Property} (h : Keeps p b make s φ)
    (sub : ∀ H, Small H → ∀ call, call.WellFormed → φ H call → ψ H call) : Keeps p b make s ψ := by
  intro cap i enters F seat m t o c conforms fits shown
  have keeps := h cap i enters F seat m t o c conforms fits shown
  split
  · next lt => rwa [ite_eq_left lt] at keeps
  · next lt =>
    rw [ite_eq_right lt] at keeps
    obtain ⟨call, read, whole, holds⟩ := keeps
    exact ⟨call, read, whole, sub _ (hashes_small F) _ whole holds⟩

/-- **From the source to the CASM of an accepted class.** `l` is what `contract-source` found out about one entry point, and `listed`
says that its row is `accepted`. -/
theorem Link.carry {c : Class Gas.Costs} {e : Entry} (l : Link p c b P e) (listed : l.gap = none) {φ : Calls.Property}
    (proved : ∀ a, e.act = .ok a → ∀ H, Small H → ∀ call, call.WellFormed → Allows P a H call → φ H call) :
    Keeps p b e.make e.selector φ := by
  obtain ⟨a, is, follows⟩ := l.casm listed
  exact follows.keeps (proved a is)

/-! ## With the original class -/

open HairyCairoChecker.Improve (Optimized Join)

/-- **One theorem from the Cairo source to optimized CASM.** `l` compares the source with the class `b`. `h` compares the same Sierra,
CASM and certificate with the original program `old`.
* Every finished call of the CASM at this entry point has each property that the source guarantees.
* The CASM never costs more than the original, in the sense and under the premises of `Join.Replaces`. This part goes by function ids. It
  does not say that the original class has the function at the same selector.

The first part does not use `h`, so it has none of the premises of `Join.Replaces`. -/
theorem Link.carry_optimized {c : Class Gas.Costs} {e : Entry} (l : Link p c b P e) (listed : l.gap = none) {x : Optimized}
    {old : V1.Sierra} {casm : V1.Casm} {cert : V1.Cert} (h : x.Valid old p casm cert) (same : b.code.casm = casm) {φ : Calls.Property}
    (proved : ∀ a, e.act = .ok a → ∀ H, Small H → ∀ call, call.WellFormed → Allows P a H call → φ H call) :
    Keeps p b e.make e.selector φ ∧ x.join.Replaces x.types b.code.casm cert x.report :=
  ⟨l.carry listed proved, same ▸ h.sound⟩

/-! ## A finished run -/

instance {cap : Nat} (i : Frame cap) : Decidable (Enters make s i) := by unfold Enters; infer_instance

open HairyCairoChecker.V1.Starknet (placed accepted conformsOk conformsOk_sound solid) in
/-- **The premises hold for a real run.** `cells` is the memory that some VM left behind. This checks every premise of `Keeps` for it and
gives the call with its property, so `Keeps` is not empty for this class. The memory is only a witness and may come from anywhere. -/
def Keeps.shown {φ : Calls.Property} (h : Keeps p b make s φ) (F : Trust.AirFns) {cap : Nat} (i : Frame cap) (seat : Seat)
    (cells : Array Felt) (fuel : Nat) : Except String {call : Calls.Call // call.WellFormed ∧ φ (hashes F) call} := do
  if enters : Enters make s i then
  if paid : i.gas.val < entryCost then throw "HOST-RUN: the frame is turned away" else
    let ⟨fits⟩ ← placed F p b i seat
    let ⟨x, shown⟩ ← accepted F p b i seat cells fuel
    if ok : conformsOk i x.1 = true then
      have holds := h cap i enters F seat (solid cells) x.1 x.2.1 x.2.2 (conformsOk_sound ok) fits shown
      match read : readCall i.calldata.val x.1 x.2.1.ending with
      | some call => return ⟨call, by
          rw [ite_eq_right paid] at holds
          obtain ⟨call', read', good⟩ := holds
          cases read.symm.trans read'
          exact good⟩
      | none => throw "HOST-RUN: not a call"
    else throw "HOST-RUN: a reply breaks the host contract"
  else throw "HOST-RUN: another entry point"

end HairyCairoChecker.V1.Contract
