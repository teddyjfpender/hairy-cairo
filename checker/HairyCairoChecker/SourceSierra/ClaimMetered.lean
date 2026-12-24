import HairyCairoChecker.SourceSierra.Claim
import HairyCairoSpec.Target.Words

/-!
# What an accepted check says about a program with a gas counter

A run with a gas counter ends as the source does without a limit, or it runs out of gas where the
source has a gas site (`EndsMetered`). Five limits of this claim:

* It does not say which of the two happens, or that the counter was too low for the work. So a
  program that always runs out of gas at a gas site would satisfy it. The amounts are fixed on the
  Sierra side (`Target.Priced`).
* The counter of a call is the one at the entry of the function, not the budget of a transaction. A
  refusal before the entry is outside.
* The counter that comes back is shown and not compared.
* A panic of the user with the words "Out of gas" looks the same as a run out of gas (`panic_told`).
  Through `meteredView`, which reads no memory, **every** panic looks the same (`panic_allowed`).
* It speaks about runs that finish. Only for a source without loops and recursion it also says that
  every run stops (`Stops`).

These definitions are trusted. They are the same for every program.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Source HairyCairoSpec.Target
open HairyCairoSpec.Cairo (SourceInput)
open HairyCairoChecker.V1.Target (Input isRc isGas gasLeft widths)

/-! ## The source side -/

/-- A source call with a counter below `2 ^ 64` and a base for the range-check segment. -/
abbrev MeteredCall (src : ByteArray) := SourceInput src .metered × { rc : Nat // rc < 2 ^ 63 }

/-- The withdrawal at gas site `k` fails, and no other one. -/
def stopAt (k : Nat) : Cairo.Tariff := ⟨fun _ => false, fun _ => some k, fun _ => 0⟩

/-- **How a metered run may end**: as without a gas limit, or out of gas at a gas site that the
source reaches. A source that runs forever leaves only the second case. -/
def EndsMetered (P : Cairo.Program) (i : Cairo.Invocation) (x : Cairo.Ending) : Prop :=
  (Cairo.Behaves P .free i (some x) ∧ x ≠ .diverged) ∨
    x = .outOfGas ∧ ∃ k, Cairo.Behaves P (stopAt k) i (some .outOfGas)

/-- **The source side of the claim.** Every value of the returned counter is allowed. -/
def sourceMetered (src : ByteArray) : Semantics ByteArray (MeteredCall src) EndToEnd.Outcome where
  admissible b := b = src ∧ ∃ P, Cairo.read src = .ok P
  possible b j o := b = src ∧ ∃ P, Cairo.read src = .ok P ∧ ∃ x g, EndsMetered P j.1.1 x ∧
    o = shown (declOf src j.1.1) ⟨x, g⟩
  honest b j r := b = src ∧ ∃ P, Cairo.read src = .ok P ∧ match r with
    | some o => ∃ x g, EndsMetered P j.1.1 x ∧ o = shown (declOf src j.1.1) ⟨x, g⟩
    | none => Cairo.Behaves P .free j.1.1 none
  honest_possible h := h

/-! ## Which Sierra call belongs to a source call -/

/-- `Link` for calls with a counter. -/
structure MeteredLink (p : Sierra) (src : ByteArray) (table : List (Nat × Nat)) where
  /-- The Sierra call. -/
  place : MeteredCall src → Input p
  /-- It calls the function that the table gives. -/
  entry : ∀ j, ∃ k, table.lookup j.1.1.entry = some k ∧ p.funcs[k]? = some (place j).f
  /-- With the same base. -/
  base : ∀ j, (place j).rc = j.2.1
  /-- With the counter of the call, wherever the signature has one. -/
  gas : ∀ j (k t : Nat), ((place j).f.params.map Prod.snd)[k]? = some t → isRc p t = false →
    isGas p t = true → (place j).args[k]? = some [Felt.ofNat' j.1.1.gas]
  /-- With exactly the source arguments. -/
  args : ∀ j, (((place j).f.params.map Prod.snd).zip (place j).args).filterMap
      (fun x => if isRc p x.1 || isGas p x.1 then none else some x.2) =
        userArgs (declOf src j.1.1) j.1.1

/-! ## The claim -/

/-- `Follows` for calls with a counter. -/
def FollowsMetered (full : Prop) (p : Sierra) (md : Meta) (src : ByteArray)
    {table : List (Nat × Nat)} (L : MeteredLink p src table) : Prop :=
  ∀ (j : MeteredCall src) (H : Sierra.RunContext) (vs : List Sierra.Value),
    Refine.Returns (recorded full p md) H (L.place j).f.entry
      (Refine.Env.ofList ((L.place j).f.params.map Prod.fst) (L.place j).args) vs →
    vs.map List.length = widths p (L.place j).f ∧
    ∃ o, (sourceMetered src).possible src j o ∧ Reads full p .family (L.place j).f H.heap vs o

/-- **What an accepted check of a metered program gives.** -/
structure ValidatedMetered (p : Sierra) (md : Meta) (src : ByteArray) (table : List (Nat × Nat)) :
    Prop where
  /-- The source has an entry that can be called with an empty counter. -/
  inhabited : ∃ j : MeteredCall src, j.1.1.gas = 0
  /-- Every source call has its Sierra call, and every Sierra run of it shows the source. The result of
  the call can be read, so no panic result is compared as plain cells. Every run stops if the source has no loop and no
  recursion. -/
  follows : ∃ L : MeteredLink p src table, (∀ full, FollowsMetered full p md src L) ∧
    (∀ j, readable p .family (L.place j).f = true) ∧
    (Straight src → ∀ j, Stops p md (L.place j))

/-! ## Reading the cells of a CASM run -/

/-- **The outcome with the words of a panic**, read from the memory between the last two returned cells.
A panic whose words cannot be read is malformed. -/
def meteredLook (p : Sierra) : Look (Input p) EndToEnd.Outcome := fun i m c =>
  match c with
  | none => ⟨.malformed, 0⟩
  | some cells =>
    let vs := Sierra.splitBy (widths p i.f) cells
    if selector p .family i.f vs = 1 then
      match lastWords m cells with
      | some words => ⟨.panicked words, gasLeft p i.f vs⟩
      | none => ⟨.malformed, 0⟩
    else if selector p .family i.f vs = 0 then
      ⟨.returned (results p .family i.f vs), gasLeft p i.f vs⟩
    else ⟨.malformed, 0⟩

/-- The outcome in the returned cells. A panic is reported without its data, so a user panic and a run
out of gas are one outcome here. -/
def meteredView (p : Sierra) : View (Input p) Blurred := fun i c =>
  match c with
  | none => .exactly ⟨.malformed, 0⟩
  | some cells =>
    let vs := Sierra.splitBy (widths p i.f) cells
    if selector p .family i.f vs = 1 then .panicked (gasLeft p i.f vs)
    else if selector p .family i.f vs = 0 then
      .exactly ⟨.returned (results p .family i.f vs), gasLeft p i.f vs⟩
    else .exactly ⟨.malformed, 0⟩

end HairyCairoChecker.V1.SourceSierra
