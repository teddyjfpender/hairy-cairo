import HairyCairoSpec.Improve.Carry
import HairyCairoSpec.Improve.Reach
import HairyCairoChecker.Improve.Optimized

/-! # Prove a property once, and keep it after `hc optimize`

`Optimized.Valid` is what `hc-check optimized-casm` has checked about an original program and the CASM of an
optimized one. Each theorem here takes a property that was proved about the **original Sierra** and gives it for every
run of the **optimized CASM** that the claim `optimized-to-original` covers. The property is a variable, so nobody
proves anything again after an optimization.

| Theorem | Which properties | Up to where |
| --- | --- | --- |
| `Optimized.Valid.carry` | `Rising`: more gas cannot make them false | where the original lacks gas |
| `Optimized.Valid.carry_funded` | the same | everywhere, if the original never lacks gas on these inputs |
| `Optimized.Valid.carry_blind` | `GasBlind`: gas does not matter | everywhere, if proved on all paths of the original (`Level.free`) |
| `Optimized.Valid.known_calls` | no other kind of system call than the original has | everywhere |
| `Optimized.Valid.invariant` | what each call of the original keeps, without gas | every finite history of calls |

"The original" is its meaning on contents (`Join.original`): the rows of the original Sierra file, with the meaning of
its libfuncs, the prices of the comparison and the table of builtin prices of the run. `accept_reads` says where these
come from. It is not the raw meaning of Sierra on memory cells (`Starknet.source`). A property that somebody proved
there needs its own link to `Join.original` first.

A run that the claim covers is an accepted run of a compared function that ends and meets the premises of
`Join.EveryRun`. These theorems are about functions. That a selector leads to the same function in both classes is
checked by `hc certify --original` and not here.
-/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.V1 (Sierra Casm Cert)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Trust (AirFns)

/-- A property of one finished call. It may use what the hash builtins compute, the memory of the run, how
results are read, and the input with its host. The theorems do not tell a proof about the original that arguments or
replies have their types. If the proof needs that, it has to be a condition inside the property. -/
abbrev Property := AirFns → RunContext → (List Val → Ending) → Input Val → Observation → Prop

variable {x : Optimized} {old new : Sierra} {c : Casm} {cert : Cert}

/-- The optimized program is cheaper than the original, in the memory of each run. -/
theorem Optimized.Valid.cheaper (h : x.Valid old new c cert) (σ : Starved) (F : AirFns) (R : RunContext)
    (refund : Nat → List Val → Nat) (decode : List Val → Ending) :
    Cheaper σ (fun i => Lossless σ i.1.host) (x.join.original F R refund decode) (x.join.optimized F R refund decode)
      x.join.pair.old.listing x.join.pair.new.listing :=
  (improves_sound h.improved (x.join.others_shaped F R refund) (Join.pricesOf R) decode Join.Every σ).1

private theorem Optimized.Valid.runs (h : x.Valid old new c cert) :
    x.join.EveryRun x.types c cert x.report fun F R refund decode i y => Sane F R ∧
      (x.join.optimized F R refund decode).real.possible x.join.pair.new.listing ⟨i, trivial⟩ y :=
  joined_run h.ok h.typable h.checked h.complete

/-- **A property of the original holds for the optimized CASM**, or the original lacks gas in that call. Here
`φ` is any property that more gas cannot make false, and `σ` says which answers mean that a called contract ran out of gas.
The premise `Lossless` about the host is that of the claim: a call that gets more gas answers the same and gives the
extra gas back. -/
theorem Optimized.Valid.carry (h : x.Valid old new c cert) {φ : Property}
    (rising : ∀ F R decode i, Rising (φ F R decode i))
    (proved : ∀ F R refund decode i, Sane F R → ∀ y,
      (x.join.original F R refund decode).real.possible x.join.pair.old.listing ⟨i, trivial⟩ y →
        φ F R decode i (observed y)) :
    x.join.EveryRun x.types c cert x.report fun F R refund decode i y => ∀ σ, Lossless σ i.host →
      φ F R decode i (observed y) ∨
        Lacked σ (x.join.original F R refund decode) x.join.pair.old.listing ⟨i, trivial⟩ y :=
  h.runs.mono fun F R refund decode i _ ⟨sane, run⟩ σ lossless => (h.cheaper σ F R refund decode).carry lossless
    (rising F R decode i) (proved F R refund decode i sane) run

/-- **The same without the exception**, for inputs in `fine` where no run of the original lacks gas. -/
theorem Optimized.Valid.carry_funded (h : x.Valid old new c cert) {φ : Property} {σ : Starved}
    {fine : AirFns → RunContext → Input Val → Prop} (rising : ∀ F R decode i, Rising (φ F R decode i))
    (funded : ∀ F R refund decode i, Sane F R → fine F R i → ∀ y,
      (x.join.original F R refund decode).runs x.join.pair.old.listing ⟨i, trivial⟩ y → Solvent σ y.1)
    (proved : ∀ F R refund decode i, Sane F R → fine F R i → ∀ y,
      (x.join.original F R refund decode).real.possible x.join.pair.old.listing ⟨i, trivial⟩ y →
        φ F R decode i (observed y)) :
    x.join.EveryRun x.types c cert x.report fun F R _ decode i y => Lossless σ i.host → fine F R i →
      φ F R decode i (observed y) :=
  h.runs.mono fun F R refund decode i _ ⟨sane, run⟩ lossless good => (h.cheaper σ F R refund decode).carry_funded lossless
    (rising F R decode i) (funded F R refund decode i sane good) (proved F R refund decode i sane good) run

/-- **A property without gas holds for every covered call of the optimized CASM, also where the original runs out of
gas.** It has to hold on all paths of the original, whatever each gas test says, and whatever Starknet would answer to
the same request at another gas level (`Level.free`). The premise `Lossless` is not needed. -/
theorem Optimized.Valid.carry_blind (h : x.Valid old new c cert) {φ : Property}
    (blind : ∀ F R decode i, GasBlind (φ F R decode i))
    (proved : ∀ F R refund decode i, Sane F R → ∀ y : Shown,
      (x.join.original F R refund decode).free x.join.pair.old.listing ⟨i, trivial⟩ (y.1, some y.2) →
        φ F R decode i (observed y)) :
    x.join.EveryRun x.types c cert x.report fun F R _ decode i y => φ F R decode i (observed y) :=
  h.runs.mono fun F R refund decode i _ ⟨sane, run⟩ => (h.cheaper (fun _ => false) F R refund decode).carry_blind
    (blind F R decode i) (proved F R refund decode i sane) run

/-! ## An example for every contract -/

/-- The selectors of the system calls that stand anywhere in the original program. The rows are those of the original. What
a libfunc id means is read from the new program, and `Pair.read` checks that the declarations of the original are the
same there. -/
def Optimized.selectors (x : Optimized) : List Felt := x.join.pair.old.listing.rows.toList.filterMap fun
  | .op lib .. => (x.join.call lib).map fun op => Felt.ofInt op.selector
  | _ => none

/-- **The optimized CASM makes no kind of system call that does not stand in the original Sierra.** So if the
original has neither `replace_class` nor `library_call`, the optimized contract cannot replace its class either. The
original is the whole program here, and not the function that was called. Calls made by library code or by other
contracts are not in the list. This is `carry_blind` for one property. Its proof looks at
the original only, and it holds for all accepted pairs. -/
theorem Optimized.Valid.known_calls (h : x.Valid old new c cert) :
    x.join.EveryRun x.types c cert x.report fun _ _ _ _ _ y =>
      ∀ e ∈ (observed y).1, e.request.selector ∈ x.selectors := by
  refine h.carry_blind (φ := fun _ _ _ _ z => ∀ e ∈ z.1, e.request.selector ∈ x.selectors)
    (fun _ _ _ _ => gasBlind_exchanges fun selector _ _ => selector ∈ x.selectors)
    fun F R refund decode i _ y path => ?_
  rintro ⟨q, r⟩ mem
  obtain ⟨w, s, -, n, t, run, -⟩ := path
  obtain ⟨at_, lib, _, _, _, request, reply, vs, -, row, act, sent⟩ :=
    Reach.asked_within (S := fun _ => True) (fun _ _ _ _ _ _ => trivial) run ⟨trivial, fun _ _ => trivial⟩
      (mem_asks.mp mem)
  have asked : request = x.join.request R.heap lib := by
    simp only [model] at act
    split at act <;> first | (cases act; rfl) | (rename_i op _; cases op <;> cases act) | cases act
  subst asked
  simp only [Join.request, Option.bind_eq_bind, Option.bind_eq_some_iff] at sent
  obtain ⟨op, known, _, _, sent⟩ := sent
  refine List.mem_filterMap.mpr ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? row), ?_⟩
  split at sent
  · have same : Felt.ofInt op.selector = q.selector := congrArg Prod.fst (Option.some.inj sent)
    simp [known, same]
  · cases sent

/-! ## Histories -/

/-- One call with its surroundings. Every call has its own memory. -/
structure Call where
  /-- What the hash builtins compute. -/
  air : AirFns
  /-- The memory of the run. -/
  memory : RunContext
  /-- What squashes pay back. -/
  refund : Nat → List Val → Nat
  /-- How results are read. -/
  decode : List Val → Ending
  /-- The entry point, the arguments, the gas and the host. -/
  input : Input Val

/-- The call can show `y` in the optimized program. `Optimized.Valid.covers` says so for each run of its CASM. -/
def Optimized.Covers (x : Optimized) (i : Call) (y : Shown) : Prop := Sane i.air i.memory ∧
  (x.join.optimized i.air i.memory i.refund i.decode).real.possible x.join.pair.new.listing ⟨i.input, trivial⟩ y

/-- Every accepted run of the CASM is a call that `Optimized.Covers` allows. -/
theorem Optimized.Valid.covers (h : x.Valid old new c cert) :
    x.join.EveryRun x.types c cert x.report fun F R refund decode i y => x.Covers ⟨F, R, refund, decode, i⟩ y := h.runs

/-- **An invariant of the original is one of the optimized contract**, for every finite history of calls. `next` says how a
call changes the world, and it may not depend on gas. `calls` says which calls a world allows, with the answers of its
host. Both are the user's, and nothing compares them with Starknet. A history has finished calls, one after another. A
call that comes in during another one is part of the replies, so `next` has to account for it. Each call of the original
has to keep the invariant on all paths, whatever each gas test says, and whatever Starknet would answer to the same
request at another gas level. -/
theorem Optimized.Valid.invariant (h : x.Valid old new c cert) {W : Type} {calls : W → Call → Prop}
    {next : W → Call → Observation → W} (blind : ∀ w i y z, content y = content z → next w i y = next w i z)
    {Inv : W → Prop} (proved : ∀ w (i : Call), Inv w → calls w i → Sane i.air i.memory → ∀ y : Shown,
      (x.join.original i.air i.memory i.refund i.decode).free x.join.pair.old.listing ⟨i.input, trivial⟩
        (y.1, some y.2) → Inv (next w i (observed y)))
    {w w' : W} (history : Leads x.Covers calls next w w') (start : Inv w) : Inv w' :=
  history.keeps (fun w i _ has may ⟨sane, run⟩ =>
    (h.cheaper (fun _ => false) i.air i.memory i.refund i.decode).carry_blind (φ := fun y => Inv (next w i y))
      (fun y z same has => by simpa only [blind w i y z same] using has) (proved w i has may sane) run) start

/-! ## Where the original comes from -/

/-- **The original of an accepted pair is read from the files.** Its rows are those of the original Sierra file. The meaning
of each libfunc id, the entry points and the prices are what `Pair.read` makes of the two programs and the cost tables. -/
theorem accept_reads {k k' : Gas.Costs} {digest digest' : String} {signature : Std.HashMap Nat Signature}
    {r : { x : Optimized // x.Valid old new c cert }}
    (h : accept old new k k' digest digest' signature c cert = .ok r) :
    r.1.join.pair.old.listing.rows = (Matching.listing old).rows ∧
    ∃ read, Pair.read old new k k' digest digest' = .ok read ∧ r.1.join.pair.old.listing = read.old.listing ∧
      r.1.join.pair.old.tariff = read.old.tariff ∧ r.1.join.pair.table = read.table := by
  refine ⟨r.2.original, ?_⟩
  unfold accept at h
  cases other : otherCost k k' with
  | some _ => simp [other, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  | none =>
    cases reading : Pair.read old new k k' digest digest' with
    | error _ => simp [other, reading, Bind.bind, Except.bind] at h
    | ok read =>
      cases amounts : Gas.solveMeta new k' digest' with
      | error _ => simp [other, reading, amounts, Bind.bind, Except.bind] at h
      | ok gas =>
        refine ⟨read, rfl, ?_⟩
        simp only [other, reading, amounts, Bind.bind, Except.bind] at h
        repeat' split at h
        all_goals first | (cases h; exact ⟨rfl, rfl, rfl⟩) | cases h

end HairyCairoChecker.Improve
