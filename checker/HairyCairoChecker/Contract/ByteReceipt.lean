import HairyCairoChecker.Contract.Calls
import HairyCairoSpec.Contract.ByteMetadata

/-!
# Checking one metadata call against the model and the host

The same trace must pass both comparisons. The behaviour sees ordered requests,
answers and the ending via the ordinary `readCall`. Independently, the Starknet
testing host runs each request, including its gas, from the supplied prestate.
The result is the **committed** world. The check rejects child calls and host stops.

The theorem concerns this trace and this prestate. A check does not establish that
compiled code produced the trace, nor constrain other executions of the code.
-/

namespace HairyCairoChecker.V1.Contract.ByteReceipt

open HairyCairoSpec HairyCairoSpec.EndToEnd
open HairyCairoSpec.Starknet (Frame World Net host commit fault entryCost constructorSelector)
open HairyCairoSpec.Contract.Metadata (Layout)
open HairyCairoSpec.Contract.Bytes (Words field Holds)
open HairyCairoSpec.Contract.Metadata (Args requests readRequests getter_returned constructor_returned)

variable {cap : Nat}

/-- Field names and selectors bound to the artifact by the caller. -/
structure Profile where
  /-- Storage and event layout. -/
  layout : Layout
  /-- External selector of `name`. -/
  name : Felt
  /-- External selector of `symbol`. -/
  symbol : Felt

private def boundedGetter (p : Profile) (i : Frame cap) (w : World) (limit : Nat) (base : Felt) :
    Option Calls.Behaviour :=
  let size := (w.read i.address base).val
  if i.calldata.val = [] ∧ size < 2 ^ 32 ∧ limit < size / 31 then none
  else some (HairyCairoSpec.Contract.Metadata.getter p.layout.pages base (w.read i.address) i.calldata.val)

/-- Frame selection depends on the kind and selector. A getter runs in its own
prestate. A supplied trace with fewer events than the declared number of full
words is refused before allocating that many cells, even on an early error. -/
def select (p : Profile) (i : Frame cap) (w : World) (limit : Nat) : Option Calls.Behaviour :=
  if i.gas.val < entryCost ∨ p.name = p.symbol then none
  else match i.kind with
    | .constructor =>
      if i.selector = constructorSelector then HairyCairoSpec.Contract.Metadata.constructor p.layout i.calldata.val
      else none
    | .external =>
      if i.selector = p.name then boundedGetter p i w limit p.layout.name
      else if i.selector = p.symbol then boundedGetter p i w limit p.layout.symbol
      else none
    | .library => none

/-- Selectors have their source-visible meaning on every accepted call.
The allocation check in `boundedGetter` can only refuse a behaviour. -/
theorem selected {p : Profile} {i : Frame cap} {w : World} {limit : Nat} {b : Calls.Behaviour}
    (h : select p i w limit = some b) :
    (i.kind = .constructor ∧ i.selector = constructorSelector ∧
      HairyCairoSpec.Contract.Metadata.constructor p.layout i.calldata.val = some b) ∨
    (i.kind = .external ∧
      ((i.selector = p.name ∧
        HairyCairoSpec.Contract.Metadata.getter p.layout.pages p.layout.name (w.read i.address) i.calldata.val = b) ∨
       (i.selector = p.symbol ∧
        HairyCairoSpec.Contract.Metadata.getter p.layout.pages p.layout.symbol (w.read i.address) i.calldata.val = b))) := by
  unfold select at h
  split at h
  · cases h
  · split at h
    · next kind =>
      split at h
      · next selector => exact .inl ⟨kind, selector, h⟩
      · cases h
    · next kind =>
      refine .inr ⟨kind, ?_⟩
      split at h
      · next selector =>
        unfold boundedGetter at h
        dsimp only at h
        split at h
        · cases h
        · exact .inl ⟨selector, Option.some.inj h⟩
      · split at h
        · next selector =>
          unfold boundedGetter at h
          dsimp only at h
          split at h
          · cases h
          · exact .inr ⟨selector, Option.some.inj h⟩
        · cases h
    · cases h

/-- Replay every exchange, stopping on a wrong reply, a nested call or a stopped
host. Gas in the reply is checked just like the result data. -/
def replay (n : Net) (i : Frame cap) : World → Trace Request EndToEnd.Reply → Option World
  | w, [] => if w.stop = none then some w else none
  | w, e :: t =>
    match (host cap n).child i w e.request with
    | some _ => none
    | none =>
      let answer := (host cap n).serve i w e.request
      if e.response = answer.1 then replay n i answer.2 t else none

/-- An accepted host journal is a genuine play of the testing host. The host
never enters a child, so no assumption about other frames is needed. -/
theorem replay_sound {n : Net} {i : Frame cap} {w v : World} {t : Trace Request EndToEnd.Reply}
    (ok : replay n i w t = some v) (beh : Frames (Frame cap) Request EndToEnd.Reply Outcome Unit) :
    v.stop = none ∧ Play (host cap n) Tally.unit beh i w t v () := by
  induction t generalizing w with
  | nil =>
    rw [replay] at ok
    split at ok
    · next live => cases ok; exact ⟨live, .nil⟩
    · cases ok
  | cons e t ih =>
    rcases e with ⟨q, r⟩
    rw [replay] at ok
    split at ok
    · cases ok
    · next leaf =>
      dsimp only at ok
      split at ok
      · next reply =>
        subst r
        obtain ⟨live, play⟩ := ih ok
        exact ⟨live, .serve leaf play⟩
      · cases ok

/-- A well-formed call satisfying the reference behaviour on the same arguments,
trace and outcome. This is the frame semantics used in the host theorem. -/
def Follows (b : Calls.Behaviour) : Frames (Frame cap) Request EndToEnd.Reply Outcome Unit :=
  fun i t o _ => ∃ c, readCall i.calldata.val t o.ending = some c ∧ c.WellFormed ∧
    Calls.Runs b c.exchanges c.ending

/-- A single, executable check. The model and the host receive the identical
frame and trace. A panic is compared before rollback. -/
def check (p : Profile) (n : Net) (i : Frame cap) (w : World)
    (t : Trace Request EndToEnd.Reply) (o : Outcome) : Option World := do
  let b ← select p i w t.length
  let c ← readCall i.calldata.val t o.ending
  if ¬ c.WellFormed then return ← none
  if !b.admits c.exchanges c.ending then return ← none
  if fault cap i.gas.val o ≠ none then return ← none
  let v ← replay n i w t
  return commit i w v o

/-- Evidence of a check, retaining the tentative world to explain panics with
writes or emitted events. -/
def Verified (p : Profile) (n : Net) (i : Frame cap) (w : World)
    (t : Trace Request EndToEnd.Reply) (o : Outcome) (post : World) : Prop :=
  ∃ b v, select p i w t.length = some b ∧ Follows b i t o () ∧
    fault cap i.gas.val o = none ∧ v.stop = none ∧
    Play (host cap n) Tally.unit (Follows b) i w t v () ∧ post = commit i w v o

/-- Both the model and the host accept, with exactly the specified resulting world. -/
theorem check_sound {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {o : Outcome} (ok : check p n i w t o = some post) :
    Verified p n i w t o post := by
  unfold check at ok
  obtain ⟨b, selected, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c, called, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · cases ok
  · next valid =>
    split at ok
    · cases ok
    · next follows =>
      split at ok
      · cases ok
      · next fine =>
        obtain ⟨v, ran, same⟩ := Option.bind_eq_some_iff.mp ok
        have good : b.admits c.exchanges c.ending = true := by simpa using follows
        obtain ⟨live, play⟩ := replay_sound ran (Follows b)
        cases same
        exact ⟨b, v, selected, ⟨c, called, by simpa using valid, Calls.Behaviour.admits_iff.mp good⟩,
          by simpa using fine, live, play, rfl⟩

/-- Composition with the host's frame execution relation, for the selected model. -/
theorem checked_run {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {o : Outcome} (ok : check p n i w t o = some post) :
    ∃ b, select p i w t.length = some b ∧ EndToEnd.Runs (host cap n) Tally.unit (Follows b) i w o post () := by
  obtain ⟨b, _, selected, model, _, _, play, rfl⟩ := check_sound ok
  exact ⟨b, selected, .run model play⟩

/-- A failing constructor or getter rolls back cells and notices, even when the
tentative journal already contains successful writes and events. -/
theorem checked_panic {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {why : List Felt}
    (ok : check p n i w t ⟨.panicked why, gas⟩ = some post) :
    post = (if i.kind = .constructor then w.remove i.address else w) := by
  obtain ⟨_, _, _, _, fine, live, _, rfl⟩ := check_sound ok
  simp [commit, fine, live]

private theorem accepted_return {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt}
    (ok : check p n i w t ⟨.returned data, gas⟩ = some post) :
    ∃ b c, select p i w t.length = some b ∧ readCall i.calldata.val t (.returned data) = some c ∧
      Calls.Runs b c.exchanges (.returned (data.map Fin.val)) := by
  obtain ⟨b, _, selected, ⟨c, called, _, run⟩, _, _, _, _⟩ := check_sound ok
  refine ⟨b, c, selected, called, ?_⟩
  unfold readCall at called
  simp only [Improve.endedAs] at called
  cases eq : exchangesIn t with
  | none => rw [eq] at called; cases called
  | some xs =>
    rw [eq] at called
    cases called
    exact run

/-- Recover both storage length bounds as well as the ordered constructor journal. -/
theorem bounded_constructor {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt}
    (kind : i.kind = .constructor) (ok : check p n i w t ⟨.returned data, gas⟩ = some post) :
    i.selector = constructorSelector ∧ data = [] ∧ ∃ (c : Calls.Call) (args : Args) (previous supply balance : Nat),
      readCall i.calldata.val t (.returned data) = some c ∧
      args.Valid ∧ i.calldata.val = args.encode ∧
      args.name.size < 2 ^ 32 ∧ args.symbol.size < 2 ^ 32 ∧ args.owner ≠ 0 ∧ args.recipient ≠ 0 ∧
      previous < 2 ^ 251 ∧ supply + args.amount < 2 ^ 256 ∧ balance + args.amount < 2 ^ 256 ∧
      c.exchanges.map Calls.Exchange.request = requests p.layout args previous supply balance := by
  obtain ⟨b, c, selected, called, run⟩ := accepted_return ok
  simp only [select, kind] at selected
  split at selected
  · cases selected
  · split at selected
    · next selector =>
      obtain ⟨args, valid, input, sizeN, sizeS, owner, recipient, empty, previous, supply,
        balance, prev, total, account, reqs⟩ := constructor_returned selected run
      exact ⟨selector, by simpa using empty, c, args, previous, supply, balance,
        called, valid, input, sizeN, sizeS, owner, recipient, prev, total, account, reqs⟩
    · cases selected

/-- A checked successful constructor contains both byte arrays, both limbs of
each amount, and the two prescribed events in the correct order. -/
theorem checked_constructor {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt}
    (kind : i.kind = .constructor) (ok : check p n i w t ⟨.returned data, gas⟩ = some post) :
    i.selector = constructorSelector ∧ data = [] ∧ ∃ (c : Calls.Call) (args : Args) (previous supply balance : Nat),
      readCall i.calldata.val t (.returned data) = some c ∧
      args.Valid ∧ i.calldata.val = args.encode ∧ args.owner ≠ 0 ∧ args.recipient ≠ 0 ∧
      previous < 2 ^ 251 ∧ supply + args.amount < 2 ^ 256 ∧ balance + args.amount < 2 ^ 256 ∧
      c.exchanges.map Calls.Exchange.request = requests p.layout args previous supply balance := by
  obtain ⟨selector, empty, c, args, previous, supply, balance, called, valid, input, _, _, rest⟩ :=
    bounded_constructor kind ok
  exact ⟨selector, empty, c, args, previous, supply, balance, called, valid, input, rest⟩

private theorem words_eq {data encoded : List Felt}
    (same : data.map Fin.val = encoded.map Fin.val) : data = encoded := by
  induction data generalizing encoded with
  | nil => simpa using same.symm
  | cons d data ih =>
    cases encoded with
    | nil => cases same
    | cons e encoded =>
      simp only [List.map_cons, List.cons.injEq] at same
      exact congr (congrArg List.cons (Fin.ext same.1)) (ih same.2)

/-- A checked successful getter returns the exact encoding of the field in
the supplied prestate. Its requests are the ordered reads of precisely that field. -/
theorem checked_getter {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt}
    (kind : i.kind = .external) (ok : check p n i w t ⟨.returned data, gas⟩ = some post) :
    i.calldata.val = [] ∧ ∃ (c : Calls.Call) (base : Felt) (v : Words),
      ((i.selector = p.name ∧ base = p.layout.name) ∨ (i.selector = p.symbol ∧ base = p.layout.symbol)) ∧
      readCall i.calldata.val t (.returned data) = some c ∧ v.Valid ∧ v.size < 2 ^ 32 ∧
      Holds (w.read i.address) (field p.layout.pages base v) ∧ data = v.encode ∧
      c.exchanges.map Calls.Exchange.request = readRequests (field p.layout.pages base v) := by
  obtain ⟨b, c, selected, called, run⟩ := accepted_return ok
  simp only [select, kind] at selected
  have chosen : ∃ base, ((i.selector = p.name ∧ base = p.layout.name) ∨
      (i.selector = p.symbol ∧ base = p.layout.symbol)) ∧ boundedGetter p i w t.length base = some b := by
    split at selected
    · cases selected
    · split at selected
      · next name => exact ⟨_, .inl ⟨name, rfl⟩, selected⟩
      · split at selected
        · next symbol => exact ⟨_, .inr ⟨symbol, rfl⟩, selected⟩
        · cases selected
  obtain ⟨base, selector, result⟩ := chosen
  unfold boundedGetter at result
  dsimp only at result
  split at result
  · cases result
  · cases result
    obtain ⟨empty, v, valid, small, held, encoded, reqs⟩ := getter_returned run
    exact ⟨empty, c, base, v, selector, called, valid, small, held, words_eq encoded, reqs⟩

end HairyCairoChecker.V1.Contract.ByteReceipt
