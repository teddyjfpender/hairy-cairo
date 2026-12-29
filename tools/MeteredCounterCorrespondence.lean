import MeteredCounterActions
import CheckedClass

/-!
# Original source and metered CASM in one kernel

This is the Cairo testing runner with typed calldata, representable storage
and an empty deployment registry for decrease. Admission and the step bound
are necessary and sufficient for progress. The witness determines every field
of the receipt, including the attempted operations on panic paths.
-/

namespace MeteredCounter.Source

open HairyCairoSpec
open CairoVM.Contracts.Metered
open MeteredCounter.Policy
open MeteredSchedule

/-- Transaction data and the ambient class hash are arbitrary. None of these
actions queries either. The span capacity accommodates both constructor cells. -/
structure Environment where
  cap : Nat
  wide : 2 ≤ cap
  tx : Starknet.Tx cap
  cls : Starknet.Hash
  storageHash : Contract.Hash

def arguments : Operation → List HairyCairoSpec.Felt
  | .get => []
  | .create n a => [word n.val, word a.val]
  | .increase n | .decrease n => [word n.val]

def sourceEntry : Operation → Contract.Elab.Entry
  | .get => readEntry
  | .create .. => createEntry
  | .increase .. => incEntry
  | .decrease .. => decEntry

def body : Operation → Contract.Act
  | .get => readAction
  | .create .. => createAction
  | .increase .. => incAction
  | .decrease .. => decAction

/-- Wrapper withdrawal in gas units, after the testing entry charge. -/
def price : Operation → Nat
  | .get => 4480
  | .create .. => 15750
  | .increase .. => 28990
  | .decrease .. => 53400

def frame (env : Environment) (address : AddressValue) (c : Command) : Starknet.Frame env.cap :=
  let ent := sourceEntry c.operation
  ⟨env.tx, if ent.make then .constructor else .external, env.cls,
    c.limits.caller, address, ent.selector,
    ⟨arguments c.operation, by
      have h : (arguments c.operation).length ≤ 2 := by cases c.operation <;> simp [arguments]
      exact Nat.le_trans h env.wide⟩,
    c.limits.gas⟩

def query (address : AddressValue) (c : Command) (s : World) : Request :=
  c.call.input.request CheckedClass.compiled address.val s

/-- No assumption that an arbitrary VM request is well typed. Each projection
is proved for the very request used by the VM acceptance predicate. -/
structure Binds (c : Command) (q : Request) {cap : Nat} (i : Starknet.Frame cap) : Prop where
  selected : sourceEntry c.operation ∈ counter.entries
  action : (sourceEntry c.operation).act = .ok (body c.operation)
  classImage : q.cls = CheckedClass.compiled
  profile : q.profile = .cairoTesting222
  caller : i.caller.val = q.ctx.caller
  address : i.address.val = q.ctx.address
  selector : i.selector.val = q.ctx.selector
  dispatched : i.selector.val = c.call.entry.selector
  kind : (i.kind = .external ∧ q.kind = .external) ∨
    (i.kind = .constructor ∧ q.kind = .constructor)
  calldata : i.calldata.val = q.args.toList.map (fun x => word x.val)
  gas : i.gas.val = q.budget
  registry : q.ctx.emptyDeployments = match c.operation with
    | .decrease .. => true
    | _ => false

private theorem one_word {n : Nat} (small : n < 2^251) :
    word (CairoVM.Felt.ofNat n).val = word n := by
  change word (n % CairoVM.feltModulus) = _
  rw [Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]

theorem binds (env : Environment) (address : AddressValue) (c : Command) (s : World) :
    Binds c (query address c s) (frame env address c) := by
  rcases c with ⟨l, _ | ⟨n,a⟩ | n | n⟩
  · exact ⟨.tail _ (.head _), rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl,rfl⟩, rfl, rfl, rfl⟩
  · refine ⟨.head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr ⟨rfl,rfl⟩, ?_, rfl, rfl⟩
    change [word n.val, word a.val] = [word (CairoVM.Felt.ofNat n.val).val,
      word (CairoVM.Felt.ofNat a.val).val]
    rw [one_word (Nat.lt_trans n.isLt (by decide)), one_word a.isLt]
  · refine ⟨.tail _ (.tail _ (.head _)), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      .inl ⟨rfl,rfl⟩, ?_, rfl, rfl⟩
    exact congrArg (fun v => [v]) (one_word (Nat.lt_trans n.isLt (by decide))).symm
  · refine ⟨.tail _ (.tail _ (.tail _ (.head _))), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      .inl ⟨rfl,rfl⟩, ?_, rfl, rfl⟩
    exact congrArg (fun v => [v]) (one_word (Nat.lt_trans n.isLt (by decide))).symm

/-- Each supported VM operation becomes exactly one exchange. All other
operations cause refusal, never an empty or truncated history. -/
def exchange : Op → Option (EndToEnd.Event EndToEnd.Request EndToEnd.Reply)
  | .read g k v => some (event storageRead (readArg (word k)) g (g-5000) (.done [[word v]]))
  | .write g k v => some (event storageWrite (writeArg (word k) v) g (g-5000) (.done []))
  | .emit g ks vs => some (event emitEvent [ks.map word,vs.map word] g (g-1000) (.done []))
  | .storageFailure g k none =>
    some (event storageRead (readArg (word k)) g g (.failed [word (ascii "Syscall out of gas")]))
  | .storageFailure g k (some v) =>
    some (event storageWrite (writeArg (word k) v) g g (.failed [word (ascii "Syscall out of gas")]))
  | .eventFailure g ks vs =>
    some (event emitEvent [ks.map word, vs.map word] g g (.failed [word (ascii "Syscall out of gas")]))
  | .contractMiss g a selector xs => some (event callContract [[word a], [word selector], xs.map word]
      g (missingLeft g) (.failed ((missingWords g).map word)))
  | .info .. | .invoke .. | .libraryMiss .. => none

def ending (r : Receipt) : EndToEnd.Ending :=
  if r.outcome.panic then .panicked (r.outcome.words.map word)
  else .returned (r.outcome.words.map word)

def conforms (env : Environment) (address : AddressValue) (c : Command) (r : Receipt) : Prop :=
  ∃ t, r.ops.mapM exchange = some t ∧
    Contract.Runs env.storageHash counter.program (body c.operation) (price c.operation)
      (frame env address c) t (ending r)

variable {env : Environment} {address : AddressValue} {c : Command} {r : Receipt} {s : World}

private theorem exhausted
    (low : c.limits.gas.val - 10000 < price c.operation)
    (empty : r.ops = []) (panic : ending r = .panicked [word (ascii "Out of gas")]) :
    conforms env address c r := by
  refine ⟨[], by rw [empty]; rfl, ?_⟩
  unfold Contract.Runs
  rw [if_pos (show (frame env address c).gas.val - Starknet.entryCost < _ from low)]
  unfold Starknet.text
  exact ⟨rfl, panic⟩

private theorem ran {t : History} {f : Contract.Final}
    (paid : ¬ c.limits.gas.val - 10000 < price c.operation)
    (ops : r.ops.mapM exchange = some t)
    (shown : (body c.operation).Shows env.storageHash [] [] (arguments c.operation) t f)
    (out : ending r = f.ending) :
    conforms env address c r := by
  refine ⟨t, ops, ?_⟩
  unfold Contract.Runs
  rw [if_neg (show ¬ (frame env address c).gas.val - Starknet.entryCost < _ from paid)]
  exact ⟨f,shown,out⟩

private theorem getter (valid : Valid s) (l : Limits) :
    conforms env address ⟨l,.get⟩ (getterResult s l.gas.val) := by
  unfold getterResult
  split_ifs
  · exact exhausted (by change l.gas.val - 10000 < 4480; omega) rfl rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 4480; omega) rfl read_refused rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 4480; omega) rfl (read_ok valid.counter) rfl

private theorem constructorCall (l : Limits) (n : Amount) (a : AddressValue) :
    conforms env address ⟨l,.create n a⟩ (Constructor.result s n.val a.val l.gas.val) := by
  unfold Constructor.result
  split_ifs
  · exact exhausted (by change l.gas.val - 10000 < 15750; omega) rfl rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 15750; omega) rfl
      (create_refused n.isLt a.isLt) rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 15750; omega) rfl
      (create_partial n.isLt a.isLt) rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 15750; omega) rfl
      (create_ok n.isLt a.isLt) rfl

private theorem increase (valid : Valid s) (l : Limits) (n : Amount) :
    conforms env address ⟨l,.increase n⟩ (Increase.result s n.val l.gas.val) := by
  unfold Increase.result
  split_ifs
  · exact exhausted (by change l.gas.val - 10000 < 28990; omega) rfl rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 28990; omega) rfl
      (inc_refused n.isLt) rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 28990; omega) rfl
      (inc_overflow n.isLt valid.counter (by assumption)) rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 28990; omega) rfl
      (inc_no_write n.isLt valid.counter (by omega)) rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 28990; omega) rfl
      (inc_no_event n.isLt valid.counter (by omega)) rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 28990; omega) rfl
      (inc_ok n.isLt valid.counter (by omega)) rfl

private theorem callback_failed (g : Nat) (n : Amount) (l : Limits) (valid : Valid s)
    (paid : ¬ l.gas.val - 10000 < 53400) :
    conforms env address ⟨l,.decrease n⟩ (Decrease.missed s g) :=
  by
    refine ran paid rfl (dec_failed (reason := (missingWords (g-5000)).map word) n.isLt valid.other) ?_
    simp only [ending, Decrease.missed, Contract.Final.ending, ↓reduceIte]

private theorem decrease (valid : Valid s) (l : Limits) (n : Amount) :
    conforms env address ⟨l,.decrease n⟩ (Decrease.result s n.val l.gas.val) := by
  unfold Decrease.result
  split_ifs
  · exact exhausted (by change l.gas.val - 10000 < 53400; omega) rfl rfl
  · exact ran (by change ¬ l.gas.val - 10000 < 53400; omega) rfl
      (dec_refused n.isLt) rfl
  · exact callback_failed _ n l valid (by omega)

theorem result_runs (env : Environment) (address : AddressValue) (c : Command) (valid : Valid s) :
    conforms env address c (c.call.result s) := by
  rcases c with ⟨l, _ | ⟨n,a⟩ | n | n⟩
  · exact getter valid l
  · exact constructorCall l n a
  · exact increase valid l n
  · exact decrease valid l n

/-- An arbitrary accepting witness includes a syscall journal, resources and a
complete final state. It need not be the witness constructed for progress. -/
def accepted (address : AddressValue) (c : Command) (s : World) (r : Receipt) : Prop :=
  ∃ w, MeteredABI.accepts CheckedClass.table (query address c s) c.call.entry r w

/-- Each accepted receipt is a source run on exactly its own attempted operations.
The exact receipt equation fixes remaining gas, steps, builtin use and final state
in addition to the source observations. -/
structure Agrees (env : Environment) (address : AddressValue) (c : Command)
    (s : World) (r : Receipt) : Prop where
  fits : c.call.fits s
  same : r = c.call.result s
  inputs : Binds c (query address c s) (frame env address c)
  runs : conforms env address c r
  preserved : Valid r.after
  atomic : r.outcome.panic = true → r.after = s

theorem accepts_iff (env : Environment) (valid : Valid s) :
    accepted address c s r ↔ Agrees env address c s r := by
  have law := CheckedClass.whole.single address c
  rw [accepted, query, law.receipt s valid r]
  constructor
  · rintro ⟨fit, rfl⟩
    exact ⟨fit, rfl, binds env address c s, result_runs env address c valid,
      law.preserves s valid, law.rollback s valid⟩
  · exact fun agree => ⟨agree.fits, agree.same⟩

theorem progress (valid : Valid s) :
    (∃ r, accepted address c s r) ↔ c.call.fits s := by
  have law := CheckedClass.whole.single address c
  constructor
  · rintro ⟨r, h⟩
    exact ((law.receipt s valid r).mp h).1
  · exact fun fit => ⟨_, (law.receipt s valid _).mpr ⟨fit, rfl⟩⟩

/-- Panic rolls back only this call. The subsequent command sees the restored
world. A refused admission or an undersized step limit yields no such history. -/
inductive Sequence (env : Environment) (address : AddressValue) :
    World → List Command → List Receipt → World → Prop
  | nil {s : World} : Sequence env address s [] [] s
  | cons {s t : World} {c : Command} {cs : List Command} {r : Receipt} {rs : List Receipt} :
      Agrees env address c s r → Sequence env address r.after cs rs t →
      Sequence env address s (c::cs) (r::rs) t

theorem sequence_iff (env : Environment) {cs : List Command} {rs : List Receipt} {t : World}
    (valid : Valid s) :
    observed CheckedClass.compiled CheckedClass.table address.val s (schedule cs) rs t ↔
      Sequence env address s cs rs t := by
  induction cs generalizing s rs with
  | nil =>
    rw [(CheckedClass.whole.many address s [] rs t valid).1]
    change some (([] : List Receipt),s) = some (rs,t) ↔ _
    constructor
    · intro eq
      cases eq
      exact .nil
    · intro done
      cases done
      rfl
  | cons c cs ih =>
    have law := CheckedClass.whole.single address c
    rw [show schedule (c::cs) = c.call :: schedule cs from rfl, observed_cons law valid]
    constructor
    · rintro ⟨fit, rest, rfl, tail⟩
      exact .cons ((accepts_iff env valid).mp ((law.receipt s valid _).mpr ⟨fit,rfl⟩))
        ((ih (law.preserves s valid)).mp tail)
    · intro seq
      cases seq with
      | cons agree tail =>
        exact ⟨agree.fits, _, by rw [agree.same],
          by rw [← agree.same]; exact (ih agree.preserved).mpr tail⟩

/-- The same accepted source bytes fix every member of every command history.
No certificate about a particular host witness or precomputed list of outputs is
a premise. Only the two public bounds and the typed prestate restrict progress. -/
structure Correspondence (src : ByteArray) : Prop where
  source : read src = .ok counter
  spelling : Spells src
  image : Whole CheckedClass.compiled CheckedClass.table
  completes : ∀ (address : AddressValue) (c : Command) (s : World), Valid s →
    ((∃ r, accepted address c s r) ↔ c.call.fits s)
  single : ∀ (env : Environment) (address : AddressValue) (c : Command)
    (s : World) (r : Receipt), Valid s → (accepted address c s r ↔ Agrees env address c s r)
  histories : ∀ (env : Environment) (address : AddressValue) (s : World)
    (cs : List Command) (rs : List Receipt) (t : World), Valid s →
    (observed CheckedClass.compiled CheckedClass.table address.val s (schedule cs) rs t ↔
      Sequence env address s cs rs t)

theorem compose {src : ByteArray} (ok : accepts src) : Correspondence src :=
  ⟨accepts_sound ok, spells ok, CheckedClass.whole, fun _ _ _ => progress,
    fun env _ _ _ _ => accepts_iff env, fun env _ _ _ _ _ => sequence_iff env⟩

#print axioms binds
#print axioms result_runs
#print axioms accepts_iff
#print axioms progress
#print axioms sequence_iff
#print axioms compose

end MeteredCounter.Source
