import HairyCairoChecker.Starknet.SpanClass
import HairyCairoChecker.Contract.ByteWitness
import HairyCairoSpec.Contract.ByteProgram
import HairyCairoChecker.SierraCasm.Keccak
import HairyCairoSpec.Contract.Rewrite

/-!
# Dispatch from the pinned ERC20Upgradeable source

Bind each source selector to a class row. Lower the three metadata wrappers
and check the exact component declarations used by their model. Each replay
must implement that script on the same trace, result, gas and committed
state as the machine and Sierra executions.

The dispatch proof is conditional on the gas bound and System chain. The
source comparison of a call is specific to its verified memory.
-/

namespace HairyCairoChecker.V1.Contract.ByteSource

open HairyCairoSpec HairyCairoSpec.Contract
open HairyCairoSpec.Contract.Metadata.Source (Script Derived Implements)
open HairyCairoSpec.Starknet (Frame World Net constructorSelector entryCost host)
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoChecker.V1.Starknet (Point Class Seat Whole inSierra inCasm solid)
open HairyCairoChecker.V1.Target (Artifact)

/-- Paths and original file contents supplied to the source reader. -/
abbrev Files := List (List String × ByteArray)

/-- A constructor and an ordinary method have separate selector namespaces. -/
def selectors (c : Elab.Contract) : List (Bool × Felt) :=
  c.entries.map fun e => (e.make, e.selector)

/-- The dispatch table supplied with the class. -/
def points (external constructor : List Point) : List (Bool × Felt) :=
  external.map (false, ·.1) ++ constructor.map (true, ·.1)

/-- Names and kinds used in metadata replay. -/
def names : List (Bool × String) :=
  [(true, "constructor"), (false, "name"), (false, "symbol")]

/-- Entry selector of a source name. -/
def named (n : String) : Felt := Felt.ofNat' (Keccak.starknet n)

/-- The complete set of selectors has been compared in both directions.
In particular the three named methods of the replay are present. -/
structure Agrees (c : Elab.Contract) (external constructor handlers : List Point) : Prop where
  /-- No silently omitted component. -/
  read : c.unread = []
  /-- This preset has no L1 handler. -/
  ordinary : handlers = []
  /-- No selector collision within a kind. -/
  distinct : (selectors c).Nodup
  /-- No duplicate in either class table. -/
  unique : (points external constructor).Nodup
  /-- No added or omitted method. -/
  same : ∀ x, x ∈ selectors c ↔ x ∈ points external constructor
  /-- Every source selector is computed from its name. -/
  namedCorrectly : ∀ e ∈ c.entries, e.selector = named e.name
  /-- Each tested function is exposed under the intended name and kind. -/
  methods : ∀ x ∈ names, x ∈ c.entries.map fun e => (e.make, e.name)

/-- Each of the three selected names gives a selector in the class table. -/
theorem Agrees.has {c : Elab.Contract} {external constructor handlers : List Point}
    (agree : Agrees c external constructor handlers) {kind : Bool} {name : String}
    (h : (kind, name) ∈ names) : (kind, named name) ∈ points external constructor := by
  obtain ⟨e, mem, eq⟩ := List.mem_map.mp (agree.methods _ h)
  cases eq
  exact (agree.same _).mp (List.mem_map.mpr ⟨e, mem, by rw [← agree.namedCorrectly e mem]⟩)

/-- Evidence about precisely the supplied source files. -/
structure Bound (files : Files) (external constructor handlers : List Point) (s : Script) : Prop where
  /-- The script came from those files. -/
  derived : Derived files s
  /-- Its wrapper interpretation agrees with the model for every input. -/
  implements : Implements s
  /-- A constructor call uses the host constructor selector. -/
  selector : named "constructor" = constructorSelector
  /-- The map and event selectors used by the mint model are recomputed from this declaration. -/
  mintKeys : (named "ERC20_balances").val = Calls.Erc20.balancesName ∧
    (named "Transfer").val = Calls.Erc20.transferName
  /-- The contract reader reports exactly these selectors. -/
  methods : ∃ c, readSource Keccak.starknet (some "ERC20Upgradeable") files = .ok c ∧
    Agrees c external constructor handlers

/-- The selector reader and the lowered calls refer to precisely the same
trees. Reprinting each tree yields all the tokens of its input file. -/
theorem Bound.tokens {files : Files} {ext ctor handlers : List Point} {s : Script}
    (h : Bound files ext ctor handlers s) :
    ∃ (p : Elab.Project) (n : Nat) (c : Elab.Contract),
      (files.map Prod.fst).Nodup ∧ files.length = p.length ∧
      (∀ x ∈ files.zip p, x.1.1 = x.2.1 ∧ ∃ ts,
        Cairo.tokenize (letters x.1.2) = .ok ts ∧ x.2.2.toks = some (ts.map mark)) ∧
      Metadata.Source.wired p = true ∧ (∀ site ∈ Metadata.Source.routes, Metadata.Source.Matches p site) ∧
      Metadata.Source.lower p = some s ∧
      Elab.contractOf Keccak.starknet p ((files.map Prod.fst).headD []) (some "ERC20Upgradeable") n = .ok c ∧
      Agrees c ext ctor handlers := by
  obtain ⟨p, ⟨distinct, ⟨_, read⟩, wire, routed⟩, lower⟩ := h.derived
  obtain ⟨c, src, agree⟩ := h.methods
  unfold readSource at src
  rw [ite_eq_left distinct, read] at src
  exact ⟨p, _, c, distinct, (readFiles_sound read).1, (readFiles_sound read).2, wire, routed, lower, src, agree⟩

/-- Read all files and compare every declared method against the class. -/
def check (files : Files) (external constructor handlers : List Point) :
    Except String {s : Script // Bound files external constructor handlers s} := do
  let ⟨s, routed, implements⟩ ← Metadata.Source.derive files
  match src : readSource Keccak.starknet (some "ERC20Upgradeable") files with
  | .error _ => .error "OBL-BYTE-SOURCE: source refused"
  | .ok c =>
    if h : named "constructor" = constructorSelector ∧
        ((named "ERC20_balances").val = Calls.Erc20.balancesName ∧
          (named "Transfer").val = Calls.Erc20.transferName) ∧
        c.unread.isEmpty = true ∧ handlers = [] ∧
        (selectors c).Nodup ∧ (points external constructor).Nodup ∧
        (selectors c).all (points external constructor).contains = true ∧
        (points external constructor).all (selectors c).contains = true ∧
        c.entries.all (fun e => e.selector == named e.name) = true ∧
        names.all (c.entries.map fun e => (e.make, e.name)).contains = true then
      .ok ⟨s, routed, implements, h.1, h.2.1, c, src, by
        obtain ⟨read, noHandlers, distinct, unique, forward, backward, correct, methods⟩ := h.2.2
        simp only [List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at forward backward correct methods
        exact ⟨List.isEmpty_iff.mp read, noHandlers, distinct, unique,
          fun x => ⟨forward x, backward x⟩, correct, methods⟩⟩
    else .error "OBL-BYTE-SOURCE: incomplete component or dispatch mismatch"

variable {files : Files} {p : V1.Sierra} {a : Class Gas.Costs} {b : Class Artifact}
  {ceiling : Felt} {F : Trust.AirFns} {cap : Nat} {n : Net} {i : Frame cap} {s : Seat}
  {cells : Array Felt} {w : World} {r : ByteWitness.Record}

/-- A frame calls precisely the method with its name, kind and arguments.
Both getters use the caller's prestate. -/
def InScript (script : Script) (F : Trust.AirFns) (i : Frame cap) (w : World)
    (beh : Calls.Behaviour) : Prop :=
  let f := (ByteWitness.profile F).layout
  (i.kind = .constructor ∧ i.selector = named "constructor" ∧
    script.install f i.calldata.val = some beh) ∨
  (i.kind = .external ∧ ∃ method ∈ ["name", "symbol"],
    i.selector = named method ∧ script.query method f (w.read i.address) i.calldata.val = some beh)

/-- One script execution, including the exact exchanges, ending and
committed world derived from the same machine memory. -/
def Executed (script : Script) (F : Trust.AirFns) (n : Net) (i : Frame cap)
    (w : World) (r : ByteWitness.Record) : Prop :=
  ∃ beh, InScript script F i w beh ∧ ByteReceipt.Follows beh i r.trace r.outcome () ∧
    EndToEnd.Runs (Starknet.host cap n) Tally.unit (ByteReceipt.Follows beh) i w r.outcome r.post ()

theorem Bound.executed {external constructor handlers : List Point} {script : Script}
    (checked : Bound files external constructor handlers script)
    (v : ByteWitness.Verified F p a b n i s cells w r) : Executed script F n i w r := by
  obtain ⟨beh, _, selected, follows, _, _, play, post⟩ := v.receipt
  refine ⟨beh, ?_, follows, by rw [post]; exact .run follows play⟩
  rcases ByteReceipt.selected selected with ⟨kind, selector, same⟩ | ⟨kind, get⟩
  · exact .inl ⟨kind, selector.trans checked.selector.symm, (checked.implements.install ..).trans same⟩
  · refine .inr ⟨kind, ?_⟩
    rcases get with ⟨selector, same⟩ | ⟨selector, same⟩
    · exact ⟨"name", by simp, selector, (checked.implements.name ..).trans (congrArg some same)⟩
    · exact ⟨"symbol", by simp, selector, (checked.implements.symbol ..).trans (congrArg some same)⟩

/-- The exact source declaration of the selected method. This includes a
check that `constructor` is a constructor and the two other methods are
external. The general reader may still refuse to interpret their bodies. -/
def Declared (files : Files) (i : Frame cap) : Prop :=
  ∃ c e, readSource Keccak.starknet (some "ERC20Upgradeable") files = .ok c ∧
    e ∈ c.entries ∧ e.selector = i.selector ∧
    ((i.kind = .constructor ∧ e.make = true ∧ e.name = "constructor") ∨
      (i.kind = .external ∧ e.make = false ∧ e.name ∈ ["name", "symbol"]))

private theorem declaration {c : Elab.Contract} {ext ctor handlers : List Point}
    (h : Agrees c ext ctor handlers) {isConstructor : Bool} {method : String}
    (found : (isConstructor, method) ∈ names) :
    ∃ e ∈ c.entries, e.make = isConstructor ∧ e.name = method ∧ e.selector = named method := by
  obtain ⟨e, mem, eq⟩ := List.mem_map.mp (h.methods _ found)
  cases eq
  exact ⟨e, mem, rfl, rfl, h.namedCorrectly e mem⟩

theorem Bound.declared {external constructor handlers : List Point} {script : Script}
    (checked : Bound files external constructor handlers script)
    (call : Executed script F n i w r) : Declared files i := by
  obtain ⟨c, read, agree⟩ := checked.methods
  obtain ⟨_, chosen, _⟩ := call
  rcases chosen with ⟨kind, selector, _⟩ | ⟨kind, name, method, selector, _⟩
  · obtain ⟨e, mem, ctor, method, named⟩ := declaration agree
      (show (true, "constructor") ∈ names from List.mem_cons_self)
    exact ⟨c, e, read, mem, named.trans selector.symm, .inl ⟨kind, ctor, method⟩⟩
  · have known : (false, name) ∈ names := by simpa [names] using method
    obtain ⟨e, mem, ext, called, named⟩ := declaration agree known
    exact ⟨c, e, read, mem, named.trans selector.symm, .inr ⟨kind, ext, called.symm ▸ method⟩⟩

/-- Both dispatch tables come from the exact points matched against the
source. The covered Sierra functions share one gas ceiling. -/
structure Certificate (files : Files) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (ceiling : Felt) where
  /-- The actual instructions of the metadata wrappers. -/
  script : Script
  /-- Source coverage and dispatch equality. -/
  bound : ∃ ext ctor handlers, Bound files ext ctor handlers script ∧
    a.external = inSierra ext ∧ a.constructor = inSierra ctor ∧
    b.external = inCasm ext ∧ b.constructor = inCasm ctor
  /-- Checked typing and pointer plans for both selector groups. -/
  session : V1.Starknet.ReplyChain.Session p b.code.md
  /-- The class theorem below the checked ceiling. -/
  dispatch : V1.Starknet.Span.Covered p a b session ceiling

/-- Validate all declared selectors. A failed method prevents establishing
the certificate, even if that method is absent from the dynamic cases. -/
def certify (files : Files) (p : V1.Sierra) (costs : Gas.Costs) (code : Artifact) (whole : Whole p costs code)
    (ceiling : Felt) (ext ctor handlers : List Point) :
    Except String (Certificate files p ⟨costs, inSierra ext, inSierra ctor⟩ ⟨code, inCasm ext, inCasm ctor⟩ ceiling) := do
  let ⟨script, checked⟩ ← check files ext ctor handlers
  let ⟨session, covered⟩ ← V1.Starknet.Span.cover p costs code whole (V1.Starknet.Span.preset p) ceiling ext ctor
  return ⟨script, ⟨ext, ctor, handlers, checked, rfl, rfl, rfl, rfl⟩, session, covered⟩

/-- For this call there is both an execution of the exact lowered script
and a Sierra execution with settlement and the step bound. -/
theorem Certificate.sound (c : Certificate files p a b ceiling)
    (v : ByteWitness.Verified F p a b n i s cells w r)
    (small : (Felt.ofNat' (i.gas.val - entryCost)).val ≤ ceiling.val)
    (suffix : V1.Starknet.ReplyChain.Suffix (solid cells) s.pointers.system) :
    Declared files i ∧ Executed c.script F n i w r ∧
    V1.Starknet.ReplyChain.Conclusion F p a i r.trace r.outcome r.steps := by
  obtain ⟨_, _, _, checked, _⟩ := c.bound
  have runs := checked.executed v
  exact ⟨checked.declared runs, runs,
    c.dispatch.sound v.conforms v.fits v.machine (fun _ => small) (fun _ => suffix)⟩

/-- Recheck the actual counter and reply chain before returning call evidence. -/
def Certificate.observe (c : Certificate files p a b ceiling)
    (v : ByteWitness.Verified F p a b n i s cells w r) :
    Except String (PLift (Declared files i ∧ Executed c.script F n i w r ∧
      V1.Starknet.ReplyChain.Conclusion F p a i r.trace r.outcome r.steps)) :=
  if small : (Felt.ofNat' (i.gas.val - entryCost)).val ≤ ceiling.val then
    if suffix : V1.Starknet.ReplyChain.check (solid cells) r.trace.length s.pointers.system = true then
      .ok ⟨c.sound v small ⟨_, suffix⟩⟩
    else .error "OBL-BYTE-ROUTE: unchecked System chain"
  else .error "OBL-BYTE-ROUTE: above the gas ceiling"

end HairyCairoChecker.V1.Contract.ByteSource
