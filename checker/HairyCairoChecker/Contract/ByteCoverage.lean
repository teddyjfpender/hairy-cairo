import HairyCairoChecker.Contract.ByteSource
import HairyCairoChecker.Contract.Report

/-!
# The two source checks on the same ERC20Upgradeable

The sixteen ordinary methods must pass the general source comparison
through CASM without a gap. The remaining three have the script evidence
of `ByteSource.Certificate`. The link to a machine execution for one of
those three still requires a verified receipt, a gas bound and a System
chain. Never count that evidence as a general source comparison.
-/

namespace HairyCairoChecker.V1.Contract.ByteSource

open HairyCairoSpec HairyCairoSpec.Contract
open HairyCairoSpec.Contract.Elab (Entry)
open HairyCairoSpec.Contract.Metadata.Source (Script Derived)
open HairyCairoChecker.V1.Starknet (Class Survey inSierra inCasm)
open HairyCairoChecker.V1.Target (Artifact)

/-- The external methods checked by the general comparison. -/
def ordinary : List String :=
  ["allowance", "approve", "balanceOf", "balance_of", "decimals", "owner", "renounceOwnership",
    "renounce_ownership", "totalSupply", "total_supply", "transfer", "transferFrom", "transferOwnership",
    "transfer_from", "transfer_ownership", "upgrade"]

/-- Exact names and kinds in the preset. -/
def roster : List (Bool × String) := names ++ ordinary.map (false, ·)

#guard roster.length == 19
#guard roster.Nodup

variable {files : Files} {p p' : V1.Sierra} {a a' : Class Gas.Costs} {b b' : Class Artifact}
  {ceiling ceiling' : Felt}

/-- A full source comparison, including the CASM theorem. -/
def Linked (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact) (P : Cairo.Program) (e : Entry) : Prop :=
  ∃ l : Link p a b P e, l.gap = none

/-- Both checks for the same supplied modules and both dispatch tables.
An unsuccessful general comparison has no path to the other check. -/
structure Coverage (files : Files) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (ceiling : Felt) where
  /-- The metadata source and class proofs. -/
  certificate : Certificate files p a b ceiling
  /-- The contract used for the general comparison. -/
  source : Elab.Contract
  /-- The same reader, file order and selection as in the certificate. -/
  read : readSource Keccak.starknet (some "ERC20Upgradeable") files = .ok source
  /-- Exact number of methods. -/
  count : source.entries.length = 19
  /-- No missing or additional method, including both spellings of the aliases. -/
  rostered : ∀ x, x ∈ roster ↔ x ∈ source.entries.map fun e => (e.make, e.name)
  /-- Every method outside the three named script paths has its full comparison. -/
  allLinked : ∀ e ∈ source.entries, (e.make, e.name) ∉ names → Linked p a b source.program e

private def full (s : Survey p a b) (P : Cairo.Program) (e : Entry) :
    Except String (PLift ((e.make, e.name) ∉ names → Linked p a b P e)) := do
  if scripted : (e.make, e.name) ∈ names then
    return ⟨fun h => False.elim (h scripted)⟩
  let l ← link s P e
  if done_ : l.gap = none then
    return ⟨fun _ => ⟨l, done_⟩⟩
  throw (l.gap.getD "incomplete CASM comparison")

private def every (s : Survey p a b) (P : Cairo.Program) :
    (es : List Entry) → Except String (PLift (∀ e ∈ es, (e.make, e.name) ∉ names → Linked p a b P e))
  | [] => .ok ⟨by simp⟩
  | e :: es => do
    let ⟨first⟩ ← (full s P e).mapError fun why => s!"OBL-BYTE-SOURCE: {e.name}: {why}"
    let ⟨rest⟩ ← every s P es
    return ⟨by
      intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact first
      · exact rest x tail⟩

/-- Check the entire roster. A Sierra-only answer or a refusal for any
ordinary method fails the whole check, even for an untested selector. -/
def cover (cert : Certificate files p a b ceiling) (s : Survey p a b) :
    Except String (Coverage files p a b ceiling) := do
  match src : readSource Keccak.starknet (some "ERC20Upgradeable") files with
  | .error _ => throw "OBL-BYTE-SOURCE: unreadable preset"
  | .ok c =>
    let pairs := c.entries.map fun e => (e.make, e.name)
    if ok : c.entries.length = 19 ∧ roster.all pairs.contains = true ∧ pairs.all roster.contains = true then
      let ⟨links⟩ ← every s c.program c.entries
      return ⟨cert, c, src, ok.1, by
        have complete := ok.2
        simp only [List.all_eq_true, List.contains_iff_mem] at complete
        exact fun x => ⟨complete.1 x, complete.2 x⟩, links⟩
    throw "OBL-BYTE-SOURCE: unexpected preset methods"

/-- Kind and selector of each row, retaining the two separate namespaces. -/
def keys {α : Type} (c : Class α) : List (Bool × Felt) :=
  c.external.map (false, ·.1) ++ c.constructor.map (true, ·.1)

/-- Each source entry has its selector in both classes. Conversely, no
selector in either class is omitted by the two source checks. -/
theorem Coverage.tables (h : Coverage files p a b ceiling) :
    (∀ x, x ∈ selectors h.source ↔ x ∈ keys a) ∧ (∀ x, x ∈ selectors h.source ↔ x ∈ keys b) := by
  obtain ⟨ext, ctor, _, checked, ae, ac, be, bc⟩ := h.certificate.bound
  obtain ⟨c, src, agree⟩ := checked.methods
  have sierra : keys a = points ext ctor := by
    unfold keys
    rw [ae, ac]
    simp only [inSierra, points, List.map_map, Function.comp_def]
  have casm : keys b = points ext ctor := by
    unfold keys
    rw [be, bc]
    simp only [inCasm, points, List.map_map, Function.comp_def]
  rw [← Except.ok.inj (src.symm.trans h.read), sierra, casm]
  exact ⟨agree.same, agree.same⟩

/-- Look up an ordinary entry by its source name. The result carries
the selector recomputation and the full comparison for that entry. -/
theorem Coverage.method (h : Coverage files p a b ceiling) {n : String} (mem : n ∈ ordinary) :
    ∃ e ∈ h.source.entries, e.make = false ∧ e.name = n ∧ e.selector = named n ∧
      Linked p a b h.source.program e := by
  have found : (false, n) ∈ roster := List.mem_append_right _ (List.mem_map.mpr ⟨n, mem, rfl⟩)
  obtain ⟨e, m, eq⟩ := List.mem_map.mp ((h.rostered _).mp found)
  obtain ⟨kind, name⟩ := Prod.mk.inj eq
  obtain ⟨_, _, _, checked, _⟩ := h.certificate.bound
  obtain ⟨c, src, agree⟩ := checked.methods
  cases Except.ok.inj (src.symm.trans h.read)
  have separate : ∀ x ∈ ordinary, (false, x) ∉ names := by decide
  exact ⟨e, m, kind, name, (agree.namedCorrectly e m).trans (congrArg named name),
    h.allLinked e m (by rw [kind, name]; exact separate n mem)⟩

private theorem unique {u v : Script} (l : Derived files u) (r : Derived files v) : u = v := by
  obtain ⟨x, ⟨_, ⟨_, hx⟩, _⟩, lx⟩ := l
  obtain ⟨y, ⟨_, ⟨_, hy⟩, _⟩, ly⟩ := r
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj (hx.symm.trans hy))
  exact Option.some.inj (lx.symm.trans ly)

/-- Two images checked against the same files use the same script for
the three metadata paths. Every ordinary method has the same source action
on both images, with independently determined entry prices. -/
theorem Coverage.crossed (h : Coverage files p a b ceiling) (h' : Coverage files p' a' b' ceiling') :
    h.certificate.script = h'.certificate.script ∧
    ∀ e ∈ h.source.entries, (e.make, e.name) ∉ names →
      ∃ act price price', e.act = .ok act ∧ Follows p b h.source.program act price e.make e.selector ∧
        Follows p' b' h.source.program act price' e.make e.selector := by
  obtain ⟨_, _, _, left, _⟩ := h.certificate.bound
  obtain ⟨_, _, _, right, _⟩ := h'.certificate.bound
  refine ⟨unique left.derived right.derived, ?_⟩
  intro e mem ordinary_
  obtain ⟨l, ok⟩ := h.allLinked e mem ordinary_
  have links := h'.allLinked
  rw [Except.ok.inj (h'.read.symm.trans h.read)] at links
  obtain ⟨l', ok'⟩ := links e mem ordinary_
  obtain ⟨act, same, first⟩ := l.casm ok
  obtain ⟨_, other, second⟩ := l'.casm ok'
  cases same.symm.trans other
  exact ⟨act, l.price, l'.price, same, first, second⟩

/-! ## The source, host and Sierra result on any memory extension -/

open HairyCairoSpec.Starknet (Net Frame World)
open HairyCairoSpec.Casm (Memory RunS)
open HairyCairoChecker.V1.Starknet (Seat platform visible)

variable {F : Trust.AirFns} {n : Net} {cap : Nat} {i : Frame cap} {s : Seat}
  {cells : Array Felt} {written : Nat → Bool} {w : World} {r : ByteWitness.Record}

/-- One decoded result with the same commit or rollback, Sierra execution
and lowered script on every completion. The step count is exact, in addition
to the Sierra proof's upper bound. The platform rules for builtin segments
are checked on the selected memory only. -/
def Replayed (coverage : Coverage files p a b ceiling) (F : Trust.AirFns) (n : Net) (i : Frame cap)
    (s : Seat) (cells : Array Felt) (written : Nat → Bool) (w : World) (r : ByteWitness.Record) : Prop :=
  Declared files i ∧
  ∀ m : Memory, Memory.Le (visible cells written) m →
    ∃ z, z.pc = s.layout.fin ∧
      RunS m (fun u => u.pc ≠ s.layout.fin) r.steps ((platform F p cap).start b i s) z ∧
      ∀ k u, RunS m (fun t => t.pc ≠ s.layout.fin) k ((platform F p cap).start b i s) u →
        u.pc = s.layout.fin →
        let x := (platform F p cap).read b i s m k u
        x = (r.trace, r.outcome, r.steps) ∧
        ByteReceipt.check (ByteWitness.profile F) n i w x.1 x.2.1 = some r.post ∧
        Executed coverage.certificate.script F n i w ⟨x.1, x.2.1, x.2.2, r.post⟩ ∧
        V1.Starknet.ReplyChain.Conclusion F p a i x.1 x.2.1 x.2.2

/-- Combine the complete roster and actual System chain with the verified
sparse image. No method outside the script can skip its CASM comparison. -/
def Coverage.replay (coverage : Coverage files p a b ceiling)
    (v : ByteWitness.Verified F p a b n i s cells w r)
    (stable : V1.Starknet.Concrete.Determined F p b i s cells written (r.trace, r.outcome, r.steps)) :
    Except String (PLift (Replayed coverage F n i s cells written w r)) := do
  let ⟨declared, executed, recovered⟩ ← coverage.certificate.observe v
  return ⟨declared, by
    intro m ext
    obtain ⟨z, last, ran, same⟩ := stable m ext
    refine ⟨z, last, ran, ?_⟩
    intro k u other halt
    have eq := (same k u other halt).2
    dsimp only
    rw [eq]
    exact ⟨rfl, v.decision, executed, recovered⟩⟩

/-! ## Finite histories of checked calls -/

/-- Inputs to one replay. Each frame may have a different placement,
sparse image and fuel. The caller supplies neither output nor poststate. -/
structure Image (cap : Nat) where
  /-- Actual invocation including selector and calldata. -/
  frame : Frame cap
  /-- Proposed placement and initial pointers. -/
  seat : Seat
  /-- Relocated data. -/
  cells : Array Felt
  /-- Addresses present in the original image. -/
  written : Nat → Bool
  /-- Maximum number of steps to search. -/
  fuel : Nat

/-- The same class, source files, testing host and builtin functions apply
to the whole sequence. Each step starts at the previous committed world,
even after a panic. -/
inductive History (coverage : Coverage files p a b ceiling) (F : Trust.AirFns) (n : Net) :
    World → List (Image cap) → List ByteWitness.Record → World → Prop where
  /-- Empty history preserves the state. -/
  | nil (w : World) : History coverage F n w ([] : List (Image cap)) [] w
  /-- One verified call and the remaining history. -/
  | step {initial final : World} {h : Image cap} {t : List (Image cap)} {x : ByteWitness.Record}
      {xs : List ByteWitness.Record} :
      ByteWitness.Verified F p a b n h.frame h.seat h.cells initial x →
      V1.Starknet.Concrete.Checked F p a b h.frame h.seat h.cells h.written (x.trace, x.outcome, x.steps) →
      Replayed coverage F n h.frame h.seat h.cells h.written initial x →
      History coverage F n x.post t xs final → History coverage F n initial (h :: t) (x :: xs) final

/-- Every input has a corresponding result, including panics. -/
theorem History.length {coverage : Coverage files p a b ceiling}
    {initial final : World} {inputs : List (Image cap)} {results : List ByteWitness.Record}
    (history : History coverage F n initial inputs results final) : results.length = inputs.length := by
  induction history with
  | nil => rfl
  | step _ _ _ _ ih => exact congrArg Nat.succ ih

/-- Check the entire sequence in order. The external methods also undergo
the gas-independent typing check. A single refusal rejects the sequence. -/
def Coverage.history (coverage : Coverage files p a b ceiling) (F : Trust.AirFns)
    (n : Net) (code : V1.Starknet.Whole p a.code b.code)
    (ctx : V1.Starknet.ReplyChain.Context p b.code.md) :
    (initial : World) → (inputs : List (Image cap)) → Except String
      {out : List ByteWitness.Record × World // History coverage F n initial inputs out.1 out.2}
  | initial, [] => .ok ⟨([], initial), .nil initial⟩
  | initial, h :: t => do
    let ⟨x, v, machine, stable⟩ ← ByteWitness.verify F a b code n h.frame h.seat h.cells h.fuel initial h.written
    let ⟨_⟩ ← v.fromSession coverage.certificate.session
    let ⟨replayed⟩ ← coverage.replay v stable
    if h.frame.kind = .external then
      let ⟨_⟩ ← v.fromChain ctx
      pure ()
    let ⟨(xs, final), rest⟩ ← coverage.history F n code ctx x.post t
    return ⟨(x :: xs, final), .step v machine replayed rest⟩

end HairyCairoChecker.V1.Contract.ByteSource
