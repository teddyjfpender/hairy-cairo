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

end HairyCairoChecker.V1.Contract.ByteSource
