import MeteredCounterLiteral
import MeteredCounterCorrespondence

/-!
# The original counter bytes and checked metered class

Use `linked` for the unconditional named-word result and `original` for
the existing reader under its nine explicit equations. The compiled value
contains literal code, dispatch entries and system sites. The compiler and
artifact checks relating the JSON files to that value still run externally.
-/
namespace MeteredCounter.Source.Literal
open HairyCairoSpec
open CairoVM.Contracts.Metered
open MeteredCounter.Policy MeteredSchedule

def route (e : Contract.Elab.Entry) : Kind × Nat :=
  (if e.make then .constructor else .external, e.selector.val)

/-- This image orders all four entries in reverse source order. -/
theorem dispatch :
    CheckedClass.compiled.entries.map (fun e => (e.kind, e.selector)) =
      counter.entries.reverse.map route := by rfl

structure Linked (hash : String → Nat) : Prop where
  source : Contract.readContract hash (some "counter_contract") bytes = .ok counter
  spelling : ∃ cs ts f, Cairo.decode bytes = .ok cs ∧ Cairo.tokenize cs = .ok ts ∧
    f.toks = some (ts.map Contract.mark) ∧
    Contract.Elab.contract hash f (some "counter_contract")
      (4 * (ts.map Contract.mark).length + 8) = .ok counter
  identity : CheckedClass.compiled = MeteredCounter.contract
  entries : CheckedClass.compiled.entries.map (fun e => (e.kind, e.selector)) =
      counter.entries.reverse.map route
  image : Whole CheckedClass.compiled CheckedClass.table
  completes : ∀ (address : AddressValue) (c : Command) (s : World), Valid s →
    ((∃ r, Source.accepted address c s r) ↔ c.call.fits s)
  single : ∀ (env : Environment) (address : AddressValue) (c : Command)
    (s : World) (r : Receipt), Valid s → (Source.accepted address c s r ↔ Agrees env address c s r)
  histories : ∀ (env : Environment) (address : AddressValue) (s : World)
    (cs : List Command) (rs : List Receipt) (t : World), Valid s →
    (observed CheckedClass.compiled CheckedClass.table address.val s (schedule cs) rs t ↔
      Sequence env address s cs rs t)

/-- The named-word profile needs no source-reader or compiler-check premise. -/
theorem linked (fallback : String → Nat) : Linked (named fallback) :=
  ⟨read_named fallback, Contract.readContract_sound (read_named fallback),
    CheckedClass.identical, dispatch, CheckedClass.whole, fun _ _ _ => progress,
    fun env _ _ _ _ => accepts_iff env, fun env _ _ _ _ _ => sequence_iff env⟩

/-- Exactly which equations remain for the checker's actual name function. -/
theorem original (ok : Names HairyCairoChecker.Keccak.starknet) :
    Correspondence bytes := compose (accepted ok)

#print axioms dispatch
#print axioms linked
#print axioms original
end MeteredCounter.Source.Literal
