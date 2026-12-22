import HairyCairoChecker.SierraCasm.OwnershipCallsSearch
import HairyCairoChecker.SierraCasm.OwnershipCallsSound
import HairyCairoChecker.SierraCasm.OwnershipMemory

/-! # The memory theorem for programs that pass arrays between functions

`callsOk` is what the checker evaluates: `planOk` for the plan of the untrusted
search and the allocation sites of the artifact. `calls_sound` is
`Memory.memory_sound` with the append clause proved across calls: one trace of
one run satisfies `Allocated`, `Located`, `Written` and `StoresFresh`.

The premises are `AllocatorContract` for the artifact's sites, and
`EntryContract` for the pointer arguments of the entry function, which
`shapeOf` reads off its signature. The second implies `SegmentProvenance`
(`EntryContract.provenance`); the release gate asks for that id by name all the
same. The theorem holds for every certified entry, so also for a function that
receives an array: there the caller's promise is about that array. For an
entry without pointer arguments the promise is empty and what remains of the
contract is about the VM's pointers.
-/

namespace HairyCairoChecker.V1.Memory

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Refine.Ownership.Calls (World)
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow HairyCairoChecker.V1.Write
open HairyCairoChecker.V1.Calls

/-- **The check of the receipt's `calls` field**, for any plan the search proposes. -/
def callsOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  match Alloc.allocSites c with
  | some sites => planOk p c cert md envs sites (Search.planOf p c cert md envs sites)
  | none => false

/-- **Every allocation and every append of an accepted run is fresh and does not
wrap**, when arrays cross calls. The conclusion speaks about the written cells.
It does not say that the appending array is the only holder of its segment: the
proof uses that fact inside `stores_fresh`, and this statement does not export it. -/
theorem calls_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (ok : callsOk p c cert md r.envs = true) {f : SFunc} {args : List Sierra.Value}
    {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ sites, Alloc.allocSites c = some sites ∧
      ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
        ∀ R allocs lent,
          AllocatorContract R base c.bytecode.toList sites (Alloc.makerSites c) m tr N allocs →
          EntryContract R base c.bytecode.toList.length sites m tr N allocs (shapeOf p f) lent →
          Allocated R allocs m tr N ∧ Located R allocs m tr N ∧
            Written p c cert md r.envs R allocs m base tr N ∧
            StoresFresh p c cert md r.envs
              ⟨⟨R, base, c.bytecode.toList, sites, Alloc.makerSites c, m, tr, N, allocs⟩, shapeOf p f, lent⟩ := by
  unfold callsOk at ok
  split at ok
  · next sites hs =>
    have w := ok
    simp only [planOk, Bool.and_eq_true] at w
    have w := w.1.1.1.1
    have ctl := w
    simp only [verifyWrite, verifyFlow, Bool.and_eq_true] at ctl
    obtain ⟨N, tr, h0, hn, live⟩ := live_trace ctl.1.1.1.1.1 run
    exact ⟨sites, hs, N, tr, h0, hn, live.trace, fun R allocs lent hc he =>
      ⟨fun _ hi => hc.alloc_owned hi, fun _ hk _ acc lo => hc.access_owned hk acc lo,
        written hc (write_fresh w live hc),
        stores_fresh ok live (h0 ▸ run.entry) (h0 ▸ run.frame) hc he⟩⟩
  · contradiction

/-- The trust-policy contract that `calls_sound` adds to the two of `AllocatorId`
(`tools/trust-policy.json`, default off). It is a requirement on the caller. -/
inductive EntryContractId where
  /-- What the caller hands to the entry function, `HairyCairoSpec.Trust.EntryContract`. -/
  | entry
  deriving DecidableEq, Repr

/-- Public identifier of the contract, as `tools/trust-policy.json` declares it. -/
def EntryContractId.label : EntryContractId → String
  | .entry => "alloc.entry"

end HairyCairoChecker.V1.Memory
