import HairyCairoChecker.SierraCasm.OwnershipAppend

/-! # One memory theorem for an accepted run

`Write.program_write_fresh` and `Append.program_append_fresh` each speak of
one kind of write. This file states what they give together, for one trace of
one run: **every allocation and every append is fresh, non-wrapping and
exclusively owned.**

* `Allocated`, for each allocation of the run, whichever hint made it: it is
  made by a step of the run, its segment is at or above the floor and below
  `2^64`, no earlier step reads any of its cells, and it shares no cell with
  any other allocation.
* `Located`, for each heap cell any step reads as an operand: exactly one
  allocation holds it, and it was made no later than the read.
* `Written`, for each write site: the steps at `array_new` allocate, and each
  cell stored by `into_box` or fixed by `blake2s` is an `OwnedCell`. An
  `OwnedCell` has no earlier reader, an address below `2^64`, exactly one owning
  allocation, and no second first reader. An `into_box` of a zero-size value
  touches no heap cell.
* `Appended`: each cell any `array_append` stores is an `OwnedCell`, and the
  store is at the end of an array of an allocation of this run.

`writes_sound` gives the first three under the allocator contract alone, for a
program that passes `Write.contractOk`. `memory_sound` adds the fourth under
both contracts, for a program that passes `Append.appendOk`. Both take the
allocation sites and the makers from the artifact's own hints, and quantify
over every certified entry, input and halting run of the backend theorem, so
over every branch, join, loop iteration and call depth in it.

The checker evaluates `Write.contractOk` and `Append.appendOk` on each artifact and
reports the verdicts in the ownership receipt, which names these theorems.

What they do not say. The two contracts are premises about honest runs of the
Cairo VM, and accepted executions can break them (`docs/spec/02-trust-base.md`).
`Allocated`, `Located` and the `array_new` clause restate clauses of the allocator
contract at the artifact's own sites. `Written` has no clause for `ec_state_init`,
or for cells that dictionary, circuit and system-call statements write. Appends to an array the entry function received
from its caller fail `Append.appendOk`. The `blake2s` clause does not say that the
instruction's own inputs lie outside its output.
-/

namespace HairyCairoChecker.V1.Memory

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow HairyCairoChecker.V1.Write

/-- Every allocation of the run is fresh, non-wrapping and disjoint from every other. -/
def Allocated (R : Relocation) (allocs : List Allocation) (m : Memory) (tr : Nat → Registers)
    (N : Nat) : Prop :=
  ∀ i, ∀ hi : i < allocs.length, allocs[i].step < N ∧ R.floor ≤ allocs[i].seg.base ∧
    allocs[i].seg.base ≤ allocs[i].seg.stop ∧ allocs[i].seg.stop < 2 ^ 64 ∧
    Untouched m allocs[i].seg.has tr allocs[i].step ∧
    ∀ j, ∀ hj : j < allocs.length, j ≠ i → allocs[j].seg.Disjoint allocs[i].seg

/-- Every heap cell a step reads is in exactly one allocation, made no later than the read. -/
def Located (R : Relocation) (allocs : List Allocation) (m : Memory) (tr : Nat → Registers)
    (N : Nat) : Prop :=
  ∀ k, k < N → ∀ c, Accesses m (tr k) c → R.floor ≤ c →
    ∃ i, ∃ hi : i < allocs.length, allocs[i].seg.has c = true ∧ allocs[i].step ≤ k ∧
      ∀ j, ∀ hj : j < allocs.length, allocs[j].seg.has c = true → j = i

/-- Every write of the allocating statements is to an owned cell. -/
structure Written (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (R : Relocation) (allocs : List Allocation) (m : Memory) (base : Nat) (tr : Nat → Registers)
    (N : Nat) : Prop where
  /-- `into_box`: the `j`-th store writes cell `P + j` of the hint's segment at `P`. -/
  box : ∀ i nc as brs comp, i < p.stmts.size → instAt p c cert md i = some (.intoBox nc, as, brs) →
    compAt p c cert md envs i = some comp → 0 < nc →
    ∀ j, j < comp.code.length → ∀ k, k < N → (tr k).pc = base + posOf (pcOfCert cert i) comp.code j →
      j ≤ k ∧ ∃ P : Felt, (tmp 0).read m (tr (k - j)) = some P ∧
        OwnedCell R.floor allocs m tr N (P.val + j) k
  /-- `into_box` of a zero-size value reads no heap cell. -/
  empty : ∀ i as brs comp, i < p.stmts.size → instAt p c cert md i = some (.intoBox 0, as, brs) →
    compAt p c cert md envs i = some comp →
    ∀ j, j < comp.code.length → ∀ k, k < N → (tr k).pc = base + posOf (pcOfCert cert i) comp.code j →
      ∀ cell, Accesses m (tr k) cell → cell < R.floor
  /-- `array_new`: the step allocates a segment, whose base is the new array. -/
  new : ∀ i as brs, i < p.stmts.size → instAt p c cert md i = some (.arrayNew, as, brs) →
    ∀ k, k < N → (tr k).pc = base + pcOfCert cert i →
      ∃ a ∈ allocs, a.step = k ∧ (CellRef.read m (tr k) (tmp 0)).map (·.val) = some a.seg.base
  /-- `blake2s`: the step fixes the eight cells of the hint's segment at `P`. -/
  hash : ∀ i last as brs, i < p.stmts.size → instAt p c cert md i = some (.blake last, as, brs) →
    ∀ k, k < N → (tr k).pc = base + pcOfCert cert i →
      ∃ P : Felt, (tmp 0).read m (tr k) = some P ∧
        ∀ j, j < 8 → OwnedCell R.floor allocs m tr N (P.val + j) k

/-- Every store of every `array_append` is to an owned cell, at the end of an array of the run. -/
def Appended (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (R : Relocation) (allocs : List Allocation) (m : Memory) (base : Nat) (tr : Nat → Registers)
    (N : Nat) : Prop :=
  ∀ i as brs comp, i < p.stmts.size → instAt p c cert md i = some (.arrayAppend, as, brs) →
    compAt p c cert md envs i = some comp →
    ∀ j (hj : j < comp.code.length), ∀ k, k < N →
      (tr k).pc = base + posOf (pcOfCert cert i) comp.code j →
      ∃ cell, comp.code[j].throughCell m (tr k) = some cell ∧
        AppendProvenance allocs m tr k cell 1 ∧ OwnedCell R.floor allocs m tr N cell k

/-- `Write.WriteFresh` in terms of owned cells. -/
theorem written {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {R : Relocation} {sites : List AllocSite} {makers : List Nat} {allocs : List Allocation}
    {m : Memory} {base : Nat} {tr : Nat → Registers} {N : Nat}
    (hc : AllocatorContract R base c.bytecode.toList sites makers m tr N allocs)
    (h : WriteFresh p c cert md envs R allocs m base tr N) :
    Written p c cert md envs R allocs m base tr N where
  box i nc as brs comp hi inst hcomp pos j hj k hk pc := by
    obtain ⟨le, _, P, hP, first⟩ := h.box i nc as brs comp hi inst hcomp pos j hj k hk pc
    exact ⟨le, P, hP, hc.owned_of_first first⟩
  empty := h.empty
  new i as brs hi inst k hk pc := by
    obtain ⟨a, ha, step, _, hit, _⟩ := h.new i as brs hi inst k hk pc
    exact ⟨a, ha, step, hit⟩
  hash := h.hash

/-- **Every allocation of an accepted run is fresh, non-wrapping and exclusively
owned**, under the allocator contract alone, for the sites and makers of the
artifact's own hints. -/
theorem writes_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (ok : contractOk p c cert md r.envs = true) {f : SFunc} {args : List Sierra.Value} {m : Memory}
    {base : Nat} {s₀ t : Registers} (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ sites, Alloc.allocSites c = some sites ∧
      ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
        ∀ R allocs,
          AllocatorContract R base c.bytecode.toList sites (Alloc.makerSites c) m tr N allocs →
          Allocated R allocs m tr N ∧ Located R allocs m tr N ∧
            Written p c cert md r.envs R allocs m base tr N := by
  unfold contractOk at ok
  split at ok
  · next sites hs =>
    obtain ⟨N, tr, h0, hn, ht, fresh⟩ := program_write_fresh ok run
    exact ⟨sites, hs, N, tr, h0, hn, ht, fun R allocs hc =>
      ⟨fun _ hi => hc.alloc_owned hi, fun _ hk _ acc lo => hc.access_owned hk acc lo,
        written hc (fresh R _ allocs hc)⟩⟩
  · contradiction

/-- **Every allocation and every append of an accepted run is fresh,
non-wrapping and exclusively owned.** One trace of one run of the backend
theorem satisfies all four clauses, under `AllocatorContract` and
`SegmentProvenance` for the sites and makers of the artifact's own hints. -/
theorem memory_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (ok : Append.appendOk p c cert md r.envs = true) {f : SFunc} {args : List Sierra.Value}
    {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ sites, Alloc.allocSites c = some sites ∧
      ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
        ∀ R allocs,
          AllocatorContract R base c.bytecode.toList sites (Alloc.makerSites c) m tr N allocs →
          SegmentProvenance base sites m tr N allocs →
          Allocated R allocs m tr N ∧ Located R allocs m tr N ∧
            Written p c cert md r.envs R allocs m base tr N ∧
            Appended p c cert md r.envs R allocs m base tr N := by
  unfold Append.appendOk at ok
  split at ok
  · next sites hs =>
    have w := ok
    simp only [Append.ownedOk, Bool.and_eq_true] at w
    have ctl := w.1.1.1
    simp only [verifyWrite, verifyFlow, Bool.and_eq_true] at ctl
    obtain ⟨N, tr, h0, hn, live⟩ := live_trace ctl.1.1.1.1.1 run
    refine ⟨sites, hs, N, tr, h0, hn, live.trace, fun R allocs hc prov =>
      ⟨fun _ hi => hc.alloc_owned hi, fun _ hk _ acc lo => hc.access_owned hk acc lo,
        written hc (write_fresh w.1.1.1 live hc), ?_⟩⟩
    intro i as brs comp hi inst hcomp j hj k hk pc
    obtain ⟨cell, thr, own, first⟩ :=
      Append.append_fresh ok live hc prov i as brs comp hi inst hcomp j hj k hk pc
    exact ⟨cell, thr, own, hc.owned_of_first first⟩
  · contradiction

/-! ## Non-vacuity and a negative control -/

/-- **Non-vacuity.** On the certified two-store `array_append` trace, whose
contract is decided, the second store is to an owned cell: 101, in the one
allocation `[100, 102)`. -/
theorem demo_owned :
    OwnedCell Alloc.demoReloc.floor Alloc.demoAllocs demoAppendMemory (traceOf demoAppendStates) 2 101 1 := by
  obtain ⟨hc, _, i, j, cl⟩ := Alloc.demo_contract
  exact hc.owned_of_first ((realize_claims hc.seg).mp ⟨i, j, cl⟩)

/-- **Negative control.** Cell 100, which step 0 stored, is not fresh at step 1. -/
theorem demo_not_owned :
    ¬OwnedCell Alloc.demoReloc.floor Alloc.demoAllocs demoAppendMemory (traceOf demoAppendStates) 2 100 1 :=
  OwnedCell.not_of_read (k' := 0) (by decide) (.inl (accessesB_sound (by decide)))

end HairyCairoChecker.V1.Memory
