import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.Target.Artifact

/-! # Checking one accepted run

`accept` takes a finite memory image and proves `Accepts` for it, or refuses. It replays the VM
from the entry to the first arrival at the saved return address, so it also applies to an image
that a dishonest prover made. With it the premise of `Contained.reflect` is met by real programs.

`follow` executes a plan, so the subject of `Covered.whole` can be compared with other runners.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Target
open Automatic (memoryAt hop loadTest)

variable {p : V1.Sierra}

/-- Check one call. -/
def Input.make (p : V1.Sierra) (f : SFunc) (args : List Sierra.Value) (rc : Nat) :
    Option (Input p) :=
  if declared : f ∈ p.funcs then
    match domains : Automatic.inputDomains p f with
    | none => none
    | some ins =>
      if ok : Typed ins args ∧ rc < 2 ^ 63 ∧ ((f.params.map Prod.snd).zipIdx.all fun x =>
          !isRc p x.1 || args[x.2]? == some [Felt.ofNat' rc]) = true then
        some ⟨f, declared, args, ⟨ins, domains, ok.1⟩, rc, ok.2.1, fun k t at_ found => by
          have := List.all_eq_true.mp ok.2.2 (t, k) (List.mem_zipIdx_iff_getElem?.mpr at_)
          simpa [found] using this⟩
      else none
  else none

/-- Run to the first arrival at `fin`. -/
def arrive (m : Memory) (fin : Nat) : Nat → (s : Registers) →
    Option {x : Nat × Registers // RunS m (·.pc ≠ fin) x.1 s x.2 ∧ x.2.pc = fin}
  | 0, s => if there : s.pc = fin then some ⟨(0, s), .done s, there⟩ else none
  | fuel + 1, s =>
    if there : s.pc = fin then some ⟨(0, s), .done s, there⟩ else do
      let ⟨t, one⟩ ← hop m s
      let ⟨(n, z), rest, last⟩ ← arrive m fin fuel t
      return ⟨(n + 1, z), .step there one rest, last⟩

/-- Execute a plan to the first arrival at `fin`, with a proof that this is its run. -/
def follow (π : Plan) (fin : Nat) : Nat → (σ : Config) →
    Option {x : Nat × Config // Plays π fin x.1 σ x.2 ∧ x.2.reg.pc = fin}
  | 0, σ => if there : σ.reg.pc = fin then some ⟨(0, σ), .refl σ, there⟩ else none
  | fuel + 1, σ =>
    if there : σ.reg.pc = fin then some ⟨(0, σ), .refl σ, there⟩ else do
      let ⟨ws, planned⟩ ← (π σ.mem σ.reg).attach
      let ⟨m, written⟩ ← (writeAll σ.mem ws).attach
      let ⟨t, one⟩ ← hop m σ.reg
      let ⟨(n, τ), rest, last⟩ ← follow π fin fuel ⟨m, t⟩
      return ⟨(n + 1, τ), .step there ⟨ws, planned, written, one⟩ rest, last⟩

/-- The range-check rule on an image. Cells after the image are zero. -/
def checkedOk (image : Array Felt) (z : Registers) (rc : Nat) (slot : Option Nat) : Bool :=
  match slot with
  | none => true
  | some q => (CellRef.read (memoryAt image) z ⟨.ap, -(q : Int)⟩).all fun Q =>
    rc ≤ Q.val && Q.val < 2 ^ 64 &&
      ((List.range (image.size - rc)).all fun k =>
        Q.val ≤ rc + k || (image[rc + k]?.getD 0).val < 2 ^ 128)

theorem checkedOk_sound {image : Array Felt} {z : Registers} {rc : Nat} {slot : Option Nat}
    (ok : checkedOk image z rc slot = true) : Checked (memoryAt image) z rc slot := by
  rintro q rfl Q read
  simp only [checkedOk, read, Option.all_some, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at ok
  refine ⟨ok.1.1, ok.1.2, fun a lo hi v hv => ?_⟩
  simp only [memoryAt, Option.some.injEq] at hv
  subst hv
  by_cases far : image.size ≤ a
  · rw [Array.getElem?_eq_none far]; decide
  · have := ok.2 (a - rc) (by omega)
    rw [show rc + (a - rc) = a by omega] at this
    exact this.resolve_left (by omega)

/-- **Check one image** whose code is at `base` and whose frame is at `fp`. The caller is whatever the image
saved. -/
def acceptAt (p : V1.Sierra) (A : Artifact) (i : Input p) (base fp : Nat) (image : Array Felt) (fuel : Nat) :
    Option {x : Layout × Nat × Nat × Registers // (abi p).entry A i x.2.1 ∧
      Accepts (abi p) A i x.1 x.2.1 (memoryAt image) x.2.2.1 x.2.2.2} := do
  let ⟨e, entry⟩ ← Automatic.entryOf p A.cert i.f
  let m := memoryAt image
  let l : Layout := ⟨base, fp, (image[fp - 1]?.getD 0).val, (image[fp - 2]?.getD 0).val⟩
  let ⟨(n, z), run, done⟩ ← arrive m l.fin fuel (l.start e)
  if ok : (base + A.casm.bytecode.toList.length + 2 ^ 32 < 2 ^ 64 ∧ (2 ≤ fp ∧ fp < 2 ^ 63) ∧
        (l.fin < base ∨ base + A.casm.bytecode.toList.length < l.fin) ∧ l.fin < 2 ^ 64 ∧ l.old < 2 ^ 64) ∧
      loadTest m base A.casm.bytecode.toList = true ∧
      (paramCells i.args.flatten.length).eval m (l.start e) = some i.args.flatten ∧
      checkedOk image z i.rc ((abi p).slot i) = true ∧ fp + n * maxGrowth < 2 ^ 64 then
    have saved : ∀ v : Felt, some v = some (Felt.ofNat' v.val) := fun v =>
      congrArg some (Fin.ext (Nat.mod_eq_of_lt v.isLt).symm)
    return ⟨(l, e, n, z), entry, {
      ok := ⟨ok.1.1, ok.1.2.1, ok.1.2.2⟩
      loaded := Automatic.loaded ok.2.1
      params := ok.2.2.1
      ret := saved _
      saved := saved _
      run := run
      done := done
      checked := checkedOk_sound ok.2.2.2.1
      short := ok.2.2.2.2 }⟩
  else none

/-- The same with the code at address 1 and the frame after the arguments, as in `Automatic.start`. -/
def accept (p : V1.Sierra) (A : Artifact) (i : Input p) (image : Array Felt) (fuel : Nat) :=
  acceptAt p A i 1 (A.casm.bytecode.size + 3 + i.args.flatten.length) image fuel

/-- The cells that an accepted image shows. -/
def shown (p : V1.Sierra) (A : Artifact) (i : Input p) (image : Array Felt) (fuel : Nat) :
    Option (List Felt) := do
  let ⟨(_, _, _, z), _⟩ ← accept p A i image fuel
  result (abi p) i (memoryAt image) z

/-- **What the test reports is a member of `possible`.** -/
theorem shown_possible {A : Artifact} {i : Input p} {image : Array Felt} {fuel : Nat}
    {cells : List Felt} {O : Type} (view : View (Input p) O) (π : Prover Artifact)
    (h : shown p A i image fuel = some cells) :
    (casm (abi p) view π).possible A i (view i (some cells)) := by
  obtain ⟨⟨⟨l, e, n, z⟩, entry, acc⟩, _, read⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨l, _, fun _ => rfl, e, n, z, entry, acc, by rw [← read]⟩

end HairyCairoChecker.V1.Target
