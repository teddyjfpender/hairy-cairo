import HairyCairoChecker.Starknet.Witness

/-! # A metered contract execution on a supplied image

This gate checks the compiled code, the selected entry and the actual run.
It can also check instructions that use modular arrays. It does not infer
`definite` or universal typing from a finite run. Those remain requirements
of `certify`.
-/

namespace HairyCairoChecker.V1.Starknet.Concrete

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Casm
open HairyCairoChecker.V1.Target (Artifact gasOf Priced widths)

variable {cap : Nat} {p : V1.Sierra} {a : Class Gas.Costs} {b : Class Artifact}

/-- Evidence for every compilation statement, without a static control-flow claim. -/
structure Complete (p : V1.Sierra) (A : Artifact) : Prop where
  /-- Kernel acceptance. -/
  checked : V1.check p A.casm A.cert A.md = .ok A.report
  /-- Coverage of the entire artifact. -/
  complete : A.cert.complete = true

/-- The complete code and its prices. No assertion of determinism or typing
of every class entry is made by this check. -/
def code (p : V1.Sierra) (c : Casm) (cert : Cert) (table : Gas.Costs) :
    Except String {A : Artifact // Complete p A ∧ Priced p table A ∧ A.casm = c} := do
  let ⟨md, priced⟩ ← Automatic.attach (gasOf p table)
  let ⟨r, complete⟩ ← Automatic.attach (checkComplete p c cert md)
  let A : Artifact := ⟨c, cert, md, r⟩
  have checked := checkComplete_ok complete
  return ⟨A, ⟨checked.1, checked.2⟩, priced, rfl⟩

/-- The last allowed PC is the extra return instruction loaded by the platform.
This is a condition on every executed instruction, including indirect targets. -/
def InCode (base last fin : Nat) (r : Registers) : Prop :=
  r.pc ≠ fin ∧ base ≤ r.pc ∧ r.pc ≤ last

/-- An execution of the stated length, bounded up to the first halt. -/
def walk (m : Memory) (base last fin : Nat) :
    (n : Nat) → (r : Registers) → Option {z : Registers // RunS m (InCode base last fin) n r z ∧ z.pc = fin}
  | 0, r => if stop : r.pc = fin then some ⟨r, .done r, stop⟩ else none
  | n + 1, r =>
    if here : r.pc ≠ fin ∧ base ≤ r.pc ∧ r.pc ≤ last then
      match step : next? m r with
      | none => none
      | some t => (walk m base last fin n t).map fun ⟨z, run, stop⟩ =>
          ⟨z, .step here (next?_sound step) run, stop⟩
    else none

/-- Precisely one metered execution and the dispatch and host conditions used
to check it. A refusal at entry cannot discharge this proposition. -/
structure Checked (F : Trust.AirFns) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (i : Frame cap) (s : Seat) (image : Array Felt) (x : Trace Request Reply × Outcome × Nat) : Prop where
  /-- A complete compilation proof. -/
  compiled : Complete p b.code
  /-- The selected costs are those charged in the code. -/
  priced : Priced p a.code b.code
  /-- The selector has the same target in both tables. -/
  entry : ∃ k e f, a.find i = some k ∧ b.find i = some e ∧ p.funcs[k]? = some f ∧
    home p b.code e = some f ∧ signed p f = true
  /-- This frame enters. -/
  enters : Starknet.turned (b.find i) i = none
  /-- Storage for arguments and returns fits. -/
  fits : (platform F p cap).fits b i s
  /-- Exact end, gas, trace and steps on the supplied memory. -/
  shown : EndToEnd.Shows (platform F p cap) b i s (solid image) x.1 x.2.1 x.2.2
  /-- This execution stays inside the loaded code up to the first return. -/
  inside : ∃ z, RunS (solid image)
    (InCode s.layout.base (s.layout.base + b.code.casm.bytecode.size) s.layout.fin)
    x.2.2 ((platform F p cap).start b i s) z ∧ z.pc = s.layout.fin
  /-- Host responses obey the testing-host rules. -/
  conforms : (starknet cap).Conforms i [] x.1

/-- Proof-producing checker for a metered run. The mask is mandatory. -/
def verify (F : Trust.AirFns) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (compiled : Complete p b.code) (prices : Priced p a.code b.code)
    (i : Frame cap) (s : Seat) (image : Array Felt) (written : Nat → Bool) (fuel : Nat) :
    Except String {x : Trace Request Reply × Outcome × Nat // Checked F p a b i s image x} := do
  match sel : a.find i, pos : b.find i with
  | some k, some e =>
    match func : p.funcs[k]? with
    | some f =>
      if ok : home p b.code e = some f ∧ signed p f = true ∧
          (Starknet.turned (b.find i) i).isNone = true then
        let ⟨fit⟩ ← placed F p b i s
        let ⟨x, proof⟩ ← accepted F p b i s image fuel written
        if h : conformsOk i x.1 = true then
          let some ⟨z, run⟩ := walk (solid image) s.layout.base (s.layout.base + b.code.casm.bytecode.size)
              s.layout.fin x.2.2 ((platform F p cap).start b i s)
            | throw "HOST-IMAGE: execution left the code"
          return ⟨x, compiled, prices, ⟨k, e, f, sel, pos, func, ok.1, ok.2.1⟩,
            Option.isNone_iff_eq_none.mp ok.2.2, fit, proof, ⟨z, run⟩, conformsOk_sound h⟩
        else throw "HOST-IMAGE: a reply breaks the host contract"
      else throw "HOST-IMAGE: entry, signature or admission differs"
    | none => throw "HOST-IMAGE: unknown function"
  | _, _ => throw "HOST-IMAGE: unknown selector"

/-- When universal certification is available, this *same* concrete result
also has a Sierra execution under the general class theorem. -/
theorem Checked.sierra {F : Trust.AirFns} {i : Frame cap} {s : Seat} {image : Array Felt}
    {x : Trace Request Reply × Outcome × Nat} (h : Checked F p a b i s image x) (class_ : Certified p a b) :
    Accepted F p a i x.1 x.2.1 :=
  (class_.sound h.conforms h.fits h.shown).2.1

end HairyCairoChecker.V1.Starknet.Concrete
