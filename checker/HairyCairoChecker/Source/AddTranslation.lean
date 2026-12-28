import HairyCairoChecker.Source.CompiledAdd
import HairyCairoChecker.Source.Translation
import HairyCairoChecker.Source.ProgramProof
import HairyCairoSpec.Source.Addition

/-!
# Validating an unsigned addition

The verifier chooses the source file, the width and the version of the language. A successful check relates every
input to one parsed Sierra program and one machine program. For a native translation the LIR is also replayed
against that Sierra program.
-/

namespace HairyCairoChecker.Source.AddTranslation

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Source HairyCairoSpec.Source.Addition
open HairyCairoChecker HairyCairoChecker.V1 CompiledAdd

variable {bits : Nat} {bytes : ByteArray} {version : Upstream}
  {p : V1.Sierra} {c : V1.Casm} {cert : Cert}

private def arg (x : Fin (2^bits)) := Felt.ofNat' x.val

private theorem exact_arg (fits : 2^bits < PRIME) (x : Fin (2^bits)) :
    (arg x).val = x.val := (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_trans x.isLt fits))

/-- Sierra and VM arguments for the entire mathematical input domain. -/
def args (i : Input bits) := inputs (arg i.1) (arg i.2)

/-- Encode the reference result with its implicit pointer. -/
def output (i : Input bits) := encode (Math.Unsigned.unsignedAdd bits i.1.val i.2.val)

private def full (bits : Nat) := decide (bits = 128)

/-- The honest witness for a particular program and ordered input pair. -/
def memory (c : V1.Casm) (i : Input bits) :=
  image c (2^bits) (full bits) (arg i.1) (arg i.2)

/-- Number of instructions before the final RET. -/
def count (i : Input bits) := steps (2^bits) (arg i.1) (arg i.2)

private theorem agree (fits : 2^bits < PRIME) (i : Input bits) :
    answer (2^bits) (arg i.1) (arg i.2) = output i := by
  simp only [answer, output, Addition.encode, Math.Unsigned.unsignedAdd, Math.Unsigned.addMod,
    exact_arg fits, decide_eq_true_eq]
  split <;> rename_i h
  · rw [ite_eq_right (Nat.not_le_of_lt h)]
  · rw [ite_eq_left (Nat.le_of_not_gt h)]

private def entry (p : V1.Sierra) (f : SFunc) (bits : Nat) : Bool := Id.run do
  let some (.invoke id _ _) := p.stmts[f.entry]? | return false
  let some d := p.libfuncs.lookup id | return false
  let op := s!"u{bits}_overflowing_add"
  return d.generic == op && d.args.isEmpty && p.libfuncs.all fun (_, lib) =>
    [op, "branch_align", "struct_construct", "enum_init", "store_temp"].contains lib.generic

/-- An accepted translation, indexed by its exact mathematical and machine inputs. -/
structure Verified (version : Upstream) (bits : Nat) (bytes : ByteArray)
    (p : V1.Sierra) (c : V1.Casm) (cert : Cert) where
  /-- The single compiled function. -/
  f : SFunc
  /-- Typed backend proof metadata. -/
  r : Report
  /-- The full original source and width are fixed outside the program. -/
  legal : (model bits).admissible bytes
  /-- Every operand and answer is a canonical field element. -/
  fits : 2^bits < PRIME
  /-- Pin the certificate and any explicit CASM profile. -/
  profile : cert.upstream = version ∧ (c.upstream = none ∨ c.upstream = some version)
  /-- Entry, allowed instructions and nominal type identifiers. -/
  function : p.funcs = [f] ∧ f.entry = 0 ∧ cert.entries = [some 0] ∧
    entry p f bits ∧ Source.Translation.additionAbi p f bits
  /-- Check every possible argument. -/
  signature : Automatic.inputDomains p f = some
    [TypedFlow.scalar .rc, TypedFlow.scalar (.word bits), TypedFlow.scalar (.word bits)]
  /-- The implicit return and the tuple are separate values. -/
  shape : (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1,2]
  /-- Type safety cannot be replaced by a conditional backend check. -/
  accepted : Automatic.check p c cert {} = .ok r
  /-- Actual code and annotations for both branches. -/
  layout : ValidLayout p c cert r f (2^bits) (full bits)

/-- Type checking and symbolic execution refer to the same parsed objects. -/
def verify (version : Upstream) (bits : Nat) (bytes : ByteArray)
    (p : V1.Sierra) (c : V1.Casm) (cert : Cert) :
    Except String (Verified version bits bytes p c cert) := do
  if legal : bits ∈ [8,16,32,64,128] ∧ bytes = text bits then
    if pin : cert.upstream = version ∧ (c.upstream = none ∨ c.upstream = some version) then
      let [f] := p.funcs | throw "function count"
      if fn : p.funcs = [f] ∧ f.entry = 0 ∧ cert.entries = [some 0] ∧
          entry p f bits ∧ Source.Translation.additionAbi p f bits then
        if ty : 2^bits < PRIME ∧ Automatic.inputDomains p f = some
            [TypedFlow.scalar .rc, TypedFlow.scalar (.word bits), TypedFlow.scalar (.word bits)] ∧
            (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1,2] then
          let ⟨r, ok⟩ ← Automatic.attach (Automatic.check p c cert {})
          if layout : ValidLayout p c cert r f (2^bits) (full bits) then
            return ⟨f, r, legal, ty.1, pin, fn, ty.2.1, ty.2.2, ok, layout⟩
          else throw "machine layout"
        else throw "semantic domains"
      else throw "entry or ABI"
    else throw "profile"
  else throw "source or width"

private theorem operands (v : Verified version bits bytes p c cert) (i : Input bits) :
    (arg i.1).val < 2^bits ∧ (arg i.2).val < 2^bits := by
  rw [exact_arg v.fits, exact_arg v.fits]
  exact ⟨i.1.isLt, i.2.isLt⟩

private theorem admissible (v : Verified version bits bytes p c cert) (i : Input bits) :
    Automatic.Admissible p v.f (args i) := by
  obtain ⟨x,y⟩ := operands v i
  exact ⟨_, v.signature, .cons (.cons trivial .nil)
    (.cons (.cons x .nil) (.cons (.cons y .nil) .nil))⟩

/-- The evaluator computes the exact mathematical result for every pair.
The proof obtains the result from the constructed stack and the ABI. -/
theorem Verified.value (v : Verified version bits bytes p c cert) (i : Input bits) :
    Automatic.evaluate p {} v.f (args i) = .ok (output i) := by
  obtain ⟨x,y⟩ := operands v i
  obtain ⟨run, _, stack⟩ := execute v.layout _ _ x y
  rw [agree v.fits i] at stack
  exact (Automatic.evaluate_iff_stack (vs := output i) v.accepted (admissible v i) run v.shape).mpr stack

/-- Ordinary execution, with all backend premises and an enabled RET. -/
theorem Verified.realize (v : Verified version bits bytes p c cert) (i : Input bits) :
    Automatic.Execution p c cert {} v.f (args i) (memory c i) (count i) (output i) v.r 0
      (final (2^bits) (full bits) (arg i.1) (arg i.2)) := by
  obtain ⟨x,y⟩ := operands v i
  exact execution v.layout _ _ x y _ v.accepted (v.value i)

/-- No witness satisfying the machine premises can change an output cell. -/
theorem Verified.all_runs (v : Verified version bits bytes p c cert) (i : Input bits)
    {mem : Memory} {base : Nat} {s t : Registers}
    (other : Automatic.Run p c cert {} v.r v.f (args i) mem base s t) :
    (stackRef 3).eval mem t = some (output i).flatten ∧ t.fp = s.fp :=
  Automatic.check_evaluated_sound v.accepted (v.value i) other

/-- Concrete instruction count and observable cells as natural numbers.
The carry is exactly 0 or 1. No input or result wraps in the Cairo field. -/
theorem Verified.total (v : Verified version bits bytes p c cert) (i : Input bits) :
    let n := i.1.val + i.2.val
    let m := Automatic.memoryAt (memory c i)
    let start := Automatic.start c 0 (args i)
    ∃ t, Automatic.Execution p c cert {} v.f (args i) (memory c i) (count i) (output i) v.r 0 t ∧
      Casm.Run m (if n < 2^bits then 8 else 9) start (Automatic.exit t) ∧
      ((stackRef 3).eval m t).map (·.map Fin.val) =
        some [129, n % 2^bits, if n < 2^bits then 0 else 1] := by
  intro n m start
  have exec := v.realize i
  refine ⟨_, exec, ?_, ?_⟩
  · have k : count i + 1 = if n < 2^bits then 8 else 9 := by
      simp only [count, steps, exact_arg v.fits, n]
      split <;> rfl
    rw [← k]
    exact Automatic.finish exec.stepsToReturn exec.last
  · have h := (v.all_runs i exec.machine).1
    unfold m
    rw [h]
    change some [129, (Felt.ofNat' (n % 2^bits)).val,
      (if decide (2^bits ≤ n) then (1 : Felt) else 0).val] = _
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n (Nat.two_pow_pos _)) v.fits)]
    by_cases lo : n < 2^bits
    · rw [decide_eq_false (Nat.not_le_of_lt lo), ite_eq_left lo]
      rfl
    · rw [decide_eq_true (Nat.le_of_not_gt lo), ite_eq_right lo]
      rfl

/-- The same obligations as the metered checker, with an empty unmetered context. -/
def policy (program : V1.Sierra) (receipt : Cert) (width : Nat) :
    ProgramProof.Policy (Input width) SFunc where
  source := model width
  args := args
  result := output
  exactResult _ _ := Addition.possible_iff
  image := memory
  steps := count
  offset _ := 0
  function f _ := f
  nominal f := program.funcs = [f] ∧ f.entry = 0 ∧ receipt.entries = [some 0] ∧
    entry program f width ∧ Source.Translation.additionAbi program f width

/-- Every source operand pair has a checked execution in the original artifact. -/
theorem Verified.evidence (v : Verified version bits bytes p c cert) :
    ProgramProof.Evidence (policy p cert bits) bytes p c cert {} v.r v.f :=
  by
    refine ⟨defined v.legal, v.function, ?_⟩
    intro i
    simp only [ProgramProof.Policy.Ran, policy]
    exact ⟨_, v.realize i⟩

/-- Soundness and completeness of the original Sierra relations, in every context. -/
theorem Verified.sierra (v : Verified version bits bytes p c cert) (H : Sierra.RunContext) :
    Preserves (model bits) ((policy p cert bits).sierra p {} H) bytes v.f :=
  v.evidence.sierra H

/-- Native LIR preservation uses exactly the Sierra program verified at the backend. -/
theorem Verified.lir {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (v : Verified version bits bytes tr.target c cert) (replay : LirSierra.check l s w lh sh = .ok tr)
    (H : Sierra.RunContext) :
    Preserves (model bits) ((policy tr.target cert bits).lowered tr {} H) bytes v.f :=
  v.evidence.lowered replay H

/-- Returning machine images, including honest executions through the final RET. -/
abbrev machine (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (r : Report) (bits : Nat) :=
  (policy p cert bits).machine p c cert {} r

/-- All honest prefixes make progress. Every returning image agrees with the source. -/
theorem Verified.preserves (v : Verified version bits bytes p c cert) :
    Preserves (model bits) (machine p c cert v.r bits) bytes v.f :=
  v.evidence.preserves

/-- Both verified machines implement exactly the same unsigned addition. -/
theorem Verified.compatible {q : V1.Sierra} {d : V1.Casm} {t : Cert}
    (a : Verified version bits bytes p c cert) (b : Verified version bits bytes q d t) :
    Preserves (machine p c cert a.r bits) (machine q d t b.r bits) a.f b.f :=
  a.preserves.parallel b.preserves

/-- Select a width by comparing the whole source. The final check repeats
the legal-domain test at the type of the returned proof. -/
def width (raw : ByteArray) : Except String Nat :=
  match [8,16,32,64,128].find? (fun n => raw == text n) with
  | some n => .ok n
  | none => .error "OBL-SRC-SCOPE: expected an exact unsigned addition source"

/-- The reference route requires a matching CASM label. -/
def reference (version : Upstream) (bits : Nat) (bytes : ByteArray)
    (p : V1.Sierra) (c : V1.Casm) (cert : Cert) :
    Except String (Verified version bits bytes p c cert) :=
  if c.upstream == some version then verify version bits bytes p c cert else .error "profile"

/-- Check the original metering mode, release, and placement on the native route. -/
def native (version : Upstream) (bits : Nat) (bytes : ByteArray)
    (l s w : Lean.Json) (lh sh : String) (c : V1.Casm) (cert : Cert) :
    Except String ((tr : LirSierra.Translation) ×
      {v : Verified version bits bytes tr.target c cert //
        LirSierra.check l s w lh sh = .ok tr ∧ tr.source.upstream = version ∧
        tr.source.metered = false ∧
        ∀ H, Preserves (model bits) ((policy tr.target cert bits).lowered tr {} H) bytes v.f}) := do
  let ⟨tr, replay⟩ ← Automatic.attach (LirSierra.check l s w lh sh)
  unless c.upstream.isNone do throw "profile"
  if pin : tr.source.upstream = version ∧ tr.source.metered = false then
    let v ← verify version bits bytes tr.target c cert
    return ⟨tr, v, replay, pin.1, pin.2, v.lir replay⟩
  else throw "LIR profile"

/-- Compare the native and pinned translations through the same source meaning. -/
def paired {version : Upstream} {bits : Nat} {bytes : ByteArray}
    {p : V1.Sierra} {c : V1.Casm} {cert : Cert} (a : Verified version bits bytes p c cert)
    (q : V1.Sierra) (d : V1.Casm) (t : Cert) :
    Except String {b : Verified version bits bytes q d t //
      Preserves (machine p c cert a.r bits) (machine q d t b.r bits) a.f b.f} := do
  let b ← reference version bits bytes q d t
  return ⟨b, a.compatible b⟩

end HairyCairoChecker.Source.AddTranslation
