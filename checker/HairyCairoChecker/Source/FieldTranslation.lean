import HairyCairoChecker.Source.CompiledField
import HairyCairoChecker.Source.ProgramProof

/-!
# Validating `felt_arith`

The ABI, the policy and the checks for the field file with two entries. `CompiledField` has the runs of
the machine. An accepted artifact runs both entries as the source model says, for all field elements.
-/

namespace HairyCairoChecker.Source.FieldTranslation

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoChecker HairyCairoChecker.V1
open CompiledField HairyCairoChecker.Source.ProgramProof HairyCairoSpec.Source

/-- Canonical limbs of the nominal result identifier. -/
def resultId := [3781419609,1294779531,2850182087,4225787322,3600103873,2077540448,3810641450,1056827]
private def panicId := [2208749170,1797821712,129214108,2539384922,764199911,1378060934,2080739472,23743629]

/-- Both returns have the nominal PanicResult for a single felt252.
Check both arms and the identity of the two input field types. -/
def abi (p : V1.Sierra) (mix caller : SFunc) : Bool := Id.run do
  let [x, y] := mix.params.map Prod.snd | return false
  let [r] := mix.rets | return false
  let some [ok, fail] := fields p r "Enum" resultId | return false
  let some [marker, array] := fields p fail "Struct" tupleId | return false
  let some d := p.types.lookup array | return false
  return caller.params.isEmpty && caller.rets == [r] && x == y && V1.plainType p x "felt252" &&
    fields p ok "Struct" tupleId == some [x] && fields p marker "Struct" panicId == some [] &&
    d.generic == "Array" && d.args.mapM V1.typeArg == some [x] &&
    [x, ok, marker, array, fail, r].mapM p.typeSize == some [1, 1, 0, 2, 2, 3]

/-- The verifier selects the profile independently of the parsed artifacts. -/
structure Bound (version : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) where
  /-- Exact original file. -/
  legal : bytes = FieldMix.text
  /-- The certificate and independent release evidence agree. -/
  profile : cert.upstream = version ∧ Release version p c
  /-- Program-wide typing and symbolic execution evidence. -/
  proof : CompiledField.Verified p c cert md
  /-- Exact input and output types, including their nominal identifiers. -/
  nominal : abi p proof.layout.mix proof.layout.caller

/-- Check the original program using independently established release evidence. -/
def validate (version : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (cert : Cert) (md : Meta) (release : Release version p c) :
    Except String (Bound version bytes p c cert md) := do
  if legal : bytes = FieldMix.text then
    if pin : cert.upstream = version then
      let v ← CompiledField.verify p c cert md
      if nominal : abi p v.layout.mix v.layout.caller then return ⟨legal, ⟨pin, release⟩, v, nominal⟩
      else throw "nominal felt_arith signature"
    else throw "artifact profile"
  else throw "source bytes"

/-- The pinned route requires the explicit reference label on the actual CASM. -/
def bind (version : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) :
    Except String (Bound version bytes p c cert md) :=
  if label : c.upstream = some version then validate version bytes p c cert md (.pinned label)
  else .error "artifact profile"

/-- The native route cannot consume a label from a pinned artifact. -/
def bindNative (version : Upstream) (bytes : ByteArray) (c : V1.Casm) (cert : Cert) (md : Meta)
    {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (checked : LirSierra.check l s w lh sh = .ok tr) :
    Except String (Bound version bytes tr.target c cert md) :=
  if pin : tr.source.upstream = version ∧ tr.source.metered = true ∧ c.upstream = none then
    validate version bytes tr.target c cert md (.placed checked rfl pin.1 pin.2.1 pin.2.2)
  else .error "artifact profile"

variable {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

theorem possible_iff (w : Case) (vs : List Sierra.Value) :
    model.possible bytes w vs ↔ vs = answer w :=
  ⟨fun h => Option.some.inj (Eq.trans (Eq.symm h) (meaning_eq w)),
    fun h => (meaning_eq w).trans (congrArg some h.symm)⟩

/-- Instantiation of the common proof with the symbolic field layout. -/
def policy (program : V1.Sierra) (code : V1.Casm) (t : Cert) (m : Meta) (r : Report) :
    Policy Case (Layout program code t m r) where
  source := model
  args := Case.args
  result := answer
  exactResult := possible_iff
  image := image
  steps := Case.steps
  offset := Case.offset
  function := Layout.function
  nominal l := abi program l.mix l.caller

theorem Bound.evidence (b : Bound version bytes p c cert md) :
    Evidence (policy p c cert md b.proof.r) bytes p c cert md b.proof.r b.proof.layout :=
  ⟨defined b.legal, b.nominal, fun w => ⟨_, b.proof.execution w⟩⟩

/-- Both entries in Sierra, in every execution context. -/
theorem Bound.sierra (b : Bound version bytes p c cert md) (H : Sierra.RunContext) :
    Preserves model ((policy p c cert md b.proof.r).sierra p md H) bytes b.proof.layout :=
  b.evidence.sierra H

/-- Native placed LIR for the same typed program. -/
abbrev lowered (tr : LirSierra.Translation) (code : V1.Casm) (t : Cert) (m : Meta) (r : Report)
    (H : Sierra.RunContext) := (policy tr.target code t m r).lowered tr m H

/-- Transfer totality, safety and exact results across replay of the native LIR. -/
theorem Bound.lowered {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (b : Bound version bytes tr.target c cert md) (replay : LirSierra.check l s k lh sh = .ok tr)
    (H : Sierra.RunContext) :
    Preserves model (FieldTranslation.lowered tr c cert md b.proof.r H) bytes b.proof.layout :=
  b.evidence.lowered replay H

/-- Complete three-cell return and execution through the final RET. -/
abbrev machine (program : V1.Sierra) (code : V1.Casm) (t : Cert) (m : Meta) (r : Report) :=
  (policy program code t m r).machine program code t m r

/-- Every field input, every admitted returning image and a constructive honest run. -/
theorem Bound.preserves (b : Bound version bytes p c cert md) :
    Preserves model (machine p c cert md b.proof.r) bytes b.proof.layout :=
  b.evidence.preserves

/-- Two validated artifacts of the same source agree. -/
theorem Bound.compatible {other : Upstream} {q : V1.Sierra} {d : V1.Casm} {t : Cert} {m : Meta}
    (left : Bound version bytes p c cert md) (right : Bound other bytes q d t m) :
    Preserves (machine p c cert md left.proof.r) (machine q d t m right.proof.r)
      left.proof.layout right.proof.layout :=
  left.preserves.parallel right.preserves

open Lean (Json)

/-- Pair the native proof for the same metered source with the checked reference translation. -/
def paired {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert}
    {md : Meta} (ref : Bound version bytes p c cert md)
    {l s k : Json} {lh sh : String} {tr : LirSierra.Translation}
    (h : LirSierra.check l s k lh sh = .ok tr) (d : V1.Casm) (t : Cert) (m : Meta) :
    Except String {b : Bound version bytes tr.target d t m //
      (∀ H, Preserves CompiledField.model (lowered tr d t m b.proof.r H) bytes b.proof.layout) ∧
      Preserves (machine p c cert md ref.proof.r) (machine tr.target d t m b.proof.r)
        ref.proof.layout b.proof.layout} := do
  let b ← bindNative version bytes d t m h
  return ⟨b, b.lowered h, ref.compatible b⟩

end HairyCairoChecker.Source.FieldTranslation
