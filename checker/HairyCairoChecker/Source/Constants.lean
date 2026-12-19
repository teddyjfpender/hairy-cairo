import HairyCairoChecker.Source.ProgramProof

/-! # Exact-source proof of the legacy constant pair

A single closed call returns a felt and a bytes31 in one tuple. The source
model uses the mathematical residue. The execution witness takes its values
from the signed immediates of the actual code, independently of that model.
-/

namespace HairyCairoChecker.Source.Constants

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoChecker.V1 ProgramProof

/-- The current release requires attributes on both extern declarations. -/
def text (v : Upstream) : ByteArray :=
  let external := "ex" ++ "tern fn "
  let attr := if v == .cairo222 then "#[allow(extern_outside_corelib)]\n" else ""
  (attr ++ external ++ "felt252_const<const VAL: felt252>() -> felt252 nopanic;\n" ++
    attr ++ external ++ "bytes31_const<const VAL: felt252>() -> bytes31 nopanic;\n\n" ++
    "fn main() -> (felt252, bytes31) {\n" ++
    "    (felt252_const::<-11>(), bytes31_const::<0x89abcdef>())\n}\n").toUTF8

/-- The only admissible call has zero argument cells. -/
def args (_ : Unit) : List Sierra.Value := []

/-- Signed reduction in the first field and an unsigned 248-bit integer in the second. -/
def result (_ : Unit) : List Sierra.Value := [[Felt.ofNat' (PRIME - 11), Felt.ofNat' 0x89abcdef]]

theorem canonical : (result ()).flatten.map Fin.val = [PRIME - 11, 0x89abcdef] ∧
    0x89abcdef < 2^248 := by decide

/-- A closed, deterministic source semantics with no exceptional case. -/
def model (v : Upstream) : Semantics ByteArray Unit (List Sierra.Value) where
  admissible raw := raw = text v
  possible _ i vs := vs = result i
  honest _ i o := o = some (result i)
  honest_possible h := Option.some.inj h

private def abi (p : V1.Sierra) (f : SFunc) : Bool := Id.run do
  let [pair] := f.rets | return false
  let some [a, b] := fields p pair "Struct" tupleId | return false
  return f.params.isEmpty && V1.plainType p a "felt252" && V1.plainType p b "bytes31" &&
    [a, b, pair].mapM p.typeSize == some [1, 1, 2]

private def emit (n : Int) : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.imm n), true⟩

/-- Unique entry and the two stores followed by a return, with no hints. -/
structure Layout (p : V1.Sierra) (c : V1.Casm) (t : Cert) where
  /-- The actual function in the translated artifact. -/
  main : SFunc
  /-- Exclude hidden additional functions. -/
  funcs : p.funcs = [main]
  /-- The statement and code offsets are both zero. -/
  entry : main.entry = 0 ∧ t.entries = [some 0]
  /-- Both immediate words are checked with their signs. -/
  machine : c.bytecode.toList = wordsOf [emit (-11), emit 2309737967, retInstr] ∧ c.hints = []

/-- Two return sentinels at the final AP and two cells read from the actual code. -/
def image (c : V1.Casm) : Array Felt :=
  let words := c.bytecode.map Felt.ofInt
  #[0] ++ words ++ #[10, 10, words[1]?.getD 0, words[3]?.getD 0]

/-- Full return observation with no projection. -/
def policy (v : Upstream) (p : V1.Sierra) (c : V1.Casm) (t : Cert) :
    Policy Unit (Layout p c t) where
  source := model v
  args := args
  result := result
  exactResult _ _ := Iff.rfl
  image code _ := image code
  steps _ := 2
  offset _ := 0
  function l _ := l.main
  nominal l := abi p l.main

/-- Execution, source binding and nominal ABI of the selected artifact. -/
structure Bound (v : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) where
  /-- Pinned reference or verified metered placed blocks. -/
  profile : t.upstream = v ∧ Release v p c
  /-- Exact code and entry. -/
  layout : Layout p c t
  /-- Whole-program typed report. -/
  report : Report
  /-- Concrete run through RET for the complete input domain. -/
  evidence : Evidence (policy v p c t) raw p c t md report layout

/-- Construct the proof only after replaying the actual artifact. -/
def validate (v : Upstream) (raw : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) (release : Release v p c) :
    Except String (Bound v raw p c t md) := do
  let ⟨legal⟩ ← verify (raw = text v) "source bytes"
  let ⟨pin⟩ ← verify (t.upstream = v) "artifact profile"
  match fs : p.funcs with
  | [f] =>
    let ⟨entry⟩ ← verify (f.entry = 0 ∧ t.entries = [some 0]) "entry point"
    let ⟨code⟩ ← verify (c.bytecode.toList = wordsOf [emit (-11), emit 2309737967, retInstr] ∧
      c.hints = []) "machine code or hints"
    let ⟨nominal⟩ ← verify (abi p f) "nominal signature"
    let l : Layout p c t := ⟨f, fs, entry, code⟩
    let ⟨r, accepted⟩ ← Automatic.attach (Automatic.check p c t md)
    let ⟨ran⟩ ← (policy v p c t).replay l () accepted (by
      intro e h
      rw [fs, entry.2] at h
      simpa [policy, l] using h)
    have defined : Defined (model v) raw :=
      ⟨⟨()⟩, legal, fun _ => ⟨_, rfl⟩, fun _ h => Option.some_ne_none _ (Eq.symm h)⟩
    return ⟨⟨pin, release⟩, l, r, defined, nominal, fun i => by cases i; exact ran⟩
  | _ => throw "function count"

variable {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm}
  {cert : Cert} {md : Meta}

/-- Check reference CASM for the verifier-selected profile. -/
def bind (v : Upstream) (raw : ByteArray) (program : V1.Sierra)
    (code : V1.Casm) (receipt : Cert) (metadata : Meta) :
    Except String (Bound v raw program code receipt metadata) :=
  if label : code.upstream = some v then validate v raw program code receipt metadata (.pinned label)
  else .error "artifact profile"

/-- Check a native translation only with the identical, metered LIR replay. -/
def bindNative (v : Upstream) (raw : ByteArray) (code : V1.Casm)
    (receipt : Cert) (metadata : Meta) {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (checked : LirSierra.check l s w lh sh = .ok tr) :
    Except String (Bound v raw tr.target code receipt metadata) :=
  if pin : tr.source.upstream = v ∧ tr.source.metered = true ∧ code.upstream = none then
    validate v raw tr.target code receipt metadata (.placed checked rfl pin.1 pin.2.1 pin.2.2)
  else .error "artifact profile"

/-- The native target must realize the very same source as the pinned translation.
The proof also covers the placed LIR at the single entry, under every execution context. -/
def paired (ref : Bound version bytes p c cert md)
    {l s k : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (h : LirSierra.check l s k lh sh = .ok tr) (code : V1.Casm) (receipt : Cert) (m : Meta) :
    let q := policy version tr.target code receipt
    Except String {b : Bound version bytes tr.target code receipt m //
      (∀ H, Preserves (model version) (q.lowered tr m H) bytes b.layout) ∧
      Preserves ((policy version p c cert).machine p c cert md ref.report)
        (q.machine tr.target code receipt m b.report) ref.layout b.layout} := do
  let b ← bindNative version bytes code receipt m h
  return ⟨b, b.evidence.lowered h, ref.evidence.preserves.parallel b.evidence.preserves⟩

end HairyCairoChecker.Source.Constants
