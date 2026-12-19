import CompiledAdd
import HairyCairoChecker.Source.Translation
import HairyCairoChecker.Sha256
import HairyCairoSpec.Source.Addition
import Lean

/-! # Translation validation for open unsigned addition

The verifier chooses the source file, unsigned width and language version.
A successful check relates every input to the same parsed Sierra and machine
code. A native translation must also replay LIR against that Sierra.
-/

namespace AddTranslation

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

private def environment (f : SFunc) (i : Input bits) :=
  Refine.Env.ofList (f.params.map Prod.fst) (args i)

private def stage (p : V1.Sierra) (returns : SFunc → Input bits → List Sierra.Value → Prop)
    (bad : SFunc → Input bits → Prop) : Semantics SFunc (Input bits) (List Sierra.Value) where
  admissible f := p.funcs = [f] ∧ f.entry = 0 ∧ Source.Translation.additionAbi p f bits
  possible := returns
  honest f i observed := match observed with
    | some vs => returns f i vs
    | none => bad f i
  honest_possible h := h

/-- All mathematical inputs in an arbitrary Sierra environment. -/
def sierra (p : V1.Sierra) (bits : Nat) (H : Sierra.RunContext) :=
  stage (bits := bits) p
    (fun f i => Returns (strictMeaning p {}) H f.entry (environment f i))
    (fun f i => IllTyped (strictMeaning p {}) H f.entry (environment f i))

/-- Soundness and completeness in the original Sierra relations. -/
theorem Verified.sierra (v : Verified version bits bytes p c cert) (H : Sierra.RunContext) :
    Preserves (model bits) (AddTranslation.sierra p bits H) bytes v.f := by
  have e := fun i => Automatic.evaluate_sound (v.value i) H
  exact ⟨defined v.legal, ⟨v.function.1, v.function.2.1, v.function.2.2.2.2⟩,
    fun i => (e i).2.2.1, fun i _ run => Addition.possible_iff.mpr ((e i).2.2.2.2 _ run),
    fun i _ h => (Addition.possible_iff.mp h).symm ▸ (e i).2.2.2.1⟩

private def store (tr : LirSierra.Translation) (f : SFunc) (i : Input bits) :=
  let g := tr.source.layout.scope f.entry
  Core.Lir.parameters (Core.Lir.names g (f.params.map Prod.fst)) (args i)

/-- Observe the actual placed blocks and scoped argument bindings. -/
def lir (tr : LirSierra.Translation) (bits : Nat) (H : Sierra.RunContext) :=
  stage (bits := bits) tr.target
    (fun f i => Core.Lir.Returns (tr.code {}) H (tr.source.layout.scope f.entry)
      (tr.source.layout.point f.entry) (store tr f i))
    (fun f i => Core.Lir.IllTyped (tr.code {}) H (tr.source.layout.scope f.entry)
      (tr.source.layout.point f.entry) (store tr f i))

/-- LIR validation is indexed by the very same Sierra as the machine proof. -/
theorem Verified.lir {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (v : Verified version bits bytes tr.target c cert) (replay : LirSierra.check l s w lh sh = .ok tr)
    (H : Sierra.RunContext) :
    Preserves (model bits) (AddTranslation.lir tr bits H) bytes v.f := by
  have a := v.sierra H
  refine ⟨a.source, a.legal, ?_, ?_, ?_⟩
  · intro i bad
    apply a.safe i
    simp only [AddTranslation.lir, stage, LirSierra.Translation.code, LirSierra.exact_image replay] at bad
    exact Core.Lir.forward_ill bad (Core.Lir.parameters_related _ (v.f.params.map Prod.fst) (args i))
  · intro i vs run
    apply a.reflect i vs
    simp only [AddTranslation.lir, stage, LirSierra.Translation.code, LirSierra.exact_image replay] at run
    exact Core.Lir.forward run (Core.Lir.parameters_related _ (v.f.params.map Prod.fst) (args i))
  · intro i vs h
    exact LirSierra.backward replay (md := {}) (params := v.f.params.map Prod.fst)
      (args := args i) (entry := v.f.entry) (a.realize i vs h)

private def observed (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (r : Report) (f : SFunc)
    (i : Input bits) (mem : Memory) (base : Nat) (s t : Registers) (vs : List Sierra.Value) : Prop :=
  Automatic.Run p c cert {} r f (args i) mem base s t ∧ vs.map List.length = [1,2] ∧
    (stackRef vs.flatten.length).eval mem t = some vs.flatten

/-- Every returning image with the backend premises is observable. The honest
execution uses a fixed hint strategy. It fails on any stuck prefix or invalid
exit. The returned observation comes from the stack before the final RET. -/
def machine (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (r : Report) (bits : Nat) :
    Semantics SFunc (Input bits) (List Sierra.Value) :=
  let mem := fun i : Input bits => Automatic.memoryAt (memory c i)
  let start := fun i : Input bits => Automatic.start c 0 (args i)
  let live := fun i => (annotOf p c cert {} r.envs).Live (mem i) false 1 (start i).fp
  let done := fun f i t vs => observed p c cert r f i (mem i) 1 (start i) t vs ∧
    Step (mem i) t (Automatic.exit t)
  { admissible := fun f => p.funcs = [f] ∧ f.entry = 0 ∧ cert.entries = [some 0] ∧
      Source.Translation.additionAbi p f bits
    possible := fun f i vs => ∃ m base s t, observed p c cert r f i m base s t vs
    honest := fun f i o => match o with
      | some vs => ∃ t, RunS (mem i) (live i) (count i) (start i) t ∧ done f i t vs
      | none => ∃ k t, RunS (mem i) (live i) k (start i) t ∧
          ¬ ((k = count i ∧ ∃ vs, done f i t vs) ∨
            (k < count i ∧ live i t ∧ ∃ u, Step (mem i) t u))
    honest_possible := by
      rintro f i vs ⟨t, _, h, _⟩
      exact ⟨mem i, 1, start i, t, h⟩ }

/-- Full observation equality, honest progress at every prefix and realization
through the final return for all pairs, including both overflow boundaries. -/
theorem Verified.preserves (v : Verified version bits bytes p c cert) :
    Preserves (model bits) (machine p c cert v.r bits) bytes v.f := by
  refine ⟨defined v.legal,
    ⟨v.function.1, v.function.2.1, v.function.2.2.1, v.function.2.2.2.2⟩, ?_, ?_, ?_⟩
  · rintro i ⟨k, t, path, stuck⟩
    have exec := v.realize i
    apply stuck
    rcases exec.progress path with ⟨eq, rfl, last⟩ | more
    · exact .inl ⟨eq, output i, ⟨exec.machine, rfl, exec.result⟩, last⟩
    · exact .inr more
  · rintro i vs ⟨_, _, _, _, run, shape, stack⟩
    have ok := (Automatic.evaluate_iff_stack (vs := vs) v.accepted (admissible v i) run
      (by rw [shape]; exact v.shape)).mpr stack
    exact Addition.possible_iff.mpr (Except.ok.inj (ok.symm.trans (v.value i)))
  · intro i vs possible
    rw [Addition.possible_iff.mp possible]
    have exec := v.realize i
    exact ⟨_, exec.stepsToReturn, ⟨exec.machine, rfl, exec.result⟩, exec.last⟩

/-- Two accepted translations of the same original bytes are interchangeable
on the whole input domain under this observation policy. -/
theorem Verified.compatible {q : V1.Sierra} {d : V1.Casm} {t : Cert}
    (a : Verified version bits bytes p c cert) (b : Verified version bits bytes q d t) :
    Preserves (machine p c cert a.r bits) (machine q d t b.r bits) a.f b.f :=
  a.preserves.parallel b.preserves

end AddTranslation

namespace AddControls

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoChecker HairyCairoChecker.V1 CompiledAdd

/-- Bind the proof-producing layout check to this artifact and compare the
constructed images with the independently generated finite witnesses. -/
def check (dir : String) (bits : Nat) (p : V1.Sierra) (c : V1.Casm)
    (cert : Cert) (f : SFunc) (r : Report) : IO (Nat × Nat) := do
  let n := 2^bits
  let wide := bits == 128
  let valid := fun c cert n wide => ValidLayout p c cert r f n wide
  let fail := fun msg => IO.userError s!"{dir} {msg}"
  unless valid c cert n wide do throw (fail "original layout rejected")
  let mut rejected := 0
  for i in [:c.bytecode.size] do
    let bad := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + 1)}
    if valid bad cert n wide then throw (fail s!"altered bytecode at {i} accepted")
    rejected := rejected + 1
  let [lo, hi] := (List.range cert.stmts.size).filter (fun i => cert.stmts[i]!.impl == "return")
    | throw (fail "expected two return sites")
  let moveRet := fun i => {cert with stmts := cert.stmts.set! i {cert.stmts[i]! with pc := 1}}
  for bad in [{cert with entries := []}, {cert with entries := [some 1]},
      {cert with codeSize := cert.codeSize + 1}, moveRet lo, moveRet hi] do
    if valid c bad n wide then throw (fail "wrong entry, code size or return PC accepted")
    rejected := rejected + 1
  let A := annotOf p c cert {} r.envs
  let some add := A.comp 0 | throw (fail "missing addition")
  -- Keep the genuine obligation at the entry and insert a second,
  -- malformed one at branch_align, which can share a PC with other sites.
  for bad in [{add with rcUses := 2}, {add with rcBase := none},
      {add with rcBase := some (⟨.ap,-5⟩,0)}, {add with rcBase := some (⟨.fp,-5⟩,1)}] do
    let altered := {A with comp := fun i => if i == 1 then some bad else A.comp i}
    if ready altered wide then throw (fail "malformed range obligation accepted")
    rejected := rejected + 1
  for (m,w) in [(n,!wide), (n+1,wide), (n-1,wide)] do
    if valid c cert m w then throw (fail "wrong arithmetic domain accepted")
    rejected := rejected + 1
  let mut compared := 0
  for (name,a,b) in [("zero",0,0), ("last",n-1,0), ("carry",n-1,1), ("largest",n-1,n-1)] do
    let x := Felt.ofNat' a
    let y := Felt.ofNat' b
    let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{dir}/{name}.json"))
    let expected ← IO.ofExcept (j.getObjValAs? (Array String) "memory")
    let count ← IO.ofExcept (j.getObjValAs? Nat "steps")
    let args ← IO.ofExcept (j.getObjValAs? (List (List String)) "args")
    let actual := image c n wide x y
    unless actual.map (fun v => toString v.val) == expected && steps n x y == count &&
        (inputs x y).map (·.map (fun v => toString v.val)) == args do
      throw (fail s!"{name} arguments, image or step count disagree")
    let vs ← IO.ofExcept (Automatic.checkRun p c cert {} f actual count (inputs x y))
    unless vs == answer n x y do throw (fail s!"{name} return disagrees")
    compared := compared + 1
  unless compared == 4 && rejected == (if wide then 35 else 36) do
    throw (fail "unexpected layout control count")
  return (compared, rejected)

end AddControls

namespace AddTranslation

open HairyCairoSpec HairyCairoSpec.Source HairyCairoSpec.Source.Addition
open HairyCairoChecker HairyCairoChecker.V1

private def native (version : Upstream) (bits : Nat) (bytes : ByteArray)
    (l s w : Lean.Json) (lh sh : String) (c : V1.Casm) (cert : Cert) :
    Except String ((tr : LirSierra.Translation) ×
      {v : Verified version bits bytes tr.target c cert //
        LirSierra.check l s w lh sh = .ok tr ∧ tr.source.upstream = version ∧
        tr.source.metered = false ∧
        ∀ H, Preserves (model bits) (lir tr bits H) bytes v.f}) := do
  let ⟨tr, replay⟩ ← Automatic.attach (LirSierra.check l s w lh sh)
  if pin : tr.source.upstream = version ∧ tr.source.metered = false then
    let v ← verify version bits bytes tr.target c cert
    return ⟨tr, v, replay, pin.1, pin.2, v.lir replay⟩
  else throw "LIR profile"

private def paired {version : Upstream} {bits : Nat} {bytes : ByteArray}
    {p : V1.Sierra} {c : V1.Casm} {cert : Cert} (a : Verified version bits bytes p c cert)
    (q : V1.Sierra) (d : V1.Casm) (t : Cert) :
    Except String {b : Verified version bits bytes q d t //
      Preserves (machine p c cert a.r bits) (machine q d t b.r bits) a.f b.f} := do
  let b ← verify version bits bytes q d t
  return ⟨b, a.compatible b⟩

-- The two packages are audited independently. Require the same axiom
-- policy in the proof harness, including imported machine constructions.
run_cmd do
  for decl in [``verify, ``native, ``paired, ``Verified.sierra, ``Verified.lir,
      ``Verified.all_runs, ``Verified.total, ``Verified.preserves, ``Verified.compatible,
      ``CompiledAdd.execute, ``CompiledAdd.execution, ``CompiledAdd.ValidLayout] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

private def reject {α : Type} (reason : String) (got : Except String α) : IO Unit := do
  match got with
  | .ok _ => throw (IO.userError s!"expected refusal {reason}")
  | .error e => unless e.startsWith reason do throw (IO.userError s!"expected {reason}, received {e}")

-- These mutations leave exactly the same machine words. Even a successful
-- typed run must be refused if the source meaning, ABI or profile changes.
private def controls (version : Upstream) (bits : Nat) (bytes : ByteArray)
    (p : V1.Sierra) (c : V1.Casm) (cert : Cert) : IO Nat := do
  let other := if version == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let changed := ((String.fromUTF8! bytes).replace "overflowing_add" "overflowing_sub").toUTF8
  reject "source or width" (verify version bits changed p c cert)
  reject "source or width" (verify version bits (bytes.push 0) p c cert)
  reject "source or width" (verify version (bits+1) bytes p c cert)
  reject "profile" (verify other bits bytes p c cert)
  reject "profile" (verify version bits bytes p {c with upstream := some other} cert)
  reject "entry or ABI" (verify version bits bytes p c {cert with entries := [some 1]})
  let [f] := p.funcs | throw (IO.userError "missing single function")
  reject "entry or ABI" (verify version bits bytes {p with funcs := [{f with rets := f.rets.reverse}]} c cert)
  -- Preserve both the layout and the payload. Only the nominal user id changes.
  for tag in ["Enum", "Struct"] do
    let types := p.types.map fun (id,d) =>
      if d.generic == tag && d.args.length == 3 then
        let fake := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [7])])]
        (id, {d with args := fake :: d.args.drop 1})
      else (id,d)
    let q := {p with types}
    let _ ← IO.ofExcept (Automatic.check q c cert {})
    reject "entry or ABI" (verify version bits bytes q c cert)
  return 9

private def read (path : String) : IO (String × Lean.Json) := do
  let bytes ← IO.FS.readBinFile path
  let some txt := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (Sha256.hexDigest bytes, ← IO.ofExcept (Lean.Json.parse txt))

private def report {version : Upstream} {bits : Nat} {bytes : ByteArray}
    {p : V1.Sierra} {c : V1.Casm} {cert : Cert}
    (v : Verified version bits bytes p c cert) (dir sh ch th : String)
    (lirFields : List (String × Lean.Json) := []) : IO Lean.Json := do
  let (n,bad) ← AddControls.check dir bits p c cert v.f v.r
  let tests ← controls version bits bytes p c cert
  return Lean.Json.mkObj ([
    ("format", .str "hc-test/source-add/v1"), ("production", .bool false),
    ("upstream", .str version.marker), ("bits", .num bits), ("function_id", .num v.f.id),
    ("source_sha256", .str (Sha256.hexDigest bytes)), ("sierra_sha256", .str sh),
    ("casm_sha256", .str ch), ("certificate_sha256", .str th),
    ("layouts_refused", .num bad), ("images", .num n), ("translations_refused", .num tests)
  ] ++ lirFields)

private def exercise (root release : String) (version : Upstream) (bits : Nat) (both : Bool) :
    IO (List Lean.Json) := do
  let dir := s!"{root}/native-{release}-u{bits}"
  let bytes ← IO.FS.readBinFile s!"{dir}/input.cairo"
  let (sh, s) ← read s!"{dir}/program.sierra.json"
  let (ch, casm) ← read s!"{dir}/program.casm.json"
  let (th, cert) ← read s!"{dir}/cert.json"
  let c ← IO.ofExcept (V1.Casm.parse casm)
  let t ← IO.ofExcept (Cert.parse cert)
  let (lh, l) ← read s!"{dir}/lir.json"
  let (wh, w) ← read s!"{dir}/lir-cert.json"
  let ⟨_, a, _⟩ ← IO.ofExcept (native version bits bytes l s w lh sh c t)
  for (x,y) in [(sh,sh),(lh,lh)] do
    reject "LIR: artifact digest mismatch" (native version bits bytes l s w x y c t)
  let row ← report a dir sh ch th [
    ("lir_sha256", .str lh), ("lir_certificate_sha256", .str wh), ("lir_refused", .num 2)]
  if !both then return [row]
  let ref := s!"{root}/upstream-{release}-u{bits}"
  unless (← IO.FS.readBinFile s!"{ref}/input.cairo") == bytes do throw (IO.userError "sources differ")
  let (qh, s) ← read s!"{ref}/program.sierra.json"
  let (dh, casm) ← read s!"{ref}/program.casm.json"
  let (kh, cert) ← read s!"{ref}/cert.json"
  let q ← IO.ofExcept (V1.Sierra.parse s)
  let d ← IO.ofExcept (V1.Casm.parse casm)
  let k ← IO.ofExcept (Cert.parse cert)
  let ⟨b,_⟩ ← IO.ofExcept (paired a q d k)
  return [row, ← report b ref qh dh kh]

end AddTranslation

/-- The caller explicitly selects which profiles also have an upstream artifact. -/
def main (args : List String) : IO Unit := do
  let [root, current, legacy] := args | throw (IO.userError "expected root and two producer selections")
  let mut rows := #[]
  for (release, version, mode) in [("2.22.0", HairyCairoChecker.V1.Upstream.cairo222, current),
      ("2.19.6", .cairo219, legacy)] do
    unless mode == "both" || mode == "native" do throw (IO.userError "expected both or native")
    for bits in [8, 16, 32, 64, 128] do
      rows := rows ++ (← AddTranslation.exercise root release version bits (mode == "both")).toArray
  IO.println (Lean.Json.arr rows).compress
