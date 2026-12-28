import HairyCairoSpec.Source.Policy
import HairyCairoChecker.LirSierra
import HairyCairoChecker.SierraCasm.AutomaticRun

/-!
# Validating a closed comparison program

The source is read from its bytes and evaluated by the source model, in the profile that the observer fixes. The
result has to equal what a total Sierra interpreter gives for the whole ABI, and the complete typed backend has to
accept the same Sierra program. A missing proof cannot be replaced by a flag or a claim of the producer.
-/

namespace HairyCairoChecker.Source.Translation

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Source HairyCairoSpec.Source.Closed

/-- The caller supplies the profile independently of the certificate. -/
def target : Profile → Upstream
  | .cairo222 => .cairo222

-- Protocol inputs for the pinned release. These are little-endian u32
-- limbs of the nominal user type IDs. Debug text is never type evidence.
private def tupleId := [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]
private def boolId := [813480306,3301943960,3129481326,2959812592,2420049613,1538456759,1268401617,52989273]

private def fields (p : V1.Sierra) (id : Nat) (tag : String) (key : List Nat) :
    Option (List Nat) := do
  let some d := p.types.lookup id | none
  let user :: args := d.args | none
  guard (d.generic == tag && (certFields user "nominal type" ["UserType"]).isOk)
  let u ← (user.getObjVal? "UserType").toOption
  guard ((u.getObjValAs? (List Nat) "id").toOption == some key)
  args.mapM fun a => do
    guard (certFields a "type argument" ["Type"]).isOk
    typeArg a

private def boolType (p : V1.Sierra) (id : Nat) : Bool :=
  match fields p id "Enum" boolId with
  | some [u, w] => u == w && fields p u "Struct" tupleId == some [] && p.typeSize id == some 1
  | _ => false

/-- One return value, either a Boolean or an ordered tuple of Booleans.
Merely having the right number of cells is insufficient. -/
def abi (p : V1.Sierra) (f : SFunc) (n : Nat) : Bool :=
  match f.rets with
  | [t] =>
    if n == 1 then boolType p t
    else match fields p t "Struct" tupleId with
      | some ts => n ≥ 2 && ts.length == n && ts.all (boolType p) && p.typeSize t == some n
      | _ => false
  | _ => false

/-- The implicit range pointer and the nominal `(uN, core::bool)` return
of an open overflowing addition. Check both operands against the result type. -/
def additionAbi (p : V1.Sierra) (f : SFunc) (bits : Nat) : Bool :=
  match f.params.map Prod.snd, f.rets with
  | [rc, x, y], [rc', pair] =>
    match fields p pair "Struct" tupleId with
    | some [z, flag] => rc == rc' && plainType p rc "RangeCheck" && p.typeSize rc == some 1 &&
        x == y && x == z && plainType p x s!"u{bits}" && p.typeSize x == some 1 &&
        boolType p flag && p.typeSize pair == some 2
    | _ => false
  | _, _ => false

/-- No host, dictionaries, builtins, external effects, or gas operations. -/
def fragment (p : V1.Sierra) : Bool :=
  p.libfuncs.all fun (_,d) => ["dup", "drop", "rename", "store_temp", "struct_construct",
    "struct_deconstruct", "enum_init", "enum_match", "const_as_immediate", "jump", "snapshot_take",
    "branch_align", "bool_not_impl", "u8_eq", "u16_eq", "u32_eq", "u64_eq", "u128_eq"].contains d.generic

/-- Exactly one ABI value, including the case of a single Boolean. -/
def encode (bs : List Bool) : List Sierra.Value :=
  [bs.map fun b => Felt.ofNat' (if b then 1 else 0)]

/-- The concrete result is calculated through the typed Core interpreter. -/
def coreResult (src : Closed.Program) : List Sierra.Value :=
  encode (src.outputs.map fun x => (x.core.eval : Bool))

theorem coreResult_eq (src : Closed.Program) : coreResult src = encode src.result := by
  simp only [coreResult, Closed.Program.result, Comparison.core_correct]

/-- Evidence is indexed by the exact inputs of all stages. -/
structure Verified (v : Profile) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert) where
  /-- Resolved source. -/
  src : Closed.Program
  /-- Unique closed function. -/
  f : SFunc
  /-- The complete checker report for these same inputs. -/
  report : Report
  /-- The original bytes were independently read and admitted. -/
  parsed : admitSource v bytes = .ok src
  /-- Version binding. -/
  pinned : t.upstream = target v
  /-- Both entry points start at offset zero. -/
  entry : p.funcs = [f] ∧ f.entry = 0 ∧ t.entries = [some 0]
  /-- Checked return ABI with no extra effects. -/
  shape : abi p f src.outputs.length = true ∧ fragment p = true ∧ c.hints = []
  /-- Automatic typing for the whole program. -/
  accepted : Automatic.check p c t {} = .ok report
  /-- Independent typed evaluation matches the original result. -/
  agrees : Automatic.evaluateClosed p {} f = .ok (encode src.result)

/-- Validate both upstream and native translations with this same function. -/
def check (v : Profile) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert) :
    Except String (Verified v bytes p c t) := do
  match h : admitSource v bytes with
  | .error e => throw e
  | .ok src =>
    if pin : t.upstream = target v then
      match hf : p.funcs with
      | [f] =>
        if he : f.entry = 0 ∧ t.entries = [some 0] then
          if shape : abi p f src.outputs.length = true ∧ fragment p = true ∧ c.hints = [] then
            match checked : Automatic.check p c t {} with
            | .error e => throw e
            | .ok r =>
              match answer : Automatic.evaluateClosed p {} f with
              | .error e => throw e
              | .ok ys =>
                if same : ys = coreResult src then
                  return ⟨src, f, r, h, pin, ⟨hf, he⟩, shape, checked,
                    by rw [answer, same, coreResult_eq]⟩
                else throw "OBL-SRC-VALUE: typed Sierra return differs from the source result"
          else throw "OBL-SRC-ABI: expected a hint-free closed Boolean translation"
        else throw "OBL-SRC-ENTRY: expected entry at zero"
      | _ => throw "OBL-SRC-ENTRY: expected exactly one function"
    else throw "OBL-SRC-PROFILE: certificate version differs from requested profile"

variable {v : Profile} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert}

/-- Observe all raw cells. A malformed tuple cannot be projected away. -/
def sourceSem (v : Profile) : Semantics Closed.Program RunContext (List Sierra.Value) where
  admissible src := src.legal v = true
  possible src _ o := o = encode src.result
  honest src _ o := o = some (encode src.result)
  honest_possible h := Option.some.inj h

/-- Here a failure is a violated primitive precondition. Totality is separately
guaranteed by a finite derivation for each admissible input. -/
def stage (returns : SFunc → RunContext → List Sierra.Value → Prop)
    (bad : SFunc → RunContext → Prop) : Semantics SFunc RunContext (List Sierra.Value) where
  admissible f := f.params = []
  possible := returns
  honest f H o := match o with
    | some vs => returns f H vs
    | none => bad f H
  honest_possible h := h

/-- Target meaning on Sierra. -/
def sierraSem (p : V1.Sierra) := stage
  (fun f H => Returns (strictMeaning p {}) H f.entry [])
  (fun f H => IllTyped (strictMeaning p {}) H f.entry [])

/-- The full observable equivalence holds for every Sierra execution context. -/
theorem Verified.sierra (e : Verified v bytes p c t) :
    Preserves (sourceSem v) (sierraSem p) e.src e.f := by
  have a := Automatic.evaluateClosed_sound e.agrees
  let empty : RunContext := ⟨fun _ => none, 0⟩
  exact ⟨⟨⟨empty⟩, (admitSource_sound e.parsed).2, fun _ => ⟨_, rfl⟩, fun _ => nofun⟩,
    (a empty).1, fun H => (a H).2.1, fun H => (a H).2.2.2,
    fun H _ eq => eq.symm ▸ (a H).2.2.1⟩

/-- The lowered program uses its own block positions and local binding store. -/
def lirSem (tr : LirSierra.Translation) := stage
  (fun f H => Core.Lir.Returns (tr.code {}) H (tr.source.layout.scope f.entry)
    (tr.source.layout.point f.entry) (Core.Lir.parameters [] []))
  (fun f H => Core.Lir.IllTyped (tr.code {}) H (tr.source.layout.scope f.entry)
    (tr.source.layout.point f.entry) (Core.Lir.parameters [] []))

/-- Source to actual placed LIR. Replay and evaluation share the exact same Sierra object. -/
theorem Verified.lir {l s w : Json} {lh sh : String} {tr : LirSierra.Translation}
    (e : Verified v bytes tr.target c t) (replay : LirSierra.check l s w lh sh = .ok tr) :
    Preserves (sourceSem v) (lirSem tr) e.src e.f := by
  refine ⟨e.sierra.source, e.sierra.legal, ?_, ?_, ?_⟩
  · intro H bad
    apply e.sierra.safe H
    simp only [lirSem, stage, LirSierra.Translation.code, LirSierra.exact_image replay] at bad
    exact Core.Lir.forward_ill bad (Core.Lir.parameters_related _ [] [])
  · intro H vs run
    apply e.sierra.reflect H vs
    simp only [lirSem, stage, LirSierra.Translation.code, LirSierra.exact_image replay] at run
    exact Core.Lir.forward run (Core.Lir.parameters_related _ [] [])
  · intro H vs eq
    exact LirSierra.backward replay (md := {}) (params := []) (args := []) (entry := e.f.entry)
      (e.sierra.realize H vs eq)

/-- Every exiting machine run satisfying the explicit backend premises has
exactly the source answer. There is no alternative for a failed precondition. -/
theorem Verified.machine (e : Verified v bytes p c t) {mem : Memory} {base : Nat} {start ret : Registers}
    (run : Automatic.Run p c t {} e.report e.f [] mem base start ret) :
    let cells := (encode e.src.result).flatten
    (stackRef cells.length).eval mem ret = some cells ∧ ret.fp = start.fp :=
  Automatic.check_closed_sound e.accepted e.agrees run

/-- A particular witness must also demonstrate execution, including the last RET.
This is a second obligation in addition to soundness for arbitrary witnesses. -/
structure Completed (v : Profile) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert)
    (image : Array Felt) (steps : Nat) extends Verified v bytes p c t where
  /-- Successful replay of the closed program. -/
  ran : Automatic.checkRun p c t {} f image steps = .ok (encode src.result)

/-- Fail closed on either a missing semantic proof or an invalid execution. -/
def complete (v : Profile) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert)
    (image : Array Felt) (steps : Nat) : Except String (Completed v bytes p c t image steps) := do
  let e ← check v bytes p c t
  match run : Automatic.checkRun p c t {} e.f image steps with
  | .error reason => throw reason
  | .ok vs =>
    if eq : vs = encode e.src.result then return ⟨e, eq ▸ run⟩
    else throw "OBL-SRC-VALUE: execution returned the wrong result"

variable {image : Array Felt} {steps : Nat}

/-- Every source outcome is realized by a real VM execution. In this language
there is exactly one source input and the surrounding heap is unobservable. -/
theorem Completed.realize (e : Completed v bytes p c t image steps)
    (H : RunContext) (vs : List Sierra.Value) (possible : (sourceSem v).possible e.src H vs) :
    ∃ ret, Automatic.Execution p c t {} e.f [] image steps vs e.report 0 ret := by
  obtain ⟨r, entry, ret, exec⟩ := Automatic.checkRun_sound e.ran
  have report := Except.ok.inj (exec.accepted.symm.trans e.accepted)
  have pc := exec.entry
  simp only [e.entry.1, e.entry.2.2, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
    Prod.mk.injEq, Option.some.injEq] at pc
  rw [show vs = encode e.src.result from possible, ← report, ← pc.2]
  exact ⟨ret, exec⟩

/-- No other valid witness can produce a different observable stack. -/
theorem Completed.unique (e : Completed v bytes p c t image steps)
    {mem : Memory} {base : Nat} {start ret : Registers}
    (run : Automatic.Run p c t {} e.report e.f [] mem base start ret) {cells : List Felt}
    (readback : (stackRef e.src.outputs.length).eval mem ret = some cells) :
    cells = (encode e.src.result).flatten := by
  have stack := (e.toVerified.machine run).1
  have size : (encode e.src.result).flatten.length = e.src.outputs.length := by
    simp [encode, Closed.Program.result]
  rw [size, readback] at stack
  exact Option.some.inj stack

/-- Observe the entire stack segment described by the ABI. The witness need not
be the image used to prove existence, nor even use the same load address. -/
def observed (p : V1.Sierra) (c : V1.Casm) (t : Cert) (r : Report) (f : SFunc) (width : Nat)
    (mem : Memory) (base : Nat) (s u : Registers) (vs : List Sierra.Value) : Prop :=
  Automatic.Run p c t {} r f [] mem base s u ∧
  ∃ cells, vs = [cells] ∧ (stackRef width).eval mem u = some cells

/-- An honest execution uses the checked image. An invalid exit or a prefix
without a continuation is a failure. A successful exit performs the final RET.
The definition does not mention a source answer or a Sierra evaluation. -/
def machineSem (p : V1.Sierra) (c : V1.Casm) (t : Cert) (r : Report)
    (width : Nat) (image : Array Felt) (steps : Nat) :
    Semantics SFunc RunContext (List Sierra.Value) :=
  let mem := Automatic.memoryAt image
  let s := Automatic.start c 0
  let live := (annotOf p c t {} r.envs).Live mem false 1 s.fp
  let done := fun f u vs => observed p c t r f width mem 1 s u vs ∧ Step mem u (Automatic.exit u)
  { admissible := fun f => p.funcs = [f] ∧ f.entry = 0 ∧ t.entries = [some 0] ∧ f.params = []
    possible := fun f _ vs => ∃ m base a u, observed p c t r f width m base a u vs
    honest := fun f _ o => match o with
      | some vs => ∃ u, RunS mem live steps s u ∧ done f u vs
      | none => ∃ n u, RunS mem live n s u ∧
          ¬ ((n = steps ∧ ∃ vs, done f u vs) ∨ (n < steps ∧ live u ∧ ∃ w, Step mem u w))
    honest_possible := by
      rintro f _ vs ⟨u, _, h, _⟩
      exact ⟨mem, 1, s, u, h⟩ }

/-- Both directions of the source contract through the VM. The arbitrary-run
direction retains the explicit backend premises in `Automatic.Run`. -/
theorem Completed.preserves (e : Completed v bytes p c t image steps) :
    Preserves (sourceSem v) (machineSem p c t e.report e.src.outputs.length image steps) e.src e.f := by
  have size : (encode e.src.result).flatten.length = e.src.outputs.length := by
    simp [encode, Closed.Program.result]
  have realized := e.realize ⟨fun _ => none, 0⟩ _ rfl
  obtain ⟨ret, exec⟩ := realized
  have result := exec.result
  rw [size] at result
  have obs : observed p c t e.report e.f e.src.outputs.length (Automatic.memoryAt image)
      1 (Automatic.start c 0) ret (encode e.src.result) :=
    ⟨exec.machine, _, by simp [encode], result⟩
  refine ⟨e.toVerified.sierra.source,
    ⟨e.entry.1, e.entry.2.1, e.entry.2.2, e.toVerified.sierra.legal⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨n, u, path, stuck⟩
    apply stuck
    rcases exec.progress path with ⟨eq, rfl, last⟩ | more
    · exact .inl ⟨eq, _, obs, last⟩
    · exact .inr more
  · rintro _ _ ⟨_, _, _, _, run, cells, rfl, readback⟩
    change [cells] = encode e.src.result
    rw [e.unique run readback]
    simp [encode]
  · intro _ vs eq
    rw [show vs = encode e.src.result from eq]
    exact ⟨ret, exec.stepsToReturn, obs, exec.last⟩

/-- Cross-compiler agreement follows from two complete checks on identical source
bytes and profile. The two programs, witnesses and step counts may all differ. -/
theorem Completed.compatible {q : V1.Sierra} {d : V1.Casm} {k : Cert}
    {other : Array Felt} {n : Nat} (left : Completed v bytes p c t image steps)
    (right : Completed v bytes q d k other n) :
    Preserves (machineSem p c t left.report left.src.outputs.length image steps)
      (machineSem q d k right.report right.src.outputs.length other n) left.f right.f := by
  have same := Except.ok.inj (left.parsed.symm.trans right.parsed)
  have h := right.preserves
  rw [← same] at h
  rw [← same]
  exact left.preserves.parallel h

end HairyCairoChecker.Source.Translation
