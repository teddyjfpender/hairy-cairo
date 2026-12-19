import CompiledField

/-! Nominal ABI and execution controls for the pinned felt_arith pair. -/

namespace FieldControls

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoChecker HairyCairoChecker.V1
open CompiledField HairyCairoSpec.Casm HairyCairoSpec.Source

-- Canonical u32 limbs of the actual nominal identifiers, identical in
-- both pinned profiles. The optional debug strings are not type evidence.
private def resultId := [3781419609,1294779531,2850182087,4225787322,3600103873,2077540448,3810641450,1056827]
private def tupleId := [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]
private def panicId := [2208749170,1797821712,129214108,2539384922,764199911,1378060934,2080739472,23743629]

private def fields (p : V1.Sierra) (id : Nat) (tag : String) (key : List Nat) : Option (List Nat) := do
  let d ← p.types.lookup id
  let user :: args := d.args | none
  guard (d.generic == tag && (certFields user "nominal type" ["UserType"]).isOk)
  let u ← (user.getObjVal? "UserType").toOption
  guard ((u.getObjValAs? (List Nat) "id").toOption == some key)
  args.mapM V1.typeArg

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
  /-- Both release identifiers match. -/
  profile : cert.upstream = version ∧ c.upstream = some version
  /-- Program-wide typing and symbolic execution evidence. -/
  proof : CompiledField.Verified p c cert md
  /-- Exact input and output types, including their nominal identifiers. -/
  nominal : abi p proof.layout.mix proof.layout.caller

/-- Require typed acceptance before using the full execution theorem. -/
def bind (version : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) :
    Except String (Bound version bytes p c cert md) := do
  if legal : bytes = FieldMix.text then
    if pin : cert.upstream = version ∧ c.upstream = some version then
      let v ← CompiledField.verify p c cert md
      if nominal : abi p v.layout.mix v.layout.caller then return ⟨legal, pin, v, nominal⟩
      else throw "nominal felt_arith signature"
    else throw "artifact profile"
  else throw "source bytes"

private def require (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw (IO.userError reason)

variable {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

private def env (f : SFunc) (w : Case) := Refine.Env.ofList (f.params.map Prod.fst) w.args

/-- Both entries in the original Sierra relations under an arbitrary execution context. -/
def sierra (program : V1.Sierra) (code : V1.Casm) (t : Cert) (m : Meta) (r : Report)
    (H : Sierra.RunContext) : Semantics (Layout program code t m r) Case (List Sierra.Value) :=
  let returns := fun (l : Layout program code t m r) w =>
    Returns (strictMeaning program m) H (l.function w).entry (env (l.function w) w)
  { admissible := fun l => abi program l.mix l.caller
    possible := returns
    honest := fun l w o => match o with
      | some vs => returns l w vs
      | none => IllTyped (strictMeaning program m) H (l.function w).entry (env (l.function w) w)
    honest_possible := fun h => h }

private theorem possible_iff (w : Case) (vs : List Sierra.Value) :
    model.possible bytes w vs ↔ vs = answer w :=
  ⟨fun h => Option.some.inj (Eq.trans (Eq.symm h) (meaning_eq w)),
    fun h => (meaning_eq w).trans (congrArg some h.symm)⟩

/-- Neither entry can be ill-typed. Every return agrees with the full source expression. -/
theorem Bound.sierra (b : Bound version bytes p c cert md) (H : Sierra.RunContext) :
    Preserves model (FieldControls.sierra p c cert md b.proof.r H) bytes b.proof.layout := by
  have e := fun w => Automatic.evaluate_sound (b.proof.value w) H
  refine ⟨defined b.legal, b.nominal, fun w => (e w).2.2.1, ?_, ?_⟩
  · exact fun w vs h => (possible_iff w vs).mpr ((e w).2.2.2.2 vs h)
  · intro w vs h
    rw [(possible_iff w vs).mp h]
    exact (e w).2.2.2.1

private def observed {r : Report} (l : Layout p c cert md r) (w : Case)
    (m : Memory) (addr : Nat) (s t : Registers) (vs : List Sierra.Value) : Prop :=
  Automatic.Run p c cert md r (l.function w) w.args m addr s t ∧ vs.map List.length = [3] ∧
    (stackRef vs.flatten.length).eval m t = some vs.flatten

/-- Possible returns admit arbitrary images satisfying the machine premises.
The honest run has a fixed initial image. A stuck prefix or missing final RET is failure. -/
def machine (program : V1.Sierra) (code : V1.Casm) (receipt : Cert) (m : Meta) (r : Report) :
    Semantics (Layout program code receipt m r) Case (List Sierra.Value) :=
  let mem := fun w => Automatic.memoryAt (image code w)
  let start := fun w : Case => Automatic.start code w.offset w.args
  let live := fun w => (annotOf program code receipt m r.envs).Live (mem w) false 1 (start w).fp
  let done := fun (l : Layout program code receipt m r) w t vs =>
    observed l w (mem w) 1 (start w) t vs ∧ Step (mem w) t (Automatic.exit t)
  { admissible := fun l => abi program l.mix l.caller
    possible := fun l w vs => ∃ a addr s t, observed l w a addr s t vs
    honest := fun l w o => match o with
      | some vs => ∃ t, RunS (mem w) (live w) w.steps (start w) t ∧ done l w t vs
      | none => ∃ k t, RunS (mem w) (live w) k (start w) t ∧
          ¬ ((k = w.steps ∧ ∃ vs, done l w t vs) ∨
            (k < w.steps ∧ live w t ∧ ∃ u, Step (mem w) t u))
    honest_possible := by
      rintro l w vs ⟨t, _, h, _⟩
      exact ⟨mem w, 1, start w, t, h⟩ }

/-- Reflection for all returning runs and an honest execution through RET for every input. -/
theorem Bound.preserves (b : Bound version bytes p c cert md) :
    Preserves model (machine p c cert md b.proof.r) bytes b.proof.layout := by
  refine ⟨defined b.legal, b.nominal, ?_, ?_, ?_⟩
  · rintro w ⟨k, t, path, stuck⟩
    have exec := b.proof.execution w
    apply stuck
    rcases exec.progress path with ⟨eq, rfl, last⟩ | more
    · exact .inl ⟨eq, answer w, ⟨exec.machine, rfl, exec.result⟩, last⟩
    · exact .inr more
  · rintro w vs ⟨_, _, _, _, run, shape, stack⟩
    have ok := (Automatic.evaluate_iff_stack (vs := vs) b.proof.accepted (b.proof.admits w)
      run (by rw [shape]; exact b.proof.shape w)).mpr stack
    exact (possible_iff w vs).mpr (Except.ok.inj (ok.symm.trans (b.proof.value w)))
  · intro w vs possible
    rw [(possible_iff w vs).mp possible]
    have exec := b.proof.execution w
    exact ⟨_, exec.stepsToReturn, ⟨exec.machine, rfl, exec.result⟩, exec.last⟩

/-- Two validated artifacts of the same source agree across the two supported profiles. -/
theorem Bound.compatible {other : Upstream} {q : V1.Sierra} {d : V1.Casm} {t : Cert} {m : Meta}
    (left : Bound version bytes p c cert md) (right : Bound other bytes q d t m) :
    Preserves (machine p c cert md left.proof.r) (machine q d t m right.proof.r)
      left.proof.layout right.proof.layout :=
  left.preserves.parallel right.preserves

private def changes (b : Bound version bytes p c cert md) : IO Nat := do
  let v := b.proof
  let reject := fun c cert => (CompiledField.layout p c cert md v.r).isOk.not
  let mut refused := 0
  for i in [:c.bytecode.size] do
    let bad := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + 1)}
    require (reject bad cert) s!"altered machine word at {i}"
    refused := refused + 1
  -- This is the same field value as -18, but the signed artifact must match.
  let rel := {c with bytecode := c.bytecode.set! 19 (Int.ofNat (PRIME - 18))}
  require (reject rel cert && reject {c with hints := [(3, ["extra"])]} cert)
    "changed encoding or injected hints"
  refused := refused + 2
  let [lo, hi] := (List.range cert.stmts.size).filter (fun i => cert.stmts[i]!.impl == "return")
    | throw (IO.userError "expected two return sites")
  let move := fun i => {cert with stmts := cert.stmts.set! i {cert.stmts[i]! with pc := 1}}
  for bad in [{cert with entries := [some 14, some 0]}, {cert with entries := [some 0]},
      {cert with codeSize := 20}, move lo, move hi] do
    require (reject c bad) "wrong entry, code length or RET"
    refused := refused + 1
  let mix := v.layout.mix
  let caller := v.layout.caller
  let [r] := mix.rets | throw (IO.userError "expected one return type")
  let some [ok, fail] := fields p r "Enum" resultId | throw (IO.userError "result")
  let some [marker, _] := fields p fail "Struct" tupleId | throw (IO.userError "panic")
  -- Keep all members and sizes while changing only a nominal ID.
  let fake := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [1])])]
  for n in [r, ok, fail, marker] do
    let types := p.types.map fun (i, d) =>
      (i, if n == i then {d with args := fake :: d.args.drop 1} else d)
    require (!abi {p with types} mix caller) s!"changed nominal type at {n}"
    refused := refused + 1
  require (!abi p mix {caller with rets := [ok]} && !abi p {mix with params := []} caller)
    "changed entry signature"
  let other := if version == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  for (program, receipt) in [({c with upstream := none}, cert), ({c with upstream := some other}, cert),
      (c, {cert with upstream := other})] do
    let .error "artifact profile" := bind version bytes p program receipt md
      | throw (IO.userError "profile control failed")
    refused := refused + 1
  for bad in [bytes.push 0, bytes.extract 0 (bytes.size - 1), bytes.set! 0 32] do
    let .error "source bytes" := bind version bad p c cert md
      | throw (IO.userError "accepted changed source")
    refused := refused + 1
  return refused + 2

/-- Open cases in replay order, followed by the unmodified closed caller. -/
def samples : List Case :=
  let top := Felt.ofInt (-1)
  [.mix 0 0, .mix 1 0, .mix 0 1, .mix 1 1, .mix top 0, .mix 0 top, .mix top top,
   .mix (Felt.ofNat' (PRIME/2)) (Felt.ofNat' (PRIME/3)), .mix 1234567 89, .caller]

/-- Run the independent executable checker on concrete images and mutate
every non-code cell, both counts and the final image extent. -/
def check (b : Bound version bytes p c cert md) (observation : Lean.Json) : IO (Nat × Nat) := do
  let expected ← IO.ofExcept (observation.getObjValAs? (List String) "values")
  let status ← IO.ofExcept (observation.getObjValAs? String "status")
  let resources ← IO.ofExcept (observation.getObjVal? "resources")
  let count ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let length ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  require (status == "success" && count == Case.caller.steps + 1 && length == c.bytecode.size &&
    expected == [toString (quotient 1234567 89).val]) "pinned closed observation"
  let mut refused ← changes b
  let mut checked := 0
  for w in samples do
    let f := b.proof.layout.function w
    let run := fun img steps => V1.Automatic.checkRun p c cert md f img steps w.args
    let img := image c w
    let vs ← IO.ofExcept (run img w.steps)
    require (vs == answer w && img.size == w.final.ap) s!"incorrect frame at {w.offset}"
    let [[tag, pad, q]] := vs | throw (IO.userError "return shape")
    let (a, d) := w.pair
    require (tag == 0 && pad == 0 &&
      q.val * 7 % PRIME == (a.val * d.val + a.val + PRIME - d.val) % PRIME) "quotient law"
    checked := checked + 1
    for i in [1 + c.bytecode.size:img.size] do
      let altered := img.set! i (img[i]! + 1)
      require (!(run altered w.steps).isOk) s!"accepted changed cell {i} at entry {w.offset}"
      refused := refused + 1
    for (data, k) in [(img, w.steps - 1), (img, w.steps + 1), (img.extract 0 (img.size - 1), w.steps)] do
      require (!(run data k).isOk) "accepted wrong count or truncated frame"
      refused := refused + 1
  require (checked == 10 && refused == 202) s!"coverage changed to {checked}/{refused}"
  return (checked, refused)

end FieldControls
