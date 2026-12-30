import HairyCairoChecker.Starknet.Check
import HairyCairoChecker.Starknet.Modular

/-! # Finished runs as evidence

`Certified.sound` speaks about all accepted runs. This file recognises one: `accepted` executes a
memory that some VM left behind and returns a proof that the platform accepts it, with the trace and
the outcome that it shows. `answered` adds the class theorem and gives an execution of the Sierra
program. So the premises of the theorem can be checked for a real contract, at frames that have gas.
The memory is only a witness. It may come from anywhere. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Casm
open HairyCairoSpec.Target (Layout maxGrowth)
open HairyCairoSpec.Sierra (Heap RunContext)
open HairyCairoChecker.V1.Target (Artifact widths)

/-! ## Memory -/

/-- The memory of a finished run. Cells that were not written are zero. -/
def solid (cells : Array Felt) : Memory := fun a => some (cells.getD (a % PRIME) 0)

theorem solid_total (cells : Array Felt) (a : Nat) : (solid cells a).isSome := rfl

theorem solid_field (cells : Array Felt) : FieldMemory (solid cells) := fun a => by
  simp only [solid, Nat.mod_mod]

/-! ## Execution -/

instance (i : Instruction) (s : Registers) (o : Operands) : Decidable (opcodeHolds i s o) := by
  unfold opcodeHolds; split <;> infer_instance

/-- One step without an opcode extension. -/
def next? (m : Memory) (s : Registers) : Option Registers := do
  let w ← m s.pc
  let i ← decode w.val
  let a ← addr (s.base i.dstRegister) i.off0.val
  let b ← addr (s.base i.op0Register) i.off1.val
  let dst ← m a
  let op0 ← m b
  let c ← op1Address i s op0
  let op1 ← m c
  let o : Operands := ⟨dst, op0, op1, vmRes i.opcodeExtension i.res ⟨dst, op0, op1, none⟩⟩
  let pc ← nextPc i s o
  let ap ← nextAp i s o
  if i.opcodeExtension = .stone ∧ opcodeHolds i s o then some ⟨pc, ap, nextFp i s o⟩ else none

theorem next?_sound {m : Memory} {s t : Registers} (h : next? m s = some t) : Step m s t := by
  simp only [next?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, i, hi, a, ha, b, hb, dst, hd, op0, h0, c, hc, op1, h1, pc, hpc, ap, hap, h⟩ := h
  split at h
  · rename_i ok
    cases h
    refine .mk (o := ⟨dst, op0, op1, _⟩) hw hi ?_ ha hb hd h0 hc h1 ?_ ok.2 hpc hap rfl
    · simp only [extensionHolds, ok.1]
    · simp only [ok.1, vmRes, computeRes]
  · cases h

/-- Execute until the program counter is `fin`. -/
def arrive (m : Memory) (fin : Nat) :
    Nat → (s : Registers) → Option {x : Nat × Registers // RunS m (·.pc ≠ fin) x.1 s x.2 ∧ x.2.pc = fin}
  | fuel, s =>
    if done : s.pc = fin then some ⟨(0, s), .done s, done⟩ else
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match h : next? m s with
      | none => none
      | some t => (arrive m fin fuel t).map fun ⟨(n, z), run, there⟩ =>
          ⟨(n + 1, z), .step done (next?_sound h) run, there⟩

/-! ## Rules -/

/-- The range-check rule, computed. -/
def airOk (p : Sierra) (f : SFunc) (m : Memory) (s z : Registers) : Bool :=
  match rcAbi p f with
  | none => true
  | some (cell, q) =>
    match cell.read m s, CellRef.read m z ⟨.ap, -(q : Int)⟩ with
    | some P, some Q => P.val < 2 ^ 64 && P.val ≤ Q.val && Q.val < 2 ^ 64 &&
        (List.range (Q.val - P.val)).all fun k => (m (P.val + k)).all fun v => v.val < 2 ^ 128
    | _, _ => false

theorem airOk_sound {p : Sierra} {f : SFunc} {m : Memory} {s z : Registers} (h : airOk p f m s z = true) :
    RcAir p f m s z := by
  intro cell q abi
  unfold airOk at h
  rw [abi] at h
  dsimp only at h
  split at h
  · rename_i P Q hP hQ
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    refine ⟨P, hP, h.1.1.1, fun Q' hQ' => ?_⟩
    cases hQ.symm.trans hQ'
    refine ⟨h.1.1.2, h.1.2, fun a lo hi v hv => ?_⟩
    have := h.2 (a - P.val) (by omega)
    rw [Nat.add_sub_cancel' lo, hv] at this
    simpa using this
  · cases h

private theorem cells_moved {H : Heap} (field : FieldMemory H) : ∀ (xs : List Felt) {a b : Nat},
    a % PRIME = b % PRIME → H.Cells a xs → (List.range xs.length).mapM (fun k => H (b + k)) = some xs
  | xs, a, b, same, h => by
    rw [← h.readFrom]
    congr 1
    funext k
    rw [field (b + k), field (a + k), Nat.add_mod b, Nat.add_mod a, same]

/-- One record of a segment, computed. A modular batch requires the whole segment and is handled by `imageSegment`. -/
def instanceOk (F : Trust.AirFns) (K : Trust.Kind) (H : Heap) (p : Felt) : Bool :=
  let go := fun (op : HairyCairoSpec.Sierra.Builtin) (f : List Felt → List Felt) =>
    match (List.range op.inputs).mapM (fun k => H (p.val + k)),
      (List.range op.outputs).mapM (fun k => H (p.val + op.inputs + k)) with
    | some xs, some ys => ys == f xs
    | _, _ => true
  match K with
  | .pedersen => go .pedersen F.pedersen
  | .poseidon => go .poseidon F.poseidon
  | .bitwise => go .bitwise HairyCairoSpec.Sierra.bitwiseOutputs
  | .ecOp => go .ecOp F.ecOp
  | .rc96 => (H p.val).all fun x => x.val < 2 ^ 96
  | .addMod | .mulMod => false

private theorem lifted {p base : Felt} {k : Nat} (h : p = base + Felt.ofInt k) :
    (base.val + k) % PRIME = p.val % PRIME := by
  subst h
  rw [Felt.ofInt_natCast, Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, Nat.mod_mod]

theorem instanceOk_sound {F : Trust.AirFns} {K : Trust.Kind} {H : Heap} {p : Felt} (field : FieldMemory H)
    (h : instanceOk F K H p = true) : K.Instance F H p := by
  have go : ∀ (op : HairyCairoSpec.Sierra.Builtin) (f : List Felt → List Felt),
      (match (List.range op.inputs).mapM (fun k => H (p.val + k)),
        (List.range op.outputs).mapM (fun k => H (p.val + op.inputs + k)) with
      | some xs, some ys => ys == f xs
      | _, _ => true) = true → op.Contract H p f := by
    intro op f ok xs ys ⟨lx, ly, base, k, _, at_, cx, cy⟩
    have one := cells_moved field xs (lifted at_) cx
    have two := cells_moved field ys (b := p.val + op.inputs)
      (by rw [Nat.add_mod, lifted at_, ← Nat.add_mod]) cy
    rw [lx] at one
    rw [ly] at two
    rw [one, two] at ok
    simpa using ok
  cases K
  case pedersen => exact go _ _ h
  case poseidon => exact go _ _ h
  case bitwise => exact go _ _ h
  case ecOp => exact go _ _ h
  case rc96 =>
    intro x ⟨base, k, _, at_, here⟩
    rw [field, lifted at_, ← field] at here
    simpa [instanceOk, here] using h
  all_goals cases h

/-- The records between two pointers, computed. -/
def servedOk (F : Trust.AirFns) (K : Trust.Kind) (H : Heap) (start stop : Felt) : Bool :=
  let d := (stop - start).val
  d % K.width != 0 || (List.range (d / K.width)).all fun j => instanceOk F K H (Trust.Chain K.width start j)

theorem servedOk_sound {F : Trust.AirFns} {K : Trust.Kind} {H : Heap} {start stop : Felt} (field : FieldMemory H)
    (h : servedOk F K H start stop = true) : Served F K H start stop := by
  intro c small last j lt
  have wide : 0 < K.width := by cases K <;> decide
  have d : (stop - start).val = c * K.width := by
    have same : start + Felt.ofNat' (c * K.width) - start = Felt.ofNat' (c * K.width) := by grind
    rw [last, Trust.Chain, same, Felt.val_ofNat', Nat.mod_eq_of_lt small]
  simp only [servedOk, d, Nat.mul_mod_left, Nat.mul_div_cancel _ wide, bne_self_eq_false, Bool.false_or,
    List.all_eq_true, List.mem_range] at h
  exact instanceOk_sound field (h j lt)

/-- Every segment of an entry point, computed. -/
def builtinOk (F : Trust.AirFns) (p : Sierra) (f : SFunc) (m : Memory) (builtins cells : List Felt) : Bool :=
  Trust.Kind.all.all fun K => match slot p K (f.params.map Prod.snd), slot p K f.rets with
    | some k, some r => match builtins[k]?, cells[r]? with
      | some P, some Q => servedOk F K m P Q
      | _, _ => true
    | _, _ => true

theorem builtinOk_sound {F : Trust.AirFns} {p : Sierra} {f : SFunc} {m : Memory} {builtins cells : List Felt}
    (field : FieldMemory m) (h : builtinOk F p f m builtins cells = true) : BuiltinAir F p f m builtins cells := by
  intro K k r P Q a b c d
  have := List.all_eq_true.mp h K K.mem_all
  rw [a, b] at this
  simp only [c, d] at this
  exact servedOk_sound field this

/-! ## Complete modular segments -/

/-- Read only cells explicitly present in the supplied image. The ordinary
execution may also read zeros in holes, which are not modular evidence. -/
def visible (image : Array Felt) (written : Nat → Bool) : Heap :=
  fun a => if written a then image[a]? else none

theorem visible_bounded {image : Array Felt} (size : image.size ≤ 2 ^ 64) (written : Nat → Bool) :
    Trust.Bounded (visible image written) := by
  intro a ha
  simp [visible, Array.getElem?_eq_none (xs := image) (i := a) (by omega)]

theorem visible_agrees {image : Array Felt} (size : image.size ≤ 2 ^ 64) (written : Nat → Bool) :
    Modular.Agrees (visible image written) (solid image) := by
  intro a v h
  unfold visible at h
  split at h
  · obtain ⟨idx, rfl⟩ := Array.getElem?_eq_some_iff.mp h
    have := Trust.two_pow_64_lt_PRIME
    simp [solid, Nat.mod_eq_of_lt (show a < PRIME by omega), Array.getD, idx]
  · contradiction

/-- A single execution can supply a complete bounded modular segment. Use
the chain checker when a batch extends across multiple executions. -/
def imageSegment (F : Trust.AirFns) (K : Trust.Kind) (image : Array Felt)
    (written : Nat → Bool) (a z : Felt) : Bool :=
  match K with
  | .addMod => Modular.check .add (visible image written) image.size a.val z.val
  | .mulMod => Modular.check .mul (visible image written) image.size a.val z.val
  | _ => servedOk F K (solid image) a z

theorem imageSegment_sound {F : Trust.AirFns} {K : Trust.Kind} {image : Array Felt}
    {written : Nat → Bool} {a z : Felt} (ok : imageSegment F K image written a z = true) :
    Served F K (solid image) a z := by
  have mod (k : Modular.Family)
      (valid : Modular.check k (visible image written) image.size a.val z.val = true) :
      Served F k.kind (solid image) a z := by
    have size := (Modular.check_iff.mp valid).2.1
    exact Modular.check_sound (visible_bounded size written) (visible_agrees size written)
      (solid_field image) valid F
  cases K
  case addMod => exact mod .add ok
  case mulMod => exact mod .mul ok
  all_goals exact servedOk_sound (solid_field image) ok

/-- Require both endpoints for each builtin that occurs in either signature. -/
def imageBuiltins (F : Trust.AirFns) (p : Sierra) (f : SFunc) (image : Array Felt)
    (written : Nat → Bool) (builtins cells : List Felt) : Bool :=
  Trust.Kind.all.all fun K => match slot p K (f.params.map Prod.snd), slot p K f.rets with
    | some k, some r => match builtins[k]?, cells[r]? with
      | some P, some Q => imageSegment F K image written P Q
      | _, _ => false
    | none, none => true
    | _, _ => false

theorem imageBuiltins_sound {F : Trust.AirFns} {p : Sierra} {f : SFunc} {image : Array Felt}
    {written : Nat → Bool} {builtins cells : List Felt}
    (h : imageBuiltins F p f image written builtins cells = true) :
    BuiltinAir F p f (solid image) builtins cells := by
  intro K k r P Q a b c d
  have := List.all_eq_true.mp h K K.mem_all
  rw [a, b] at this
  simp only [c, d] at this
  exact imageSegment_sound this

/-- The price table, computed. -/
def tabledOk (p : Sierra) (md : Meta) (H : RunContext) : Bool :=
  !charged p md || ((H.heap (H.limit + 1)).isSome &&
    (List.range prices.length).all fun s => H.heap (H.priceTable.val + s) == some (Felt.ofNat' (prices.getD s 0)))

theorem tabledOk_sound {p : Sierra} {md : Meta} {H : RunContext} (h : tabledOk p md H = true) : Tabled p md H := by
  intro on
  simp only [tabledOk, on, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  exact h

/-- What a reply may be, computed. -/
def dataOk {cap : Nat} (i : Frame cap) (q : Request) (data : List (List Felt)) : Bool :=
  match decode q, data with
  | some (.read ..), [[_]] | some (.blockHash _), [[_]] => true
  | some (.write ..), [] | some (.emit ..), [] | some (.message ..), [] | some (.replace _), [] => true
  | some .info, d => d = i.info
  | some (.classAt _), [[c]] => c.val < 2 ^ 251
  | some (.call ..), [d] | some (.library ..), [d] => d.length ≤ cap
  | some (.deploy ..), [[a], d] => a.val < 2 ^ 251 && d.length ≤ cap
  | _, _ => false

private theorem word_hash {c : Felt} (h : c.val < 2 ^ 251) : c = Hash.felt ⟨c.val, h⟩ := by
  apply Fin.ext
  simp only [Hash.felt, Felt.val_ofNat']
  exact (Nat.mod_eq_of_lt c.val_lt).symm

theorem dataOk_sound {cap : Nat} {i : Frame cap} {t : Trace Request Reply} {q : Request} {data : List (List Felt)}
    (h : dataOk i q data = true) : shape i t q data := by
  unfold dataOk at h
  unfold shape
  split at h <;> simp_all
  · exact ⟨_, word_hash h⟩
  · exact ⟨_, _, ⟨word_hash h.1, rfl⟩, h.2⟩

/-- The host contract on a trace, computed. -/
def conformsOk {cap : Nat} (i : Frame cap) (t : Trace Request Reply) : Bool :=
  t.all fun x => x.response.gas ≤ x.request.gas && match x.response.answer with
    | .done data => dataOk i x.request data
    | .failed reason => reason.length ≤ cap
    | .garbled => false

theorem conformsOk_sound {cap : Nat} {i : Frame cap} : ∀ {t h : Trace Request Reply},
    conformsOk i t = true → (starknet cap).Conforms i h t
  | [], _, _ => trivial
  | x :: t, h, ok => by
    simp only [conformsOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨⟨ok.1.1, ?_⟩, conformsOk_sound (by simpa only [conformsOk] using ok.2)⟩
    have here := ok.1.2
    split <;> rename_i e <;> rw [e] at here
    · exact dataOk_sound here
    · simpa using here
    · cases here

/-! ## Acceptance -/

variable {F : Trust.AirFns} {p : Sierra} {cap : Nat}

private def no {α : Type} (why : String) : Except String α := .error s!"HOST-RUN: {why}"

/-- A placement that fits. -/
def placed (F : Trust.AirFns) (p : Sierra) (b : Class Artifact) (i : Frame cap) (s : Seat) :
    Except String (PLift ((platform F p cap).fits b i s)) :=
  match he : b.find i with
  | none => no "no such entry point"
  | some e =>
    match hf : home p b.code e with
    | none => no "no such function"
    | some f =>
      match hs : p.sizesOf (f.params.map Prod.snd) with
      | .error _ => no "a parameter of unknown size"
      | .ok sizes =>
        let l := s.layout
        let code := b.code.casm.bytecode.toList.length
        if h : (l.base + code + 2 ^ 32 < 2 ^ 64 ∧ (2 ≤ l.fp ∧ l.fp < 2 ^ 63) ∧
            (l.fin < l.base ∨ l.base + code < l.fin) ∧ l.fin < 2 ^ 64 ∧ l.old < 2 ^ 64) ∧
            sizes = (callArgs s.pointers i).map List.length ∧
            (callArgs s.pointers i).flatten.length + 2 ≤ l.fp ∧
            s.pointers.data + i.calldata.val.length < PRIME then
          .ok ⟨fun _ => ⟨e, f, he, hf, ⟨h.1.1, h.1.2.1, h.1.2.2⟩, by rw [hs, h.2.1], h.2.2.1, h.2.2.2⟩⟩
        else no "the placement does not fit"

/-- What a finished run shows, with the proof that the platform accepts it. -/
abbrev Shown (F : Trust.AirFns) (p : Sierra) (b : Class Artifact) (i : Frame cap) (s : Seat) (m : Memory) :=
  {x : Trace Request Reply × Outcome × Nat // EndToEnd.Shows (platform F p cap) b i s m x.1 x.2.1 x.2.2}

/-- **Execute a finished run and check every rule of the platform.** -/
def accepted (F : Trust.AirFns) (p : Sierra) (b : Class Artifact) (i : Frame cap) (s : Seat) (cells : Array Felt) (fuel : Nat) (written : Nat → Bool := fun _ => true) :
    Except String (Shown F p b i s (solid cells)) :=
  let m := solid cells
  match away : (platform F p cap).refuses b i with
  | some (o, k) => .ok ⟨([], o, k), .refused away⟩
  | none =>
    if loaded : ((platform F p cap).cells b i s).all (fun c => m c.1 = some c.2) = true then
      match arrive m ((platform F p cap).halt s) fuel ((platform F p cap).start b i s) with
      | none => no "the run does not arrive"
      | some ⟨(n, z), run, there⟩ =>
        if short : s.layout.fp + n * maxGrowth < 2 ^ 64 then
          match found : b.find i with
          | none => no "no such entry point"
          | some e =>
            match own : home p b.code e with
            | none => no "no such function"
            | some f =>
              let back := ((stackRef (widths p f).sum).eval m z).getD []
              let H : RunContext := ⟨m, s.layout.base + b.code.casm.bytecode.toList.length⟩
              if air : airOk p f m (s.layout.start e) z = true then
                if hashes : imageBuiltins F p f cells written s.pointers.builtins back = true then
                if priced : tabledOk p b.code.md H = true then
                .ok ⟨(platform F p cap).read b i s m n z, .ran away
                  ⟨solid_total cells, fun c hc => by simpa using List.all_eq_true.mp loaded c hc, run, there,
                    solid_field cells, short, fun e' f' he hf => by
                      cases found.symm.trans he
                      cases own.symm.trans hf
                      exact ⟨airOk_sound air, imageBuiltins_sound hashes, tabledOk_sound priced⟩⟩ rfl⟩
                else no "another price table"
                else no "a bad builtin segment"
              else no "a bad range-check segment"
        else no "too many steps"
    else no "a public cell differs"

/-- What a finished run of a certified class gives. -/
structure Answered (F : Trust.AirFns) (p : Sierra) (a : Class Gas.Costs) (b : Class Artifact) (i : Frame cap)
    (x : Trace Request Reply × Outcome × Nat) : Prop where
  /-- The Sierra program has an execution with this trace and outcome. -/
  runs : Accepted F p a i x.1 x.2.1
  /-- The entry point ran. -/
  ran : Ran F p b i

/-- **A finished run of a certified class is an execution of its Sierra program.** A frame that is turned
away is refused here, because it is no run. -/
def answered (F : Trust.AirFns) {a : Class Gas.Costs} {b : Class Artifact} (h : Certified p a b) (i : Frame cap) (s : Seat)
    (cells : Array Felt) (fuel : Nat) (written : Nat → Bool := fun _ => true) : Except String
      {x : Trace Request Reply × Outcome × Nat // Answered F p a b i x} := do
  if enters : (Starknet.turned (b.find i) i).isNone = true then
    let ⟨fits⟩ ← placed F p b i s
    let ⟨x, shown⟩ ← accepted F p b i s cells fuel written
    if ok : conformsOk i x.1 = true then
      have ran : Ran F p b i :=
        ⟨Option.isNone_iff_eq_none.mp enters, s, _, _, _, _, conformsOk_sound ok, fits, shown⟩
      return ⟨x, (h.sound (conformsOk_sound ok) fits shown).2.1, ran⟩
    else no "a reply breaks the host contract"
  else no "the frame is turned away"

/-- The claim about a class for the frames that a class with fewer entry points treats alike. -/
abbrev Claim (cap : Nat) (F : Trust.AirFns) (p : Sierra) (a a' : Class Gas.Costs) (b b' : Class Artifact) : Prop :=
  HairyCairoSpec.Target.SoundOnly (starknet cap) HairyCairoSpec.Target.atMost Outcome.Settled (steps F p cap)
    (platform F p cap) (fun i : Frame cap => a.Same a' i ∧ b.Same b' i ∧ Answerable F p a' i) a' b'

/-- **The claim about a real class**, from the certificate of some of its entry points and one finished run
of them. The real class has the same code and any tables. -/
def claimed (F : Trust.AirFns) {a : Class Gas.Costs} {b : Class Artifact} (h : Certified p a b)
    (a' : Class Gas.Costs) (b' : Class Artifact) (same : a'.code = a.code ∧ b'.code = b.code)
    (i : Frame cap) (s : Seat) (cells : Array Felt) (fuel : Nat) (written : Nat → Bool := fun _ => true) : Except String
      {x : Trace Request Reply × Outcome × Nat // Accepted F p a i x.1 x.2.1 ∧ Claim cap F p a a' b b'} := do
  if alike : a'.find i = a.find i ∧ b'.find i = b.find i then
    let ⟨x, runs, ran⟩ ← answered F h i s cells fuel written
    return ⟨x, runs, h.soundWithin ⟨i, ⟨same.1, alike.1⟩, ⟨same.2, alike.2⟩, ran.same ⟨same.2, alike.2⟩⟩⟩
  else no "the real class has another entry point for this frame"

end HairyCairoChecker.V1.Starknet
