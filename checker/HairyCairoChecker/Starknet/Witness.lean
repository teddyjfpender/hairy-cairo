import HairyCairoChecker.Starknet.Check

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
open HairyCairoChecker.V1.Target (Artifact)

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

variable {p : Sierra} {cap : Nat}

private def no {α : Type} (why : String) : Except String α := .error s!"HOST-RUN: {why}"

/-- A placement that fits. -/
def placed (p : Sierra) (b : Class Artifact) (i : Frame cap) (s : Seat) :
    Except String (PLift ((platform p cap).fits b i s)) :=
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
abbrev Shown (p : Sierra) (b : Class Artifact) (i : Frame cap) (s : Seat) (m : Memory) :=
  {x : Trace Request Reply × Outcome × Nat // EndToEnd.Shows (platform p cap) b i s m x.1 x.2.1 x.2.2}

/-- **Execute a finished run and check every rule of the platform.** -/
def accepted (p : Sierra) (b : Class Artifact) (i : Frame cap) (s : Seat) (cells : Array Felt) (fuel : Nat) :
    Except String (Shown p b i s (solid cells)) :=
  let m := solid cells
  match away : (platform p cap).refuses b i with
  | some (o, k) => .ok ⟨([], o, k), .refused away⟩
  | none =>
    if loaded : ((platform p cap).cells b i s).all (fun c => m c.1 = some c.2) = true then
      match arrive m ((platform p cap).halt s) fuel ((platform p cap).start b i s) with
      | none => no "the run does not arrive"
      | some ⟨(n, z), run, there⟩ =>
        if short : s.layout.fp + n * maxGrowth < 2 ^ 64 then
          match found : b.find i with
          | none => no "no such entry point"
          | some e =>
            match own : home p b.code e with
            | none => no "no such function"
            | some f =>
              if air : airOk p f m (s.layout.start e) z = true then
                .ok ⟨(platform p cap).read b i s m n z, .ran away
                  ⟨solid_total cells, fun c hc => by simpa using List.all_eq_true.mp loaded c hc, run, there,
                    solid_field cells, short, fun e' f' he hf => by
                      cases found.symm.trans he
                      cases own.symm.trans hf
                      exact airOk_sound air⟩ rfl⟩
              else no "a bad range-check segment"
        else no "too many steps"
    else no "a public cell differs"

/-- **A finished run of a certified class is an execution of its Sierra program.** -/
def answered {a : Class Gas.Costs} {b : Class Artifact} (h : Certified p a b) (i : Frame cap) (s : Seat)
    (cells : Array Felt) (fuel : Nat) : Except String
      {x : Trace Request Reply × Outcome × Nat // Accepted p a i x.1 x.2.1 ∧ Answerable p a i} := do
  let ⟨fits⟩ ← placed p b i s
  let ⟨x, shown⟩ ← accepted p b i s cells fuel
  if ok : conformsOk i x.1 = true then
    have runs := (h.sound (conformsOk_sound ok) fits shown).2.1
    return ⟨x, runs, ⟨_, _, conformsOk_sound ok, runs⟩⟩
  else no "a reply breaks the host contract"

end HairyCairoChecker.V1.Starknet
