import HairyCairoChecker.SierraCasm.Automatic

/-! # Constructive verification of an actual machine execution

The witness supplies a finite memory image, a step count and any input values.
The checker computes the registers itself, proving each VM step, the exact
backend premises and the last RET into the two sentinel pointers.
-/

namespace HairyCairoChecker.V1.Automatic

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- Total write-once memory. The image includes address zero. -/
def memoryAt (image : Array Felt) : Memory := fun a => some (image[a]?.getD 0)

/-- Code starts at one, followed by the input cells and two return pointers. -/
def start (c : Casm) (e : Nat) (args : List Sierra.Value := []) : Registers :=
  let fp := c.bytecode.size + 3 + args.flatten.length
  ⟨1 + e, fp, fp⟩

theorem uniqueStep {mem : Memory} {s t u : Registers}
    (h : Step mem s t) (g : Step mem s u) : t = u := by
  cases h with
  | @mk _ _ o _ _ _ fetch dec _ dst op0 hd h0 op1 h1 res _ pc ap fp =>
    cases g with
    | @mk _ _ p _ _ _ fetch' dec' _ dst' op0' hd' h0' op1' h1' res' _ pc' ap' fp' =>
      rw [fetch] at fetch'; cases fetch'
      rw [dec] at dec'; cases dec'
      rw [dst] at dst'; cases dst'
      rw [op0] at op0'; cases op0'
      cases o; cases p
      rw [hd] at hd'; cases hd'
      rw [h0] at h0'; cases h0'
      rw [op1] at op1'; cases op1'
      rw [h1] at h1'; cases h1'
      have hr := res.trans res'.symm
      cases hr
      cases t; cases u
      rw [pc] at pc'; cases pc'
      rw [ap] at ap'; cases ap'
      cases fp.symm.trans fp'
      rfl

private instance (i : Instruction) (s : Registers) (o : Operands) :
    Decidable (opcodeHolds i s o) := by
  unfold opcodeHolds
  cases i.opcode <;> simp only <;> infer_instance

/-- Decode one base instruction and verify its successor against immutable memory. -/
def hop (mem : Memory) (s : Registers) : Option {t // Step mem s t} := do
  let ⟨w, hf⟩ ← (mem s.pc).attach
  let ⟨i, hi⟩ ← (Casm.decode w.val).attach
  if he : i.opcodeExtension = .stone then
    let ⟨d, hd⟩ ← (addr (s.base i.dstRegister) i.off0.val).attach
    let ⟨a, ha⟩ ← (addr (s.base i.op0Register) i.off1.val).attach
    let ⟨x, hx⟩ ← (mem d).attach
    let ⟨y, hy⟩ ← (mem a).attach
    let ⟨b, hb⟩ ← (op1Address i s y).attach
    let ⟨z, hz⟩ ← (mem b).attach
    let o : Operands := ⟨x, y, z, computeRes i.res y z⟩
    if ho : opcodeHolds i s o then
      let ⟨pc, hp⟩ ← (nextPc i s o).attach
      let ⟨ap, hq⟩ ← (nextAp i s o).attach
      return ⟨⟨pc, ap, nextFp i s o⟩,
        .mk (o := o) hf hi (by simp [extensionHolds, he]) hd ha hx hy hb hz
          (by simp [vmRes, he, o]) ho hp hq rfl⟩
    else none
  else none

/-- Check each program word at its actual load address. -/
def loadTest (mem : Memory) (base : Nat) (ws : List Int) : Bool :=
  (List.range ws.length).all fun k => mem (base + k) == ws[k]?.map Felt.ofInt

theorem loaded {mem : Memory} {base : Nat} {ws : List Int} (h : loadTest mem base ws) :
    Loaded mem base ws := by
  intro i hi
  have hi' := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa [List.getElem?_eq_getElem hi] using hi'

private def isReturn : Option PStmt → Bool
  | some (.ret _) => true
  | _ => false

private theorem isReturn_iff (s : Option PStmt) : isReturn s ↔ ∃ args, s = some (.ret args) := by
  cases s with
  | none => simp [isReturn]
  | some s => cases s <;> simp [isReturn]

/-- Recognize a return boundary in the certified code loaded at address one. -/
def atReturn (A : Annot) (pc : Nat) : Bool :=
  (List.range A.n).any fun i => pc == 1 + A.pcOf i && isReturn (A.stmt i)

theorem atReturn_iff (A : Annot) (pc : Nat) : atReturn A pc ↔ A.RetPc 1 pc := by
  simp [atReturn, Annot.RetPc, Annot.IsRet, List.any_eq_true, isReturn_iff, and_comm]

-- Check the entire prefix through the maximum branch consumption. A
-- missing pointer or range cell cannot use memoryAt's default zero.
private def cellsOk (image : Array Felt) (rcStart : Nat) (s : Registers) (c : Compiled) : Bool :=
  match c.rcBase with
  | none => c.rcUses == 0
  | some (cell, k) =>
    let n := k + c.rcUses.upper
    match cell.addr s, cell.read (memoryAt image) s with
    | some a, some p =>
      if 0 < a ∧ a < image.size ∧ 0 < p.val ∧ rcStart ≤ p.val ∧ p.val + n ≤ image.size then
        (List.range n).all fun j => (memoryAt image (p.val + j)).any (·.val < 2^128)
      else false
    | _, _ => false

/-- A PC can label several statements, including zero-width fragments. -/
def rangesOk (A : Annot) (image : Array Felt) (rcStart : Nat) (s : Registers) : Bool :=
  s.ap ≤ rcStart && rcStart ≤ image.size && (List.range A.n).all fun i =>
    if s.pc = 1 + A.pcOf i then (A.comp i).all (cellsOk image rcStart s) else true

private theorem rangesOk_sound {A : Annot} {image : Array Felt} {rcStart : Nat} {s : Registers}
    (ok : rangesOk A image rcStart s) (i : Nat) (c : Compiled)
    (pc : s.pc = 1 + A.pcOf i) (hi : i < A.n) (hc : A.comp i = some c) :
    RcHyp (memoryAt image) s c := by
  simp only [rangesOk, Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
  intro cell k base p hp j hj v hv
  simp only [ite_eq_left pc, hc, Option.all_some, cellsOk, base, hp] at h
  cases ha : cell.addr s with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h
    split at h
    · have hit := List.all_eq_true.mp h j (List.mem_range.mpr
        (Nat.lt_of_lt_of_le hj (Nat.add_le_add_left (c.rcUses.eval_le_upper _ _) k)))
      simpa [hv] using hit
    · contradiction

/-- A verified prefix stopping just before the requested frame returns. -/
structure Path (A : Annot) (mem : Memory) (F n : Nat) (s t : Registers) : Prop where
  /-- Exact number of live machine steps. -/
  steps : RunS mem (A.Live mem false 1 F) n s t
  /-- The next instruction is a certified return. -/
  ret : A.RetPc 1 t.pc
  /-- That return belongs to the original frame. -/
  frame : t.fp = F
  /-- AP and all applicable range checks hold at every prefix, including RET. -/
  safe : ∀ m u, RunS mem (A.Live mem false 1 F) m s u → u.ap < 2 ^ 64 ∧
    ∀ i c, u.pc = 1 + A.pcOf i → i < A.n → A.comp i = some c → RcHyp mem u c

/-- Replay against a finite image. Every allocation stays below the
range-check region beginning at rcStart, including the final prefix. -/
def replay (A : Annot) (image : Array Felt) (F rcStart : Nat) :
    (n : Nat) → (s : Registers) → Option {t // Path A (memoryAt image) F n s t}
  | 0, s =>
    if h : atReturn A s.pc ∧ s.fp = F ∧ s.ap < 2 ^ 64 ∧ rangesOk A image rcStart s then
      let ret := (atReturn_iff A _).mp h.1
      some ⟨s, .done s, ret, h.2.1, by
        intro m u r
        cases r with
        | done => exact ⟨h.2.2.1, rangesOk_sound h.2.2.2⟩
        | step live => exact False.elim (live.2 ⟨ret, h.2.1⟩)⟩
    else none
  | n + 1, s => do
    if h : 1 ≤ s.pc ∧ s.pc < 1 + A.pcOf A.n ∧ ¬ (atReturn A s.pc ∧ s.fp = F) ∧
        s.ap < 2 ^ 64 ∧ rangesOk A image rcStart s then
      let ⟨u, step⟩ ← hop (memoryAt image) s
      let ⟨t, path⟩ ← replay A image F rcStart n u
      have live : A.Live (memoryAt image) false 1 F s :=
        ⟨.inl ⟨h.1, h.2.1⟩, fun ⟨hr, hf⟩ => h.2.2.1 ⟨(atReturn_iff _ _).mpr hr, hf⟩⟩
      return ⟨t, .step live step path.steps, path.ret, path.frame, by
        intro m v r
        cases r with
        | done => exact ⟨h.2.2.2.1, rangesOk_sound h.2.2.2.2⟩
        | step _ hs rest =>
          cases uniqueStep step hs
          exact path.safe _ _ rest⟩
    else none

/-- Look up the certified entry paired with the specified function. -/
def entryOf (p : Sierra) (cert : Cert) (f : SFunc) :
    Option {e // (f, some e) ∈ p.funcs.zip cert.entries} := do
  let ⟨(g, some e), hm⟩ ← (p.funcs.zip cert.entries).attach.find? (fun a => a.val.1.id == f.id)
    | none
  letI : Decidable (g = f) := by
    cases g; cases f; simp only [SFunc.mk.injEq]; infer_instance
  if h : g = f then return ⟨e, h ▸ hm⟩
  else none

/-- Once the top-level RET executes, both saved pointers equal the final allocation pointer. -/
def exit (t : Registers) : Registers := ⟨t.ap, t.ap, t.ap⟩

/-- Everything needed to use a concrete trace with the backend proof, including
the literal VM execution of the top-level RET. -/
structure Execution (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (args : List Sierra.Value) (image : Array Felt) (steps : Nat) (vs : List Sierra.Value) (r : Report) (e : Nat)
    (t : Registers) : Prop where
  /-- Whole-program semantic and backend acceptance. -/
  accepted : check p c cert md = .ok r
  /-- Actual deterministic evaluation of the selected function on the supplied typed inputs. -/
  evaluated : evaluate p md f args = .ok vs
  /-- Certified entry at the observed offset. -/
  entry : (f, some e) ∈ p.funcs.zip cert.entries
  /-- The complete backend assumptions, discharged by the witness. -/
  machine : Run p c cert md r f args (memoryAt image) 1 (start c e args) t
  /-- Exact number of executed instructions before RET, with no helper PCs. -/
  stepsToReturn : RunS (memoryAt image)
    ((annotOf p c cert md r.envs).Live (memoryAt image) false 1 (start c e args).fp) steps (start c e args) t
  /-- The observed stack contents follow from the backend proof. -/
  result : (stackRef vs.flatten.length).eval (memoryAt image) t = some vs.flatten
  /-- Actual final instruction. -/
  ret : Loaded (memoryAt image) t.pc retInstr.words
  /-- Saved frame pointer. -/
  savedFrame : memoryAt image (t.fp - 2) = some (Felt.ofNat' t.ap)
  /-- Saved return address. -/
  savedPc : memoryAt image (t.fp - 1) = some (Felt.ofNat' t.ap)
  /-- Final VM step restores both pointers. -/
  last : Step (memoryAt image) t (exit t)

/-- Common machine evidence. A return policy separately checks semantic typing. -/
structure Machine (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (args : List Sierra.Value) (image : Array Felt) (steps : Nat) (r : Report) (e : Nat)
    (t : Registers) : Prop where
  /-- Entry paired with this exact function. -/
  entry : (f, some e) ∈ p.funcs.zip cert.entries
  /-- Every obligation of the backend simulation. -/
  run : Run p c cert md r f args (memoryAt image) 1 (start c e args) t
  /-- Machine path with the advertised step count. -/
  path : RunS (memoryAt image)
    ((annotOf p c cert md r.envs).Live (memoryAt image) false 1 (start c e args).fp) steps (start c e args) t
  /-- Actual return instruction. -/
  ret : Loaded (memoryAt image) t.pc retInstr.words
  /-- Caller frame sentinel. -/
  frame : memoryAt image (t.fp - 2) = some (Felt.ofNat' t.ap)
  /-- Caller PC sentinel. -/
  pc : memoryAt image (t.fp - 1) = some (Felt.ofNat' t.ap)
  /-- Last instruction restores both pointers. -/
  last : Step (memoryAt image) t (exit t)

/-- Construct the common machine premises without guessing the return value. -/
def machineRun (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (image : Array Felt) (steps : Nat) (args : List Sierra.Value) (r : Report) :
    Except String {et : Nat × Registers // Machine p c cert md f args image steps r et.1 et.2} := do
  let some ⟨e, he⟩ := entryOf p cert f | throw "OBL-AUTO-RUN: missing function entry"
  let A := annotOf p c cert md r.envs
  let mem := memoryAt image
  let s := start c e args
  if hp : loadTest mem 1 c.bytecode.toList ∧ 1 + c.bytecode.size < 2 ^ 64 ∧
      (paramCells args.flatten.length).eval mem s = some args.flatten then
    let some ⟨t, path⟩ := replay A image s.fp ((image[s.fp-1]?).getD 0).val steps s
      | throw "OBL-AUTO-RUN: invalid machine execution or step count (including range checks)"
    let some ⟨u, last⟩ := hop mem t | throw "OBL-AUTO-RUN: invalid return step"
    if ht : loadTest mem t.pc retInstr.words ∧ mem (t.fp - 2) = some (Felt.ofNat' t.ap) ∧
        mem (t.fp - 1) = some (Felt.ofNat' t.ap) ∧ u = exit t then
      have machine : Run p c cert md r f args mem 1 s t :=
        ⟨⟨e, he, rfl⟩, loaded hp.1, hp.2.1, fun _ => rfl, rfl, hp.2.2, path.ret, path.frame,
          false, steps, path.steps, fun m u run => (path.safe m u run).1,
          fun m u i comp run => (path.safe m u run).2 i comp⟩
      return ⟨(e,t), he, machine, path.steps, loaded ht.1, ht.2.1, ht.2.2.1, ht.2.2.2 ▸ last⟩
    else throw "OBL-AUTO-RUN: invalid top-level RET or sentinel pointers"
  else throw "OBL-AUTO-RUN: load, code bound or argument mismatch"

private def verified (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (image : Array Felt) (steps : Nat) (args : List Sierra.Value) :
    Except String {vs // ∃ r e t, Execution p c cert md f args image steps vs r e t} := do
  let ⟨r, h⟩ ← attach (check p c cert md)
  let ⟨vs, out⟩ ← attach (evaluate p md f args)
  let ⟨(e,t),w⟩ ← machineRun p c cert md f image steps args r
  return ⟨vs, r, e, t, h, out, w.entry, w.run, w.path, (check_evaluated_sound h out w.run).1,
    w.ret, w.frame, w.pc, w.last⟩

/-- Replay the supplied finite witness through the whole-program proof and machine semantics.
The count excludes the top-level RET, which is verified separately. -/
def checkRun (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (memory : Array Felt) (steps : Nat) (args : List Sierra.Value := []) : Except String (List Sierra.Value) :=
  (verified p c cert md f memory steps args).map (·.val)

/-- A successful replay has an actual CASM execution. No machine-side hypotheses remain. -/
theorem checkRun_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc}
    {memory : Array Felt} {steps : Nat} {args vs : List Sierra.Value}
    (h : checkRun p c cert md f memory steps args = .ok vs) :
    ∃ r e t, Execution p c cert md f args memory steps vs r e t :=
  evidence (a := vs) (verified p c cert md f memory steps args) h

private theorem advances {mem : Memory} {inside : Registers → Prop} {n : Nat} {s t : Registers}
    (path : RunS mem inside n s t) (stop : ¬ inside t) :
    ∀ {m u}, RunS mem inside m s u →
      (m = n ∧ u = t) ∨ (m < n ∧ inside u ∧ ∃ v, Step mem u v) := by
  induction path with
  | done =>
    intro m u r
    cases r with
    | done => exact .inl ⟨rfl, rfl⟩
    | step live => exact (stop live).elim
  | step live step _ ih =>
    intro m u r
    cases r with
    | done => exact .inr ⟨Nat.zero_lt_succ _, live, _, step⟩
    | step _ other rest =>
      cases uniqueStep step other
      rcases ih stop rest with ⟨rfl, eq⟩ | ⟨lt, next⟩
      · exact .inl ⟨rfl, eq⟩
      · exact .inr ⟨Nat.succ_lt_succ lt, next⟩

/-- On the verified memory, every prefix is either at the final RET with the exit
step enabled, or strictly shorter than the verified path with another legal step. -/
theorem Execution.progress {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc}
    {image : Array Felt} {steps : Nat} {args vs : List Sierra.Value} {r : Report} {e : Nat}
    {t : Registers} (h : Execution p c cert md f args image steps vs r e t)
    {m : Nat} {u : Registers} :
    let mem := memoryAt image
    let live := (annotOf p c cert md r.envs).Live mem false 1 (start c e args).fp
    RunS mem live m (start c e args) u →
      (m = steps ∧ u = t ∧ Step mem u (exit t)) ∨ (m < steps ∧ live u ∧ ∃ v, Step mem u v) := by
  intro mem live path
  have stop : ¬ live t := fun hl => hl.2 ⟨h.machine.ret, h.machine.fp⟩
  rcases advances h.stepsToReturn stop path with ⟨eq, rfl⟩ | more
  · exact .inl ⟨eq, rfl, h.last⟩
  · exact .inr more

theorem finish {mem : Memory} {inside : Registers → Prop} {n : Nat} {s t u : Registers}
    (path : RunS mem inside n s t) (last : Step mem t u) :
    HairyCairoSpec.Casm.Run mem (n + 1) s u := by
  induction path with
  | done => exact .step last (.refl _)
  | step _ hs _ ih => exact .step hs (ih last)

/-- The complete run, including RET, and the unique Sierra return hold simultaneously.
The stack observation is made in the returning frame, before RET restores the pointers. -/
theorem checkRun_total {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc}
    {memory : Array Felt} {steps : Nat} {args vs : List Sierra.Value}
    (h : checkRun p c cert md f memory steps args = .ok vs) :
    let V := Refine.Env.ofList (f.params.map (·.1)) args
    ∃ e t, (f, some e) ∈ p.funcs.zip cert.entries ∧
      HairyCairoSpec.Casm.Run (memoryAt memory) (steps + 1) (start c e args) (exit t) ∧
      (stackRef vs.flatten.length).eval (memoryAt memory) t = some vs.flatten ∧
      ∀ H, Admissible p f args ∧ ¬ IllTyped (strictMeaning p md) H f.entry V ∧
        Returns (strictMeaning p md) H f.entry V vs ∧
        ∀ other, Returns (strictMeaning p md) H f.entry V other → other = vs := by
  obtain ⟨_, e, t, evidence⟩ := checkRun_sound h
  exact ⟨e, t, evidence.entry, finish evidence.stepsToReturn evidence.last, evidence.result,
    fun H => let h := evaluate_sound evidence.evaluated H; ⟨h.1, h.2.2⟩⟩

end HairyCairoChecker.V1.Automatic
