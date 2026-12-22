import HairyCairoChecker.SierraCasm.Recorded
import HairyCairoChecker.Target.Contain

/-! # Accepted runs of code that uses the word after it

Every contract with a gas counter calls the runner's word behind the bytecode, a `ret` followed by
the pointer to the price table. `Target/Contain` excludes such code, because that word is not public
for a loose program. For a contract the operating system writes it, so it is a public cell.

`Enclosed.backend` is `Contained.backend` for these programs. The one new state is the program
counter at the word itself. It is always reached by a `call` from the code, so its `ret` goes back.
It also keeps the length of the run, which bounds the number of system calls. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Target
open HairyCairoChecker.V1.Flow
open HairyCairoChecker.V1.Target (Artifact growth growth_sound growthOk insideOk tableOf Leaves)

/-! ## The check -/

/-- A `call` stays in the code or goes to the first word after it. -/
def nearTail (ws : List Int) (t : Table) : Bool :=
  (List.range t.size).all fun o =>
    match t.at o with
    | some (⟨.call (.imm v) true, _⟩, _) => (target o v).any (· ≤ ws.length)
    | _ => true

/-- **The class of artifacts whose accepted runs are backend runs**, if the word after the code is
public. Decided from the program, the code and the certificate. -/
def enclosed (p : V1.Sierra) (A : Artifact) : Bool :=
  flowOk A.casm.bytecode.toList (tableOf p A) (retAt p A.cert) (entriesOf A.cert) &&
    growthOk (tableOf p A) maxGrowth && nearTail A.casm.bytecode.toList (tableOf p A) &&
    insideOk (tableOf p A) (pcOfCert A.cert p.stmts.size) && A.report.rcSegment

/-! ## One step -/

variable {m : Memory} {base g : Nat} {ws : List Int} {t : Table} {rets : Nat → Bool}
  {entries : List Nat} {F₀ : Nat} {x y : Registers}

/-- At an instruction of the table, or at the word after the code. -/
structure Within (m : Memory) (base : Nat) (ws : List Int) (t : Table) (F₀ : Nat) (x : Registers) :
    Prop where
  /-- The invariant of the control-flow check. -/
  inv : Inv m base ws t F₀ x
  /-- Never anywhere else. -/
  pc : (∃ o, x.pc = base + o ∧ t.start o = true) ∨ x.pc = base + ws.length

private theorem ret_valid : retInstr.valid = true := by decide

private theorem ap_step (ok : flowOk ws t rets entries = true) (small : growthOk t g = true)
    (hl : Loaded m base ws) (word : Loaded m (base + ws.length) retInstr.words)
    (h : Within m base ws t F₀ x) (step : Step m x y) : y.ap ≤ x.ap + g := by
  rcases h.pc with ⟨o, pc, st⟩ | pc
  · obtain ⟨⟨i, f⟩, e⟩ := Table.start_iff.mp st
    obtain ⟨sl, hv, _⟩ := flowOk_entry ok e
    have grows := List.all_eq_true.mp small o (List.mem_range.mpr (Table.at_lt e))
    simp only [e, Option.all_some, Option.any_eq_true, decide_eq_true_eq] at grows
    obtain ⟨k, hk, le⟩ := grows
    have := growth_sound hk (Instr.sem_of_step hv (pc ▸ loaded_slice hl sl) step)
    omega
  · obtain ⟨_, _, _, _, _, a, _⟩ := Instr.sem_of_step ret_valid (pc ▸ word) step
    omega

/-- A `ret` in a frame that a `call` made goes to an instruction. -/
private theorem returns_inside (cal : Callee m base t F₀ x.fp) (sem : retInstr.Sem m x y) :
    ∃ o, y.pc = base + o ∧ t.start o = true := by
  obtain ⟨r, _, h1, ⟨a, ha, hs, _⟩, _, _⟩ := cal
  obtain ⟨r', _, e1, _, p, _, _⟩ := sem
  rw [read_fp, h1] at e1
  cases e1
  exact ⟨a, p ▸ ha, hs⟩

/-- **One step of any accepted memory stays in the code or at the word after it**, unless the entry
frame returns. -/
theorem within_step (ok : flowOk ws t rets entries = true) (tail : nearTail ws t = true)
    (hl : Loaded m base ws) (word : Loaded m (base + ws.length) retInstr.words)
    (hb : base + ws.length < 2 ^ 64) (stay : ¬ Leaves base rets F₀ x)
    (h : Within m base ws t F₀ x) (ap : x.ap < 2 ^ 64) (step : Step m x y) :
    Within m base ws t F₀ y := by
  have ne : ∀ o, rets o = true → x.pc = base + o → x.fp ≠ F₀ := fun o h p q => stay ⟨⟨o, h, p⟩, q⟩
  have runtime : base + ws.length ≤ x.pc → Loaded m x.pc retInstr.words := by
    intro ge
    rcases h.pc with ⟨o, pc, st⟩ | pc
    · have := flowOk_lt ok st; omega
    · exact pc ▸ word
  refine ⟨inv_step ok hl hb ne runtime h.inv ap step, ?_⟩
  rcases h.pc with ⟨o, pc, st⟩ | pc
  case inr =>
    have cal : Callee m base t F₀ x.fp := by
      rcases h.inv.pc with ⟨o, pc', st⟩ | ⟨_, cal⟩
      · have := flowOk_lt ok st; omega
      · exact cal
    exact .inl (returns_inside cal (Instr.sem_of_step ret_valid (pc ▸ word) step))
  obtain ⟨⟨ins, f⟩, e⟩ := Table.start_iff.mp st
  obtain ⟨sl, hv, so⟩ := flowOk_entry ok e
  have sem := Instr.sem_of_step hv (pc ▸ loaded_slice hl sl) step
  have next : t.start (o + ins.size) = true → y.pc = x.pc + ins.size →
      ∃ o, y.pc = base + o ∧ t.start o = true := fun s p => ⟨_, by rw [p, pc, Nat.add_assoc], s⟩
  have jump : ∀ v : Int, (target o v).any t.start = true →
      y.pc = (x.pc + (Felt.ofInt v).val) % PRIME → ∃ o, y.pc = base + o ∧ t.start o = true := by
    intro v s p
    simp only [target] at s
    split at s
    · simp only [Option.any_some] at s
      have := flowOk_lt ok s
      exact ⟨_, by rw [p, rel_target (by omega) (by omega)]; omega, s⟩
    · simp at s
  rcases ins with ⟨body, inc⟩
  cases body with
  | assertEq | qm31 | blake => obtain ⟨_, p, _, _⟩ := sem; exact .inl (next so p)
  | addAp => obtain ⟨_, _, p, _, _⟩ := sem; exact .inl (next so p)
  | jump tg rel =>
    cases tg with
    | deref _ => simp [succOk] at so
    | imm v =>
      cases rel
      · simp [succOk] at so
      · obtain ⟨w, hw, p, _, _⟩ := sem
        cases hw
        exact .inl (jump v so p)
  | jnz tg cc =>
    cases tg with
    | deref _ => simp [succOk] at so
    | imm v =>
      obtain ⟨xv, _, z, nz, _, _⟩ := sem
      simp only [succOk, Bool.and_eq_true] at so
      by_cases zero : xv = 0
      · exact .inl (next so.1 (z zero))
      · obtain ⟨w, hw, p⟩ := nz zero
        cases hw
        exact .inl (jump v so.2 p)
  | call tg rel =>
    cases tg with
    | deref _ => simp [succOk] at so
    | imm v =>
      cases rel
      · simp [succOk] at so
      · obtain ⟨w, hw, _, _, p, _, _⟩ := sem
        cases hw
        have near := List.all_eq_true.mp tail o (List.mem_range.mpr (Table.at_lt e))
        simp only [e, Option.any_eq_true, decide_eq_true_eq] at near
        simp only [succOk, Bool.and_eq_true, Option.any_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at so
        obtain ⟨a, ha, close⟩ := near
        obtain ⟨_, b, hb', s⟩ := so
        cases ha.symm.trans hb'
        rcases s with s | far
        · exact .inl (jump v (by rw [ha]; exact s) p)
        · obtain rfl : a = ws.length := Nat.le_antisymm close far.1
          simp only [target] at ha
          split at ha
          · have at_ := Option.some.inj ha
            have p : y.pc = (x.pc + (Felt.ofInt v).val) % PRIME := p
            exact .inr (by rw [p, rel_target (by omega) (by omega)]; omega)
          · cases ha
  | ret =>
    have hr : rets o = true := by simpa [succOk] using so
    exact .inl (returns_inside (h.inv.frame.callee (ne o hr pc)) sem)

/-! ## The whole run -/

/-- **Containment** with a public word after the code. A run that reaches the caller passes the first
`return` of the entry frame, and is inside until then. -/
theorem first_return (ok : flowOk ws t rets entries = true) (small : growthOk t g = true)
    (tail : nearTail ws t = true) (hl : Loaded m base ws)
    (word : Loaded m (base + ws.length) retInstr.words) (hb : base + ws.length < 2 ^ 64) {fin : Nat}
    (outside : fin < base ∨ base + ws.length < fin) {n : Nat} {x z : Registers}
    (run : RunS m (·.pc ≠ fin) n x z) (done : z.pc = fin) (start : Within m base ws t F₀ x)
    (short : x.ap + n * g < 2 ^ 64) :
    ∃ k u v, k + 1 ≤ n ∧
      RunS m (fun y => Within m base ws t F₀ y ∧ y.ap < 2 ^ 64 ∧ ¬ Leaves base rets F₀ y) k x u ∧
      Leaves base rets F₀ u ∧ u.ap < 2 ^ 64 ∧ Step m u v ∧ RunS m (·.pc ≠ fin) (n - k - 1) v z := by
  induction run with
  | done x =>
    rcases start.pc with ⟨o, pc, st⟩ | pc
    · have := flowOk_lt ok st; omega
    · omega
  | @step n x y z away a rest ih =>
    have mul : (n + 1) * g = n * g + g := Nat.succ_mul n g
    have ap : x.ap < 2 ^ 64 := by omega
    by_cases l : Leaves base rets F₀ x
    · exact ⟨0, x, y, by omega, .done _, l, ap, a, by simpa using rest⟩
    · have grow := ap_step ok small hl word start a
      obtain ⟨k, u, v, le, live, lu, ua, last, more⟩ :=
        ih done (within_step ok tail hl word hb l start ap a) (by omega)
      exact ⟨k + 1, u, v, by omega, .step ⟨start, ap, l⟩ a live, lu, ua, last,
        by simpa [show n + 1 - (k + 1) - 1 = n - k - 1 by omega] using more⟩

/-! ## The backend run -/

/-- One call of a declared function, by its cells. Unlike `Target.Input` it promises nothing about
their types. -/
structure Call where
  /-- The function. -/
  f : SFunc
  /-- Grouped arguments. -/
  args : List Sierra.Value

/-- How the operating system runs one entry point. The range-check rule is `RcAir`, stated apart. -/
def callAbi (p : V1.Sierra) : Abi Artifact Call where
  legal A := V1.check p A.casm A.cert A.md = .ok A.report ∧ A.cert.complete = true
  code A := A.casm.bytecode.toList
  entry A i e := (i.f, some e) ∈ p.funcs.zip A.cert.entries
  args i := i.args.flatten
  width i := (Target.widths p i.f).sum
  base _ := 0
  slot _ := none

/-- A checked artifact of the class. -/
structure Enclosed (p : V1.Sierra) (A : Artifact) : Prop where
  /-- The kernel accepted. -/
  checked : V1.check p A.casm A.cert A.md = .ok A.report
  /-- The certificate covers every statement. -/
  complete : A.cert.complete = true
  /-- The class check passed. -/
  inside : enclosed p A = true

/-- The annotation of the kernel, with the elements that appends stored. -/
abbrev notes (p : V1.Sierra) (A : Artifact) : Annot :=
  (annotOfF p A.casm A.cert A.md A.report.envs (frmsOf p A.casm A.cert A.md A.report.envs)).recorded
    (appendsAt p)

/-- What the backend theorem needs to know about a run of `k` steps from `s` to `u`. -/
structure Backend (p : V1.Sierra) (A : Artifact) (m : Memory) (base k : Nat) (s u : Registers) :
    Prop where
  /-- Inside the code until the `return` of the entry frame. -/
  run : RunS m ((notes p A).Live m true base s.fp) k s u
  /-- At a `return`. -/
  ret : (notes p A).RetPc base u.pc
  /-- Of the entry frame. -/
  fp : u.fp = s.fp
  /-- No address wraps. -/
  ap : ∀ j x, RunS m ((notes p A).Live m true base s.fp) j s x → x.ap < 2 ^ 64
  /-- The range-check pointer is good at every invocation. -/
  rc : ∀ j x i comp, RunS m ((notes p A).Live m true base s.fp) j s x → x.pc = base + pcOfCert A.cert i →
    i < p.stmts.size → compAt p A.casm A.cert A.md A.report.envs i = some comp → RcHyp m x comp

variable {p : V1.Sierra} {A : Artifact} {i : Call} {l : Layout} {e n : Nat} {z : Registers}

private theorem prefix_ap {own live : Registers → Prop} {k : Nat} {a u : Registers}
    (run : RunS m own k a u) (small : ∀ x, own x → x.ap < 2 ^ 64)
    (last : u.ap < 2 ^ 64) (stop : ¬ live u) :
    ∀ j x, RunS m live j a x → x.ap < 2 ^ 64 := by
  induction run with
  | done =>
    intro j x r
    cases r with
    | done => exact last
    | step stay => exact absurd stay stop
  | step here s _ ih =>
    intro j x r
    cases r with
    | done => exact small _ here
    | step _ s' r => cases Step.det s s'; exact ih last stop _ x r

private theorem enclosed_parts (h : enclosed p A = true) :
    flowOk A.casm.bytecode.toList (tableOf p A) (retAt p A.cert) (entriesOf A.cert) = true ∧
      growthOk (tableOf p A) maxGrowth = true ∧ nearTail A.casm.bytecode.toList (tableOf p A) = true ∧
      insideOk (tableOf p A) (pcOfCert A.cert p.stmts.size) = true ∧ A.report.rcSegment = true := by
  simp only [enclosed, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- A state inside that does not leave is live for the backend theorem. -/
private theorem live_of (h : Enclosed p A) (word : Loaded m (base + A.casm.bytecode.toList.length) retInstr.words)
    (there : Within m base A.casm.bytecode.toList (tableOf p A) F₀ x)
    (stay : ¬ Leaves base (retAt p A.cert) F₀ x) :
    (annotOf p A.casm A.cert A.md A.report.envs).Live m true base F₀ x := by
  obtain ⟨-, -, -, inside, -⟩ := enclosed_parts h.inside
  refine ⟨?_, fun ⟨r, fp⟩ => stay ⟨Target.retAt_complete r, fp⟩⟩
  rcases there.pc with ⟨o, pc, st⟩ | pc
  · have low := List.all_eq_true.mp inside o (List.mem_range.mpr (by
      obtain ⟨_, e⟩ := Table.start_iff.mp st; exact Table.at_lt e))
    simp only [st, Bool.not_true, Bool.false_or, decide_eq_true_eq] at low
    exact .inl ⟨by omega, by rw [pc]; exact Nat.add_lt_add_left low _⟩
  · by_cases low : pcOfCert A.cert p.stmts.size ≤ A.casm.bytecode.toList.length
    · exact .inr ⟨rfl, by rw [pc]; exact Nat.add_le_add_left low _, Nat.le_of_eq pc, pc ▸ word⟩
    · exact .inl ⟨by omega, by rw [pc]; exact Nat.add_lt_add_left (Nat.lt_of_not_le low) _⟩

/-- **Every accepted run of an enclosed artifact is a run of the backend theorem**, followed by one
`return` to the caller. The memory, its hints and its placement are arbitrary. -/
theorem Enclosed.backend (h : Enclosed p A) (acc : Accepts (callAbi p) A i l e m n z)
    (entry : (callAbi p).entry A i e) (total : ∀ a, (m a).isSome)
    (word : Loaded m (l.base + A.casm.bytecode.toList.length) retInstr.words)
    (air : RcAir p i.f m (l.start e) z) :
    ∃ k u, k ≤ n ∧ Backend p A m l.base k (l.start e) u ∧ z = ⟨l.fin, u.ap, l.old⟩ := by
  obtain ⟨ok, small, tail, inside, seg⟩ := enclosed_parts h.inside
  have hl : Loaded m l.base A.casm.bytecode.toList := acc.loaded
  have region : l.base + A.casm.bytecode.size + 2 ^ 32 < 2 ^ 64 := by simpa [callAbi] using acc.ok.region
  have hb : l.base + A.casm.bytecode.toList.length < 2 ^ 64 := by
    simp only [Array.length_toList]; omega
  have caller := acc.ok.caller
  have code : ((callAbi p).code A).length = A.casm.bytecode.toList.length := rfl
  rw [code] at caller
  have frame := acc.ok.frame
  have big := prime_big
  have st : (tableOf p A).start e = true := by
    simp only [flowOk, Bool.and_eq_true, List.all_eq_true] at ok
    exact ok.2 e (List.mem_filterMap.mpr ⟨some e, (List.of_mem_zip entry).2, rfl⟩)
  have start : Within m l.base A.casm.bytecode.toList (tableOf p A) l.fp (l.start e) :=
    ⟨⟨by simp only [Layout.start]; omega, .entry, .inl ⟨e, rfl, st⟩⟩, .inl ⟨e, rfl, st⟩⟩
  obtain ⟨k, u, v, le, live, ⟨⟨o, ho, upc⟩, ufp⟩, ua, last, rest⟩ :=
    first_return ok small tail hl word hb caller.1 acc.run acc.done start acc.short
  have ret : (annotOf p A.casm A.cert A.md A.report.envs).RetPc l.base u.pc := upc ▸ retAt_sound ho _
  obtain ⟨vpc, vfp, vap⟩ := Refine.ret_step (Target.ret_loaded h.checked h.complete hl ret) last (by omega)
    (by rw [ufp]; exact acc.saved) (by rw [ufp]; exact acc.ret) (by omega) (by omega)
  have final : z = v := by
    generalize n - k - 1 = d at rest
    cases rest with
    | done => rfl
    | step away => exact absurd vpc away
  have shape : z = ⟨l.fin, u.ap, l.old⟩ := by cases v; simp_all
  have live' := live.mono fun x (hx : _ ∧ _ ∧ _) => live_of h word hx.1 hx.2.2
  have bounded := prefix_ap (live := (annotOf p A.casm A.cert A.md A.report.envs).Live m true l.base l.fp)
    live (fun _ x => x.2.1) ua fun stay => stay.2 ⟨ret, ufp⟩
  have same : RcAir p i.f m (l.start e) u := by
    intro cell q abi
    obtain ⟨P, read, small, seg⟩ := air cell q abi
    refine ⟨P, read, small, fun Q hQ => seg Q ?_⟩
    rw [shape]
    exact hQ
  have rc := check_rc h.checked h.complete seg entry hl region total rfl rfl live' ret ufp bounded
    (by have := acc.short; simp only [maxGrowth] at this; omega) same
    (fun _ => by simpa using word)
  have liveEq : (notes p A).Live = (annotOf p A.casm A.cert A.md A.report.envs).Live := Annot.recorded_live _
  have retEq : (notes p A).RetPc = (annotOf p A.casm A.cert A.md A.report.envs).RetPc := Annot.recorded_retPc _
  exact ⟨k, u, by omega, ⟨by rw [liveEq]; exact live', by rw [retEq]; exact ret, ufp,
    by rw [liveEq]; exact bounded, by rw [liveEq]; exact rc⟩, shape⟩

end HairyCairoChecker.V1.Starknet
