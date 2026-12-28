import HairyCairoChecker.SierraCasm.OwnershipFlow
import HairyCairoChecker.Target.Artifact

/-! # An accepted run stays in the compiled code

The backend theorem speaks about a run that is inside the code at every step, has a bounded `ap`
and stops at a `return` of the entry frame. A verifier sees none of that: it sees a trace from the
entry to the caller's program counter. This file proves the first from the second, for every
memory (`first_return`, `Accepts.backend`).

The reason is the frame chain. The cells below a frame hold what the `call` instruction asserted.
Memory is write-once, so no hint can change a saved return address or frame pointer, and every
`return` goes to a call site until the entry frame itself returns.

`contained` is the class: an executable check on the artifact.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Target
open HairyCairoChecker.V1.Flow

/-! ## Growth of `ap` -/

/-- Bound on the `ap` increase of one instruction. A dynamic `ap += [x]` has none. -/
def growth (i : Instr) : Option Nat :=
  match i.body with
  | .addAp (.imm v) => if 0 ≤ v then some v.toNat else none
  | .addAp _ => none
  | .call _ _ => some 2
  | _ => some (incApBy i.incAp)

theorem growth_sound {i : Instr} {m : Memory} {s t : Registers} {g : Nat} (h : growth i = some g)
    (sem : i.Sem m s t) : t.ap ≤ s.ap + g := by
  rcases i with ⟨b, inc⟩
  cases b with
  | addAp r =>
    cases r with
    | imm v =>
      simp only [growth] at h
      split at h
      · next nonneg =>
        cases h
        obtain ⟨w, hw, _, hap, _⟩ := sem
        simp only [ResOperand.eval, Option.some.injEq] at hw
        subst hw
        have : (Felt.ofInt v).val ≤ v.toNat := by rw [Felt.val_ofInt, PRIME_eq]; omega
        have := Nat.mod_le (s.ap + (Felt.ofInt v).val) PRIME
        omega
      · cases h
    | _ => simp [growth] at h
  | call t rel => cases h; obtain ⟨_, _, _, _, _, a, _⟩ := sem; omega
  | assertEq | qm31 | blake => cases h; obtain ⟨_, _, a, _⟩ := sem; exact Nat.le_of_eq a
  | jump => cases h; obtain ⟨_, _, _, a, _⟩ := sem; exact Nat.le_of_eq a
  | jnz => cases h; obtain ⟨_, _, _, _, a, _⟩ := sem; exact Nat.le_of_eq a
  | ret => cases h; obtain ⟨_, _, _, _, _, a, _⟩ := sem; omega

/-- No instruction raises `ap` by more than `g`. -/
def growthOk (t : Table) (g : Nat) : Bool :=
  (List.range t.size).all fun o => (t.at o).all fun x => (growth x.1).any (· ≤ g)

/-- No `call` enters the word after the code. That word is not public for a loose program. -/
def noTail (ws : List Int) (t : Table) : Bool :=
  (List.range t.size).all fun o =>
    match t.at o with
    | some (⟨.call (.imm v) true, _⟩, _) => (target o v).any (· < ws.length)
    | _ => true

/-- Every instruction belongs to a statement, none to a constant segment. -/
def insideOk (t : Table) (size : Nat) : Bool :=
  (List.range t.size).all fun o => !t.start o || o < size

/-! ## One step -/

variable {m : Memory} {base g : Nat} {ws : List Int} {t : Table} {rets : Nat → Bool}
  {entries : List Nat} {F₀ : Nat} {x y : Registers}

/-- The program counter is at an instruction of the table, and the frame is in the chain. -/
structure Inside (m : Memory) (base : Nat) (ws : List Int) (t : Table) (F₀ : Nat) (x : Registers) :
    Prop where
  /-- The invariant of the control-flow check. -/
  inv : Inv m base ws t F₀ x
  /-- Never in the code after the image. -/
  pc : ∃ o, x.pc = base + o ∧ t.start o = true

/-- The entry frame is about to return. -/
def Leaves (base : Nat) (rets : Nat → Bool) (F₀ : Nat) (x : Registers) : Prop :=
  (∃ o, rets o = true ∧ x.pc = base + o) ∧ x.fp = F₀

theorem Inside.lt (ok : flowOk ws t rets entries = true) (h : Inside m base ws t F₀ x) :
    x.pc < base + ws.length := by
  obtain ⟨o, pc, st⟩ := h.pc
  have := flowOk_lt ok st
  omega

/-- An instruction of the table raises `ap` by at most `g`. -/
theorem ap_step {o : Nat} (ok : flowOk ws t rets entries = true) (small : growthOk t g = true)
    (hl : Loaded m base ws) (pc : x.pc = base + o) (st : t.start o = true) (step : Step m x y) :
    y.ap ≤ x.ap + g := by
  obtain ⟨⟨i, f⟩, e⟩ := Table.start_iff.mp st
  obtain ⟨sl, hv, _⟩ := flowOk_entry ok e
  have grows := List.all_eq_true.mp small o (List.mem_range.mpr (Table.at_lt e))
  simp only [e, Option.all_some, Option.any_eq_true, decide_eq_true_eq] at grows
  obtain ⟨k, hk, le⟩ := grows
  have := growth_sound hk (Instr.sem_of_step hv (pc ▸ loaded_slice hl sl) step)
  omega

/-- A `ret` in a frame that a `call` made goes to an instruction. -/
theorem returns_inside (cal : Callee m base t F₀ x.fp) (sem : retInstr.Sem m x y) :
    ∃ o, y.pc = base + o ∧ t.start o = true := by
  obtain ⟨r, _, h1, ⟨a, ha, hs, _⟩, _, _⟩ := cal
  obtain ⟨r', _, e1, _, p, _, _⟩ := sem
  rw [read_fp, h1] at e1
  cases e1
  exact ⟨a, p ▸ ha, hs⟩

/-- **Where a step from an instruction goes**, unless the entry frame returns: to an instruction, or by a `call`
to an address `a` behind the code. -/
theorem code_step {o : Nat} (ok : flowOk ws t rets entries = true) (hl : Loaded m base ws)
    (hb : base + ws.length < 2 ^ 64) (stay : ¬ Leaves base rets F₀ x) (inv : Inv m base ws t F₀ x)
    (pc : x.pc = base + o) (st : t.start o = true) (step : Step m x y) :
    (∃ o, y.pc = base + o ∧ t.start o = true) ∨ ∃ v inc f a, t.at o = some (⟨.call (.imm v) true, inc⟩, f) ∧
      target o v = some a ∧ ws.length ≤ a ∧ y.pc = (x.pc + (Felt.ofInt v).val) % PRIME := by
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
        simp only [succOk, Bool.and_eq_true, Option.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at so
        obtain ⟨_, a, ha, s | far⟩ := so
        · exact .inl (jump v (by rw [ha]; exact s) p)
        · exact .inr ⟨v, inc, f, a, e, ha, far.1, p⟩
  | ret =>
    have hr : rets o = true := by simpa [succOk] using so
    exact .inl (returns_inside (inv.frame.callee fun same => stay ⟨⟨o, hr, pc⟩, same⟩) sem)

/-- **One step of any accepted memory stays in the code**, unless the entry frame returns. -/
theorem inside_step (ok : flowOk ws t rets entries = true) (tail : noTail ws t = true)
    (hl : Loaded m base ws) (hb : base + ws.length < 2 ^ 64) (stay : ¬ Leaves base rets F₀ x)
    (h : Inside m base ws t F₀ x) (ap : x.ap < 2 ^ 64) (step : Step m x y) :
    Inside m base ws t F₀ y := by
  have lt := h.lt ok
  refine ⟨inv_step ok hl hb (fun o r p q => stay ⟨⟨o, r, p⟩, q⟩) (fun ge => absurd lt (Nat.not_lt.mpr ge)) h.inv ap
    step, ?_⟩
  obtain ⟨o, pc, st⟩ := h.pc
  refine (code_step ok hl hb stay h.inv pc st step).resolve_right ?_
  rintro ⟨v, _, _, a, e, ha, far, _⟩
  have near := List.all_eq_true.mp tail o (List.mem_range.mpr (Table.at_lt e))
  simp only [e, ha, Option.any_some, decide_eq_true_eq] at near
  exact absurd near (Nat.not_lt.mpr far)

/-! ## The whole run -/

/-- A run to a program counter `fin` that no state with `P` has, where every step keeps `P` until the entry frame
returns, passes the first such `return`. -/
theorem returns_first {P : Registers → Prop} {fin : Nat} (away : ∀ x, P x → x.pc ≠ fin)
    (grow : ∀ x y, P x → Step m x y → y.ap ≤ x.ap + g)
    (keep : ∀ x y, ¬ Leaves base rets F₀ x → P x → x.ap < 2 ^ 64 → Step m x y → P y) {n : Nat} {x z : Registers}
    (run : RunS m (·.pc ≠ fin) n x z) (done : z.pc = fin) (start : P x) (short : x.ap + n * g < 2 ^ 64) :
    ∃ k u v, k + 1 ≤ n ∧ RunS m (fun y => P y ∧ y.ap < 2 ^ 64 ∧ ¬ Leaves base rets F₀ y) k x u ∧
      P u ∧ Leaves base rets F₀ u ∧ u.ap < 2 ^ 64 ∧ Step m u v ∧ RunS m (·.pc ≠ fin) (n - k - 1) v z := by
  induction run with
  | done x => exact absurd done (away x start)
  | @step n x y z _ a rest ih =>
    have mul : (n + 1) * g = n * g + g := Nat.succ_mul n g
    have ap : x.ap < 2 ^ 64 := by omega
    by_cases l : Leaves base rets F₀ x
    · exact ⟨0, x, y, by omega, .done _, start, l, ap, a, by simpa using rest⟩
    · have := grow x y start a
      obtain ⟨k, u, v, le, live, there, lu, ua, last, more⟩ := ih done (keep x y l start ap a) (by omega)
      exact ⟨k + 1, u, v, by omega, .step ⟨start, ap, l⟩ a live, there, lu, ua, last,
        by simpa [show n + 1 - (k + 1) - 1 = n - k - 1 by omega] using more⟩

/-- **Containment.** A run that reaches a program counter outside the code passes the first
`return` of the entry frame, and is inside the code with a bounded `ap` until then. Nothing is
assumed about the memory except the loaded code. -/
theorem first_return (ok : flowOk ws t rets entries = true) (small : growthOk t g = true)
    (tail : noTail ws t = true) (hl : Loaded m base ws) (hb : base + ws.length < 2 ^ 64) {fin : Nat}
    (outside : fin < base ∨ base + ws.length ≤ fin) {n : Nat} {x z : Registers}
    (run : RunS m (·.pc ≠ fin) n x z) (done : z.pc = fin) (start : Inside m base ws t F₀ x)
    (short : x.ap + n * g < 2 ^ 64) :
    ∃ k u v, k + 1 ≤ n ∧
      RunS m (fun y => Inside m base ws t F₀ y ∧ y.ap < 2 ^ 64 ∧ ¬ Leaves base rets F₀ y) k x u ∧
      Inside m base ws t F₀ u ∧ Leaves base rets F₀ u ∧ u.ap < 2 ^ 64 ∧ Step m u v ∧
      RunS m (·.pc ≠ fin) (n - k - 1) v z := by
  refine returns_first (fun x h => ?_) (fun x y h a => ?_) (fun x y l h ap a => inside_step ok tail hl hb l h ap a)
    run done start short
  · have := h.lt ok
    obtain ⟨_, pc, _⟩ := h.pc
    omega
  · obtain ⟨_, pc, st⟩ := h.pc
    exact ap_step ok small hl pc st a

/-! ## The class -/

/-- The instruction table that the kernel's evidence describes. -/
def tableOf (p : V1.Sierra) (A : Artifact) : Table := table p A.casm A.cert A.md A.report.envs

/-- **The class of artifacts whose accepted runs are backend runs.** Decided from the program, the
code and the certificate. It says nothing about types. -/
def contained (p : V1.Sierra) (A : Artifact) : Bool :=
  flowOk A.casm.bytecode.toList (tableOf p A) (retAt p A.cert) (entriesOf A.cert) &&
    growthOk (tableOf p A) maxGrowth && noTail A.casm.bytecode.toList (tableOf p A) &&
    insideOk (tableOf p A) (pcOfCert A.cert p.stmts.size) && !A.report.rcTail && A.report.rcSegment

/-- A checked artifact of the class. -/
structure Contained (p : V1.Sierra) (A : Artifact) : Prop where
  /-- The kernel accepted. -/
  checked : V1.check p A.casm A.cert A.md = .ok A.report
  /-- The certificate covers every statement. -/
  complete : A.cert.complete = true
  /-- The class check passed. -/
  inside : contained p A = true

variable {p : V1.Sierra} {A : Artifact} {i : Input p} {l : Layout} {e n : Nat} {z : Registers}

/-- The code that keeps the range-check pointer passed its check. -/
theorem Contained.segment (h : Contained p A) :
    rcSegmentB p A.casm A.cert A.md A.report.envs A.report.rcTail = true := by
  have cls := h.inside
  simp only [contained, Bool.and_eq_true] at cls
  exact check_rcSegment h.checked h.complete ▸ cls.2

/-- An accepted run starts inside the code. -/
theorem Contained.starts (h : Contained p A) (acc : Accepts (abi p) A i l e m n z)
    (entry : (abi p).entry A i e) :
    Inside m l.base A.casm.bytecode.toList (tableOf p A) l.fp (l.start e) := by
  have ok := h.inside
  simp only [contained, flowOk, Bool.and_eq_true, List.all_eq_true] at ok
  have st : (tableOf p A).start e = true :=
    ok.1.1.1.1.1.2 e (List.mem_filterMap.mpr ⟨some e, (List.of_mem_zip entry).2, rfl⟩)
  have caller := acc.ok.caller
  have frame := acc.ok.frame
  have big := prime_big
  exact ⟨⟨by simp only [Layout.start]; omega, .entry, .inl ⟨e, rfl, st⟩⟩, e, rfl, st⟩

/-- A `return` statement is found by the boolean test on its offset. -/
theorem retAt_complete {c : V1.Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {pc : Nat} (h : (annotOf p c cert md envs).RetPc base pc) :
    ∃ o, retAt p cert o = true ∧ pc = base + o := by
  obtain ⟨r, hr, ⟨as, ha⟩, h⟩ := h
  refine ⟨pcOfCert cert r, ?_, h⟩
  simp only [retAt, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  refine ⟨r, hr, ?_, rfl⟩
  change V1.meaning p md r = _ at ha
  unfold V1.meaning at ha
  unfold isRetStmt
  repeat' split at ha
  all_goals first | contradiction | simp_all

/-- The kernel checked the instruction of every `return` statement. -/
theorem ret_loaded (checked : V1.check p A.casm A.cert A.md = .ok A.report)
    (complete : A.cert.complete = true) (hl : Loaded m base A.casm.bytecode.toList) {pc : Nat}
    (ret : (annotOf p A.casm A.cert A.md A.report.envs).RetPc base pc) :
    Loaded m pc retInstr.words := by
  obtain ⟨r, hr, ⟨as, stmt⟩, rfl⟩ := ret
  have ok := (kernelC_valid (check_kernelC checked complete).1).stmts r hr
  unfold Annot.StmtOkC at ok
  rw [show (annotOfF p A.casm A.cert A.md A.report.envs _).stmt r = some (.ret as) from stmt] at ok
  obtain ⟨_, _, _, _, _, _, slice, _⟩ := ok
  exact Refine.Loaded.slice hl slice

theorem Contained.ret_loaded (h : Contained p A) (hl : Loaded m base A.casm.bytecode.toList) {pc : Nat}
    (ret : (annotOf p A.casm A.cert A.md A.report.envs).RetPc base pc) :
    Loaded m pc retInstr.words := Target.ret_loaded h.checked h.complete hl ret

/-- A bound that holds along a run up to a state that is not `live` holds at every `live` prefix. -/
theorem prefix_ap {own live : Registers → Prop} {k : Nat} {a u : Registers}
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

/-- A run that must stop at `fin` stops there at once. -/
theorem stopped {fin n : Nat} {v z : Registers} (run : RunS m (·.pc ≠ fin) n v z) (at_ : v.pc = fin) : z = v := by
  cases run with
  | done => rfl
  | step away => exact absurd at_ away

/-- **Every accepted run of a contained artifact is a run of the backend theorem**, followed by one
`return` to the caller. The memory, its hints and its placement are arbitrary. -/
theorem Contained.backend (h : Contained p A) (acc : Accepts (abi p) A i l e m n z)
    (entry : (abi p).entry A i e) (total : ∀ a, (m a).isSome)
    (sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length)) :
    ∃ u, Automatic.Run p A.casm A.cert A.md A.report i.f i.args m l.base (l.start e) u ∧
      z = ⟨l.fin, u.ap, l.old⟩ := by
  have cls := h.inside
  simp only [contained, Bool.and_eq_true] at cls
  obtain ⟨⟨⟨⟨⟨ok, small⟩, tail⟩, inside⟩, noWord⟩, seg⟩ := cls
  have hl : Loaded m l.base A.casm.bytecode.toList := acc.loaded
  have region : l.base + A.casm.bytecode.size + 2 ^ 32 < 2 ^ 64 := by
    simpa [abi] using acc.ok.region
  have hb : l.base + A.casm.bytecode.toList.length < 2 ^ 64 := by
    simp only [Array.length_toList]; omega
  have caller := acc.ok.caller
  have code : ((abi p).code A).length = A.casm.bytecode.toList.length := rfl
  rw [code] at caller
  have frame := acc.ok.frame
  have big := prime_big
  have start := h.starts acc entry
  obtain ⟨k, u, v, le, live, there, ⟨⟨o, ho, upc⟩, ufp⟩, ua, last, rest⟩ :=
    first_return ok small tail hl hb (by omega) acc.run acc.done start acc.short
  have ret : (annotOf p A.casm A.cert A.md A.report.envs).RetPc l.base u.pc := upc ▸ retAt_sound ho _
  -- The entry frame returns to the public caller, so the run ends there.
  obtain ⟨vpc, vfp, vap⟩ := Refine.ret_step (h.ret_loaded hl ret) last (by omega)
    (by rw [ufp]; exact acc.saved) (by rw [ufp]; exact acc.ret) (by omega) (by omega)
  have final : z = v := stopped rest vpc
  have shape : z = ⟨l.fin, u.ap, l.old⟩ := by cases v; simp_all
  -- Before that every state is live in the sense of the backend theorem.
  have relive : ∀ x, Inside m l.base A.casm.bytecode.toList (tableOf p A) l.fp x ∧ x.ap < 2 ^ 64 ∧
      ¬ Leaves l.base (retAt p A.cert) l.fp x →
      (annotOf p A.casm A.cert A.md A.report.envs).Live m true l.base l.fp x := by
    rintro x ⟨there, _, stay⟩
    obtain ⟨o, pc, st⟩ := there.pc
    have low := List.all_eq_true.mp inside o (List.mem_range.mpr (by
      obtain ⟨_, e⟩ := Table.start_iff.mp st; exact Table.at_lt e))
    simp only [st, Bool.not_true, Bool.false_or, decide_eq_true_eq] at low
    refine ⟨.inl ⟨by omega, by rw [pc]; exact Nat.add_lt_add_left low _⟩, fun ⟨r, fp⟩ => ?_⟩
    exact stay ⟨retAt_complete r, fp⟩
  have live' := live.mono relive
  have bounded := prefix_ap
    (live := (annotOf p A.casm A.cert A.md A.report.envs).Live m true l.base l.fp)
    live (fun _ x => x.2.1) ua fun stay => stay.2 ⟨ret, ufp⟩
  have air : RcAir p i.f m (l.start e) u := by
    intro cell q abi
    obtain ⟨P, read, small, seg⟩ := rcAir acc sizes cell q abi
    refine ⟨P, read, small, fun Q hQ => seg Q ?_⟩
    rw [shape]
    exact hQ
  refine ⟨u, ⟨⟨e, entry, rfl⟩, hl, by omega, total, rfl, acc.params, ret, ufp, true, k, live', bounded,
    ?_⟩, shape⟩
  exact check_rc h.checked h.complete seg entry hl region total rfl rfl live' ret ufp bounded
    (by have := acc.short; simp only [maxGrowth] at this; omega) air
    (fun need => absurd need (by simpa using noWord))

end HairyCairoChecker.V1.Target
