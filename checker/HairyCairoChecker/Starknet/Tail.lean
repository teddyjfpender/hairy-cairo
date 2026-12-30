import HairyCairoChecker.SierraCasm.Recorded
import HairyCairoChecker.Starknet.Jump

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

/-- The program tail carries no tag. Restrict the plan to real bytecode offsets. -/
private def codeTags (size : Nat) (π : Tag.Plan) : RcTags :=
  fun o => if o < size then π o else none

/-- Use the generic segment check when available. Otherwise use the same exit
and entry rules with displacements checked by this contract's containment proof. -/
private def segmentOk (p : V1.Sierra) (A : Artifact) : Bool :=
  A.report.rcSegment ||
    rcSegmentWith (codeTags A.casm.bytecode.size (Tag.propose (tableOf p A)))
      p A.casm A.cert A.md A.report.envs A.report.rcTail

/-- **The class of artifacts whose accepted runs are backend runs**, if the word after the code is
public. Decided from the program, the code and the certificate. -/
def enclosed (p : V1.Sierra) (A : Artifact) : Bool :=
  Tag.checked A.casm.bytecode.toList (tableOf p A) (Tag.propose (tableOf p A)) (retAt p A.cert) (entriesOf A.cert) &&
    growthOk (tableOf p A) maxGrowth && nearTail A.casm.bytecode.toList (tableOf p A) &&
    insideOk (tableOf p A) (pcOfCert A.cert p.stmts.size) && segmentOk p A

/-! ## One step -/

variable {m : Memory} {base g : Nat} {ws : List Int} {t : Table} {rets : Nat → Bool}
  {entries : List Nat} {F₀ : Nat} {x y : Registers}

/-- At an instruction of the table, or at the word after the code. -/
structure Within (m : Memory) (base : Nat) (ws : List Int) (t : Table) (F₀ : Nat) (x : Registers) :
    Prop where
  /-- The invariant of the control-flow check. -/
  inv : Inv m base ws t F₀ x
  /-- Never anywhere else. -/
  pc : (∃ o, x.pc = base + o ∧ t.start o = true ∧ Tag.Holds (Tag.propose t o) m x) ∨ x.pc = base + ws.length

private theorem ret_valid : retInstr.valid = true := by decide

private theorem ap_step (ok : Tag.checked ws t (Tag.propose t) rets entries = true)
    (small : growthOk t g = true) (hl : Loaded m base ws) (word : Loaded m (base + ws.length) retInstr.words)
    (h : Within m base ws t F₀ x) (step : Step m x y) : y.ap ≤ x.ap + g := by
  rcases h.pc with ⟨o, pc, st, _⟩ | pc
  · obtain ⟨⟨i, f⟩, e⟩ := Table.start_iff.mp st
    obtain ⟨sl, hv, _⟩ := Tag.entry ok e
    have grows := List.all_eq_true.mp small o (List.mem_range.mpr (Table.at_lt e))
    simp only [e, Option.all_some, Option.any_eq_true, decide_eq_true_eq] at grows
    obtain ⟨k, hk, le⟩ := grows
    have := growth_sound hk (Instr.sem_of_step hv (pc ▸ loaded_slice hl sl) step)
    omega
  · obtain ⟨_, _, _, _, _, a, _⟩ := Instr.sem_of_step ret_valid (pc ▸ word) step
    omega

private theorem returnWithin (ok : Tag.checked ws t (Tag.propose t) rets entries)
    (cal : Callee m base t F₀ x.fp) (sem : retInstr.Sem m x y) : Within m base ws t F₀ y := by
  obtain ⟨o, pc, st⟩ := Target.returns_inside cal sem
  exact ⟨Flow.ret_step cal sem, .inl ⟨o, pc, st, (Tag.unmarked (Tag.returned ok (cal.lands sem pc))).2⟩⟩

/-- **One step of any accepted memory stays in the code or at the word after it**, unless the entry
frame returns. Each incoming edge also establishes the tag fact of its successor. -/
theorem within_step (ok : Tag.checked ws t (Tag.propose t) rets entries = true)
    (hl : Loaded m base ws) (word : Loaded m (base + ws.length) retInstr.words)
    (hb : base + ws.length < 2 ^ 64) (stay : ¬ Leaves base rets F₀ x)
    (h : Within m base ws t F₀ x) (ap : x.ap < 2 ^ 64) (step : Step m x y) :
    Within m base ws t F₀ y := by
  have ne : ∀ o, rets o = true → x.pc = base + o → x.fp ≠ F₀ := fun o h p q => stay ⟨⟨o, h, p⟩, q⟩
  rcases h.pc with ⟨o, pc, st, tag⟩ | pc
  case inr =>
    have cal : Callee m base t F₀ x.fp := by
      rcases h.inv.pc with ⟨o, pc', st⟩ | ⟨_, cal⟩
      · have := Tag.lt ok st; omega
      · exact cal
    exact returnWithin ok cal (Instr.sem_of_step ret_valid (pc ▸ word) step)
  obtain ⟨⟨⟨body, inc⟩, f⟩, e⟩ := Table.start_iff.mp st
  obtain ⟨sl, hv, so⟩ := Tag.entry ok e
  have sem := Instr.sem_of_step hv (pc ▸ loaded_slice hl sl) step
  have advance : ∀ {a}, y.fp = x.fp → y.pc = base + a → t.start a →
      Tag.Holds (Tag.propose t a) m y → Within m base ws t F₀ y :=
    fun hfp to next held => ⟨⟨hfp ▸ h.inv.fp, hfp ▸ h.inv.frame, .inl ⟨_, to, next⟩⟩,
      .inl ⟨_, to, next, held⟩⟩
  have next : ∀ {a}, y.fp = x.fp → y.pc = x.pc + a → Tag.free t (Tag.propose t) (o + a) →
      Within m base ws t F₀ y := fun hfp to dst =>
    advance hfp (by rw [to, pc, Nat.add_assoc]) (Tag.unmarked (m := m) (x := y) dst).1 (Tag.unmarked (m := m) (x := y) dst).2
  have jump : ∀ {v : Int}, y.fp = x.fp → y.pc = (x.pc + (Felt.ofInt v).val) % PRIME →
      (target o v).any (Tag.free t (Tag.propose t)) → Within m base ws t F₀ y := by
    intro v hfp to dst
    obtain ⟨a, there, good⟩ := Tag.destination ok hb pc dst to
    exact advance hfp there (Tag.unmarked (m := m) (x := y) good).1 (Tag.unmarked (m := m) (x := y) good).2
  match body, so, sem with
  | .assertEq dst r, so, sem =>
    obtain ⟨next, store⟩ := Bool.and_eq_true_iff.mp so
    exact advance sem.2.2.2 (by rw [sem.2.1, pc, Nat.add_assoc]) next (Tag.stored tag store sem)
  | .qm31 .., so, ⟨_, to, _, fp⟩ | .blake .., so, ⟨_, to, _, fp⟩
  | .addAp _, so, ⟨_, _, to, _, fp⟩ => exact next fp to so
  | .jump (.imm v) true, so, ⟨_, hw, to, _, fp⟩ =>
    cases Option.some.inj hw
    exact jump fp to so
  | .jump (.deref ⟨.ap, k⟩) true, so, ⟨_, hw, to, _, fp⟩ =>
    simp only [Tag.succ, Option.any_eq_true, Prod.exists, Bool.and_eq_true, beq_iff_eq] at so
    obtain ⟨_, v, marked, rfl, target⟩ := so
    cases Option.some.inj (hw.symm.trans (tag _ _ marked))
    exact jump fp to ((Option.any_eq_true ..).mpr target)
  | .jnz (.imm v) c, so, ⟨z, _, zero, nonzero, _, fp⟩ =>
    by_cases h : z = 0
    · exact next fp (zero h) (Bool.and_eq_true_iff.mp so).1
    · obtain ⟨_, hw, to⟩ := nonzero h
      cases Option.some.inj hw
      exact jump fp to (Bool.and_eq_true_iff.mp so).2
  | .call (.imm v) true, so, sem =>
    simp only [Tag.succ, Bool.and_eq_true, Option.any_eq_true, Bool.or_eq_true, beq_iff_eq] at so
    obtain ⟨clear, a, ha, there⟩ := so
    have st := (Bool.and_eq_true_iff.mp clear).1
    have near : a ≤ ws.length := there.elim
      (fun h => Nat.le_of_lt (Tag.lt ok (Bool.and_eq_true_iff.mp h).1)) Nat.le_of_eq
    have big := prime_big
    have lt := Tag.lt ok st
    obtain ⟨r1, r2⟩ := call_frame sem ap
    obtain ⟨_, hw, _, _, to, _, fp⟩ := sem
    cases Option.some.inj hw
    have dest : y.pc = base + a := by
      unfold target at ha
      split at ha
      · cases ha
        change y.pc = (x.pc + (Felt.ofInt v).val) % PRIME at to
        rw [to, rel_target (by omega) (by omega), pc]; omega
      · cases ha
    have site : Good base t (Felt.ofNat' (x.pc + Instr.size ⟨.call (.imm v) true, inc⟩)).val :=
      ⟨_, by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]; omega, st, Table.retSite_of e⟩
    have saved : FrameOk m base t F₀ (Felt.ofNat' x.fp).val := by
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt h.inv.fp]; exact h.inv.frame
    rcases there with here | rfl
    · obtain ⟨starts, held⟩ := Tag.unmarked (m := m) (x := y) here
      exact ⟨⟨by omega, .call r1 site r2 saved, .inl ⟨_, dest, starts⟩⟩, .inl ⟨_, dest, starts, held⟩⟩
    · exact ⟨⟨by omega, .call r1 site r2 saved, .inr ⟨by omega, _, _, r1, site, r2, saved⟩⟩, .inr dest⟩
  | .ret, so, sem => exact returnWithin ok (h.inv.frame.callee (ne o so pc)) sem

/-! ## The whole run -/

/-- **Containment** with a public word after the code. A run that reaches the caller passes the first
`return` of the entry frame, and is inside until then. -/
theorem first_return (ok : Tag.checked ws t (Tag.propose t) rets entries = true) (small : growthOk t g = true)
    (hl : Loaded m base ws)
    (word : Loaded m (base + ws.length) retInstr.words) (hb : base + ws.length < 2 ^ 64) {fin : Nat}
    (outside : fin < base ∨ base + ws.length < fin) {n : Nat} {x z : Registers}
    (run : RunS m (·.pc ≠ fin) n x z) (done : z.pc = fin) (start : Within m base ws t F₀ x)
    (short : x.ap + n * g < 2 ^ 64) :
    ∃ k u v, k + 1 ≤ n ∧
      RunS m (fun y => Within m base ws t F₀ y ∧ y.ap < 2 ^ 64 ∧ ¬ Leaves base rets F₀ y) k x u ∧
      Within m base ws t F₀ u ∧ Leaves base rets F₀ u ∧ u.ap < 2 ^ 64 ∧ Step m u v ∧ RunS m (·.pc ≠ fin) (n - k - 1) v z := by
  have away : ∀ x, Within m base ws t F₀ x → x.pc ≠ fin := fun x h => by
    rcases h.pc with ⟨o, pc, st, _⟩ | pc
    · have := Tag.lt ok st; omega
    · omega
  exact Target.returns_first away (fun x y h a => ap_step ok small hl word h a)
    (fun x y l h ap a => within_step ok hl word hb l h ap a) run done start short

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

private theorem enclosed_parts (h : enclosed p A = true) :
    Tag.checked A.casm.bytecode.toList (tableOf p A) (Tag.propose (tableOf p A)) (retAt p A.cert) (entriesOf A.cert) = true ∧
      growthOk (tableOf p A) maxGrowth = true ∧ nearTail A.casm.bytecode.toList (tableOf p A) = true ∧
      insideOk (tableOf p A) (pcOfCert A.cert p.stmts.size) = true ∧ segmentOk p A = true := by
  simp only [enclosed, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- A state inside that does not leave is live for the backend theorem. -/
private theorem live_of (h : Enclosed p A) (word : Loaded m (base + A.casm.bytecode.toList.length) retInstr.words)
    (there : Within m base A.casm.bytecode.toList (tableOf p A) F₀ x)
    (stay : ¬ Leaves base (retAt p A.cert) F₀ x) :
    (annotOf p A.casm A.cert A.md A.report.envs).Live m true base F₀ x := by
  obtain ⟨-, -, -, inside, -⟩ := enclosed_parts h.inside
  refine ⟨?_, fun ⟨r, fp⟩ => stay ⟨Target.retAt_complete r, fp⟩⟩
  rcases there.pc with ⟨o, pc, st, _⟩ | pc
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
  have free : Tag.free (tableOf p A) (Tag.propose (tableOf p A)) e := by
    simp only [Tag.checked, Bool.and_eq_true, List.all_eq_true] at ok
    exact ok.2 e (List.mem_filterMap.mpr ⟨some e, (List.of_mem_zip entry).2, rfl⟩)
  obtain ⟨st, held⟩ := Tag.unmarked (m := m) (x := l.start e) free
  have start : Within m l.base A.casm.bytecode.toList (tableOf p A) l.fp (l.start e) :=
    ⟨⟨by simp only [Layout.start]; omega, .entry, .inl ⟨e, rfl, st⟩⟩, .inl ⟨e, rfl, st, held⟩⟩
  obtain ⟨k, u, v, le, live, endWithin, ⟨⟨o, ho, upc⟩, ufp⟩, ua, last, rest⟩ :=
    first_return ok small hl word hb caller.1 acc.run acc.done start acc.short
  have ret : (annotOf p A.casm A.cert A.md A.report.envs).RetPc l.base u.pc := upc ▸ retAt_sound ho _
  obtain ⟨vpc, vfp, vap⟩ := Refine.ret_step (Target.ret_loaded h.checked h.complete hl ret) last (by omega)
    (by rw [ufp]; exact acc.saved) (by rw [ufp]; exact acc.ret) (by omega) (by omega)
  have final : z = v := Target.stopped rest vpc
  have shape : z = ⟨l.fin, u.ap, l.old⟩ := by cases v; simp_all
  have live' := live.mono fun x (hx : _ ∧ _ ∧ _) => live_of h word hx.1 hx.2.2
  have bounded := Target.prefix_ap (live := (annotOf p A.casm A.cert A.md A.report.envs).Live m true l.base l.fp)
    live (fun _ x => x.2.1) ua fun stay => stay.2 ⟨ret, ufp⟩
  have same : RcAir p i.f m (l.start e) u := by
    intro cell q abi
    obtain ⟨P, read, small, seg⟩ := air cell q abi
    refine ⟨P, read, small, fun Q hQ => seg Q ?_⟩
    rw [shape]
    exact hQ
  have len : k < 2 ^ 64 := by have := acc.short; simp only [maxGrowth] at this; omega
  have htail : RcTail A.report A.casm m l.base := fun _ => by simpa using word
  have rc : ∀ j x i comp, RunS m ((annotOf p A.casm A.cert A.md A.report.envs).Live m true l.base l.fp)
      j (l.start e) x → x.pc = l.base + pcOfCert A.cert i → i < p.stmts.size →
      compAt p A.casm A.cert A.md A.report.envs i = some comp → RcHyp m x comp := by
    rcases Bool.or_eq_true_iff.mp seg with generic | tagged
    · exact check_rc h.checked h.complete generic entry hl region total rfl rfl live' ret ufp bounded len same htail
    · refine check_rc_with h.checked h.complete tagged entry hl region total rfl rfl live' ret ufp
        bounded ?_ len same htail
      intro j x run o pc
      have there : Within m l.base A.casm.bytecode.toList (tableOf p A) l.fp x := by
        rcases live.on_terminal live' (fun hx => hx.2 ⟨ret, ufp⟩) run with hx | rfl
        · exact hx.1
        · exact endWithin
      unfold codeTags
      split
      · rename_i low
        rcases there.pc with ⟨o', pc', _, held'⟩ | pc'
        · cases show o' = o by omega
          exact held'
        · simp only [Array.length_toList] at pc'
          omega
      · exact fun _ _ h => by cases h
  have liveEq : (notes p A).Live = (annotOf p A.casm A.cert A.md A.report.envs).Live := Annot.recorded_live _
  have retEq : (notes p A).RetPc = (annotOf p A.casm A.cert A.md A.report.envs).RetPc := Annot.recorded_retPc _
  exact ⟨k, u, by omega, ⟨by rw [liveEq]; exact live', by rw [retEq]; exact ret, ufp,
    by rw [liveEq]; exact bounded, by rw [liveEq]; exact rc⟩, shape⟩

end HairyCairoChecker.V1.Starknet
