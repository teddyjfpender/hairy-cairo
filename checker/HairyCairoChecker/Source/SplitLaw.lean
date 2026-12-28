import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.Source.CompiledSplit

/-!
# What every run of the split has checked

The split writes a number below `2 ^ 128` as four words of 32 bits. The first theorems are arithmetic on natural
numbers. The others accept any memory and any returning run that the backend allows, so they do not assume that the
hints of the compiler were run.
-/

namespace HairyCairoChecker.Source.SplitLaw

/-- Little-endian base-2^32 digits of an unsigned integer. -/
def limbs (n : Nat) : List Nat :=
  [n % 2^32, n / 2^32 % 2^32, n / 2^64 % 2^32, n / 2^96 % 2^32]

/-- The eight natural range-check values in their required order. -/
def cells (n : Nat) : List Nat :=
  (limbs n).flatMap fun a => [a, a + (2^128 - 2^32)]

/-- Exact reconstruction, including the raw input bound. Larger integers
cannot be represented by dropping all but their four low words. -/
theorem limbs_iff (n a b c d : Nat) :
    n < 2^128 ∧ limbs n = [a, b, c, d] ↔
    a < 2^32 ∧ b < 2^32 ∧ c < 2^32 ∧ d < 2^32 ∧
    n = ((d * 2^32 + c) * 2^32 + b) * 2^32 + a := by
  simp only [limbs, List.cons.injEq, and_true]
  omega

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker HairyCairoChecker.V1

/-- Each guaranteed output is a singleton Sierra cell. -/
def outputs (n : Nat) : List Sierra.Value :=
  (limbs n).map fun a => [Felt.ofNat' a]

/-- The strong Sierra relation has exactly the independently computed answer.
This does not assume that a weaker producer already gave bounded outputs. -/
theorem guaranteed_iff (x : Felt) (branch : Nat) (ys : List Sierra.Value) :
    guaranteedWords.rel branch [[x]] ys ↔ x.val < 2^128 ∧ branch = 0 ∧ ys = outputs x.val := by
  constructor
  · rintro ⟨rfl, _, a, b, c, d, input, rfl, law⟩
    cases input
    obtain ⟨bound, split⟩ := (limbs_iff ..).mpr law
    refine ⟨bound, rfl, ?_⟩
    rw [outputs, split]
    have read (v : Felt) : Felt.ofNat' v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    simp [read]
  · rintro ⟨bound, rfl, rfl⟩
    have read (n : Nat) : (Felt.ofNat' (n % 2^32)).val = n % 2^32 :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2^32)) (by decide))
    refine ⟨rfl, x, _, _, _, _, rfl, rfl, ?_⟩
    simp only [read]
    exact (limbs_iff ..).mp ⟨bound, rfl⟩

/-- Missing cells and reordered limbs change this observation. -/
def readCells (mem : Memory) (rc : Felt) : Option (List Nat) :=
  (List.range 8).mapM fun j => (mem (rc.val + j)).map Fin.val

private def pointer : CellRef := ⟨.fp, -4⟩
private def input : CellRef := ⟨.fp, -3⟩

-- Every check below is expressed in the original entry frame.
private def producer : Checks :=
  let k := DerefOrImm.imm (2^32)
  [times (tmp 0) (tmp 3) k, plus input (tmp 0) (.deref (tmp 5)),
   times (tmp 1) (tmp 4) k, plus (tmp 3) (tmp 1) (.deref (tmp 6)),
   times (tmp 2) (tmp 8) k, plus (tmp 4) (tmp 2) (.deref (tmp 7))]

private def verifier (j : Nat) : Checks :=
  [atPtr (tmp (5+j)) pointer (2*j), plus (tmp (9+j)) (tmp (5+j)) (.imm (2^128 - 2^32)),
   atPtr (tmp (9+j)) pointer (2*j+1)]

private def first : Checks := producer ++ (verifier 0 ++ (verifier 1 ++ verifier 2))
private def body : Checks := first ++ (verifier 3 ++ [plus (tmp 13) pointer (.imm 8)])

private def code (qs : Checks) : List Int := wordsOf (reserveInstr 3 :: qs.emit 3)

-- Neither the compiler nor an annotation supplies the equations used below.
private theorem first_image : Slice CompiledSplit.words 7 (code first) := by
  unfold Slice
  decide +kernel

private theorem body_image : Slice CompiledSplit.words 7 (code body) := by
  unfold Slice
  decide +kernel

/-- The four untrusted cells allocated for the producer's output. -/
def readWords (mem : Memory) (s : Registers) : Option (List Sierra.Value) :=
  evalRefs mem s [[.deref (tmp 5)], [.deref (tmp 6)], [.deref (tmp 7)], [.deref (tmp 8)]]

/-- Exact observations from the same write-once memory as the machine run. -/
structure Verified (mem : Memory) (s : Registers) (rc x : Felt) : Prop where
  /-- A successful check forces even the input bound. -/
  bounded : x.val < 2^128
  /-- All producer cells have the prescribed values and order. -/
  produced : readWords mem s = some (outputs x.val)
  /-- The stronger Sierra postcondition after discharging the guarantees. -/
  strong : guaranteedWords.rel 0 [[x]] (outputs x.val)
  /-- All eight range-check cells are present, including the adjusted copies. -/
  range : readCells mem rc = some (cells x.val)
  /-- The final store advances the original range-check pointer by eight. -/
  stored : (tmp 13).read mem s = some (rc + 8)

variable {mem : Memory} {s t : Registers} {rc x : Felt}

private theorem pair (j : Nat) (hj : j < 4) (hp : pointer.read mem s = some rc)
    (ranges : RcValid mem rc 8) (qs : (verifier j).Holds mem s) :
    ∃ a, (tmp (5+j)).read mem s = some a ∧ a.val < 2^32 ∧
      (mem (rc.val + 2*j)).map Fin.val = some a.val ∧
      (mem (rc.val + (2*j+1))).map Fin.val = some (a.val + (2^128 - 2^32)) := by
  obtain ⟨lo, add, hi, -⟩ := qs
  have ⟨a, ha, _⟩ := lo
  have firstCell := read_atPtr lo hp ha
  have secondCell := read_atPtr hi hp (read_plus add ha rfl)
  have bound := shifted_bound (x := a) (limit := 2^32) (by decide)
    (ranges _ (by omega) _ firstCell) (ranges _ (by omega) _ secondCell)
  refine ⟨a, ha, bound, by rw [firstCell]; rfl, ?_⟩
  rw [secondCell, Option.map_some, Felt.val_add,
    show (Felt.ofInt (2^128 - 2^32)).val = 2^128 - 2^32 by decide,
    Nat.mod_eq_of_lt (by have := PRIME_eq; omega)]

private theorem verified (hp : pointer.read mem s = some rc) (hx : input.read mem s = some x)
    (ranges : RcValid mem rc 8) (holds : body.Holds mem s) : Verified mem s rc x := by
  simp only [body, first, Checks.holds_append_iff] at holds
  obtain ⟨⟨eqs, checkA, checkB, checkC⟩, checkD, store, -⟩ := holds
  obtain ⟨a, ha, ba, c0, c1⟩ := pair 0 (by decide) hp ranges checkA
  obtain ⟨b, hb, bb, c2, c3⟩ := pair 1 (by decide) hp ranges checkB
  obtain ⟨c, hc, bc, c4, c5⟩ := pair 2 (by decide) hp ranges checkC
  obtain ⟨d, hd, bd, c6, c7⟩ := pair 3 (by decide) hp ranges checkD
  obtain ⟨mulA, addA, mulB, addB, mulC, addC, -⟩ := eqs
  have high := read_plus addC (read_times mulC hd rfl) hc
  have mid := read_plus addB (read_times mulB high rfl) hb
  have low := read_plus addA (read_times mulA mid rfl) ha
  have law := word_equation ba bb bc bd (Option.some.inj (hx.symm.trans low))
  have strong : guaranteedWords.rel 0 [[x]] [[a], [b], [c], [d]] :=
    ⟨rfl, x, a, b, c, d, rfl, rfl, ba, bb, bc, bd, law⟩
  obtain ⟨bound, _, right⟩ := (guaranteed_iff ..).mp strong
  refine ⟨bound, ?_, right ▸ strong, ?_, read_plus store hp rfl⟩
  · rw [← right]
    simp [readWords, evalRefs, RefExpr.eval, CellExpr.eval, List.mapM_cons, ha, hb, hc, hd]
  · have split := (limbs_iff ..).mpr ⟨ba, bb, bc, bd, law⟩
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at c0 c1 c2 c3 c4 c5 c6 c7
    simp [readCells, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
      List.mapM_cons, c0, c1, c2, c3, c4, c5, c6, c7, cells, split.2]

private structure Passed (mem : Memory) (s u : Registers) (qs : Checks) (steps : Nat) : Prop where
  equations : qs.Holds mem s
  pc : u.pc = s.pc + 2 + codeSize (qs.emit 3)
  fp : u.fp = s.fp
  ap : u.ap = s.ap + 3 + apIncs (qs.emit 3)
  count : steps = (qs.emit 3).length + 1

-- Cut a real execution at the first PC outside the selected block. The
-- symbolic equations follow from decode and Step at the actual memory.
private theorem blockPrefix {live : Registers → Prop} {n : Nat} (qs : Checks)
    (load : Loaded mem s.pc (code qs)) (valid : (qs.emit 3).all Instr.valid)
    (small : s.ap < 2^64) (run : RunS mem live n s t)
    (outside : ¬ InRange s.pc (2 + codeSize (qs.emit 3)) t.pc) :
    ∃ m u, m ≤ n ∧ RunS mem live m s u ∧ RunS mem live (n-m) u t ∧ Passed mem s u qs m := by
  let region := InRange s.pc (2 + codeSize (qs.emit 3))
  obtain ⟨m, u, le, front, tail, cut⟩ := RunS.split (fun w => region w.pc) run
  refine ⟨m, u, le, front.mono (fun _ h => h.2), tail, ?_⟩
  have exit : ¬ region u.pc := by
    rcases cut with stop | ⟨rfl, _⟩
    · exact stop
    · exact outside
  have path : RunIn mem region m s u := front.toRunIn (fun _ h => h.1)
  obtain ⟨reserve, block⟩ := loaded_cons.mp load
  have atStart : region s.pc := by unfold region InRange; omega
  obtain ⟨v, k, steps, ⟨a, ha, pc, ap, fp⟩, rest⟩ :=
    path.stepAt (ins := reserveInstr 3) atStart exit (by decide) reserve
  cases ha
  rw [apAdd_small (by omega) (by decide) (by decide)] at ap
  have advance : v.ap = s.ap + 3 := by omega
  have size : (reserveInstr 3).size = 2 := rfl
  rw [size] at pc block
  obtain ⟨holds, r, hlen, suffix⟩ := RunIn.asserts (code := qs.emit 3) (qs.isAssert 3) valid
    (by rw [pc]; exact block) (by unfold region InRange; omega) rest exit
  have final := v.afterAsserts_pc (qs.emit 3)
  obtain ⟨rfl, rfl⟩ := suffix.stop (by unfold region InRange; omega)
  refine ⟨Checks.of_run advance fp holds, ?_, ?_, ?_, by omega⟩
  · rw [final, pc]
  · rw [Registers.afterAsserts_fp, fp]
  · rw [Registers.afterAsserts_ap, advance]

/-- Exact register, stack and memory postcondition just before the top-level
RET. The 20 steps are the reservation and nineteen assertions in the split. -/
structure Conclusion (mem : Memory) (s t : Registers) (rc x : Felt) : Prop
    extends Verified mem s rc x where
  /-- Execution reaches the actual RET address. -/
  pc : t.pc = s.pc + 29
  /-- The frame is unchanged. -/
  fp : t.fp = s.fp
  /-- The allocation pointer accounts for all fourteen slots. -/
  ap : t.ap = s.ap + 14
  /-- The return stack contains the advanced pointer. -/
  stack : (stackRef 1).eval mem t = some [rc + 8]
  /-- Execution in the raw instruction semantics. -/
  machine : HairyCairoSpec.Casm.Run mem 20 s t

private theorem returns {A : Annot} (ready : CompiledSplit.ready A) {base k : Nat}
    (lo : 7 ≤ k) (hi : k ≤ 36) : A.RetPc base (base + k) ↔ k = 36 := by
  have h := CompiledSplit.return_iff ready (pc := 1+k) (by omega) (by omega)
  rw [show 37 = 1 + 36 by decide] at h
  simpa only [Annot.RetPc, Nat.add_left_cancel_iff] using h

private theorem stopped {inside : Registers → Prop} {n : Nat} (tail : RunS mem inside n s t)
    (stop : ¬inside s) : n = 0 ∧ s = t := by
  cases tail with
  | done => exact ⟨rfl, rfl⟩
  | step live _ _ => exact (stop live).elim

/-- Cut an enclosing run at a return of this frame or its caller. The
split's actual instructions force this frame's RET first. Both the AP
bound and range checks can come directly from the enclosing trace. -/
theorem toReturn {A : Annot} {base N : Nat} {live : Registers → Prop}
    (ready : CompiledSplit.ready A) (loaded : Loaded mem base CompiledSplit.words)
    (start : s.pc = base + 7) (params : (paramCells 2).eval mem s = some [rc, x])
    (small : s.ap < 2^64) (path : RunS mem live N s t)
    (halt : ∀ u, live u → ¬ (A.RetPc base u.pc ∧ u.fp = s.fp))
    (ret : A.RetPc base t.pc)
    (rcCheck : ∀ m u i comp, RunS mem live m s u → u.pc = base + A.pcOf i →
      i < A.n → A.comp i = some comp → RcHyp mem u comp) : Conclusion mem s t rc x := by
  change RefExpr.eval mem s [.deref pointer, .deref input] = some [rc, x] at params
  simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, Option.bind_eq_some_iff] at params
  obtain ⟨hp, hx⟩ := params
  have outside : ¬ InRange s.pc 29 t.pc := by
    intro inside
    unfold InRange at inside
    obtain ⟨i, hi, here, pc⟩ := ret
    change t.pc = base + A.pcOf i at pc
    have endPc : A.RetPc base (base + A.pcOf i) := ⟨i, hi, here, rfl⟩
    have := (returns ready (base := base) (k := A.pcOf i) (by omega) (by omega)).mp endPc
    omega
  have portion (qs : Checks) (sl : Slice CompiledSplit.words 7 (code qs)) :
      Loaded mem s.pc (code qs) := by
    rw [start]
    exact Loaded.slice loaded sl
  -- The fourth verifier has offset six and uses two cells. Its builtin
  -- obligation covers all eight cells starting at the entry pointer.
  obtain ⟨_, u, _, front, _, pre⟩ := blockPrefix first (portion _ first_image)
    (by decide +kernel) small path (by
      change ¬ InRange s.pc 23 t.pc
      unfold InRange at outside ⊢
      omega)
  have upto : u.pc = s.pc + 2 + 21 := pre.pc
  have ann : 14 < A.n ∧ A.pcOf 14 = 30 ∧ ∃ c, A.comp 14 = some c ∧
      c.rcBase = some (pointer, 6) ∧ c.rcUses = 2 := CompiledSplit.verifier ready 3
  obtain ⟨hi, here, comp, hc, loc, uses⟩ := ann
  have check : RcHyp mem u comp := rcCheck _ u 14 comp front (by
    change u.pc = base + A.pcOf 14
    rw [here]
    omega) hi hc
  have hptr : pointer.read mem u = some rc := by
    simp only [pointer, CellRef.read, CellRef.addr, Registers.base, pre.fp] at hp ⊢
    exact hp
  have ranges := check pointer 6 loc rc hptr
  rw [uses] at ranges
  obtain ⟨m, v, le, executed, tail, passed⟩ := blockPrefix body (portion _ body_image)
    (by decide +kernel) small path outside
  have last : v.pc = s.pc + 2 + 27 := passed.pc
  have terminal : ¬ live v := by
    intro hv
    apply halt v hv
    refine ⟨?_, passed.fp⟩
    rw [show v.pc = base + 36 by omega]
    exact (returns ready (by decide) (by decide)).mpr rfl
  obtain ⟨done, rfl⟩ := stopped tail terminal
  have count : m = 20 := passed.count
  have length : N = 20 := by omega
  have machine : HairyCairoSpec.Casm.Run mem 20 s v := by
    rw [← length]
    exact (path.toRunIn (P := fun _ => True) (fun _ _ => trivial)).toRun
  have advances : v.ap = s.ap + 3 + 11 := passed.ap
  have ap : v.ap = s.ap + 14 := by omega
  have law := verified hp hx ranges passed.equations
  refine ⟨law, by omega, passed.fp, ap, ?_, machine⟩
  have stored : CellRef.read mem v ⟨.ap, -1⟩ = some (rc + 8) :=
    (read_moved ap passed.fp (by decide)).trans law.stored
  change RefExpr.eval mem v [.deref ⟨.ap,-1⟩] = some [rc + 8]
  simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, stored]

/-- Every admissible returning execution from the split entry has the exact
natural digits and eight range-check values, independently of the producer's
choice of witness, the frame position and the initial range-check pointer. -/
theorem runs {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report} {f : SFunc}
    {base : Nat} (ok : CompiledSplit.ValidLayout p c cert md r f)
    (run : Automatic.Run p c cert md r f [[rc],[x]] mem base s t)
    (start : s.pc = base + 7) : Conclusion mem s t rc x := by
  simp only [CompiledSplit.ValidLayout, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨image, _⟩, ready⟩ := ok
  obtain ⟨_, _, path, bounds, rcCheck⟩ := run.trace
  exact toReturn ready (image ▸ run.loaded) start run.params (bounds 0 s (.done _))
    path (fun _ h => h.2) run.ret rcCheck

end HairyCairoChecker.Source.SplitLaw
