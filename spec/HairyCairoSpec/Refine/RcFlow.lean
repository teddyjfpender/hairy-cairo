import HairyCairoSpec.Refine.RcJump
import HairyCairoSpec.Refine.RcLoop
import HairyCairoSpec.Refine.RcSegment

/-! # The range-check pointer along a whole run

`Annot.simC` (`Refine/Calls.lean`) assumes the range-check premise `RcHyp` at every reachable
invocation. This file discharges that premise from the single AIR segment premise
(`RcSegment`, `Refine/RcSegment.lean`) for programs that pass a decidable check.

**The certificate** (`RcCert`) names, per statement, the *carrier*: the buffer `[cell] + k`
through which the statement sees the range-check pointer (or none, in a function that has no
pointer), the function the statement belongs to, and per function the stack slot at which its
`return`s hand the pointer back. The checker computes it from the Sierra program (the
executable plan in the checker's `RcPlan.lean`); nothing here trusts how.

**The check** (`rcValidB`) is local and value-free:
* an invocation's code is walked (`exitsOf`, `Refine/RcExits.lean`): at every exit, the target
  statement's carrier is the input cell (shifted by the exit's `ap` change) plus an offset no
  smaller than the input's, or a cell that the path wrote as `[cell] + n`; at a site that reads
  range-checked cells (`rcBase`) the carrier is exactly the site's buffer and every exit
  advances past all the cells its own path relies on (`usesOn`, decided by the zero tests the
  path went through; a path that does not settle the test counts the larger arm);
* the one loop the walk refuses and the check still follows is a dictionary squash, recognized
  by its code (`squashOf`, `Refine/RcLoop.lean`): the carrier is its range-check input, and it
  hands the pointer on in its own output cell, advanced by a data-dependent amount;
* an invocation may call a bare return outside the Sierra code (`rcArea`). `redeposit_gas`,
  `withdraw_gas` and `get_builtin_costs` with runtime prices and `local_into_box` call the word
  right after the loaded bytecode, and `const_as_box` the word that opens its constant segment.
  A word inside the bytecode must be `ret` in the bytecode itself. The word after the bytecode is
  not part of the artifact, so it is accepted only when the certificate says that it relies on it
  (`RcCert.tail`), and every theorem below then asks for a `ret` there (`htail`);
* a call passes the carrier at the stack top to the callee's matching parameter cell, and the
  carrier comes back in the callee's return slot; a callee without a pointer leaves a carrier
  that lives in the caller's frame (`fp`-based) untouched;
* a statement that reads range-checked cells is the only statement at its pc.

**The theorem** (`Annot.rcFlow`) follows the pointer along the run, by the same induction as
`Annot.simC` but using only the code (never a libfunc's refinement theorem, which would need the
premise being proved): the pointer value moves monotonically from the received pointer to the
returned one, and at every state of the run whose pc is a site, the site's window
`[P, P + k + rcUses.eval)` lies between them (`RcGood`). `Annot.rc_of_segment` then gives `RcHyp` at
every reachable invocation from the AIR's segment premise on the received and returned
pointers, which is exactly the `hrc` hypothesis of `Annot.simC`/`Annot.soundC`.

**Jump tables are refused.** A match with more than two arms jumps by a selector it reads from
memory (`enum_match`, `enum_boxed_match`). The code alone does not say that the selector is one of
the table's. The Sierra typing that says so is proved forward along the run (`Annot.simC`) from the
range checks of the earlier sites, and those range checks are what this file derives from the
*final* pointer. A run with a bad selector could leave the table for any statement and return a
smaller pointer, so that the earlier windows lie outside the checked segment. Until the selector's
validity is proved without the range checks, the walk refuses the computed jump and the program
keeps its `range_check` premises.

The pointer advances at most `rcStep` per VM step (a walked invocation at most `rcStep` in all, a
squash at most one cell per step), so it cannot wrap around the field when the run is shorter than about `2^235` steps
(the hypothesis `hbound`).
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The range-check certificate of an annotated program. -/
structure RcCert where
  /-- The carrier buffer `(cell, k)` at statement `i`: the pointer is `[cell] + k`. -/
  car : Nat → Option (CellRef × Nat)
  /-- The entry statement of the function statement `i` belongs to. -/
  owner : Nat → Nat
  /-- Per function entry: the return slot `[ap - slot]` of the pointer. -/
  slot : Nat → Option Nat
  /-- `ap - fp` at statement `i`, when known. -/
  off : Nat → Option Nat
  /-- Per function entry: `ap - fp` at its returns, when known. -/
  ret : Nat → Option Nat
  /-- Whether the certificate relies on a `ret` in the word right after the loaded bytecode. The
  runner writes that word, so the theorems then take it as a premise. -/
  tail : Bool := false

/-- The most range-checked cells an invocation relies on over all its paths: `k + rcUses.upper`
for buffer `(cell, k)`. Zero means the invocation is not a site. -/
def rcWindow (c : Compiled) : Nat :=
  match c.rcBase with
  | some (_, k) => k + c.rcUses.upper
  | none => 0

/-- The largest pointer advance one invocation may make. -/
def rcStep : Nat := 65536

/-- The new carrier `b` at an exit with `ap` change `d` and path facts `fs`, as an offset from
the value of the input carrier's cell `cell`. -/
def rcMove (fs : List ExitFact) (cell : CellRef) (d : Nat) (b : CellRef × Nat) : Option Nat :=
  if toEntry d b.1 == cell then some b.2 else
  match copyOf fs (toEntry d b.1) with
  | some (src, n) => if src == cell then some (n + b.2) else none
  | none => none

/-- The Sierra branch target of an exit at offset `o` of invocation `i`. -/
def rcTarget (A : Annot) (i o : Nat) (brs : List (Nat × List Nat)) : Option Nat :=
  (brs.map Prod.fst).find? fun t =>
    decide (t < A.n) && A.pcOf t == A.pcOf i + o && (o != 0 || t == i + 1)

/-- The carrier moves from `ci` to `ct` across an exit of `c`. At a site the new pointer covers
every cell the exit's own path relies on. -/
def rcCarOk (c : Compiled) (fs : List ExitFact) (d : Nat) :
    Option (CellRef × Nat) → Option (CellRef × Nat) → Bool
  | none, none => true
  | some (cell, k), some b =>
    match rcMove fs cell d b with
    | none => false
    | some k' => decide (k ≤ k') && decide (k' ≤ k + rcStep) && (k' == k || decide (0 < c.size)) &&
        (rcWindow c == 0 || decide (k + usesOn fs c.rcUses ≤ k'))
  | _, _ => false

/-- A known `ap - fp` offset moves by the exit's `ap` change `d`. -/
def rcOffOk (oi ot : Option Nat) (d : Nat) : Bool :=
  match ot with
  | none => true
  | some b => oi.any (fun a => b == a + d)

/-- One exit `(o, d, fs)` of invocation `i`. -/
def rcExitOk (A : Annot) (R : RcCert) (i : Nat) (c : Compiled) (brs : List (Nat × List Nat))
    (x : Nat × Nat × List ExitFact) : Bool :=
  match rcTarget A i x.1 brs with
  | none => false
  | some t => R.owner t == R.owner i && rcOffOk (R.off i) (R.off t) x.2.1 &&
      rcCarOk c x.2.2 x.2.1 (R.car i) (R.car t)

/-- An invocation the exit walk refuses because its code loops: a dictionary squash. It must
claim no range-check window, take the carrier as its range-check buffer and hand it on in its own
output cell. Its `ap` change depends on the data, so the successor may claim no offset. -/
def rcSquashOk (A : Annot) (R : RcCert) (i : Nat) (c : Compiled) (brs : List (Nat × List Nat)) :
    Bool :=
  match squashOf c.code with
  | none => false
  | some x => rcWindow c == 0 && R.car i == some x.rc &&
      match rcTarget A i c.size brs with
      | none => false
      | some t => R.owner t == R.owner i && R.off t == none && R.car t == some squashOut

/-- The word at offset `a` of the program is a bare return: a `ret` in the bytecode, or the word
right after the bytecode when the certificate relies on it (`RcCert.tail`). -/
def rcRetAt (A : Annot) (R : RcCert) (a : Nat) : Bool :=
  (A.words.drop a).take retInstr.words.length == retInstr.words || (R.tail && a == A.words.length)

/-- Where the code of invocation `i` may call out to. Code without a `call` gets no area, and its
run then never leaves it for one. A dictionary squash calls only into its own code (its recursion),
and `squash_pointer` covers it whole, so it gets none either. -/
def rcArea (A : Annot) (R : RcCert) (i : Nat) (code : List Instr) : Option RetArea :=
  if code.any isCall && (squashOf code).isNone then some ⟨A.pcOf A.n - A.pcOf i, fun k => rcRetAt A R (A.pcOf i + k)⟩
  else none

/-- A site reads through its carrier and has code, so no other statement with code shares its
pc. -/
def rcSiteOk (A : Annot) (R : RcCert) (i : Nat) (c : Compiled) : Bool :=
  rcWindow c == 0 || (R.car i == c.rcBase && decide (0 < A.size i))

/-- No range-check window is claimed at a statement that is not an invocation. -/
def rcClear (A : Annot) (i : Nat) : Bool := (A.comp i).all (rcWindow · == 0)

/-- The carrier across a call. A carrier that the callee does not receive keeps its cell: an
`fp`-based cell is untouched, an `ap`-based one is shifted by the callee's known `ap` change. -/
def rcCallOk (R : RcCert) (i entry : Nat) :
    Option (CellRef × Nat) → Option (CellRef × Nat) → Bool
  | none, none => R.car (i + 1) == none
  | some (cell, k), none =>
    match R.ret entry with
    | some r => R.car (i + 1) == some (cell.shift (r + 2), k)
    | none => cell.register == .fp && R.car (i + 1) == some (cell, k)
  | some (cell, k), some (cell', k') =>
    k == 0 && k' == 0 && cell.register == .ap && cell' == ⟨.fp, cell.offset - 2⟩ &&
      match R.slot entry with
      | some q => R.car (i + 1) == some (⟨.ap, -(q : Int)⟩, 0)
      | none => false
  | none, some _ => false

/-- Known offsets across a call: the callee starts at `ap = fp`, and the caller resumes with
the callee's known `ap` change plus the two cells `call` pushed. -/
def rcCallOffOk (R : RcCert) (i entry : Nat) : Bool :=
  (R.off entry == none || R.off entry == some 0) &&
    match R.off (i + 1) with
    | none => true
    | some b => match R.off i, R.ret entry with
      | some a, some r => b == a + r + 2
      | _, _ => false

/-- The statement check with optional proven jump displacements. The check of
the range-check carrier on each exit is independent of how that exit is found. -/
def rcStmtWith (tags : RcTags) (A : Annot) (R : RcCert) (i : Nat) : Bool :=
  match A.stmt i with
  | none => false
  | some (.invoke _ _ brs) =>
    match A.comp i with
    | none => false
    | some c => rcSiteOk A R i c &&
      match exitsWith (tags (A.pcOf i)) c.code (rcArea A R i c.code) with
      | none => rcSquashOk A R i c brs
      | some exits => exits.all (rcExitOk A R i c brs)
  | some (.call entry _ _ _) =>
    rcClear A i && R.owner (i + 1) == R.owner i && R.owner entry == entry &&
      rcCallOffOk R i entry && rcCallOk R i entry (R.car i) (R.car entry)
  | some (.ret _) =>
    rcClear A i && (R.ret (R.owner i)).all (fun r => R.off i == some r) &&
      match R.car i with
      | none => true
      | some b =>
        match R.slot (R.owner i) with
        | some q => b == (⟨.ap, -(q : Int)⟩, 0)
        | none => false

/-- **The check at one statement**, without path facts from a surrounding run. -/
def rcStmtOkB (A : Annot) (R : RcCert) (i : Nat) : Bool :=
  rcStmtWith (fun _ => none) A R i

/-- The tagged variant needs proof of every tag on every reachable path. -/
def rcValidWith (tags : RcTags) (A : Annot) (R : RcCert) : Bool :=
  (List.range A.n).all (rcStmtWith tags A R)

/-- **The check.** Every statement passes. -/
def rcValidB (A : Annot) (R : RcCert) : Bool := (List.range A.n).all (rcStmtOkB A R)

variable {c : Compiled} {B : Nat} {x : Registers}

theorem rcValidWith_stmt {tags : RcTags} {A : Annot} {R : RcCert} (h : rcValidWith tags A R = true)
    {i : Nat} (hi : i < A.n) : rcStmtWith tags A R i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem rcValidB_stmt {A : Annot} {R : RcCert} (h : rcValidB A R = true) {i : Nat} (hi : i < A.n) :
    rcStmtOkB A R i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-! ## What the check says -/

theorem rcClear_window {A : Annot} {i : Nat} (h : rcClear A i = true) (hc : A.comp i = some c) : rcWindow c = 0 := by
  simp only [rcClear, hc, Option.all_some, beq_iff_eq] at h
  exact h

/-- Only invocations carry windows, and a site reads through its carrier and has code. -/
theorem rcSite_of_valid {A : Annot} {R : RcCert} {tags : RcTags} (h : rcValidWith tags A R = true) {j : Nat} (hj : j < A.n)
    (hc : A.comp j = some c) (hw : rcWindow c ≠ 0) : R.car j = c.rcBase ∧ 0 < A.size j := by
  have hb := rcValidWith_stmt h hj
  unfold rcStmtWith at hb
  split at hb
  · cases hb
  · rw [hc] at hb
    simp only [Bool.and_eq_true] at hb
    have := hb.1
    simp only [rcSiteOk, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with h0 | ⟨h1, h2⟩
    · exact absurd h0 hw
    · exact ⟨h1, h2⟩
  · simp only [Bool.and_eq_true] at hb
    exact absurd (rcClear_window hb.1.1.1.1 hc) hw
  · simp only [Bool.and_eq_true] at hb
    exact absurd (rcClear_window hb.1.1 hc) hw

/-- Two statements with code never share a pc. -/
theorem rcSized_eq {A : Annot} (layout : A.Contiguous) {i j : Nat} (hi : i < A.n) (hj : j < A.n)
    (hsi : 0 < A.size i) (hsj : 0 < A.size j) (h : A.pcOf i = A.pcOf j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have h1 := layout.mono (i := i + 1) (j := j) hlt (by omega)
    rw [layout i hi] at h1
    omega
  · exact heq
  · have h1 := layout.mono (i := j + 1) (j := i) hgt (by omega)
    rw [layout j hj] at h1
    omega

theorem pc_between {A : Annot} (layout : A.Contiguous) {i j : Nat} (hi : i < A.n) (hj : j < A.n)
    (h1 : A.pcOf i < A.pcOf j) (h2 : A.pcOf j < A.pcOf i + A.size i) : False := by
  rcases Nat.lt_or_ge i j with hlt | hge
  · have := layout.mono (i := i + 1) (j := j) hlt (by omega)
    rw [layout i hi] at this
    omega
  · have := layout.mono (i := j) (j := i) hge (by omega)
    omega

/-- The words a checked helper call relies on hold `ret`: those inside the bytecode because it is
loaded, the one after it by the premise `htail`. -/
theorem rcArea_loaded {A : Annot} {R : RcCert} {mem : Memory} {base i : Nat} {code : List Instr}
    (hload : Loaded mem base A.words)
    (htail : R.tail = true → Loaded mem (base + A.words.length) retInstr.words) :
    RetArea.Loaded (rcArea A R i code) mem (base + A.pcOf i) := by
  intro a ha k hk
  unfold rcArea at ha
  split at ha <;> cases ha
  simp only [rcRetAt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rw [Nat.add_assoc]
  rcases hk with h | ⟨h, heq⟩
  · refine Loaded.slice hload ⟨?_, h⟩
    have eq := congrArg List.length h
    have pos : 0 < retInstr.words.length := by decide
    simp only [List.length_take, List.length_drop] at eq
    omega
  · rw [heq]; exact htail h

theorem rcArea_squash {A : Annot} {R : RcCert} {i : Nat} {code : List Instr} {x : Squash.Inputs}
    (h : squashOf code = some x) : rcArea A R i code = none := by simp [rcArea, h]

/-- Outside its own code an invocation's run is past all Sierra code, and the code is not
empty. -/
theorem rcArea_outside {A : Annot} {R : RcCert} {i base pc : Nat} {code : List Instr}
    (hi : A.pcOf i ≤ A.pcOf A.n) {a : RetArea} (ha : rcArea A R i code = some a)
    (h : base + A.pcOf i + a.stop ≤ pc) : base + A.pcOf A.n ≤ pc ∧ 0 < codeSize code := by
  unfold rcArea at ha
  split at ha <;> cases ha
  rename_i hc
  refine ⟨by simp only at h; omega, ?_⟩
  cases code with
  | nil => simp at hc
  | cons x xs => rw [codeSize_cons]; have := Instr.size_pos x; omega

theorem rcTarget_facts {A : Annot} {i o t : Nat} {brs : List (Nat × List Nat)}
    (h : rcTarget A i o brs = some t) :
    t < A.n ∧ A.pcOf t = A.pcOf i + o ∧ (o = 0 → t = i + 1) := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    ne_eq] at hp
  refine ⟨hp.1.1, hp.1.2, fun h0 => ?_⟩
  rcases hp.2 with h1 | h1
  · exact absurd h0 h1
  · exact h1

theorem rcExitOk_facts {A : Annot} {R : RcCert} {i : Nat} {brs : List (Nat × List Nat)} {o d : Nat} {fs : List ExitFact}
    (h : rcExitOk A R i c brs (o, d, fs) = true) :
    ∃ t, t < A.n ∧ A.pcOf t = A.pcOf i + o ∧ (o = 0 → t = i + 1) ∧ R.owner t = R.owner i ∧
      rcOffOk (R.off i) (R.off t) d = true ∧ rcCarOk c fs d (R.car i) (R.car t) = true := by
  unfold rcExitOk at h
  split at h
  · cases h
  · rename_i t ht
    obtain ⟨h1, h2, h3⟩ := rcTarget_facts ht
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨t, h1, h2, h3, h.1.1, h.1.2, h.2⟩

theorem rcMove_sound {mem : Memory} {u w : Registers} {fs : List ExitFact} {cell : CellRef} {d : Nat}
    {b : CellRef × Nat} {k' : Nat} {p : Felt} (h : rcMove fs cell d b = some k')
    (hfs : ∀ f ∈ fs, f.Holds mem u) (hap : w.ap = u.ap + d) (hfp : w.fp = u.fp)
    (hp : cell.read mem u = some p) (hb : p.val + k' < PRIME) :
    ∃ p' : Felt, b.1.read mem w = some p' ∧ p.val ≤ p'.val ∧ p'.val + b.2 = p.val + k' := by
  have hr := read_toEntry (mem := mem) hap hfp b.1
  unfold rcMove at h
  split at h
  · rename_i he
    simp only [beq_iff_eq] at he
    cases h
    refine ⟨p, ?_, Nat.le_refl _, rfl⟩
    rw [← hr, he, hp]
  · split at h
    · rename_i src n hfind
      split at h
      · rename_i hsrc
        simp only [beq_iff_eq] at hsrc
        cases h
        obtain ⟨y, hy, hdy⟩ := hfs _ (copyOf_mem hfind)
        rw [hsrc, hp] at hy
        cases hy
        have hn : (Felt.ofNat' n).val = n := by
          rw [Felt.val_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hv : (p + Felt.ofNat' n).val = p.val + n := by
          rw [Felt.val_add_of_lt (by omega), hn]
        refine ⟨p + Felt.ofNat' n, ?_, by omega, by omega⟩
        rw [← hr, hdy]
      · cases h
    · cases h

/-- **One exit.** What `rcCarOk` gives about the pointer: it moves from `q` to some `q'` no
smaller and at most `rcStep` larger, only in code that takes a step, and past every cell the
path taken from `u` relies on. -/
theorem rcCarOk_step {mem : Memory} {u w : Registers} {c : Compiled} {fs : List ExitFact} {d : Nat}
    {ci ct : Option (CellRef × Nat)} {start q : Nat} (h : rcCarOk c fs d ci ct = true)
    (hfs : ∀ f ∈ fs, f.Holds mem u) (hap : w.ap = u.ap + d) (hfp : w.fp = u.fp)
    (hptr : ∀ cell k, ci = some (cell, k) →
      ∃ p : Felt, cell.read mem u = some p ∧ start ≤ p.val ∧ p.val + k = q)
    (hq : q + rcStep < PRIME) :
    ∃ q', q ≤ q' ∧ q' ≤ q + rcStep ∧ (q' ≠ q → 0 < c.size) ∧ (ci = none → q' = q) ∧
      ct.isSome = ci.isSome ∧
      (∀ cell k, ct = some (cell, k) →
        ∃ p : Felt, cell.read mem w = some p ∧ start ≤ p.val ∧ p.val + k = q') ∧
      (ci.isSome = true → rcWindow c ≠ 0 → q + c.rcUses.eval mem u ≤ q') := by
  match ci, ct, h with
  | none, none, _ =>
    refine ⟨q, Nat.le_refl _, Nat.le_add_right _ _, fun h => absurd rfl h, fun _ => rfl, rfl, ?_, ?_⟩
    · intro _ _ h; cases h
    · intro h; cases h
  | some (cell, k), some b, h =>
    simp only [rcCarOk] at h
    split at h
    · cases h
    rename_i k' hmv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨p, hp, hs, hpq⟩ := hptr cell k rfl
    have hstep : rcStep = 65536 := rfl
    obtain ⟨p', hp', hpp, hpk⟩ := rcMove_sound hmv hfs hap hfp hp (by omega)
    refine ⟨p.val + k', by omega, by omega, fun hne => ?_, (fun h => nomatch h), rfl, ?_, ?_⟩
    · rcases h3 with h3 | h3
      · exact absurd (by omega) hne
      · exact h3
    · intro cell' k'' hb
      cases hb
      exact ⟨p', hp', by omega, hpk⟩
    · intro _ hw
      rcases h4 with h4 | h4
      · exact absurd h4 hw
      · have := usesOn_sound hfs c.rcUses
        omega
  | none, some _, h => simp [rcCarOk] at h
  | some _, none, h => simp [rcCarOk] at h

theorem rcSquashOk_facts {A : Annot} {R : RcCert} {i : Nat} {c : Compiled}
    {brs : List (Nat × List Nat)} (h : rcSquashOk A R i c brs = true) :
    ∃ x t, squashOf c.code = some x ∧ rcWindow c = 0 ∧ R.car i = some x.rc ∧ t < A.n ∧
      A.pcOf t = A.pcOf i + c.size ∧ (c.size = 0 → t = i + 1) ∧ R.owner t = R.owner i ∧
      R.off t = none ∧ R.car t = some squashOut := by
  unfold rcSquashOk at h
  split at h
  · cases h
  rename_i x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hw, hc⟩, h⟩ := h
  split at h
  · cases h
  rename_i t ht
  obtain ⟨h1, h2, h3⟩ := rcTarget_facts ht
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨x, t, hx, hw, hc, h1, h2, h3, h.1.1, h.1.2, h.2⟩

theorem rcOffOk_some {oi ot : Option Nat} {d : Nat} (h : rcOffOk oi ot d = true) {b : Nat}
    (hb : ot = some b) : ∃ a, oi = some a ∧ b = a + d := by
  subst hb
  simp only [rcOffOk] at h
  cases hoi : oi with
  | none => rw [hoi] at h; cases h
  | some a =>
    rw [hoi] at h
    simp only [Option.any_some, beq_iff_eq] at h
    exact ⟨a, rfl, h⟩

theorem rcCallOffOk_facts {R : RcCert} {i entry : Nat} (h : rcCallOffOk R i entry = true) :
    (∀ a, R.off entry = some a → a = 0) ∧
    (∀ b, R.off (i + 1) = some b →
      ∃ a r, R.off i = some a ∧ R.ret entry = some r ∧ b = a + r + 2) := by
  simp only [rcCallOffOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases h1 with h1 | h1 <;> rw [h1] at ha <;> cases ha; rfl
  · rw [hb] at h2
    simp only at h2
    split at h2
    · rename_i a r ha hr
      simp only [beq_iff_eq] at h2
      exact ⟨a, r, ha, hr, h2⟩
    · cases h2

theorem rcCallOk_cases {R : RcCert} {i entry : Nat} {ci ce : Option (CellRef × Nat)}
    (h : rcCallOk R i entry ci ce = true) :
    (ci = none ∧ ce = none ∧ R.car (i + 1) = none) ∨
    (∃ cell k, ci = some (cell, k) ∧ ce = none ∧
      ((cell.register = .fp ∧ R.car (i + 1) = some (cell, k)) ∨
        ∃ r, R.ret entry = some r ∧ R.car (i + 1) = some (cell.shift (r + 2), k))) ∨
    (∃ cell sl, ci = some (cell, 0) ∧ ce = some (⟨.fp, cell.offset - 2⟩, 0) ∧
      cell.register = .ap ∧ R.slot entry = some sl ∧ R.car (i + 1) = some (⟨.ap, -(sl : Int)⟩, 0)) := by
  match ci, ce, h with
  | none, none, h =>
    simp only [rcCallOk, beq_iff_eq] at h
    exact .inl ⟨rfl, rfl, h⟩
  | some (cell, k), none, h =>
    simp only [rcCallOk] at h
    split at h
    · rename_i r hr
      simp only [beq_iff_eq] at h
      exact .inr (.inl ⟨cell, k, rfl, rfl, .inr ⟨r, hr, h⟩⟩)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inr (.inl ⟨cell, k, rfl, rfl, .inl ⟨h.1, h.2⟩⟩)
  | some (cell, k), some (cell', k'), h =>
    simp only [rcCallOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    subst h1 h2 h4
    split at h5
    · rename_i sl hsl
      simp only [beq_iff_eq] at h5
      exact .inr (.inr ⟨cell, sl, rfl, rfl, h3, hsl, h5⟩)
    · cases h5
  | none, some _, h => simp [rcCallOk] at h

/-- Where the certificate says `car`, the cell holds a range-check pointer at or above `start`, and with
its offset it is `q`. -/
def RcPtr (mem : Memory) (start q : Nat) (u : Registers) (car : Option (CellRef × Nat)) : Prop :=
  ∀ cell k, car = some (cell, k) → ∃ p : Felt, cell.read mem u = some p ∧ start ≤ p.val ∧ p.val + k = q

section RcCall
variable {R : RcCert} {i entry : Nat} (ok : rcCallOk R i entry (R.car i) (R.car entry) = true)
include ok

theorem rcCall_same : (R.car (i + 1)).isSome = (R.car i).isSome := by
  rcases rcCallOk_cases ok with ⟨h1, -, h2⟩ | ⟨_, _, h1, -, ⟨-, h2⟩ | ⟨_, -, h2⟩⟩ |
      ⟨_, _, h1, -, -, -, h2⟩ <;> rw [h1, h2] <;> rfl

/-- A caller without a pointer cannot give one to the callee. -/
theorem rcCall_none (none_ : R.car i = none) : R.car entry = none := by
  rcases rcCallOk_cases ok with ⟨-, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
  · exact h
  · rw [none_] at h; cases h
  · rw [none_] at h; cases h

variable {mem : Memory} {start q : Nat} {u w v : Registers}

/-- The callee gets the pointer of its caller. -/
theorem rcCall_enter (ptr : RcPtr mem start q u (R.car i)) (fp : w.fp = u.ap + 2) :
    RcPtr mem start q w (R.car entry) := by
  intro cell' k' hce
  rcases rcCallOk_cases ok with ⟨-, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨⟨rg, o⟩, sl, hci, hce', hreg, -, -⟩
  · rw [h] at hce; cases hce
  · rw [h] at hce; cases hce
  · rw [hce'] at hce; cases hce
    obtain ⟨p, hp, hs, hpq⟩ := ptr _ 0 hci
    refine ⟨p, ?_, hs, by omega⟩
    simp only at hreg
    subst hreg
    rw [← read_callee fp]
    exact hp

/-- The caller goes on with the pointer that the callee returns, or keeps its own if the callee has none. -/
theorem rcCall_back {B : Nat} (ptr : RcPtr mem start q u (R.car i)) (ap : v.ap = w.ap) (fp : v.fp = u.fp)
    (ret : ∀ a, R.ret entry = some a → w.ap = u.ap + 2 + a) (low : start ≤ q → start ≤ B)
    (kept : R.car entry = none → B = q)
    (slot : ∀ cell k, R.car entry = some (cell, k) → ∃ (sl : Nat) (r : Felt), R.slot entry = some sl ∧
      CellRef.read mem w ⟨.ap, -(sl : Int)⟩ = some r ∧ r.val = B) :
    RcPtr mem start B v (R.car (i + 1)) := by
  intro cell' k' hc1
  rcases rcCallOk_cases ok with ⟨-, -, h⟩ | ⟨cell, k, hci, hce, ⟨hreg, h⟩ | ⟨r, hr, h⟩⟩ |
      ⟨cell, sl, hci, hce, -, hsl, h⟩
  · rw [h] at hc1; cases hc1
  · rw [h] at hc1; cases hc1
    rw [kept hce, CellRef.read_fp (s := u) (t := v) fp hreg]
    exact ptr _ _ hci
  · rw [h] at hc1; cases hc1
    rw [kept hce, CellRef.read_shift (by rw [ap, ret r hr]; omega) fp]
    exact ptr _ _ hci
  · rw [h] at hc1; cases hc1
    obtain ⟨sl', r', hsl', hr', hrv⟩ := slot _ _ hce
    cases hsl.symm.trans hsl'
    obtain ⟨p, -, hs, hpq⟩ := ptr _ _ hci
    exact ⟨r', (read_after_ret ap _).trans hr', by have := low (by omega); omega, hrv⟩

end RcCall

/-- **One invocation.** A run through the code of a checked invocation, from pointer `q`, leaves
at a statement of the same function with the pointer at some `q'` no smaller and at most `rcStep`
larger per step, in that statement's carrier. At a site, `q'` is past every cell the path taken
relies on, and the run never comes back to the site's first word. The code is either walked
(`exitsOf`, helper calls into `rcArea` included) or a dictionary squash (`squash_pointer`), whose
advance depends on the data. -/
theorem rcInvoke_step {tags : RcTags} {A : Annot} {R : RcCert} {i : Nat} {brs : List (Nat × List Nat)} {mem : Memory}
    (htotal : ∀ a, (mem a).isSome) (hb : (match exitsWith (tags (A.pcOf i)) c.code (rcArea A R i c.code) with
      | none => rcSquashOk A R i c brs
      | some exits => exits.all (rcExitOk A R i c brs)) = true)
    {u w : Registers} {m start q : Nat} (htag : RcTag (tags (A.pcOf i)) mem u)
    (hl : Loaded mem u.pc (wordsOf c.code))
    (hret : RetArea.Loaded (rcArea A R i c.code) mem u.pc) (hfit : u.pc + c.size + 2 ^ 32 < 2 ^ 64)
    (hframe : u.fp < 2 ^ 64)
    (path : RunS mem (fun y => Within (rcArea A R i c.code) u.pc c.size y.pc ∧ y.ap < 2 ^ 64) m u w)
    (hout : ¬ Within (rcArea A R i c.code) u.pc c.size w.pc)
    (hptr : ∀ cell k, R.car i = some (cell, k) → ∃ p : Felt, cell.read mem u = some p ∧ start ≤ p.val ∧ p.val + k = q)
    (hq : q + (m + 1) * rcStep < PRIME) :
    ∃ t q', t < A.n ∧ w.pc = u.pc + (A.pcOf t - A.pcOf i) ∧ A.pcOf i ≤ A.pcOf t ∧
      (m = 0 → t = i + 1) ∧ R.owner t = R.owner i ∧ w.fp = u.fp ∧ u.ap ≤ w.ap ∧
      (∀ b, R.off t = some b → ∃ a, R.off i = some a ∧ w.ap + a = u.ap + b) ∧
      q ≤ q' ∧ q' ≤ q + m * rcStep ∧ (R.car i = none → q' = q) ∧
      (R.car t).isSome = (R.car i).isSome ∧
      (∀ cell k, R.car t = some (cell, k) →
        ∃ p : Felt, cell.read mem w = some p ∧ start ≤ p.val ∧ p.val + k = q') ∧
      (rcWindow c ≠ 0 → ((R.car i).isSome = true → q + c.rcUses.eval mem u ≤ q') ∧
        RunS mem (fun y => y = u ∨ u.pc < y.pc) m u w) := by
  simp only [rcStep] at hq ⊢
  have moved : ∀ o, w.pc = u.pc + o → o ≠ 0 → 0 < m := by
    intro o hw ho
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      cases path
      omega
    · exact h0
  split at hb
  · -- A dictionary squash.
    obtain ⟨x, t, hx, hwin, hci, ht, hpc, ht0, hown, hoff, hct⟩ := rcSquashOk_facts hb
    rw [rcArea_squash hx] at path hout
    simp only [Within.none] at path hout
    obtain ⟨p, hp, hs, hpq⟩ := hptr x.rc.1 x.rc.2 hci
    simp only [Compiled.size] at hfit path hout hpc ht0
    obtain ⟨hwpc, hwfp, hwap, r, hr, hlo, hhi⟩ :=
      squash_pointer hx htotal hl (by omega) hframe path hout hp (by omega)
    refine ⟨t, r.val, ht, by omega, by omega, fun hm => ?_, hown, hwfp, hwap, ?_, by omega,
      by omega, ?_, by rw [hct, hci]; rfl, ?_, fun h => absurd hwin h⟩
    · by_cases h0 : codeSize c.code = 0
      · exact ht0 h0
      · have := moved _ hwpc h0; omega
    · intro b h; rw [hoff] at h; cases h
    · intro h; rw [hci] at h; cases h
    · intro cell k h
      rw [hct] at h
      cases h
      exact ⟨r, hr, by omega, rfl⟩
  · -- Code the walk follows.
    rename_i exits hexits
    obtain ⟨⟨o, d, fs, hmem, hwpc, hwap, hwfp, hfs⟩, hfwd⟩ :=
      exitsWith_sound htag hexits hl (by simp only [Compiled.size] at hfit; omega) hframe hret path hout
    obtain ⟨t, ht, htpc, ht0, htown, hoffb, hcarb⟩ :=
      rcExitOk_facts (List.all_eq_true.mp hb _ hmem)
    obtain ⟨q', hq1, hq2, hqm, hqn, hsome, hptr', hwin⟩ :=
      rcCarOk_step (start := start) hcarb hfs hwap hwfp hptr (by simp only [rcStep]; omega)
    simp only [rcStep] at hq2
    have small : q' ≤ q + m * 65536 := by
      by_cases hqq : q' = q
      · omega
      · have hs := hqm hqq
        have : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0
            cases path
            exact absurd (.inl ⟨Nat.le_refl _, by omega⟩) hout
          · exact h0
        omega
    refine ⟨t, q', ht, by omega, by omega, fun hm => ?_, htown, hwfp, by omega, ?_, hq1, small,
      hqn, hsome, hptr', fun hw => ⟨fun hc => hwin hc hw, hfwd⟩⟩
    · by_cases h0 : o = 0
      · exact ht0 h0
      · have := moved _ hwpc h0; omega
    · intro b h
      obtain ⟨a, ha, rfl⟩ := rcOffOk_some hoffb h
      exact ⟨a, ha, by omega⟩

/-! ## The invariant -/

/-- A site's window at state `x` lies in `[start, B)`: the cells the path from `x` relies on. -/
def RcWin (mem : Memory) (start B : Nat) (x : Registers) (c : Compiled) : Prop :=
  ∀ cell k, c.rcBase = some (cell, k) → 0 < k + c.rcUses.eval mem x →
    ∃ p : Felt, cell.read mem x = some p ∧ start ≤ p.val ∧ p.val + k + c.rcUses.eval mem x ≤ B

/-- Every site at the pc of state `x` has its window in `[start, B)`. -/
def RcGood (A : Annot) (mem : Memory) (base start B : Nat) (x : Registers) : Prop :=
  ∀ j c, j < A.n → x.pc = base + A.pcOf j → A.comp j = some c → RcWin mem start B x c

theorem RcGood.mono {A : Annot} {mem : Memory} {base start B' : Nat} (h : RcGood A mem base start B x) (hB : B ≤ B') :
    RcGood A mem base start B' x := by
  intro j c hj hpc hc cell k hb hk
  obtain ⟨p, hp, h1, h2⟩ := h j c hj hpc hc cell k hb hk
  exact ⟨p, hp, h1, by omega⟩

theorem rcWin_of_window {mem : Memory} {start : Nat} (h : rcWindow c = 0) : RcWin mem start B x c := by
  intro cell k hb hk
  simp only [rcWindow, hb] at h
  have := c.rcUses.eval_le_upper mem x
  omega

/-- A state between a statement's first word and its end is at no site. -/
theorem rcGood_inside {A : Annot} (layout : A.Contiguous) {mem : Memory} {base start : Nat} {i : Nat} (hi : i < A.n)
    (h1 : base + A.pcOf i < x.pc) (h2 : x.pc < base + A.pcOf i + A.size i) : RcGood A mem base start B x := by
  intro j c hj hpc _
  exact (pc_between layout hi hj (by omega) (by omega)).elim

/-- A state past all Sierra code, as in a helper call, is at no site. -/
theorem rcGood_outside {A : Annot} {R : RcCert} {tags : RcTags} (hv : A.ValidC) (hR : rcValidWith tags A R = true) {mem : Memory}
    {base start : Nat} (h : base + A.pcOf A.n ≤ x.pc) : RcGood A mem base start B x := by
  intro j c hj hpc hc
  by_cases hw : rcWindow c = 0
  · exact rcWin_of_window hw
  · obtain ⟨-, hu⟩ := rcSite_of_valid hR hj hc hw
    have := hv.end_le hj
    omega

/-- At the first word of a statement `i` with code, the only site is `i` itself. -/
theorem rcGood_visit {A : Annot} {R : RcCert} {tags : RcTags} (hv : A.ValidC) (hR : rcValidWith tags A R = true) {mem : Memory}
    {base start : Nat} {i : Nat} (hi : i < A.n) (hpc : x.pc = base + A.pcOf i) (hsz : 0 < A.size i)
    (hself : ∀ c, A.comp i = some c → rcWindow c ≠ 0 → RcWin mem start B x c) : RcGood A mem base start B x := by
  intro j c hj hpcj hc
  by_cases hw : rcWindow c = 0
  · exact rcWin_of_window hw
  · obtain ⟨-, hu⟩ := rcSite_of_valid hR hj hc hw
    have := rcSized_eq hv.layout hi hj hsz hu (by omega)
    subst this
    exact hself c hc hw

section Flow

variable (A : Annot) (R : RcCert) (mem : Memory) (enabled : Bool) (base start : Nat)
  (s₀ : Registers)

/-- The run is at the start of statement `i`, in frame `F`, in the function with entry `e`,
with pointer value `q` (when the function has one). -/
structure RcAt (i : Nat) (u : Registers) (F e q : Nat) : Prop where
  /-- A statement. -/
  lt : i < A.n
  /-- At its first word. -/
  pc : u.pc = base + A.pcOf i
  /-- In frame `F`. -/
  fp : u.fp = F
  /-- `ap` is at or above the frame. -/
  apLe : F ≤ u.ap
  /-- In function `e`. -/
  owner : R.owner i = e
  /-- A carrier exactly where the function has a pointer. -/
  same : (R.car i).isSome = (R.car e).isSome
  /-- The carrier's cell holds a pointer of the chain at or above `start`, and the pointer
  is `q`. -/
  ptr : ∀ cell k, R.car i = some (cell, k) →
    ∃ p : Felt, cell.read mem u = some p ∧ start ≤ p.val ∧ p.val + k = q
  /-- A known offset is the real one. -/
  off : ∀ a, R.off i = some a → u.ap = F + a
  /-- On the run from the top entry. -/
  reached : ∃ m, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u

/-- What the flow concludes for a run of `N` steps from `u` to `t` in frame `F` of function `e`
entered with pointer `q`: the run returns in its frame; the returned pointer `B` is at least
`q`, grew by at most `rcStep` per step, and is in the function's return slot; and every state
of the run has its sites' windows in `[start, B)`. -/
def RcConcl (u t : Registers) (N F e q : Nat) : Prop :=
  t.fp = F ∧ F ≤ t.ap ∧ (∀ a, R.ret e = some a → t.ap = F + a) ∧ ∃ B, q ≤ B ∧ B ≤ q + N * rcStep ∧ (R.car e = none → B = q) ∧
    (∀ cell k, R.car e = some (cell, k) → ∃ (sl : Nat) (r : Felt), R.slot e = some sl ∧
      CellRef.read mem t ⟨.ap, -(sl : Int)⟩ = some r ∧ r.val = B) ∧
    RunS mem (RcGood A mem base start B) N u t ∧ RcGood A mem base start B t

end Flow

/-- The selector facts must hold on each prefix admitted by the backend. -/
def RcTags.Hold (tags : RcTags) (A : Annot) (mem : Memory) (enabled : Bool)
    (base : Nat) (s₀ : Registers) : Prop :=
  ∀ m u, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u →
    ∀ o, u.pc = base + o → RcTag (tags o) mem u

theorem Annot.rcFlowAux {A : Annot} {R : RcCert} {tags : RcTags} (hv : A.ValidC) (hR : rcValidWith tags A R = true)
    {mem : Memory} {enabled : Bool} {base start : Nat} {s₀ : Registers}
    (hbase : base + A.words.length + 2 ^ 32 < 2 ^ 64) (hload : Loaded mem base A.words)
    (htail : R.tail = true → Loaded mem (base + A.words.length) retInstr.words)
    (htotal : ∀ a, (mem a).isSome)
    (hap : ∀ m u, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64)
    (htags : RcTags.Hold tags A mem enabled base s₀) :
    ∀ (N i : Nat) (u : Registers) (F e q : Nat) (t : Registers), q + (N + 1) * rcStep < PRIME →
      RcAt A R mem enabled base start s₀ i u F e q →
      RunS mem (fun x => A.Live mem enabled base s₀.fp x ∧ A.Live mem enabled base F x) N u t →
      A.RetPc base t.pc → t.fp ≤ F → RcConcl A R mem base start u t N F e q := by
  have codeBound : base + A.pcOf A.n + 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hv.inWords _) _) hbase
  intro N i
  induction N, i using runInduction (n := A.n) with
  | step N i ih =>
  intro u F e q t hbound hat hrun hfinal htfp
  simp only [rcStep] at hbound ⊢
  obtain ⟨hi, hpc, hfp, hapLe, howner, hsame, hptr, hoffI, ⟨m₀, hreach⟩⟩ := hat
  have hok := hv.stmts i hi
  have hb := rcValidWith_stmt hR hi
  unfold Annot.StmtOkC at hok
  unfold rcStmtWith at hb
  split at hok
  · exact hok.elim
  · -- A return: the run stops here.
    rename_i args hst
    rw [hst] at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨hclear, hretall⟩, hretb⟩ := hb
    have hgood : ∀ B, RcGood A mem base start B u := fun B =>
      rcGood_visit hv hR hi hpc (by rw [Annot.size_ret ⟨args, hst⟩]; omega)
        fun c hc hw => absurd (rcClear_window hclear hc) hw
    cases hrun with
    | done =>
      refine ⟨hfp, hapLe, fun a ha => ?_, q, Nat.le_refl _, by omega, fun _ => rfl, ?_, .done _,
        hgood q⟩
      · rw [howner, ha] at hretall
        simp only [Option.all_some, beq_iff_eq] at hretall
        exact hoffI a hretall
      intro cell k hce
      have hci : (R.car i).isSome = true := by rw [hsame, hce]; rfl
      obtain ⟨b, hbi⟩ := Option.isSome_iff_exists.mp hci
      rw [hbi] at hretb
      simp only at hretb
      split at hretb
      · rename_i sl hsl
        simp only [beq_iff_eq] at hretb
        subst hretb
        obtain ⟨p, hp, -, hpq⟩ := hptr _ _ hbi
        rw [howner] at hsl
        exact ⟨sl, p, hsl, hp, by omega⟩
      · cases hretb
    | step hin _ _ =>
      exact absurd ⟨⟨i, hi, ⟨args, hst⟩, hpc⟩, hfp⟩ hin.2.2
  · -- An invocation.
    rename_i sem args brs hst
    obtain ⟨E', c, ins, account, hE', hc, hins, -, hslice, hlen, hbr⟩ := hok
    rw [hst, hc] at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨hsite, hexb⟩ := hb
    have hsize : A.size i = c.size := by simp [Annot.size, hst, hc]
    have hend := hv.end_le hi
    rw [hsize] at hend
    have hipc : A.pcOf i ≤ A.pcOf A.n := hv.mono (by omega) (Nat.le_refl _)
    have harea : RetArea.Loaded (rcArea A R i c.code) mem u.pc := by
      rw [hpc]; exact rcArea_loaded hload htail
    have past : ∀ {pc a}, rcArea A R i c.code = some a → u.pc + a.stop ≤ pc →
        base + A.pcOf A.n ≤ pc ∧ 0 < codeSize c.code := fun ha h =>
      rcArea_outside hipc ha (by rw [← hpc]; exact h)
    obtain ⟨m, w, hmN, hwu, hwout, hp, hrest⟩ :=
      hv.through_invoke (inside := Within (rcArea A R i c.code) u.pc c.size) hi (by simp [Annot.IsRet, hst]) hpc
        (fun pc => Or.imp (hsize ▸ ·) fun ⟨_, ha, h⟩ => (past ha h).1) hrun hfinal
    have path := hp.bounded (live := A.Live mem enabled base s₀.fp) (fun _ h => h.2.1)
      (fun k v trail => hap (m₀ + k) v (hreach.append trail))
    have hl : Loaded mem u.pc (wordsOf c.code) := by rw [hpc]; exact Loaded.slice hload hslice
    have hroom : q + (m + 1) * rcStep < PRIME :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) q) hbound
    have huap := hap m₀ u hreach
    obtain ⟨t', q', ht', hwpc, hpcle, ht0, htown, hwfp, hwap, hoffb, hq1, hq2, hqn, hsome, hptr',
        hwin⟩ :=
      rcInvoke_step (start := start) htotal hexb (htags m₀ u hreach _ hpc) hl harea (by omega) (by omega)
        (path.mono fun _ h => ⟨h.1.1, h.2⟩) hwout hptr hroom
    simp only [rcStep] at hq2
    have hat' : RcAt A R mem enabled base start s₀ t' w F e q' := {
      lt := ht'
      pc := by omega
      fp := by rw [hwfp, hfp]
      apLe := by omega
      owner := htown.trans howner
      same := hsome.trans hsame
      ptr := hptr'
      off := by
        intro b hb
        obtain ⟨a, ha, eq⟩ := hoffb b hb
        have := hoffI a ha
        omega
      reached := ⟨m₀ + m, hreach.append (hp.mono fun _ h => h.2.1)⟩ }
    have later : N - m < N ∨ (N - m = N ∧ A.n - t' < A.n - i) := by
      by_cases hm : m = 0
      · have := ht0 hm
        omega
      · omega
    obtain ⟨htf, htap, hret, B, hB1, hB2, hBn, hslot, hgood, hgoodt⟩ :=
      ih (N - m) t' later w F e q' t (by simp only [rcStep]; omega) hat' hrest hfinal htfp
    simp only [rcStep] at hB2
    have hgu : RcGood A mem base start B u := by
      by_cases hsz : c.size = 0
      · have hm : m = 0 := by
          cases hp with
          | done => rfl
          | step hin _ _ =>
            rcases hin.1 with h | ⟨a, ha, h⟩
            · exact absurd h.2 (by omega)
            · have := (past ha h).2
              simp only [Compiled.size] at hsz
              omega
        obtain rfl := hwu hm
        rcases hgood.first_or_end with h | h
        · exact h
        · rw [h]; exact hgoodt
      refine rcGood_visit hv hR hi hpc (by omega) fun c' hc' hw => ?_
      rw [hc] at hc'
      cases hc'
      intro cell k hbase _
      obtain ⟨hcar, -⟩ := rcSite_of_valid hR hi hc hw
      rw [hbase] at hcar
      obtain ⟨p, hp, hs, hpq⟩ := hptr cell k hcar
      have := (hwin hw).1 (by rw [hcar]; rfl)
      exact ⟨p, hp, hs, by omega⟩
    have inside : ∀ x : Registers, InRange u.pc c.size x.pc → u.pc < x.pc →
        RcGood A mem base start B x := fun x hx hlt =>
      rcGood_inside hv.layout hi (by omega) (by rw [hsize]; have := hx.2; omega)
    have hfrag : RunS mem (RcGood A mem base start B) m u w := by
      by_cases hw : rcWindow c = 0
      · -- Without a window the first word may be visited again.
        refine hp.mono fun x hx => ?_
        rcases hx.1 with hin | ⟨a, ha, h⟩
        case inr => exact rcGood_outside hv hR (past ha h).1
        by_cases hlt : u.pc < x.pc
        · exact inside x hin hlt
        · have hxpc : x.pc = u.pc := by have := hin.1; omega
          refine rcGood_visit hv hR hi (hxpc.trans hpc)
            (by rw [hsize]; have := hin.2; omega) fun c' hc' hw' => ?_
          rw [hc] at hc'
          cases hc'
          exact absurd hw hw'
      · refine (hp.both (hwin hw).2).mono fun x hx => ?_
        rcases hx.2 with rfl | hlt
        · exact hgu
        · rcases hx.1.1 with hin | ⟨a, ha, h⟩
          · exact inside x hin hlt
          · exact rcGood_outside hv hR (past ha h).1
    have hall := hfrag.append hgood
    rw [show m + (N - m) = N by omega] at hall
    refine ⟨htf, htap, hret, B, by omega, ?_, fun he => ?_, hslot, hall, hgoodt⟩
    · simp only [rcStep]; omega
    · have hci : R.car i = none := by simpa [he] using hsame
      rw [hBn he, hqn hci]
  · -- A call.
    rename_i entry ps args xs hst
    obtain ⟨E', rs, kk, ps', fe, outs, E₁, hE', hrs, hstk, hcv, hslice, hk, hentry, hi1, hps',
      hpsl, ⟨Ee, hEe, hEsub⟩, hfe, hfe0, hfs, hostk, hosz, holen, hE₁, hsub⟩ := hok
    rw [hst] at hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨⟨⟨hclear, hown1⟩, hownE⟩, hoffc⟩, hcallb⟩ := hb
    obtain ⟨hoffE, hoff1⟩ := rcCallOffOk_facts hoffc
    have hsize : A.size i = 2 := by simp [Annot.size, hst]
    have hend := hv.end_le hi
    rw [hsize] at hend
    have hap₀ := hap m₀ u hreach
    have hgu : ∀ B, RcGood A mem base start B u := fun B =>
      rcGood_visit hv hR hi hpc (by omega) fun c hc hw => absurd (rcClear_window hclear hc) hw
    obtain ⟨w₀, m, w, live, hstep, hw₀pc, hw₀ap, hw₀fp, hmN, callee, hwret, hwle, back⟩ :=
      hv.through_call (by omega) hload hi hst hcv hslice hk hentry hpc hfp hapLe hap₀ hrun hfinal htfp
    have hatE : RcAt A R mem enabled base start s₀ entry w₀ (u.ap + 2) entry q := {
      lt := hentry
      pc := hw₀pc
      fp := hw₀fp
      apLe := by omega
      owner := hownE
      same := rfl
      ptr := rcCall_enter hcallb hptr hw₀fp
      off := by
        intro a ha
        have := hoffE a ha
        omega
      reached := ⟨m₀ + 1, hreach.append (.step live hstep (.done _))⟩ }
    obtain ⟨hwfp, hwapLe, hretc, Bc, hBc1, hBc2, hBcn, hslotc, hgoodc, hgoodcw⟩ :=
      ih m entry (.inl hmN) w₀ (u.ap + 2) entry q w
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) q) hbound)
        hatE callee hwret hwle
    simp only [rcStep] at hBc2
    obtain ⟨v, n', hN, live', hstep', hvpc, hvfp, hvap, hrest⟩ := back hwfp
    have hat₁ : RcAt A R mem enabled base start s₀ (i + 1) v F e Bc := {
      lt := hi1
      pc := by rw [hvpc, hpc, hv.layout i hi, hsize]; omega
      fp := by rw [hvfp, hfp]
      apLe := by rw [hvap]; omega
      owner := hown1.trans howner
      same := (rcCall_same hcallb).trans hsame
      ptr := rcCall_back hcallb hptr hvap hvfp hretc (Nat.le_trans · hBc1) hBcn hslotc
      off := by
        intro b hb
        obtain ⟨a, r, ha, hr, rfl⟩ := hoff1 b hb
        have := hretc r hr
        have := hoffI a ha
        omega
      reached := ⟨m₀ + 1 + m + 1, ((hreach.append (.step live hstep (.done _))).append
        (callee.mono fun _ h => h.1)).append (.step live' hstep' (.done _))⟩ }
    have hcont := ih n' (i + 1) (.inl (by omega)) v F e Bc t
      (by simp only [rcStep]; omega) hat₁ hrest hfinal htfp
    obtain ⟨htf, htap, hretf, Bf, hBf1, hBf2, hBfn, hslotf, hgoodf, hgoodft⟩ := hcont
    simp only [rcStep] at hBf2
    have hall := RunS.step (hgu Bf) hstep
      ((hgoodc.mono fun x hx => hx.mono hBf1).append (RunS.step (hgoodcw.mono hBf1) hstep' hgoodf))
    rw [show m + (n' + 1) + 1 = N by omega] at hall
    refine ⟨htf, htap, hretf, Bf, by omega, by simp only [rcStep]; omega, fun he => ?_, hslotf, hall,
      hgoodft⟩
    have hci : R.car i = none := by simpa [he] using hsame
    rw [hBfn he, hBcn (rcCall_none hcallb hci)]

section
variable {A : Annot} {R : RcCert} {tags : RcTags} (hv : A.ValidC) (hR : rcValidWith tags A R = true)
    {mem : Memory} {enabled : Bool} {base : Nat} {s₀ t : Registers} {N e₀ : Nat}
    (hbase : base + A.words.length + 2 ^ 32 < 2 ^ 64) (hload : Loaded mem base A.words)
    (htail : R.tail = true → Loaded mem (base + A.words.length) retInstr.words)
    (htotal : ∀ a, (mem a).isSome)
    (hap : ∀ m u, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64)
    (htags : RcTags.Hold tags A mem enabled base s₀)
    (hentry : e₀ < A.n) (hpc₀ : s₀.pc = base + A.pcOf e₀) (hap₀ : s₀.ap = s₀.fp)
    (howner : R.owner e₀ = e₀) (hoff₀ : ∀ a, R.off e₀ = some a → a = 0)
    (hrun : RunS mem (A.Live mem enabled base s₀.fp) N s₀ t) (hfinal : A.RetPc base t.pc)
    (htfp : t.fp = s₀.fp)
include hv hR hbase hload htail htotal hap htags hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp

/-- **The pointer along a whole run.** For a program that passes `rcValidWith`, a run from a
function's entry whose carrier `[cell] + k` reads pointer `p` there, ending when the function
returns in its own frame, hands back a pointer `r ≥ p + k` in the function's return slot, and
at every state of the run every site's window lies in `[p, r)`. -/
theorem Annot.rcFlowWith {cell : CellRef} {k : Nat} {p : Felt}
    (hcar : R.car e₀ = some (cell, k)) (hp : cell.read mem s₀ = some p)
    (hbound : p.val + k + (N + 1) * rcStep < PRIME) :
    ∃ (sl : Nat) (r : Felt), R.slot e₀ = some sl ∧ CellRef.read mem t ⟨.ap, -(sl : Int)⟩ = some r ∧
      p.val + k ≤ r.val ∧ RunS mem (RcGood A mem base p.val r.val) N s₀ t ∧
      RcGood A mem base p.val r.val t := by
  obtain ⟨-, -, -, B, hB1, -, -, hslot, hgood, hgoodt⟩ :=
    Annot.rcFlowAux hv hR (start := p.val) hbase hload htail htotal hap htags N e₀ s₀ s₀.fp e₀ (p.val + k) t
      hbound
      { lt := hentry, pc := hpc₀, fp := rfl, apLe := by omega, owner := howner, same := rfl
        off := fun a ha => by have := hoff₀ a ha; omega
        ptr := by
          intro c k' h
          rw [hcar] at h
          cases h
          exact ⟨p, hp, Nat.le_refl _, rfl⟩
        reached := ⟨0, .done s₀⟩ }
      (hrun.mono fun x h => ⟨h, h⟩) hfinal (Nat.le_of_eq htfp)
  obtain ⟨sl, r, hsl, hr, hrB⟩ := hslot _ _ hcar
  subst hrB
  exact ⟨sl, r, hsl, hr, hB1, hgood, hgoodt⟩

omit hv hR hbase hload htail htotal hap htags hentry hpc₀ hap₀ howner hoff₀ in
/-- Windows inside a segment with the builtin contract give every reachable invocation its `RcHyp`. -/
private theorem rcHyp_of_good {start B : Nat} (hgood : RunS mem (RcGood A mem base start B) N s₀ t)
    (hgoodt : RcGood A mem base start B t) (seg : RcSegment mem start B) :
    ∀ m u i c, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.pc = base + A.pcOf i →
      i < A.n → A.comp i = some c → RcHyp mem u c := by
  intro m u i c hu hpc hi hc cell k hb P hP
  have hG : RcGood A mem base start B u := by
    rcases RunS.on_terminal hgood hrun (fun h => h.2 ⟨hfinal, htfp⟩) hu with h | rfl
    · exact h
    · exact hgoodt
  by_cases hk : k + c.rcUses.eval mem u = 0
  · intro j hj; omega
  · obtain ⟨P', hP', h1, h2⟩ := hG i c hi hpc hc cell k hb (by omega)
    cases hP.symm.trans hP'
    exact seg.window h1 (by omega)

/-- **The range-check premise from the AIR segment.** If the AIR's range-check builtin contract
holds on the segment from the received pointer `p` to the returned pointer `r`
(`RcSegment mem p r`), every invocation reachable on the run has its `RcHyp`: this is the `hrc`
hypothesis of `Annot.simC` and `Annot.soundC`. -/
theorem Annot.rc_of_segment_with {cell : CellRef} {k : Nat} {p : Felt}
    (hcar : R.car e₀ = some (cell, k)) (hp : cell.read mem s₀ = some p)
    (hbound : p.val + k + (N + 1) * rcStep < PRIME)
    (hseg : ∀ (sl : Nat) (r : Felt), R.slot e₀ = some sl →
      CellRef.read mem t ⟨.ap, -(sl : Int)⟩ = some r → RcSegment mem p.val r.val) :
    ∀ m u i c, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.pc = base + A.pcOf i →
      i < A.n → A.comp i = some c → RcHyp mem u c := by
  obtain ⟨sl, r, hsl, hr, -, hgood, hgoodt⟩ :=
    Annot.rcFlowWith hv hR hbase hload htail htotal hap htags hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp hcar hp hbound
  exact rcHyp_of_good hrun hfinal htfp hgood hgoodt (hseg sl r hsl hr)

/-- **A function without a pointer reaches no site.** For a program that passes `rcValidWith`, a run
from a function's entry where the function has no carrier never reaches an invocation that reads
range-checked cells, so `RcHyp` holds at every reachable invocation without any premise on the
builtin. -/
theorem Annot.rc_of_none_with (hcar : R.car e₀ = none) (hbound : (N + 1) * rcStep < PRIME) :
    ∀ m u i c, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.pc = base + A.pcOf i →
      i < A.n → A.comp i = some c → RcHyp mem u c := by
  obtain ⟨-, -, -, B, -, -, hB0, -, hgood, hgoodt⟩ :=
    Annot.rcFlowAux hv hR (start := 0) hbase hload htail htotal hap htags N e₀ s₀ s₀.fp e₀ 0 t
      (by omega)
      { lt := hentry, pc := hpc₀, fp := rfl, apLe := by omega, owner := howner, same := rfl
        off := fun a ha => by have := hoff₀ a ha; omega
        ptr := by
          intro c k' h
          rw [hcar] at h
          cases h
        reached := ⟨0, .done s₀⟩ }
      (hrun.mono fun x h => ⟨h, h⟩) hfinal (Nat.le_of_eq htfp)
  cases hB0 hcar
  exact rcHyp_of_good hrun hfinal htfp hgood hgoodt
    ⟨Nat.le_refl _, by decide, fun a _ above => absurd above (Nat.not_lt_zero a)⟩

end

section
variable {A : Annot} {R : RcCert} (hv : A.ValidC) (hR : rcValidB A R = true)
    {mem : Memory} {enabled : Bool} {base : Nat} {s₀ t : Registers} {N e₀ : Nat}
    (hbase : base + A.words.length + 2 ^ 32 < 2 ^ 64) (hload : Loaded mem base A.words)
    (htail : R.tail = true → Loaded mem (base + A.words.length) retInstr.words)
    (htotal : ∀ a, (mem a).isSome)
    (hap : ∀ m u, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64)
    (hentry : e₀ < A.n) (hpc₀ : s₀.pc = base + A.pcOf e₀) (hap₀ : s₀.ap = s₀.fp)
    (howner : R.owner e₀ = e₀) (hoff₀ : ∀ a, R.off e₀ = some a → a = 0)
    (hrun : RunS mem (A.Live mem enabled base s₀.fp) N s₀ t) (hfinal : A.RetPc base t.pc)
    (htfp : t.fp = s₀.fp)
include hv hR hbase hload htail htotal hap hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp

theorem Annot.rcFlow {cell : CellRef} {k : Nat} {p : Felt}
    (hcar : R.car e₀ = some (cell, k)) (hp : cell.read mem s₀ = some p)
    (hbound : p.val + k + (N + 1) * rcStep < PRIME) :
    ∃ (sl : Nat) (r : Felt), R.slot e₀ = some sl ∧ CellRef.read mem t ⟨.ap, -(sl : Int)⟩ = some r ∧
      p.val + k ≤ r.val ∧ RunS mem (RcGood A mem base p.val r.val) N s₀ t ∧
      RcGood A mem base p.val r.val t :=
  Annot.rcFlowWith (tags := fun _ => none) hv hR hbase hload htail htotal hap
    (fun _ _ _ _ _ _ _ h => by cases h) hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp hcar hp hbound

theorem Annot.rc_of_segment {cell : CellRef} {k : Nat} {p : Felt}
    (hcar : R.car e₀ = some (cell, k)) (hp : cell.read mem s₀ = some p)
    (hbound : p.val + k + (N + 1) * rcStep < PRIME)
    (hseg : ∀ (sl : Nat) (r : Felt), R.slot e₀ = some sl →
      CellRef.read mem t ⟨.ap, -(sl : Int)⟩ = some r → RcSegment mem p.val r.val) :
    ∀ m u i c, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.pc = base + A.pcOf i →
      i < A.n → A.comp i = some c → RcHyp mem u c :=
  Annot.rc_of_segment_with (tags := fun _ => none) hv hR hbase hload htail htotal hap
    (fun _ _ _ _ _ _ _ h => by cases h) hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp hcar hp hbound hseg

theorem Annot.rc_of_none (hcar : R.car e₀ = none) (hbound : (N + 1) * rcStep < PRIME) :
    ∀ m u i c, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.pc = base + A.pcOf i →
      i < A.n → A.comp i = some c → RcHyp mem u c :=
  Annot.rc_of_none_with (tags := fun _ => none) hv hR hbase hload htail htotal hap
    (fun _ _ _ _ _ _ _ h => by cases h) hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp hcar hbound

end

/-- **Soundness with calls, range checks discharged.** `Annot.soundC` with its per-site
range-check hypothesis replaced by the checked certificate and the AIR segment premise on the
received and returned pointers. -/
theorem Annot.soundC_rc {A : Annot} {R : RcCert} (hv : A.ValidC) (hR : rcValidB A R = true)
    {mem : Memory} {enabled : Bool} {base : Nat} {s₀ t : Registers} {N entry : Nat}
    {V₀ : Env Value} {f : Frm}
    (hload : Loaded mem base A.words) (hbase : base + A.words.length + 2 ^ 32 < 2 ^ 64)
    (htail : R.tail = true → Loaded mem (base + A.words.length) retInstr.words)
    (htotal : ∀ a, (mem a).isSome)
    (hentry : entry < A.n) (hpc₀ : s₀.pc = base + A.pcOf entry) (hap₀ : s₀.ap = s₀.fp)
    (hagree : ∃ E, A.env entry = some E ∧ Agree mem s₀ E V₀)
    (hfrm : A.frm entry = some f) (hoff : f.apOff = none ∨ f.apOff = some 0)
    (hrun : RunS mem (A.Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : A.RetPc base t.pc) (htfp : t.fp = s₀.fp)
    (hap : ∀ m u, RunS mem (A.Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64)
    (howner : R.owner entry = entry) (hoff₀ : ∀ a, R.off entry = some a → a = 0)
    {cell : CellRef} {k : Nat} {p : Felt}
    (hcar : R.car entry = some (cell, k)) (hp : cell.read mem s₀ = some p)
    (hbound : p.val + k + (N + 1) * rcStep < PRIME)
    (hseg : ∀ (sl : Nat) (r : Felt), R.slot entry = some sl →
      CellRef.read mem t ⟨.ap, -(sl : Int)⟩ = some r → RcSegment mem p.val r.val) :
    (∃ vs, Returns A.stmt ⟨mem, base + A.words.length⟩ entry V₀ vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    IllTyped A.stmt ⟨mem, base + A.words.length⟩ entry V₀ :=
  Annot.soundC hv hload (by omega) htotal hentry hpc₀ hap₀ hagree hfrm hoff hrun hfinal htfp hap
    (Annot.rc_of_segment hv hR hbase hload htail htotal hap hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp hcar
      hp hbound hseg)

end HairyCairoSpec.Refine
