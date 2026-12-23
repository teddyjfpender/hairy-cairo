import HairyCairoSpec.Refine.Calls
import HairyCairoSpec.Casm.Deterministic

/-! # Where a fragment can leave, from its code alone

The range-check invariant (`Refine/RcFlow.lean`) follows the range-check pointer along a run
*before* any libfunc's range-check premise is known. It therefore cannot use the libfunc
refinement theorems (`Compiled.Implements`), which assume that premise. This file supplies the
replacement: an executable walk over a fragment's instructions (`walk`) that lists every way a
run can leave it, with the `ap` change and the pointer facts the path established, and its
soundness theorem `walk_sound`, which needs nothing but the code in memory.

The walk follows only control flow it can decide from the code: straight-line instructions,
non-negative immediate `ap +=`, forward relative jumps by an immediate (taken or not), and a
relative `call` of a *bare return*: one word at or past the end of all Sierra code that holds
`ret` (`RetArea`, `callW`). Such a call executes exactly two instructions and resumes after the
`call`, two cells of `ap` higher, in the caller's frame. The walk itself does not know what the
word holds. `RetArea.ret` names the words the caller vouches for, and `walk_sound` asks for each
of them to be loaded with `ret`. The walk rejects every other call, returns, absolute or computed
jumps (a jump table's selector is a runtime value, see `Refine/RcFlow.lean`), and backward jumps,
so every walk is finite and a run never revisits an offset. Assertions `[a] = [c]` and `[a] = [c] + n` record the fact
that cell `a` holds `[c] + n` (in the entry's frame). A conditional jump records on each side
whether the tested cell is zero, so an exit knows which arm it came through. The walk ends at an
assertion `[a] = [a] + n` with `n ≠ 0` (the compiler's trap), which no run passes. Memory is
write-once, so a fact holds at every later state.

Run lemmas (`RunS.toRun`, `RunS.at_of_run`, `RunS.suffix`, `RunS.live_stop`, `RunS.on_terminal`) place every
reachable state on the one terminal run, using determinism (`Casm/Deterministic.lean`).
-/

namespace HairyCairoSpec.Casm

namespace RunS

variable {mem : Memory}

/-- Forgetting the predicate gives a VM run. -/
theorem toRun {P : Registers → Prop} {n : Nat} {s t : Registers} (h : RunS mem P n s t) :
    Run mem n s t := by
  induction h with
  | done s => exact .refl s
  | step _ hs _ ih => exact .step hs ih

/-- Every state a VM run from `s` reaches strictly before the end of a predicated run from `s`
satisfies the predicate. -/
theorem at_of_run {P : Registers → Prop} {n : Nat} {s t : Registers} (h : RunS mem P n s t) :
    ∀ {m : Nat} {u : Registers}, Run mem m s u → m < n → P u := by
  induction h with
  | done => intro m u _ hm; omega
  | step hin hs _ ih =>
    intro m u hu hm
    cases hu with
    | refl => exact hin
    | step hs' hu' =>
      have := Step.det hs hs'
      subst this
      exact ih hu' (by omega)

/-- **Prefix.** A predicated run continues from every state a shorter VM run reaches. -/
theorem suffix {P : Registers → Prop} {n : Nat} {s t : Registers} (h : RunS mem P n s t) :
    ∀ {m : Nat} {u : Registers}, Run mem m s u → m ≤ n → RunS mem P (n - m) u t := by
  induction h with
  | done => intro m u hu hm; cases hu with
    | refl => exact .done _
    | step => omega
  | @step k _ _ _ hin hs hr ih =>
    intro m u hu hm
    cases hu with
    | refl => exact .step hin hs hr
    | @step m' _ _ _ hs' hu' =>
      have := Step.det hs hs'
      subst this
      have := ih hu' (by omega)
      rwa [show k + 1 - (m' + 1) = k - m' by omega]

/-- **Live stop.** A run whose last state fails the predicate is the longest run from its
start under that predicate. -/
theorem live_stop {P : Registers → Prop} {n m : Nat} {s t u : Registers} (h : RunS mem P n s t)
    (ht : ¬ P t) (hu : RunS mem P m s u) : m ≤ n :=
  Nat.le_of_not_lt fun hlt => ht (hu.at_of_run h.toRun hlt)

/-- Two predicated runs of the same length between the same states are one run, whose states
satisfy both predicates. -/
theorem both {P Q : Registers → Prop} {n : Nat} {s t : Registers} (hp : RunS mem P n s t) :
    RunS mem Q n s t → RunS mem (fun x => P x ∧ Q x) n s t := by
  induction hp with
  | done => intro _; exact .done _
  | step hin hs _ ih =>
    intro hq
    cases hq with
    | step hin' hs' hr' =>
      have := Step.det hs hs'
      subst this
      exact .step ⟨hin, hin'⟩ hs (ih hr')

/-- The first state of a predicated run satisfies the predicate, unless it is the last. -/
theorem first_or_end {P : Registers → Prop} {n : Nat} {s t : Registers} (h : RunS mem P n s t) :
    P s ∨ s = t := by
  cases h with
  | done => exact .inr rfl
  | step hin _ _ => exact .inl hin

/-- A state some predicated run from `s` reaches is a state of the terminal run from `s`: either
one of its states before the end, or the end itself. -/
theorem on_terminal {P Q : Registers → Prop} {n m : Nat} {s t u : Registers}
    (h : RunS mem Q n s t) (hlive : RunS mem P n s t) (ht : ¬ P t) (hu : RunS mem P m s u) :
    Q u ∨ u = t := by
  have hm := hlive.live_stop ht hu
  rcases Nat.lt_or_ge m n with hlt | hge
  · exact .inl (h.at_of_run hu.toRun hlt)
  · have : m = n := by omega
    subst this
    exact .inr (Run.det hu.toRun h.toRun)

end RunS

end HairyCairoSpec.Casm

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-- A cell at a state whose `ap` is `d` above the entry's, named in the entry's frame. -/
def toEntry (d : Nat) (c : CellRef) : CellRef :=
  match c.register with
  | .ap => ⟨.ap, c.offset + d⟩
  | .fp => c

theorem read_toEntry {mem : Memory} {e x : Registers} {d : Nat} (hap : x.ap = e.ap + d)
    (hfp : x.fp = e.fp) (c : CellRef) : (toEntry d c).read mem e = c.read mem x := by
  rcases c with ⟨r, o⟩
  cases r
  · simp only [toEntry, CellRef.read, CellRef.addr, Registers.base, hap]
    have : ((e.ap : Int) + (o + (d : Int))) = (((e.ap + d : Nat) : Int) + o) := by push_cast; omega
    simp only [Casm.addr, this]
  · simp [toEntry, CellRef.read, CellRef.addr, Registers.base, hfp]

theorem Felt.ofNat'_add (m n : Nat) : Felt.ofNat' (m + n) = Felt.ofNat' m + Felt.ofNat' n := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.add_mod]

/-- What a path establishes about cells, named in the entry's frame. -/
inductive ExitFact where
  /-- Cell `dst` holds `[src] + n`. -/
  | copy (dst src : CellRef) (n : Nat)
  /-- A conditional jump found the cell zero, or nonzero. -/
  | test (cell : CellRef) (zero : Bool)
  deriving DecidableEq, Repr

/-- What a fact says, at the entry registers `e`. -/
def ExitFact.Holds (mem : Memory) (e : Registers) : ExitFact → Prop
  | .copy dst src n => ∃ x, src.read mem e = some x ∧ dst.read mem e = some (x + Felt.ofNat' n)
  | .test cell true => cell.read mem e = some 0
  | .test cell false => cell.read mem e ≠ some 0

/-- The source and offset a fact gives for cell `c`. -/
def ExitFact.of (c : CellRef) : ExitFact → Option (CellRef × Nat)
  | .copy dst src n => if dst == c then some (src, n) else none
  | .test .. => none

/-- The latest source and offset recorded for cell `c`. -/
def copyOf (fs : List ExitFact) (c : CellRef) : Option (CellRef × Nat) := fs.findSome? (ExitFact.of c)

theorem copyOf_mem {fs : List ExitFact} {c src : CellRef} {n : Nat}
    (h : copyOf fs c = some (src, n)) : .copy c src n ∈ fs := by
  obtain ⟨f, hf, hof⟩ := List.exists_of_findSome?_eq_some h
  cases f with
  | test => cases hof
  | copy dst s m =>
    simp only [ExitFact.of] at hof
    split at hof
    · rename_i he
      cases hof
      rw [← eq_of_beq he]
      exact hf
    · cases hof

/-- The range-check cells a path with facts `fs` relies on. A path that does not settle the
test counts the larger arm. -/
def usesOn (fs : List ExitFact) : RcUses → Nat
  | .fixed n => n
  | .test cell z nz =>
    if fs.contains (.test cell true) then z
    else if fs.contains (.test cell false) then nz
    else max z nz

/-- **The usage law.** What the walk counts on a path is at least what the implementation
relies on in the run that took it. -/
theorem usesOn_sound {mem : Memory} {e : Registers} {fs : List ExitFact}
    (hfs : ∀ f ∈ fs, f.Holds mem e) (u : RcUses) : u.eval mem e ≤ usesOn fs u := by
  cases u with
  | fixed => exact Nat.le_refl _
  | test cell z nz =>
    simp only [usesOn]
    split
    · rename_i h
      have zero : cell.read mem e = some 0 := hfs (.test cell true) (List.contains_iff_mem.mp h)
      exact Nat.le_of_eq (RcUses.eval_zero zero)
    · split
      · rename_i h
        have nonzero : cell.read mem e ≠ some 0 :=
          hfs (.test cell false) (List.contains_iff_mem.mp h)
        exact Nat.le_of_eq (RcUses.eval_nonzero nonzero)
      · exact RcUses.eval_le_upper _ _ _

/-- Record that `dst` holds `[src] + n` (both at `ap` offset `d`), resolving `src` through an
earlier fact so that a copy of a copy names the original cell. -/
def addFact (d : Nat) (dst src : CellRef) (n : Nat) (fs : List ExitFact) : List ExitFact :=
  match copyOf fs (toEntry d src) with
  | some (s, m) => .copy (toEntry d dst) s (m + n) :: fs
  | none => .copy (toEntry d dst) (toEntry d src) n :: fs

/-- The facts an assertion `[a] = r` adds. -/
def assertFacts (d : Nat) (a : CellRef) (r : ResOperand) (fs : List ExitFact) : List ExitFact :=
  match r with
  | .deref c => addFact d a c 0 fs
  | .binOp .add c (.imm n) => if 0 ≤ n then addFact d a c n.toNat fs else fs
  | _ => fs

/-- The instruction at offset `o` of a code list, if one starts there. -/
def instrAt : List Instr → Nat → Option Instr
  | [], _ => none
  | i :: is, o => if o = 0 then some i else if o < i.size then none else instrAt is (o - i.size)

/-- An assertion `[a] = [a] + n` with `n ≠ 0`, the trap the compiler places after a guarded
exit. No memory satisfies it. -/
def stuck (a : CellRef) : ResOperand → Bool
  | .binOp .add c (.imm n) => c == a && Felt.ofInt n != 0
  | _ => false

theorem stuck_sound {mem : Memory} {x : Registers} {a : CellRef} {r : ResOperand}
    (h : stuck a r = true) : ¬ ∃ v, a.read mem x = some v ∧ r.eval mem x = some v := by
  unfold stuck at h
  split at h
  case h_2 => cases h
  rename_i c n
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨rfl, nz⟩ := h
  rintro ⟨v, hv, hr⟩
  simp only [ResOperand.eval, hv, DerefOrImm.eval, Option.bind_some, Option.map_some,
    Option.some.injEq, Operation.apply] at hr
  apply nz
  have eq := congrArg Fin.val hr
  have hvl := v.isLt
  have hnl := (Felt.ofInt n).isLt
  rw [Felt.val_add] at eq
  apply Fin.ext
  change (Felt.ofInt n).val = 0
  generalize (Felt.ofInt n).val = m at eq hnl
  generalize v.val = w at eq hvl
  rw [PRIME_eq] at eq hvl hnl
  omega

/-- One instruction of the walk at offset `o`, `ap` offset `d` and facts `fs`: its successors
(none at a trap no run passes), or `none` when the walk cannot follow it. -/
def stepW (ins : Instr) (o d : Nat) (fs : List ExitFact) : Option (List (Nat × Nat × List ExitFact)) :=
  if ins.valid then
    match ins.body with
    | .assertEq a r =>
      if stuck a r then some []
      else some [(o + ins.size, d + incApBy ins.incAp, assertFacts d a r fs)]
    | .qm31 .. => some [(o + ins.size, d + incApBy ins.incAp, fs)]
    | .blake .. => some [(o + ins.size, d + incApBy ins.incAp, fs)]
    | .addAp (.imm v) => if 0 ≤ v ∧ v < 2 ^ 32 then some [(o + ins.size, d + v.toNat, fs)] else none
    | .jump (.imm v) true =>
      if 0 < v ∧ v < 2 ^ 32 then some [(o + v.toNat, d + incApBy ins.incAp, fs)] else none
    | .jnz (.imm v) c =>
      if 0 < v ∧ v < 2 ^ 32 then
        some [(o + ins.size, d + incApBy ins.incAp, .test (toEntry d c) true :: fs),
          (o + v.toNat, d + incApBy ins.incAp, .test (toEntry d c) false :: fs)]
      else none
    | _ => none
  else none

/-- Where a fragment may call out to. Offsets count from the fragment's first word. -/
structure RetArea where
  /-- The end of all Sierra code. No statement starts here or later. -/
  stop : Nat
  /-- The words that hold a bare `ret`. -/
  ret : Nat → Bool

/-- Whether an instruction is a `call`. -/
def isCall (ins : Instr) : Bool :=
  match ins.body with
  | .call .. => true
  | _ => false

/-- A helper call at offset `o` that the walk can follow: forward and relative, to a bare return
at or past the end of the code. Without a `RetArea` there is none. -/
def callW (T : Option RetArea) (ins : Instr) (o : Nat) : Bool :=
  match T, ins.body with
  | some a, .call (.imm v) true =>
    ins.valid && decide (0 < v ∧ v < 2 ^ 32) && decide (a.stop ≤ o + v.toNat) && a.ret (o + v.toNat)
  | _, _ => false

/-- **The exit walk.** Every way a run from offset `o` (with `ap` offset `d` and facts `fs`) can
leave the code: the exit offset, the `ap` offset there and the facts on that path. With helper
calls allowed, an exit into the area of the helpers is refused. -/
def walk (T : Option RetArea) (code : List Instr) : Nat → Nat → Nat → List ExitFact → Option (List (Nat × Nat × List ExitFact))
  | 0, _, _, _ => none
  | fuel + 1, o, d, fs =>
    if codeSize code ≤ o then
      if T.all (fun a => decide (o < a.stop)) then some [(o, d, fs)] else none
    else
    match instrAt code o with
    | none => none
    | some ins =>
      if callW T ins o then walk T code fuel (o + ins.size) (d + 2) fs else
      match stepW ins o d fs with
      | none => none
      | some succ => (succ.mapM fun x => walk T code fuel x.1 x.2.1 x.2.2).map List.flatten

/-- The exits of a whole fragment, from its entry. Helper calls are followed only with a
`RetArea`. -/
def exitsOf (code : List Instr) (T : Option RetArea := none) :
    Option (List (Nat × Nat × List ExitFact)) :=
  walk T code (codeSize code + 1) 0 0 []

/-- The program counters of one invocation's run: its own code, or the helpers' area. -/
def Within (T : Option RetArea) (pc0 size pc : Nat) : Prop :=
  InRange pc0 size pc ∨ ∃ a, T = some a ∧ pc0 + a.stop ≤ pc

theorem Within.none {pc0 size pc : Nat} : Within none pc0 size pc ↔ InRange pc0 size pc :=
  ⟨fun h => h.resolve_right (fun ⟨_, h, _⟩ => nomatch h), .inl⟩

/-- Every word a `RetArea` vouches for holds `ret`. -/
def RetArea.Loaded (T : Option RetArea) (mem : Memory) (pc0 : Nat) : Prop :=
  ∀ a, T = some a → ∀ k, a.ret k = true → Casm.Loaded mem (pc0 + k) retInstr.words

/-! ## Soundness -/

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, x, hx => by cases hx
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., hb⟩
    · obtain ⟨y, hy, hfy⟩ := mapM_some_mem hbs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem instrAt_loaded {mem : Memory} :
    ∀ {code : List Instr} {o pc : Nat} {ins : Instr}, instrAt code o = some ins →
      Loaded mem pc (wordsOf code) → Loaded mem (pc + o) ins.words
  | [], _, _, _, h, _ => by cases h
  | i :: is, o, pc, ins, h, hl => by
    have hl' := loaded_cons.mp hl
    unfold instrAt at h
    split at h
    · rename_i h0
      subst h0
      cases h
      simpa using hl'.1
    · split at h
      · cases h
      · rename_i h0 h1
        have := instrAt_loaded (pc := pc + i.size) h hl'.2
        rwa [show pc + i.size + (o - i.size) = pc + o by omega] at this

theorem addFact_holds {mem : Memory} {e x : Registers} {d : Nat} (hap : x.ap = e.ap + d)
    (hfp : x.fp = e.fp) {dst src : CellRef} {n : Nat} {fs : List ExitFact}
    (hfs : ∀ f ∈ fs, f.Holds mem e) {v : Felt} (hsrc : src.read mem x = some v)
    (hdst : dst.read mem x = some (v + Felt.ofNat' n)) :
    ∀ f ∈ addFact d dst src n fs, f.Holds mem e := by
  have hs := read_toEntry (mem := mem) hap hfp src
  have hd := read_toEntry (mem := mem) hap hfp dst
  unfold addFact
  split
  · rename_i s m hfind
    obtain ⟨y, hy, hcy⟩ := hfs _ (copyOf_mem hfind)
    rw [hs, hsrc] at hcy
    cases hcy
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · refine ⟨y, hy, ?_⟩
      rw [hd, hdst, Felt.ofNat'_add, Felt.add_assoc']
    · exact hfs f hf
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨v, by rw [hs, hsrc], by rw [hd, hdst]⟩
    · exact hfs f hf

theorem assertFacts_holds {mem : Memory} {e x : Registers} {d : Nat} (hap : x.ap = e.ap + d)
    (hfp : x.fp = e.fp) {a : CellRef} {r : ResOperand} {fs : List ExitFact}
    (hfs : ∀ f ∈ fs, f.Holds mem e) (h : ∃ v, a.read mem x = some v ∧ r.eval mem x = some v) :
    ∀ f ∈ assertFacts d a r fs, f.Holds mem e := by
  obtain ⟨v, ha, hr⟩ := h
  cases r with
  | deref c =>
    simp only [ResOperand.eval] at hr
    exact addFact_holds hap hfp hfs hr (by rw [ha, show Felt.ofNat' 0 = 0 from rfl, Fin.add_zero])
  | binOp op c b =>
    cases op with
    | mul => exact hfs
    | add =>
      cases b with
      | deref _ => exact hfs
      | imm n =>
        simp only [assertFacts]
        split
        · rename_i hn
          simp only [ResOperand.eval, DerefOrImm.eval, Option.map_some, Operation.apply] at hr
          cases hc : c.read mem x with
          | none => rw [hc] at hr; cases hr
          | some y =>
            rw [hc] at hr
            simp only [Option.bind_some, Option.some.injEq] at hr
            refine addFact_holds hap hfp hfs hc ?_
            rw [ha, ← hr, ← Felt.ofInt_natCast, Int.toNat_of_nonneg hn]
        · exact hfs
  | doubleDeref _ _ => exact hfs
  | imm _ => exact hfs

theorem lt_prime_of_lt_64 {x : Nat} (h : x < 2 ^ 64) : x < PRIME := by
  rw [PRIME_eq]; omega

/-- **One walked instruction.** Every VM step from a state at a walked offset lands at one of the
walk's successors, with `ap`, `fp` and the facts as the walk says, strictly further on. -/
theorem stepW_sound {mem : Memory} {ins : Instr} {o d pc0 : Nat} {fs : List ExitFact}
    {succ : List (Nat × Nat × List ExitFact)} {e x y : Registers}
    (hw : stepW ins o d fs = some succ) (hl : Loaded mem x.pc ins.words) (hs : Step mem x y)
    (hpc : x.pc = pc0 + o) (hpcb : x.pc + 2 ^ 32 < 2 ^ 64) (hapb : x.ap < 2 ^ 64)
    (hap : x.ap = e.ap + d) (hfp : x.fp = e.fp) (hfs : ∀ f ∈ fs, f.Holds mem e) :
    ∃ o' d' fs', (o', d', fs') ∈ succ ∧ o < o' ∧ y.pc = pc0 + o' ∧ y.ap = e.ap + d' ∧
      y.fp = e.fp ∧ ∀ f ∈ fs', f.Holds mem e := by
  unfold stepW at hw
  split at hw
  case isFalse => cases hw
  rename_i hv
  have hsem := Instr.sem_of_step hv hl hs
  have hsz := Instr.size_pos ins
  unfold Instr.Sem at hsem
  split at hw
  · rename_i a r hb
    rw [hb] at hsem
    obtain ⟨ha, hypc, hyap, hyfp⟩ := hsem
    split at hw
    · rename_i trap
      exact absurd ha (stuck_sound trap)
    cases hw
    exact ⟨_, _, _, List.mem_singleton_self _, by omega, by omega, by omega, by omega,
      assertFacts_holds hap hfp hfs ha⟩
  · rename_i hb
    rw [hb] at hsem
    cases hw
    obtain ⟨-, hypc, hyap, hyfp⟩ := hsem
    exact ⟨_, _, _, List.mem_singleton_self _, by omega, by omega, by omega, by omega, hfs⟩
  · rename_i hb
    rw [hb] at hsem
    cases hw
    obtain ⟨-, hypc, hyap, hyfp⟩ := hsem
    exact ⟨_, _, _, List.mem_singleton_self _, by omega, by omega, by omega, by omega, hfs⟩
  · rename_i v hb
    rw [hb] at hsem
    split at hw
    case isFalse => cases hw
    rename_i hvb
    cases hw
    obtain ⟨w, hw, hypc, hyap, hyfp⟩ := hsem
    simp only [ResOperand.eval, Option.some.injEq] at hw
    subst hw
    have hlt : x.ap + v.toNat < PRIME := by rw [PRIME_eq]; omega
    rw [Felt.val_ofInt_of_nonneg hvb.1 (by rw [PRIME_eq]; omega), Nat.mod_eq_of_lt hlt] at hyap
    exact ⟨_, _, _, List.mem_singleton_self _, by omega, by omega, by omega, by omega, hfs⟩
  · rename_i v hb
    rw [hb] at hsem
    split at hw
    case isFalse => cases hw
    rename_i hvb
    cases hw
    obtain ⟨w, hw, hypc, hyap, hyfp⟩ := hsem
    simp only [DerefOrImm.eval, Option.some.injEq] at hw
    subst hw
    simp only [jumpTarget, ite_true] at hypc
    have hlt : x.pc + v.toNat < PRIME := lt_prime_of_lt_64 (by omega)
    rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega), Nat.mod_eq_of_lt hlt] at hypc
    exact ⟨_, _, _, List.mem_singleton_self _, by omega, by omega, by omega, by omega, hfs⟩
  · rename_i v c hb
    rw [hb] at hsem
    split at hw
    case isFalse => cases hw
    rename_i hvb
    cases hw
    obtain ⟨xv, hxv, hz, hnz, hyap, hyfp⟩ := hsem
    rw [← read_toEntry hap hfp] at hxv
    by_cases h0 : xv = 0
    · exact ⟨_, _, _, List.mem_cons_self .., by omega, by rw [hz h0]; omega, by omega, by omega,
        List.forall_mem_cons.mpr ⟨hxv.trans (congrArg some h0), hfs⟩⟩
    · obtain ⟨w, hw, hypc⟩ := hnz h0
      simp only [DerefOrImm.eval, Option.some.injEq] at hw
      subst hw
      have hlt : x.pc + v.toNat < PRIME := lt_prime_of_lt_64 (by omega)
      rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega), Nat.mod_eq_of_lt hlt] at hypc
      exact ⟨_, _, _, List.mem_cons_of_mem _ (List.mem_singleton_self _), by omega, by omega,
        by omega, by omega, List.forall_mem_cons.mpr
          ⟨fun h => h0 (Option.some.inj (hxv.symm.trans h)), hfs⟩⟩
  · cases hw

/-- **One helper call.** A run from a walked call either has not moved, or takes the two steps
`call` and `ret` and resumes after the call, two cells of `ap` higher and in the same frame. -/
theorem callW_sound {mem : Memory} {T : Option RetArea} {ins : Instr} {o pc0 size n : Nat}
    {x t : Registers} (hw : callW T ins o = true) (hret : RetArea.Loaded T mem pc0)
    (hl : Loaded mem x.pc ins.words) (hpc : x.pc = pc0 + o) (hpcb : x.pc + 2 ^ 32 < 2 ^ 64)
    (hfpb : x.fp < 2 ^ 64) {P : Registers → Prop} (hP : ∀ y, P y → Within T pc0 size y.pc)
    (hrun : RunS mem P n x t) (hin : P x) (hout : ¬ Within T pc0 size t.pc) :
    ∃ m u y, n = m + 2 ∧ Step mem x u ∧ Step mem u y ∧ pc0 + o < u.pc ∧ RunS mem P m y t ∧
      y.pc = pc0 + (o + ins.size) ∧ y.ap = x.ap + 2 ∧ y.fp = x.fp := by
  cases T with
  | none => simp [callW] at hw
  | some a =>
  unfold callW at hw
  split at hw
  case h_2 => cases hw
  rename_i a' v hT hb
  cases hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hv, hv0, hv1⟩, hstop⟩, hk⟩ := hw
  have hinc : ins.incAp = false := by
    unfold Instr.valid at hv
    rw [hb] at hv
    simp only [Bool.and_eq_true] at hv
    simpa using hv.2
  have hins : ins = callInstr v := by
    rcases ins with ⟨b, i⟩
    simp only at hb hinc
    subst hb hinc
    rfl
  subst hins
  cases hrun with
  | done => exact absurd (hP _ hin) hout
  | @step n' _ u _ _ hs hr =>
    obtain ⟨-, -, hupc, huap, -⟩ := call_step hv hl hs
    have hlt : x.pc + v.toNat < PRIME := lt_prime_of_lt_64 (by omega)
    rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega), Nat.mod_eq_of_lt hlt] at hupc
    have hu : u.pc = pc0 + (o + v.toNat) := by omega
    have huin : Within (some a) pc0 size u.pc := .inr ⟨a, rfl, by omega⟩
    have hlr : Loaded mem u.pc retInstr.words := by
      rw [hu]; exact hret a rfl _ hk
    cases hr with
    | done => exact absurd huin hout
    | @step m _ y _ _ hs' hr' =>
      obtain ⟨hypc, hyfp, hyap⟩ := call_ret hv hl hs (by omega) hfpb rfl hlr hs'
      exact ⟨m, u, y, rfl, hs, hs', by omega, hr', by rw [callInstr_size]; omega, by omega, hyfp⟩

/-- **Exit soundness.** A run from a walked offset that stays in the code and the helpers' area
until it leaves both leaves at one of the walk's exits, with the `ap` offset and facts the walk
lists there; and it never returns to an offset at or before the one it started from. The words
the walk calls as helpers must hold `ret` (`hret`). -/
theorem walk_sound {mem : Memory} {T : Option RetArea} {code : List Instr} {pc0 : Nat}
    {e : Registers} (hl : Loaded mem pc0 (wordsOf code))
    (hb : pc0 + codeSize code + 2 ^ 32 < 2 ^ 64) (hfb : e.fp < 2 ^ 64)
    (hret : RetArea.Loaded T mem pc0) :
    ∀ (fuel o d : Nat) (fs : List ExitFact) (exits : List (Nat × Nat × List ExitFact)) (n : Nat)
      (x t : Registers),
      walk T code fuel o d fs = some exits →
      x.pc = pc0 + o → x.ap = e.ap + d → x.fp = e.fp → (∀ f ∈ fs, f.Holds mem e) →
      RunS mem (fun y => Within T pc0 (codeSize code) y.pc ∧ y.ap < 2 ^ 64) n x t →
      ¬ Within T pc0 (codeSize code) t.pc →
      (∃ o' d' fs', (o', d', fs') ∈ exits ∧ t.pc = pc0 + o' ∧ t.ap = e.ap + d' ∧ t.fp = e.fp ∧
        ∀ f ∈ fs', f.Holds mem e) ∧ RunS mem (fun y => y = x ∨ pc0 + o < y.pc) n x t := by
  intro fuel
  induction fuel with
  | zero => intro o d fs exits n x t hw; cases hw
  | succ fuel ih =>
    intro o d fs exits n x t hw hpc hap hfp hfs hrun hout
    unfold walk at hw
    split at hw
    · rename_i hsz
      split at hw
      case isFalse => cases hw
      rename_i hstop
      cases hw
      have hx : ¬ Within T pc0 (codeSize code) x.pc := by
        rintro (h | ⟨a, rfl, h⟩)
        · simp only [InRange] at h; omega
        · simp only [Option.all_some, decide_eq_true_eq] at hstop; omega
      cases hrun with
      | done => exact ⟨⟨o, d, fs, List.mem_singleton_self _, hpc, hap, hfp, hfs⟩, .done _⟩
      | step hin _ _ => exact absurd hin.1 hx
    · rename_i hsz
      have hinx : Within T pc0 (codeSize code) x.pc := .inl ⟨by omega, by omega⟩
      split at hw
      · cases hw
      rename_i ins hins
      have hlx : Loaded mem x.pc ins.words := by rw [hpc]; exact instrAt_loaded hins hl
      split at hw
      · -- A helper call: two steps, then the walk goes on after the call.
        rename_i hcall
        have hin : Within T pc0 (codeSize code) x.pc ∧ x.ap < 2 ^ 64 := by
          rcases hrun.first_or_end with h | rfl
          · exact h
          · exact absurd hinx hout
        obtain ⟨m, u, y, rfl, hs, hs', hu, hr, hypc, hyap, hyfp⟩ :=
          callW_sound (size := codeSize code) hcall hret hlx hpc (by omega) (by omega)
            (fun _ h => h.1) hrun hin hout
        have hsz' := Instr.size_pos ins
        obtain ⟨hexit, hrest⟩ := ih _ _ _ _ m y t hw hypc (by omega) (hyfp.trans hfp) hfs hr hout
        refine ⟨hexit, .step (.inl rfl) hs (.step (.inr hu) hs' (hrest.mono fun z hz => ?_))⟩
        rcases hz with rfl | hz
        · exact .inr (by omega)
        · exact .inr (by omega)
      split at hw
      · cases hw
      rename_i succ hstep
      obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp hw
      cases hrun with
      | done => exact absurd hinx hout
      | @step n' _ y _ hin hs hr =>
        obtain ⟨o', d', fs', hmem, hlt, hypc, hyap, hyfp, hfs'⟩ :=
          stepW_sound hstep hlx hs hpc (by omega) hin.2 hap hfp hfs
        obtain ⟨r', hr', hwr'⟩ := mapM_some_mem hrs _ hmem
        obtain ⟨⟨o'', d'', fs'', hm'', h1, h2, h3, h4⟩, hrest⟩ :=
          ih o' d' fs' r' n' y t hwr' hypc hyap hyfp hfs' hr hout
        refine ⟨⟨o'', d'', fs'', List.mem_flatten.mpr ⟨r', hr', hm''⟩, h1, h2, h3, h4⟩, ?_⟩
        refine .step (.inl rfl) hs (hrest.mono fun z hz => ?_)
        rcases hz with rfl | hz
        · exact .inr (by omega)
        · exact .inr (by omega)

/-- The exits of a whole fragment, from its entry: the `walk_sound` statement at offset `0`. -/
theorem exitsOf_sound {mem : Memory} {T : Option RetArea} {code : List Instr}
    {exits : List (Nat × Nat × List ExitFact)} {n : Nat} {x t : Registers}
    (hw : exitsOf code T = some exits) (hl : Loaded mem x.pc (wordsOf code))
    (hb : x.pc + codeSize code + 2 ^ 32 < 2 ^ 64) (hfb : x.fp < 2 ^ 64)
    (hret : RetArea.Loaded T mem x.pc)
    (hrun : RunS mem (fun y => Within T x.pc (codeSize code) y.pc ∧ y.ap < 2 ^ 64) n x t)
    (hout : ¬ Within T x.pc (codeSize code) t.pc) :
    (∃ o d fs, (o, d, fs) ∈ exits ∧ t.pc = x.pc + o ∧ t.ap = x.ap + d ∧ t.fp = x.fp ∧
      ∀ f ∈ fs, f.Holds mem x) ∧ RunS mem (fun y => y = x ∨ x.pc < y.pc) n x t := by
  have := walk_sound (e := x) hl hb hfb hret _ 0 0 [] exits n x t hw rfl rfl rfl
    (fun _ h => by cases h) hrun hout
  simpa using this

end HairyCairoSpec.Refine
