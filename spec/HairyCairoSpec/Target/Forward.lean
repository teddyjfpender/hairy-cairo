import HairyCairoSpec.Refine.ExecutionTree
import HairyCairoSpec.Refine.AllPaths
import HairyCairoSpec.Target.Script

/-! # The reference prover's run arrives

HONEST ONLY in its subject, not in its premises: the theorem is about our own plan, and it assumes
nothing about it. `forward` follows a tree of Sierra computations (`AllPaths`) and builds the run
of the VM step by step, calls included. At each statement the script's cells are unset, the code
runs to a declared exit (`Serves`), and the refinement theorem on the filled memory says that the
outputs are outputs of the Sierra relation. So the next Sierra state is in the tree again.

`Site` is what an artifact must satisfy at each statement. The checker decides it. The weight
bounds the run statically and excludes recursion.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- An array that is open at a statement stays open, or a new one is opened. `V` has the
arguments `vals`, and `a` is written before the statement. -/
structure Opens (Q : Script) (i : Nat) (args : List Nat) (V : Env Sierra.Value) (a : Advice) (b : Nat)
    (outs : List Sierra.Value) (t : Nat) (xs : List Nat) : Prop where
  /-- The array at the target. -/
  keeps : ∀ v r, Q.opens t = some (v, r) →
    ∃ s e : Felt, ((V.drop args).setAll xs outs).find? v = some [s, e] ∧
      ((a.fresh = some e ∧ r ≤ width) ∨
        ∃ (v₀ r₀ k : Nat) (s₀ e₀ : Felt), Q.opens i = some (v₀, r₀) ∧ V.find? v₀ = some [s₀, e₀] ∧
          (e₀.val + r₀ < 2 ^ 64 → e.val = e₀.val + k) ∧ k + r ≤ r₀ ∧
          (a.heap.2 = [] ∨ a.heap.1 = e₀.val ∧ a.heap.2.length ≤ k))

/-- Every claimed token holds the product of its operands. -/
def Claimed (Q : Script) (i : Nat) (V : Env Sierra.Value) : Prop :=
  ∀ v ∈ Q.claims i, ∃ a b hi lo : Felt, V.find? v = some [a, b, hi, lo] ∧ MulOK a b hi lo

/-- **The checks at an invocation** whose Sierra meaning is `sem'`. The backend theorem knows it as
`sem`. The two differ only where a later statement proves the result. -/
structure InvokeSite (A : Annot) (Q : Script) (i : Nat) (args : List Nat) (brs : List (Nat × List Nat))
    (sem sem' : ExecSem) (c : Compiled) (ins : List RefExpr)
    (Pre : RunContext → List Sierra.Value → Prop) (G : List Sierra.Value → Nat → List Sierra.Value → Prop) :
    Prop where
  /-- The assembler accepts the code. -/
  valid : c.code.all Instr.valid = true
  /-- It calls nothing. The kernel also follows a call of a bare `ret` outside the code and the loop of a
  dictionary squash, and the plan serves neither. -/
  plain : c.code.any isCall = false ∧ squashOf c.code = none
  /-- The meaning does not read the heap. -/
  heapless : ∀ H H', sem H = sem H'
  /-- The refinement theorem. -/
  sound : ∀ H, c.Implements (sem H) ins
  /-- The premise is at least as strong. -/
  pre : ∀ H vals, (sem' H).pre vals → (sem H).pre vals
  /-- What the duty assumes of the arguments. -/
  known : ∀ H V vals, V.get args = some vals → (sem' H).pre vals → Claimed Q i V → Pre H vals
  /-- The local duty. -/
  serves : ∀ H, Serves c (Pre H) ins (Q.adv i) G
  /-- The two facts about the outputs give the Sierra meaning. -/
  strong : ∀ H vals b outs, (sem' H).pre vals → (sem H).rel b vals outs → G vals b outs →
    (sem' H).rel b vals outs
  /-- The bound covers the code. -/
  own : c.size ≤ Q.weight i
  /-- The bound. -/
  weight : ∀ (b : Nat) br t xs, c.branches[b]? = some br → brs[b]? = some (t, xs) →
    Q.weight t + c.size + br.apChange ≤ Q.weight i
  /-- The program counter tells the branch. -/
  distinct : ∀ (b b' t t' : Nat) (xs xs' : List Nat), brs[b]? = some (t, xs) → brs[b']? = some (t', xs') →
    A.pcOf t = A.pcOf t' → b = b'
  /-- A range-check site uses the pointer, and its first output is the new one. -/
  site : c.rcBase.isSome = true → Q.car.car i = c.rcBase ∧
    ∀ (b : Nat) br t xs, c.branches[b]? = some br → brs[b]? = some (t, xs) →
      ∃ r rest, br.outs = r :: rest ∧ r.asBuffer = Q.car.car t
  /-- Other code does not move the pointer. -/
  still : c.rcBase = none → ∀ exits, exitsOf c.code = some exits → ∀ x ∈ exits, ∀ t cell k b,
    rcTarget A i x.1 brs = some t → Q.car.car i = some (cell, k) → Q.car.car t = some b →
    rcMove x.2.2 cell x.2.1 b = some k
  /-- An element goes to the open array. -/
  element : ∀ (H : RunContext) (V : Env Sierra.Value) vals ap, V.get args = some vals →
    (sem' H).pre vals → vals.map List.length = ins.map List.length → (Q.adv i vals ap).heap.2 = [] ∨
      ∃ (v r : Nat) (s e : Felt), Q.opens i = some (v, r) ∧ V.find? v = some [s, e] ∧
        (Q.adv i vals ap).heap.1 = e.val ∧ (Q.adv i vals ap).heap.2.length ≤ r
  /-- Bookkeeping of the open array. -/
  arrays : ∀ (H : RunContext) (V : Env Sierra.Value) vals ap b outs t xs, V.get args = some vals →
    (sem' H).pre vals → vals.map List.length = ins.map List.length →
    (∀ v r, Q.opens i = some (v, r) → ∃ s e : Felt, V.find? v = some [s, e]) → brs[b]? = some (t, xs) → (sem' H).rel b vals outs → outs.length = xs.length →
    (∀ p, (Q.adv i vals ap).fresh = some p → outs = [[p, p]]) →
    Opens Q i args V (Q.adv i vals ap) b outs t xs
  /-- Bookkeeping of the claims. -/
  claims : ∀ (H : RunContext) (V : Env Sierra.Value) vals b outs t xs, V.get args = some vals →
    brs[b]? = some (t, xs) → (sem' H).rel b vals outs → outs.length = xs.length → Claimed Q i V →
    Claimed Q t ((V.drop args).setAll xs outs)

/-- **The checks at one statement** of the program with meaning `S`. -/
def Site (A : Annot) (S : Nat → Option PStmt) (Q : Script) (i : Nat) : Prop :=
  match A.stmt i with
  | some (.invoke sem args brs) => ∃ sem', S i = some (.invoke sem' args brs) ∧
      ∀ E c ins, A.env i = some E → A.comp i = some c → E.get args = some ins →
        ∃ Pre G, InvokeSite A Q i args brs sem sem' c ins Pre G
  | some (.call entry ps args xs) => S i = some (.call entry ps args xs) ∧
      Q.weight entry + Q.weight (i + 1) + 2 ≤ Q.weight i ∧ Q.opens entry = none ∧
      Q.opens (i + 1) = none ∧ Q.claims entry = [] ∧ Q.claims (i + 1) = []
  | some (.ret args) => S i = some (.ret args)
  | none => True

/-- What is fixed for a run. -/
structure World (A : Annot) (S : Nat → Option PStmt) (Q : Script) (base fin F₀ rc : Nat) : Prop where
  /-- The kernel's annotation. -/
  valid : A.ValidC
  /-- The kernel's range-check certificate. -/
  flow : rcValidB A Q.car = true
  /-- The checks of this file. -/
  sites : ∀ i, i < A.n → Site A S Q i
  /-- The regions. -/
  zones : Zones F₀ rc
  /-- The code is at real addresses. -/
  region : base + A.words.length + 2 ^ 32 < 2 ^ 64
  /-- The caller is outside the code. -/
  away : ∀ pc, base ≤ pc → pc < base + A.pcOf A.n → pc ≠ fin

/-- **The prover is at statement `i`** in frame `F` of the function with entry `e`. The Sierra state is `V`
and `cur` is the end of the used range checks. -/
structure At (A : Annot) (Q : Script) (base F₀ rc : Nat) (m : Memory) (u : Registers) (i : Nat)
    (V : Env Sierra.Value) (F e cur : Nat) (f : Frm) : Prop where
  /-- A statement. -/
  lt : i < A.n
  /-- Its first word. -/
  pc : u.pc = base + A.pcOf i
  /-- The frame. -/
  fp : u.fp = F
  /-- The stack is above the frame. -/
  apLe : F ≤ u.ap
  /-- The references give the values. -/
  agree : ∃ E, A.env i = some E ∧ Agree m u E V
  /-- Facts about the function. -/
  frm : A.frm i = some f
  /-- A known offset is right. -/
  off : ∀ a, f.apOff = some a → u.ap = F + a
  /-- The function. -/
  owner : Q.car.owner i = e
  /-- It has a pointer here if it has one at its entry. -/
  same : (Q.car.car i).isSome = (Q.car.car e).isSome
  /-- The pointer is the end of the used range checks. -/
  ptr : ∀ cell k, Q.car.car i = some (cell, k) →
    ∃ p : Felt, cell.read m u = some p ∧ rc ≤ p.val ∧ p.val + k = cur
  /-- A known offset is right. -/
  known : ∀ a, Q.car.off i = some a → u.ap = F + a
  /-- The link cells are set. -/
  link : 2 ≤ F ∧ (m (F - 1)).isSome ∧ (m (F - 2)).isSome
  /-- The code is loaded. -/
  loaded : Loaded m base A.words
  /-- The unset cells. -/
  free : Free F₀ rc m u.ap cur
  /-- The open array. -/
  opened : ∀ v r, Q.opens i = some (v, r) →
    ∃ s e : Felt, V.find? v = some [s, e] ∧ Tail F₀ m u.ap e.val r
  /-- The tokens. -/
  claimed : Claimed Q i V

variable {A : Annot} {S : Nat → Option PStmt} {Q : Script} {base fin F₀ rc : Nat} {H : RunContext}

theorem heapAt_small (z : Zones F₀ rc) {a : Nat} (h : a < F₀ + depth) :
    heapAt a + width < 2 ^ 64 ∧ (Felt.ofNat' (heapAt a)).val = heapAt a := by
  have := z.small.1
  have : heapAt a + width < 2 ^ 64 := by simp only [heapAt, width, depth, room] at *; omega
  refine ⟨this, ?_⟩
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]

theorem Tail.small {m : Memory} {ap e n : Nat} (z : Zones F₀ rc) (h : Tail F₀ m ap e n) :
    e + n < 2 ^ 64 := by
  obtain ⟨a, _, _, h3, _, h5⟩ := h.window
  have := (heapAt_small z h3).1
  omega

theorem length_le_codeSize : ∀ code : List Instr, code.length ≤ codeSize code
  | [] => Nat.le_refl _
  | i :: is => by
    have := i.size_pos
    have := length_le_codeSize is
    rw [codeSize_cons, List.length_cons]
    omega

/-- **One invocation.** The prover writes, the code runs, and the next state is one that the Sierra
relation allows. -/
theorem World.invoke (w : World A S Q base fin F₀ rc) {m : Memory} {u : Registers} {i F e cur : Nat}
    {V : Env Sierra.Value} {f : Frm} (at_ : At A Q base F₀ rc m u i V F e cur f)
    {sem sem' : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)} {vals : List Sierra.Value}
    (stmt : A.stmt i = some (.invoke sem args brs)) (strict : S i = some (.invoke sem' args brs))
    (hvals : V.get args = some vals) (hpre : (sem' H).pre vals)
    (deep : u.ap + Q.weight i ≤ F₀ + depth) (more : cur + Q.weight i ≤ rc + room) :
    ∃ m' v n b outs t xs cur' f', Plays (plan A Q base) fin n ⟨m, u⟩ ⟨m', v⟩ ∧
      brs[b]? = some (t, xs) ∧ (sem' H).rel b vals outs ∧ outs.length = xs.length ∧
      At A Q base F₀ rc m' v t ((V.drop args).setAll xs outs) F e cur' f' ∧
      n + Q.weight t ≤ Q.weight i ∧ v.ap + Q.weight t ≤ u.ap + Q.weight i ∧
      cur' + Q.weight t ≤ cur + Q.weight i ∧ f'.ret = f.ret ∧ f'.apRet = f.apRet ∧
      (Q.car.car e = none → cur' = cur) ∧ Quiet F₀ rc m m' := by
  obtain ⟨hi, hpc, hfp, hapLe, ⟨E, hE, hag⟩, hfrm, hoff, howner, hsame, hptr, hknown, hlink, hload,
    hfree, hopen, hclaim⟩ := at_
  have big := PRIME_eq
  have hv := w.valid
  have region := w.region
  have zs := w.zones.small
  have codeBound : base + A.pcOf A.n + 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hv.inWords _) _) region
  have hok := hv.stmts i hi
  unfold Annot.StmtOkC at hok
  rw [stmt] at hok
  obtain ⟨E', c, ins, account, hE', hc, hins, -, hslice, hblen, hbr⟩ := hok
  rw [hE] at hE'; cases hE'
  have hsite := w.sites i hi
  unfold Site at hsite
  rw [stmt] at hsite
  obtain ⟨sem₁, strict₁, hsite⟩ := hsite
  rw [strict] at strict₁; cases strict₁
  obtain ⟨Pre, G, site⟩ := hsite E c ins hE hc hins
  have hlocal := site.known H V vals hvals hpre hclaim
  have hsize : A.size i = c.size := by simp [Annot.size, stmt, hc]
  have hend := hv.end_le hi
  rw [hsize] at hend
  obtain ⟨vals', hvals', hevals⟩ := hag.get hins
  rw [hvals] at hvals'; cases hvals'
  obtain ⟨hexit, outside⟩ := Annot.Contiguous.exits hv.layout hi (by omega) hpc hsize hblen
    (fun b br t xs hb ht => by
      obtain ⟨lt, exit, _⟩ := (hbr b br t xs hb ht).1
      exact ⟨lt, exit⟩)
  have hcode : Loaded m u.pc (wordsOf c.code) := by rw [hpc]; exact Refine.Loaded.slice hload hslice
  have apSmall : u.ap < 2 ^ 64 := by simp only [depth, room] at *; omega
  have curSmall : cur < 2 ^ 64 := by simp only [room] at *; omega
  -- The pointer of a site.
  have hcur : ∀ cell k, c.rcBase = some (cell, k) → ∃ P : Felt, cell.read m u = some P ∧ P.val + k = cur := by
    intro cell k h
    have := (site.site (by rw [h]; rfl)).1
    rw [h] at this
    obtain ⟨p, hp, _, e⟩ := hptr cell k this
    exact ⟨p, hp, e⟩
  generalize hadv : Q.adv i vals u.ap = a
  have fits : a.Fits c u.ap := hadv ▸ (site.serves H).fits vals u.ap hlocal (evalRefs_shape hevals) apSmall
  have own := site.own
  have l1 := fits.stack
  have l2 := fits.checks
  -- The writes.
  have hall := rcValidB_stmt w.flow hi
  unfold rcStmtOkB at hall
  rw [stmt, hc] at hall
  simp only [Bool.and_eq_true] at hall
  obtain ⟨hwin, hexb⟩ := hall
  have elem : a.heap.2 = [] ∨ ∃ (v r : Nat) (s e : Felt), Q.opens i = some (v, r) ∧
      V.find? v = some [s, e] ∧ a.heap.1 = e.val ∧ a.heap.2.length ≤ r := hadv ▸ site.element H V vals u.ap hvals hpre
    (evalRefs_shape hevals)
  have tail : a.heap.2 = [] ∨ Tail F₀ m u.ap a.heap.1 a.heap.2.length := by
    rcases elem with h | ⟨v, r, s, e₀, ho, hf, h1, h2⟩
    · exact .inl h
    · obtain ⟨s', e', hf', t⟩ := hopen v r ho
      rw [hf] at hf'; cases hf'
      refine .inr ?_
      rw [h1]
      have := t.skip (k := 0) (r := a.heap.2.length) (by omega)
      simpa using this
  obtain ⟨m', written, cells, hfree', hkeep, hnew', still⟩ := hfree.write (a := a) w.zones (by omega) (by omega) fits.small tail
  have le : m.Le m' := writeAll_le written
  have evals' := refs_mono le hevals
  have hcode' := loaded_mono le hcode
  have hload' := loaded_mono le hload
  have link' : 1 ≤ u.fp ∧ (m' (u.fp - 1)).isSome := by
    obtain ⟨h1, h2, -⟩ := hlink
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
    exact ⟨by omega, by rw [hfp, le _ _ hx]; rfl⟩
  have walk := (site.serves H).walks m' u vals cur evals' hlocal apSmall (by omega) curSmall
    (fun cell k h => by obtain ⟨P, hP, e⟩ := hcur cell k h; exact ⟨P, read_mono le hP, e⟩)
    (hadv ▸ cells)
  rw [hadv] at walk
  obtain ⟨n, t, len, leaves, -, tfp, climb⟩ := walk.climb apSmall link' site.valid (by simpa using hcode')
    (by simp only [Compiled.size] at hend; omega)
  simp only [Nat.add_zero] at climb
  obtain ⟨b, br, outs, hb, tpc, tap, room₁, houts, hhead, hfresh, hG⟩ := leaves
  have tap' : t.ap = u.ap + br.apChange := by have := climb.rises; simp only at this; omega
  rw [show u.ap + (t.ap - u.ap) = t.ap by omega,
    show (⟨t.pc, t.ap, u.fp⟩ : Registers) = t by rw [← tfp]] at houts
  have hmem : br ∈ c.branches := List.mem_of_getElem? hb
  obtain ⟨t', xs, hbrs, hpct⟩ := hexit b br hb
  have hwpc : t.pc = base + A.pcOf t' := tpc.trans hpct
  have tout : ¬ InRange u.pc c.size t.pc := by rw [tpc]; exact outside br hmem
  have hw := site.weight b br t' xs hb hbrs
  have tSmall : t.ap < 2 ^ 64 := by simp only [depth, room] at *; omega
  have csize : codeSize c.code = c.size := rfl
  rw [csize] at climb
  -- The pointer after the code.
  have frag : RunS m' (fun y => InRange u.pc (codeSize c.code) y.pc ∧ y.ap < 2 ^ 64) n u t :=
    climb.runS.mono fun y h => ⟨h.1, by omega⟩
  have area : rcArea A Q.car i c.code = none := by simp [rcArea, site.plain.1]
  rw [area] at hexb
  split at hexb
  · simp [rcSquashOk, site.plain.2] at hexb
  rename_i exits hexits
  have within : ∀ {y : Registers}, InRange u.pc (codeSize c.code) y.pc ∧ y.ap < 2 ^ 64 →
      Within none u.pc (codeSize c.code) y.pc ∧ y.ap < 2 ^ 64 := fun h => ⟨Within.none.mpr h.1, h.2⟩
  have left_ : ¬ Within none u.pc (codeSize c.code) t.pc := fun h => tout (Within.none.mp h)
  have frame : u.fp < 2 ^ 64 := by omega
  have noArea : ∀ m₀, RetArea.Loaded none m₀ u.pc := fun _ _ h => nomatch h
  obtain ⟨⟨o, d, fs, hx, ho, hd, -, hfacts⟩, -⟩ := exitsOf_sound hexits hcode' (by rw [csize]; omega) frame
    (noArea _) (frag.mono fun _ h => within h) left_
  have hexok := List.all_eq_true.mp hexb _ hx
  -- The exit of the walk is the branch.
  have target : rcTarget A i o brs = some t' := by
    unfold rcExitOk at hexok
    split at hexok
    · cases hexok
    · rename_i t'' ht
      have found := List.find?_some ht
      obtain ⟨⟨_, ys⟩, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some ht)
      obtain ⟨b'', hb''⟩ := List.mem_iff_getElem?.mp mem
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at found
      have := site.distinct b b'' t' _ xs ys hbrs hb'' (by omega)
      subst this
      rw [hbrs] at hb''; cases hb''
      exact ht
  unfold rcExitOk at hexok
  rw [target] at hexok
  simp only [Bool.and_eq_true, beq_iff_eq] at hexok
  obtain ⟨⟨hown, hoffb⟩, hcarb⟩ := hexok
  have hdd : d = br.apChange := by omega
  subst hdd
  obtain ⟨q', hq1, hq2, -, hqn, hsome, hptr', -⟩ :=
    rcCarOk_step (start := rc) hcarb hfacts hd tfp
      (fun cell k h => by obtain ⟨p, hp, r⟩ := hptr cell k h; exact ⟨p, read_mono le hp, r⟩)
      (by simp only [rcStep]; omega)
  simp only [rcStep] at hq2
  -- It has passed exactly the cells that were written.
  have exact_ : (Q.car.car i).isSome = true → q' = cur + a.checks.length := by
    intro has
    obtain ⟨⟨cell, k⟩, hci⟩ := Option.isSome_iff_exists.mp has
    obtain ⟨⟨cell', k'⟩, hct⟩ := Option.isSome_iff_exists.mp (hsome.trans has)
    obtain ⟨p', hp', -, e'⟩ := hptr' cell' k' hct
    by_cases hs : c.rcBase.isSome = true
    · obtain ⟨r, rest, hr, hbuf⟩ := (site.site hs).2 b br t' xs hb hbrs
      rw [hct] at hbuf
      rw [hr] at houts
      obtain ⟨v, vs, hv, -, rfl⟩ := evalRefs_cons.mp houts
      have hh := hhead hs
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      obtain ⟨p, hp, e⟩ := RefExpr.eval_asBuffer hbuf hv
      rw [hp'] at hp; cases hp
      simp only [List.cons.injEq, and_true] at e
      have e2 := congrArg (Fin.val) e
      have kv : (Felt.ofInt (k' : Int)).val = k' := by
        rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast]
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by simp only [room] at *; omega),
        Felt.val_add_of_lt (by omega), kv] at e2
      omega
    · have none_ : c.rcBase = none := by simpa using hs
      have mv := site.still none_ exits hexits _ hx t' cell k (cell', k') target hci hct
      obtain ⟨p, hp, -, e⟩ := hptr cell k hci
      obtain ⟨p₁, hp₁, -, e₁⟩ := rcMove_sound mv hfacts hd tfp (read_mono le hp) (by omega)
      rw [hp'] at hp₁; cases hp₁
      rw [fits.site none_]
      simp only [List.length_nil]
      omega
  -- The window depends on the memory that the theorem speaks about, so walk the filled one too.
  have window : (Q.car.car i).isSome = true → rcWindow c ≠ 0 → cur + c.rcUses.eval m'.fill u ≤ q' := by
    intro has hz
    obtain ⟨⟨o₂, d₂, fs₂, hx₂, ho₂, hd₂, -, hfacts₂⟩, -⟩ := exitsOf_sound hexits
      (loaded_mono m'.fill_le hcode') (by rw [csize]; omega) frame (noArea _)
      ((frag.extend m'.fill_le).mono fun _ h => within h) left_
    obtain rfl : o₂ = o := by omega
    obtain rfl : d₂ = br.apChange := by omega
    have hexok₂ := List.all_eq_true.mp hexb _ hx₂
    unfold rcExitOk at hexok₂
    rw [target] at hexok₂
    simp only [Bool.and_eq_true, beq_iff_eq] at hexok₂
    obtain ⟨q₂, -, -, -, -, -, hptr₂, hwin₂⟩ :=
      rcCarOk_step (start := rc) hexok₂.2 hfacts₂ hd₂ tfp
        (fun cell k h => by
          obtain ⟨p, hp, r⟩ := hptr cell k h
          exact ⟨p, read_mono m'.fill_le (read_mono le hp), r⟩)
        (by simp only [rcStep]; omega)
    obtain ⟨⟨cell', k'⟩, hct⟩ := Option.isSome_iff_exists.mp (hsome.trans has)
    obtain ⟨p', hp', -, e'⟩ := hptr' cell' k' hct
    obtain ⟨p₂, hp₂, -, e₂⟩ := hptr₂ cell' k' hct
    obtain rfl := Option.some.inj ((read_mono m'.fill_le hp').symm.trans hp₂)
    have := hwin₂ has hz
    omega
  -- The result, from the refinement theorem on the filled memory.
  have set : c.Setting (sem H) ins m'.fill u vals := {
    loaded := loaded_mono m'.fill_le hcode'
    pcBound := by omega
    apBound := apSmall
    exitsOutside := outside
    inputs := refs_mono m'.fill_le evals'
    typed := site.pre H vals hpre
    rc := by
      intro cell k hb₀ p hp j hj v hv'
      obtain ⟨P, hP, e⟩ := hcur cell k hb₀
      obtain rfl := Option.some.inj ((read_mono m'.fill_le (read_mono le hP)).symm.trans hp)
      have most := c.rcUses.eval_le_upper m'.fill u
      by_cases hz : rcWindow c = 0
      · simp only [rcWindow, hb₀] at hz; omega
      · have hci := (site.site (by rw [hb₀]; rfl)).1
        have has : (Q.car.car i).isSome = true := by rw [hci, hb₀]; rfl
        have ex := exact_ has
        have win := window has hz
        obtain ⟨p₂, hp₂, low, -⟩ := hptr cell k (hci.trans hb₀)
        obtain rfl := Option.some.inj (hP.symm.trans hp₂)
        obtain ⟨x, hx₁, hx₂⟩ := (hfree' _ (Nat.le_refl _)).used (P.val + j) (by omega) (by omega)
        rw [m'.fill_le _ _ hx₁] at hv'; cases hv'
        exact hx₂
    total := m'.fill_total }
  obtain ⟨b₁, outs₁, br₁, hb₁, hpc₁, hap₁, hfp₁, -, houts₁, hrel⟩ := site.sound H m'.fill u t n vals set
    ((frag.extend m'.fill_le).toRunIn fun _ h => h.1) tout
  have same_b : b = b₁ := by
    obtain ⟨t₁, xs₁, hbrs₁, hpct₁⟩ := hexit b₁ br₁ hb₁
    exact site.distinct b b₁ t' t₁ xs xs₁ hbrs hbrs₁ (by omega)
  subst same_b
  rw [hb] at hb₁; cases hb₁
  rw [refs_mono m'.fill_le houts] at houts₁; cases houts₁
  have hrel' := site.strong H vals b outs hpre hrel hG
  -- The run of the prover.
  have plays : Plays (plan A Q base) fin n ⟨m, u⟩ ⟨m', t⟩ := by
    have inside : ∀ pc, u.pc ≤ pc → pc < u.pc + c.size → pc ≠ fin := fun pc h1 h2 => w.away pc (by omega) (by omega)
    cases climb with
    | done =>
      -- No code, so nothing was written.
      have zero : c.size = 0 := by
        apply Classical.byContradiction
        intro h
        exact tout ⟨Nat.le_refl _, show u.pc < _ by omega⟩
      have e1 : a.stack = [] := List.eq_nil_of_length_eq_zero (by omega)
      have e2 : a.checks = [] := List.eq_nil_of_length_eq_zero (by omega)
      have e3 : a.heap.2 = [] := List.eq_nil_of_length_eq_zero (by have := fits.heap; omega)
      have : m' = m := by
        simp only [Advice.writes, e1, e2, e3, row, List.nil_append, writeAll, Option.some.injEq] at written
        exact written.symm
      subst this
      exact .refl _
    | @step _ k _ y _ _ hlt _ st rest =>
      have first : plan A Q base m u = some (a.writes u.ap (((cursor c m u)).getD 0)) := by
        unfold plan
        rw [hpc, startAt_self hv.layout hi (by omega)]
        simp only [stmt, hE, hc, hins, hevals, Option.bind_eq_bind, Option.bind_some]
        cases hb₀ : c.rcBase with
        | none => simp [cursor, hb₀, hadv]
        | some x =>
          obtain ⟨cell, k⟩ := x
          obtain ⟨P, hP, e⟩ := hcur cell k hb₀
          simp [cursor, hb₀, hadv, hP]
      have same : a.writes u.ap ((cursor c m u).getD 0) = a.writes u.ap cur := by
        cases hb₀ : c.rcBase with
        | none => simp [Advice.writes, fits.site hb₀, row]
        | some x =>
          obtain ⟨cell, k⟩ := x
          obtain ⟨P, hP, e⟩ := hcur cell k hb₀
          simp [cursor, hb₀, hP, e]
      refine .step (τ := ⟨m', y⟩) (inside _ (Nat.le_refl _) (by omega)) ⟨_, first, by rw [same]; exact written, st⟩
        (rest.plays (fun pc h1 h2 => inside pc (by omega) (by omega)) fun y h1 h2 => ?_)
      unfold plan
      rw [startAt_inside hv.layout hi (by omega) (by omega)]
  -- The next state.
  obtain ⟨⟨ht', -, hxs, E', hE', hsub⟩, hfs⟩ := hbr b br t' xs hb hbrs
  obtain ⟨f₁, f', hf₁, hf', hret', hapr', hoffs⟩ := hfs
  rw [hfrm] at hf₁; cases hf₁
  have moved : ∀ k, apDelta account br = some k → t.ap = u.ap + k := by
    intro k hk
    cases account <;> simp only [apDelta] at hk <;> cases hk
    exact tap'
  have hag' : Agree m' t E' ((V.drop args).setAll xs outs) :=
    ((((agree_mono le hag).drop args).afterInvoke tfp moved).setAll houts).sub hsub
  have outsLen : outs.length = xs.length := by rw [evalRefs_length houts, hxs]
  have steps : n ≤ c.size := Nat.le_trans len (length_le_codeSize _)
  -- The end of the range checks, also in a function without them.
  have cur_eq : (Q.car.car e = none → cur + a.checks.length = cur) := by
    intro none_
    have : c.rcBase = none := by
      cases h : c.rcBase with
      | none => rfl
      | some x =>
        have := (site.site (by rw [h]; rfl)).1
        rw [this, h, none_] at hsame; cases hsame
    simp [fits.site this]
  refine ⟨m', t, n, b, outs, t', xs, cur + a.checks.length, f', plays, hbrs, hrel', outsLen, {
    lt := ht', pc := hwpc, fp := tfp.trans hfp, apLe := by omega, agree := ⟨E', hE', hag'⟩, frm := hf'
    off := ?_, owner := hown.trans howner, same := hsome.trans hsame, ptr := ?_, known := ?_
    link := ?_, loaded := hload', free := hfree' _ (by omega), opened := ?_
    claimed := site.claims H V vals b outs t' xs hvals hbrs hrel' outsLen hclaim }, by omega, by omega, by omega,
    hret', hapr', cur_eq, still⟩
  · intro x hx
    rcases hoffs with h | ⟨a₀, e, ha₀, he, h⟩
    · rw [h] at hx; cases hx
    · rw [h] at hx; cases hx
      rw [moved e he, hoff a₀ ha₀]; omega
  · intro cell k h
    obtain ⟨p, hp, lo, e⟩ := hptr' cell k h
    exact ⟨p, hp, lo, by rw [e, exact_ (by rw [← hsome, h]; rfl)]⟩
  · intro x hx
    obtain ⟨a₀, ha₀, rfl⟩ := rcOffOk_some hoffb hx
    have := hknown a₀ ha₀
    omega
  · obtain ⟨h1, h2, h3⟩ := hlink
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h3
    exact ⟨h1, by rw [le _ _ hx]; rfl, by rw [le _ _ hy]; rfl⟩
  · intro v r ho
    have arr := site.arrays H V vals u.ap b outs t' xs hvals hpre
      (evalRefs_shape hevals)
      (fun v r h => by obtain ⟨s, e, hf, _⟩ := hopen v r h; exact ⟨s, e, hf⟩) hbrs hrel' outsLen (hadv ▸ hfresh)
    rw [hadv] at arr
    obtain ⟨s, e₁, hf, how⟩ := arr.keeps v r ho
    refine ⟨s, e₁, hf, ?_⟩
    rcases how with ⟨hnew, hr⟩ | ⟨v₀, r₀, k, s₀, e₀, ho₀, hf₀, move, hr, clear⟩
    · obtain ⟨eq, pos, noheap⟩ := fits.fresh _ hnew
      have inside : u.ap < F₀ + depth := by omega
      rw [eq, (heapAt_small w.zones inside).2]
      -- The window was unset before and no write touched it.
      exact ⟨⟨u.ap, hfree.low, by omega, inside, Nat.le_refl _, by omega⟩,
        fun j hj => hnew' noheap inside j (by omega)⟩
    · obtain ⟨s', e', hf', tl⟩ := hopen v₀ r₀ ho₀
      rw [hf₀] at hf'; cases hf'
      rw [move (tl.small w.zones)]
      have cut : Tail F₀ m u.ap (e₀.val + k) r := tl.skip (by omega)
      exact (hkeep _ _ cut (by rcases clear with h | ⟨h1, h2⟩; exact .inl h; exact .inr (by omega))).later (by omega)

/-- **The run has reached a `return` of its own frame** with the results of a Sierra computation on
the stack. -/
structure Comes (A : Annot) (S : Nat → Option PStmt) (Q : Script) (base fin F₀ rc : Nat)
    (H : RunContext) (m : Memory) (u : Registers) (i : Nat) (V : Env Sierra.Value) (F e cur : Nat)
    (f : Frm) (m' : Memory) (t : Registers) (n cur' : Nat) (vs : List Sierra.Value) : Prop where
  /-- The run. -/
  plays : Plays (plan A Q base) fin n ⟨m, u⟩ ⟨m', t⟩
  /-- Its length. -/
  steps : n ≤ Q.weight i
  /-- At a `return`. -/
  pc : A.RetPc base t.pc
  /-- In the same frame. -/
  fp : t.fp = F
  /-- Above the frame. -/
  apLe : F ≤ t.ap
  /-- The stack used. -/
  deep : t.ap ≤ u.ap + Q.weight i
  /-- The cells still unset. -/
  free : Free F₀ rc m' t.ap cur'
  /-- The range checks used. -/
  more : cur' ≤ cur + Q.weight i
  /-- The Sierra computation. -/
  returns : Returns S H i V vs
  /-- The results have the declared sizes. -/
  shape : vs.map List.length = f.ret
  /-- They are on the stack. -/
  stack : (stackRef vs.flatten.length).eval m' t = some vs.flatten
  /-- A known offset is right. -/
  off : ∀ a, f.apRet = some a → t.ap = F + a
  /-- A known offset is right. -/
  known : ∀ a, Q.car.ret e = some a → t.ap = F + a
  /-- A function without a pointer makes no range check. -/
  none_ : Q.car.car e = none → cur' = cur
  /-- The returned pointer is the end of the used range checks. -/
  slot : ∀ cell k, Q.car.car e = some (cell, k) → ∃ (q : Nat) (r : Felt), Q.car.slot e = some q ∧
    CellRef.read m' t ⟨.ap, -(q : Int)⟩ = some r ∧ r.val = cur'
  /-- Nothing is written elsewhere. -/
  still : Quiet F₀ rc m m'

/-- **Progress.** From a state that matches a Sierra state with only good computations, the
prover's run comes home within the weight. -/
theorem World.forward (w : World A S Q base fin F₀ rc) {i : Nat} {V : Env Sierra.Value}
    (tree : AllPaths S H i V) :
    ∀ {m : Memory} {u : Registers} {F e cur : Nat} {f : Frm}, At A Q base F₀ rc m u i V F e cur f →
      u.ap + Q.weight i ≤ F₀ + depth → cur + Q.weight i ≤ rc + room →
      ∃ m' t n cur' vs, Comes A S Q base fin F₀ rc H m u i V F e cur f m' t n cur' vs := by
  have hv := w.valid
  have region := w.region
  have zs := w.zones.small
  have codeBound : base + A.pcOf A.n + 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hv.inWords _) _) region
  induction tree with
  | @ret i V args vs hst hvs =>
    intro m u F e cur f at_ deep more
    obtain ⟨hi, hpc, hfp, hapLe, ⟨E, hE, hag⟩, hfrm, hoff, howner, hsame, hptr, hknown, hlink, hload,
      hfree, hopen, hclaim⟩ := at_
    have hsite := w.sites i hi
    have hok := hv.stmts i hi
    have hall := rcValidB_stmt w.flow hi
    unfold Annot.StmtOkC at hok
    unfold Site at hsite
    unfold rcStmtOkB at hall
    split at hok
    · exact hok.elim
    · rename_i args' stmt
      rw [stmt] at hsite hall
      rw [hst] at hsite; cases hsite
      obtain ⟨E', rs, f', hE', hrs, hstack, -, hf', hsz, hapr⟩ := hok
      rw [hE] at hE'; cases hE'
      rw [hfrm] at hf'; cases hf'
      obtain ⟨vs', hvs', hev⟩ := hag.get hrs
      rw [hvs] at hvs'; cases hvs'
      simp only [Bool.and_eq_true] at hall
      obtain ⟨⟨-, hretall⟩, hretb⟩ := hall
      refine ⟨m, u, 0, cur, vs, {
        plays := .refl _, steps := Nat.zero_le _, pc := ⟨i, hi, ⟨args, stmt⟩, hpc⟩, fp := hfp
        apLe := hapLe, deep := by omega, free := hfree, more := by omega, returns := .ret hst hvs
        shape := by rw [evalRefs_shape hev, hsz], stack := stackRef_flatten_eval hstack hev
        off := fun d hd => hoff d (hapr d hd), known := fun a ha => ?_, none_ := fun _ => rfl
        slot := fun cell k hce => ?_, still := fun _ _ _ => rfl }⟩
      · rw [howner, ha] at hretall
        simp only [Option.all_some, beq_iff_eq] at hretall
        exact hknown a hretall
      · obtain ⟨b, hbi⟩ := Option.isSome_iff_exists.mp (show (Q.car.car i).isSome = true by rw [hsame, hce]; rfl)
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
    · rename_i stmt
      rw [stmt] at hsite
      obtain ⟨_, h, _⟩ := hsite
      rw [hst] at h; cases h
    · rename_i stmt
      rw [stmt] at hsite
      rw [hst] at hsite; cases hsite.1
  | @invoke i V sem' args brs vals hst hvals hpre _ hshape _ ih =>
    intro m u F e cur f at_ deep more
    have hsite := w.sites i at_.lt
    have hok := hv.stmts i at_.lt
    unfold Site at hsite
    unfold Annot.StmtOkC at hok
    cases stmt : A.stmt i with
    | none => rw [stmt] at hok; exact hok.elim
    | some x =>
      rw [stmt] at hsite
      cases x with
      | ret args' => rw [hst] at hsite; cases hsite
      | call entry ps args' xs => rw [hst] at hsite; cases hsite.1
      | invoke sem args' brs' =>
        obtain ⟨sem₁, h, _⟩ := hsite
        rw [hst] at h; cases h
        obtain ⟨m₁, v, n₁, b, outs, t, xs, cur₁, f₁, plays, hb, hrel, hlen, next, st, sa, sc, hret, hapr, hn, still⟩ :=
          w.invoke at_ stmt hst hvals hpre deep more
        obtain ⟨m₂, z, n₂, cur₂, vs, home⟩ := ih b outs t xs hrel hb next (by omega) (by omega)
        exact ⟨m₂, z, n₁ + n₂, cur₂, vs, {
          plays := plays.append home.plays, steps := by have := home.steps; omega, pc := home.pc
          fp := home.fp, apLe := home.apLe, deep := by have := home.deep; omega, free := home.free
          more := by have := home.more; omega
          returns := .invoke hst hvals hpre hrel hb hlen home.returns
          shape := by rw [home.shape, hret], stack := home.stack
          off := fun a ha => home.off a (by rw [hapr, ha]), known := home.known
          none_ := fun h => (home.none_ h).trans (hn h), slot := home.slot
          still := still.trans home.still }⟩
  | @call i entry V ps args xs vals hst hvals _ hlens _ ihc ihk =>
    intro m u F e cur f at_ deep more
    have hsite := w.sites i at_.lt
    have hok := hv.stmts i at_.lt
    have hall := rcValidB_stmt w.flow at_.lt
    unfold Site at hsite
    unfold Annot.StmtOkC at hok
    unfold rcStmtOkB at hall
    cases stmt : A.stmt i with
    | none => rw [stmt] at hok; exact hok.elim
    | some x =>
    rw [stmt] at hsite hok hall
    cases x with
    | ret args' => rw [hst] at hsite; cases hsite
    | invoke sem args' brs' => obtain ⟨_, h, _⟩ := hsite; rw [hst] at h; cases h
    | call entry' ps' args' xs' =>
    obtain ⟨same, heavy, noOpen, noOpen', noClaim, noClaim'⟩ := hsite
    rw [hst] at same; cases same
    obtain ⟨hi, hpc, hfp, hapLe, ⟨E, hE, hag⟩, hfrm, hoff, howner, hsame, hptr, hknown, hlink, hload,
      hfree, hopen, hclaim⟩ := at_
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    obtain ⟨⟨⟨⟨-, hown1⟩, hownE⟩, hoffc⟩, hcallb⟩ := hall
    obtain ⟨hoffE, hoff1⟩ := rcCallOffOk_facts hoffc
    have hcases := rcCallOk_cases hcallb
    obtain ⟨E', rs, kk, ps₁, fe, outs, E₁, hE', hrs, hstk, hcv, hslice, hk, hentry, hi1, hps',
      hpsl, ⟨Ee, hEe, hEsub⟩, hfe, hfe0, hfs, hostk, hosz, holen, hE₁, hsub⟩ := hok
    rw [hE] at hE'; cases hE'
    have hsize : A.size i = 2 := by simp [Annot.size, stmt]
    have hend := hv.end_le hi
    rw [hsize] at hend
    obtain ⟨vals', hvals', hevals⟩ := hag.get hrs
    rw [hvals] at hvals'; cases hvals'
    have dd : depth = 2 ^ 28 := rfl
    have rr : room = 2 ^ 60 := rfl
    -- Write the link cells.
    let a : Advice := { stack := [Felt.ofNat' u.fp, Felt.ofNat' (u.pc + 2)] }
    obtain ⟨m₀, written, cells, hfree₀, -, -, still⟩ := hfree.write (a := a) w.zones (by simp [a]; omega)
      (by simp [a]; omega) (by simp [a]) (.inl rfl)
    have le₀ : m.Le m₀ := writeAll_le written
    have c0 : m₀ u.ap = some (Felt.ofNat' u.fp) := cells.stack 0 _ rfl
    have c1 : m₀ (u.ap + 1) = some (Felt.ofNat' (u.pc + 2)) := cells.stack 1 _ rfl
    have hcall := step_call (s := u) (loaded_mono le₀ (by rw [hpc]; exact Refine.Loaded.slice hload hslice)) c0 c1
    generalize hw : (⟨(u.pc + (Felt.ofInt kk).val) % PRIME, u.ap + 2, u.ap + 2⟩ : Registers) = w₀ at hcall
    have hwap : w₀.ap = u.ap + 2 := by rw [← hw]
    have hwfp : w₀.fp = u.ap + 2 := by rw [← hw]
    have hwpc : w₀.pc = base + A.pcOf entry := by
      rw [← hw]
      have := hv.mono (i := entry) (j := A.n) (by omega) (Nat.le_refl _)
      apply exit_jump_pc (by omega) (by omega)
      push_cast; omega
    have callTick : Tick (plan A Q base) ⟨m, u⟩ ⟨m₀, w₀⟩ := by
      refine ⟨a.writes u.ap cur, ?_, written, hcall⟩
      show plan A Q base m u = _
      unfold plan
      rw [hpc, startAt_self hv.layout hi (by omega)]
      simp [stmt, a, Advice.writes, row, hpc]
    have hagE : Agree m₀ w₀ Ee (Env.ofList ps vals) := by
      have hl' : ps₁.flatten.length = rs.flatten.length := flatten_length_of_shape hpsl
      have hevals₀ := refs_mono le₀ hevals
      have hev : evalRefs m₀ w₀ ps₁ = some vals := by
        apply evalRefs_of_flatten (by rw [hpsl, evalRefs_shape hevals])
        rw [hps', paramCells_eval hwfp, hl', ← hstk]
        exact eval_flatten hevals₀
      exact (Agree.setAll (E := []) (V := []) (fun _ _ h => by cases h) hev).sub hEsub
    obtain ⟨m₁, z, n₁, cur₁, rets, home⟩ := ihc (m := m₀) (u := w₀) (F := u.ap + 2) (e := entry)
      (cur := cur) (f := fe) {
        lt := hentry, pc := hwpc, fp := hwfp, apLe := by omega, agree := ⟨Ee, hEe, hagE⟩, frm := hfe
        off := by
          intro x hx
          rcases hfe0 with h | h <;> rw [h] at hx <;> cases hx
          omega
        owner := hownE, same := rfl
        ptr := by
          intro cell' k' hce
          rcases hcases with ⟨-, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨cell, sl, hci, hce', hreg, -, -⟩
          · rw [h] at hce; cases hce
          · rw [h] at hce; cases hce
          · rw [hce'] at hce; cases hce
            obtain ⟨p, hp, hs, hpq⟩ := hptr cell 0 hci
            refine ⟨p, ?_, hs, by omega⟩
            rcases cell with ⟨rg, o⟩
            simp only at hreg
            subst hreg
            rw [← read_callee hwfp]
            exact read_mono le₀ hp
        known := by
          intro x hx
          have := hoffE x hx
          omega
        link := ⟨by omega, by rw [show u.ap + 2 - 1 = u.ap + 1 by omega, c1]; rfl,
          by rw [show u.ap + 2 - 2 = u.ap by omega, c0]; rfl⟩
        loaded := loaded_mono le₀ hload
        free := by simpa [a] using hfree₀ w₀.ap (by simp [a]; omega)
        opened := fun v r h => by rw [noOpen] at h; cases h
        claimed := fun v h => by rw [noClaim] at h; cases h } (by omega) (by omega)
    have le₁ : m₀.Le m₁ := home.plays.le
    have le₀₁ : m.Le m₁ := fun x v h => le₁ x v (le₀ x v h)
    -- The callee returns.
    obtain ⟨r, hr, ⟨rargs, hrst⟩, hrpc⟩ := id home.pc
    have hrok := hv.stmts r hr
    unfold Annot.StmtOkC at hrok
    rw [hrst] at hrok
    obtain ⟨-, -, -, -, -, -, hrslice, -⟩ := hrok
    have hrend := hv.end_le hr
    rw [Annot.size_ret ⟨rargs, hrst⟩] at hrend
    have zpc : base ≤ z.pc ∧ z.pc < base + A.pcOf A.n := by rw [hrpc]; omega
    have hzfp := home.fp
    have hback := step_ret (s := z) (f := Felt.ofNat' u.fp) (r := Felt.ofNat' (u.pc + 2))
      (by rw [hrpc]; exact Refine.Loaded.slice (loaded_mono le₀₁ hload) hrslice) (by omega)
      (by rw [hzfp]; exact le₁ _ _ c1) (by rw [hzfp]; exact le₁ _ _ c0)
    have hlt : ∀ x, x < 2 ^ 64 + 2 → x < PRIME := by intro x hx; rw [PRIME_eq]; omega
    rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (hlt _ (by omega)),
      Nat.mod_eq_of_lt (hlt _ (by omega))] at hback
    generalize hv' : (⟨u.pc + 2, z.ap, u.fp⟩ : Registers) = v at hback
    have hvpc : v.pc = u.pc + 2 := by rw [← hv']
    have hvap : v.ap = z.ap := by rw [← hv']
    have hvfp : v.fp = u.fp := by rw [← hv']
    have retTick : Tick (plan A Q base) ⟨m₁, z⟩ ⟨m₁, v⟩ := by
      refine ⟨[], ?_, rfl, hback⟩
      show plan A Q base m₁ z = _
      unfold plan
      rw [hrpc, startAt_self hv.layout hr (by rw [Annot.size_ret ⟨rargs, hrst⟩]; omega)]
      simp only [hrst]
    obtain ⟨f₁, f', hf₁, hf', hret', hapr', hoffs⟩ := hfs
    rw [hfrm] at hf₁; cases hf₁
    have hevo : evalRefs m₁ v outs = some rets := by
      apply evalRefs_of_flatten (by rw [hosz, home.shape])
      have hol : outs.flatten.length = rets.flatten.length := by
        apply flatten_length_of_shape; rw [hosz, home.shape]
      rw [hostk, hol, stackRef_eval_ap (s := z) (t := v) hvap]
      exact home.stack
    have hvap' : ∀ e, fe.apRet = some e → v.ap = u.ap + (e + 2) := by
      intro e he; rw [hvap, home.off e he]; omega
    have hag₁ : Agree m₁ v E₁ ((V.drop args).setAll xs rets) :=
      ((((agree_mono le₀₁ hag).drop args).keepAcross hvfp fe.apRet hvap').setAll hevo).sub hsub
    have retLen := hlens rets home.returns
    have zdeep := home.deep
    have zmore := home.more
    have zlow := home.apLe
    obtain ⟨m₂, y, n₂, cur₂, vs, back⟩ := ihk rets home.returns (m := m₁) (u := v) (F := F) (e := e)
      (cur := cur₁) (f := f') {
        lt := hi1, pc := by rw [hvpc, hpc, hv.layout i hi, hsize]; omega
        fp := hvfp.trans hfp, apLe := by omega, agree := ⟨E₁, hE₁, hag₁⟩, frm := hf'
        off := by
          intro x hx
          rcases hoffs with h | ⟨a₀, e, ha₀, he, h⟩
          · rw [h] at hx; cases hx
          · rw [h] at hx; cases hx
            obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp he
            rw [hvap, home.off d hd, hoff a₀ ha₀]; omega
        owner := hown1.trans howner
        same := by
          rw [← hsame]
          rcases hcases with ⟨h1, -, h2⟩ | ⟨_, _, h1, -, ⟨-, h2⟩ | ⟨_, -, h2⟩⟩ |
              ⟨_, _, h1, -, -, -, h2⟩ <;> rw [h1, h2] <;> rfl
        ptr := by
          intro cell' k' hc1
          rcases hcases with ⟨-, -, h⟩ | ⟨cell, k, hci, hce, ⟨hreg, h⟩ | ⟨r, hr, h⟩⟩ |
              ⟨cell, sl, hci, hce, hreg, hsl, h⟩
          · rw [h] at hc1; cases hc1
          · rw [h] at hc1; cases hc1
            obtain ⟨p, hp, hs, hpq⟩ := hptr cell' k' hci
            refine ⟨p, ?_, hs, by rw [home.none_ hce]; exact hpq⟩
            rw [CellRef.read_fp (s := u) (t := v) hvfp hreg]
            exact read_mono le₀₁ hp
          · rw [h] at hc1; cases hc1
            obtain ⟨p, hp, hs, hpq⟩ := hptr _ _ hci
            refine ⟨p, ?_, hs, by rw [home.none_ hce]; exact hpq⟩
            have hva : v.ap = u.ap + (r + 2) := by rw [hvap, home.known r hr]; omega
            rw [CellRef.read_shift hva hvfp]
            exact read_mono le₀₁ hp
          · rw [h] at hc1; cases hc1
            obtain ⟨sl', r', hsl', hr', hrv⟩ := home.slot _ _ hce
            rw [hsl] at hsl'; cases hsl'
            refine ⟨r', ?_, by have := home.free.start; omega, by omega⟩
            rw [read_after_ret hvap]
            exact hr'
        known := by
          intro b hb
          obtain ⟨a₀, r, ha₀, hr, rfl⟩ := hoff1 b hb
          rw [hvap, home.known r hr]
          have := hknown a₀ ha₀
          omega
        link := by
          obtain ⟨h1, h2, h3⟩ := hlink
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h3
          exact ⟨h1, by rw [le₀₁ _ _ hx]; rfl, by rw [le₀₁ _ _ hy]; rfl⟩
        loaded := loaded_mono le₀₁ hload
        free := by rw [hvap]; exact home.free
        opened := fun v r h => by rw [noOpen'] at h; cases h
        claimed := fun v h => by rw [noClaim'] at h; cases h } (by omega) (by omega)
    have s1 := home.steps
    have s2 := back.steps
    refine ⟨m₂, y, (n₁ + (n₂ + 1)) + 1, cur₂, vs, {
      plays := .step (w.away u.pc (by omega) (by omega)) callTick (home.plays.append
        (.step (w.away z.pc zpc.1 zpc.2) retTick back.plays))
      steps := by omega, pc := back.pc, fp := back.fp, apLe := back.apLe
      deep := by have := back.deep; omega, free := back.free
      more := by have := back.more; omega
      returns := .call hst hvals home.returns retLen back.returns
      shape := by rw [back.shape, hret'], stack := back.stack
      off := fun x hx => back.off x (by rw [hapr', hx]), known := back.known
      none_ := fun h => (back.none_ h).trans ?_, slot := back.slot
      still := (still.trans home.still).trans back.still }⟩
    -- A caller without a pointer cannot give one to the callee.
    refine home.none_ ?_
    rw [h] at hsame
    rcases hcases with ⟨-, h2, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, h1, -⟩
    · exact h2
    · rw [h1] at hsame; cases hsame
    · rw [h1] at hsame; cases hsame

end HairyCairoSpec.Target
