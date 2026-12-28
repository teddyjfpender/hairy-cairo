import HairyCairoChecker.Contract.Walk
import HairyCairoChecker.Starknet.Class
import HairyCairoSpec.Contract.Entry

/-!
# What an accepted walk says

`Path.Good` is the claim of a path: in every memory of a proof, for all values of its variables and lists, each
execution of the code from there shows a trace of system calls and an outcome that the source shows from its own
position. `step_sound` proves it for a path from its next ones, and `walk_sound` follows. No property of the
host is assumed. See docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoChecker.V1.Contract

open HairyCairoSpec HairyCairoSpec.SourceSierra HairyCairoSpec.Contract
open HairyCairoSpec.Sierra (Heap RunContext SystemCall)
open HairyCairoSpec.Refine (FieldMemory PStmt)
open HairyCairoSpec.EndToEnd (Trace Request Event Ending)
open HairyCairoSpec.Starknet (content exchange)
open HairyCairoChecker.V1.SourceSierra
open HairyCairoChecker.V1.Host (Traced Guard Inst guardP)
open HairyCairoChecker.V1.Starknet (callAt logged eventOf events outcomeOf meant results segmentAt Tabled prices)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-! ## The accepted meaning -/

/-- Appends are found under both names. -/
def named (p : V1.Sierra) (md : Meta) : Bool :=
  (List.range p.stmts.size).all fun i => !isAppend p md i || appendsAt p i

theorem named_at {p : V1.Sierra} {md : Meta} (ok : named p md = true) {i : Nat} (on : isAppend p md i = true) :
    appendsAt p i = true := by
  have small : i < p.stmts.size := Nat.lt_of_not_le fun out => by
    simp [isAppend, sourceAt, Array.getElem?_eq_none out] at on
  simpa [on] using List.all_eq_true.mp ok i (List.mem_range.mpr small)

/-- The program that the walk follows: recorded appends, and builtins compute their functions. -/
def code (F : Trust.AirFns) (p : V1.Sierra) (md : Meta) : Nat → Option PStmt :=
  guardP (recorded True p md) (results F p md)

/-- A guarded library function. -/
theorem guarded {P : Nat → Option PStmt} (r : Nat → Option Guard) {i : Nat} {sem : Sierra.ExecSem} {args : List Nat}
    {brs : List (Nat × List Nat)} (h : P i = some (.invoke sem args brs)) :
    ∃ sem', guardP P r i = some (.invoke sem' args brs) ∧ ∀ H b vs ws, ((sem' H).pre vs ↔ (sem H).pre vs) ∧
      ((sem' H).rel b vs ws ↔ (sem H).rel b vs ws ∧ ∀ G, r i = some G → G H b vs ws) := by
  cases hr : r i with
  | none => exact ⟨sem, by simp [guardP, h, hr], fun _ _ _ _ => ⟨Iff.rfl, by simp⟩⟩
  | some G => exact ⟨Host.guardSem sem G, by simp [guardP, h, hr], fun _ _ _ _ => ⟨Iff.rfl, by simp [Host.guardSem]⟩⟩

theorem guarded_ret {P : Nat → Option PStmt} {r : Nat → Option Guard} {i : Nat} {args : List Nat}
    (h : P i = some (.ret args)) : guardP P r i = some (.ret args) := by
  unfold guardP; rw [h]

theorem guarded_call {P : Nat → Option PStmt} {r : Nat → Option Guard} {i e : Nat} {ps args xs : List Nat}
    (h : P i = some (.call e ps args xs)) : guardP P r i = some (.call e ps args xs) := by
  unfold guardP; rw [h]

/-- **An execution of a class is one of the meaning that the walk follows.** -/
theorem traced_recorded {F : Trust.AirFns} {p : V1.Sierra} {md : Meta} {g : Nat → Option Guard} {H : RunContext}
    (ok : named p md = true) (field : FieldMemory H.heap) {i : Nat} {V : Refine.Env Value} {vs : List Value}
    {L : List Inst} (h : Traced (meant F p md) g H i V vs L) : Traced (code F p md) g H i V vs L := by
  induction h with
  | @ret i _ _ _ a b =>
    refine .ret (guarded_ret ?_) b
    unfold meant Host.guardP at a
    cases hs : strictMeaning p md i with
    | none => simp [recordedStrict, Refine.recordedProgram, hs] at a
    | some st =>
      cases st with
      | ret => 
        simp only [recordedStrict, Refine.recordedProgram, hs, Option.map_some, Refine.PStmt.recorded] at a
        cases a
        unfold recorded; rw [hs]; simp only [Option.map_some]; split <;> rfl
      | call => simp [recordedStrict, Refine.recordedProgram, hs, Refine.PStmt.recorded] at a
      | invoke => 
        simp only [recordedStrict, Refine.recordedProgram, hs, Option.map_some, Refine.PStmt.recorded] at a
        split at a <;> simp_all
  | @call i _ _ _ _ _ _ _ _ _ _ a b _ d _ ih ih' =>
    refine .call (guarded_call ?_) b ih d ih'
    unfold meant Host.guardP at a
    cases hs : strictMeaning p md i with
    | none => simp [recordedStrict, Refine.recordedProgram, hs] at a
    | some st =>
      cases st with
      | call =>
        simp only [recordedStrict, Refine.recordedProgram, hs, Option.map_some, Refine.PStmt.recorded] at a
        cases a
        unfold recorded; rw [hs]; simp only [Option.map_some]; split <;> rfl
      | ret => simp [recordedStrict, Refine.recordedProgram, hs, Refine.PStmt.recorded] at a
      | invoke =>
        simp only [recordedStrict, Refine.recordedProgram, hs, Option.map_some, Refine.PStmt.recorded] at a
        split at a <;> simp_all
  | @invoke i _ sem args brs b vals outs _ _ _ _ a get pre rel br len _ ih =>
    have plain : ∃ sem', recordedStrict p md i = some (.invoke sem' args brs) ∧ (sem' H).pre vals ∧
        (sem' H).rel b vals outs ∧ ∀ G, results F p md i = some G → G H b vals outs := by
      unfold meant Host.guardP at a
      cases hs : recordedStrict p md i with
      | none => simp [hs] at a
      | some st =>
        cases st with
        | ret => simp [hs] at a
        | call => simp [hs] at a
        | invoke sem' args' brs' =>
          simp only [hs] at a
          split at a
          · next e g => cases e; cases a; exact ⟨_, rfl, pre, rel.1, fun G h => by cases g.symm.trans h; exact rel.2⟩
          · next no => cases a; exact ⟨_, rfl, pre, rel, fun G h => (no _ _ _ G rfl h).elim⟩
    clear a pre rel
    obtain ⟨sem', a, pre, rel, post⟩ := plain
    unfold recordedStrict Refine.recordedProgram at a
    obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp a
    cases st with
    | ret => cases eq
    | call => cases eq
    | invoke sem₀ args₀ brs₀ =>
      cases eq
      by_cases q : isAppend p md i = true
      · rw [named_at ok q] at pre rel
        obtain ⟨sem₁, c, spec⟩ := guarded (P := recorded True p md) (results F p md)
          (sem := SourceSierra.recordSem True sem₀) (args := args) (brs := brs) (i := i)
          (by simp only [recorded, hs, Option.map_some, q, ite_true]; rfl)
        exact .invoke c get ((spec H b vals outs).1.mpr pre) ((spec H b vals outs).2.mpr
          ⟨⟨rel.1, fun _ x y v same => (rel.2 x y v same).read field⟩, post⟩) br len ih
      · obtain ⟨sem₁, c, spec⟩ := guarded (P := recorded True p md) (results F p md) (sem := sem₀) (args := args)
          (brs := brs) (i := i) (by simp only [recorded, hs, Option.map_some, q]; rfl)
        refine .invoke c get ((spec H b vals outs).1.mpr ?_) ((spec H b vals outs).2.mpr ⟨?_, post⟩) br len ih
        · split at pre <;> exact pre
        · split at rel
          · exact rel.1
          · exact rel

/-! ## Executions with callers -/

/-- An execution from a statement of a callee to the end of the entry point. -/
def Runs (P : Nat → Option PStmt) (g : Nat → Option Guard) (H : RunContext) (w : World) :
    List Caller → Nat → Refine.Env Value → List Value → List Inst → Prop
  | [], i, V, vs, L => Traced P g H i V vs L
  | c :: cs, i, V, vs, L => ∃ V' rets L₁ L₂, Tracks V' (c.store.map (cellsDen w)) ∧ Traced P g H i V rets L₁ ∧
      rets.length = c.outs.length ∧ Runs P g H w cs c.pc (V'.setAll c.outs rets) vs L₂ ∧ L = L₁ ++ L₂

variable {P : Nat → Option PStmt} {g : Nat → Option Guard} {H : RunContext} {w w' : World} {l l' : Lists}
  {i : Nat} {V : Refine.Env Value} {vs : List Value} {L : List Inst}

theorem Runs.agree {n : Nat} (old : ∀ i < n, w i = w' i) : ∀ {cs : List Caller} {i : Nat} {V : Refine.Env Value}
    {L : List Inst}, (cs.all fun c => c.store.all fun x => x.2.all (Term.below n)) = true →
    Runs P g H w cs i V vs L → Runs P g H w' cs i V vs L
  | [], _, _, _, _, h => h
  | c :: cs, _, _, _, b, ⟨V', rets, L₁, L₂, a, t, len, more, e⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at b
    exact ⟨V', rets, L₁, L₂, by rw [← store_agree old b.1]; exact a, t, len, Runs.agree old b.2 more, e⟩

theorem Runs.invoke {sem : Sierra.ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (stmt : P i = some (.invoke sem args brs)) : ∀ {cs : List Caller}, Runs P g H w cs i V vs L →
    ∃ vals b outs t xs L', V.get args = some vals ∧ (sem H).pre vals ∧ (sem H).rel b vals outs ∧
      brs[b]? = some (t, xs) ∧ outs.length = xs.length ∧ Runs P g H w cs t ((V.drop args).setAll xs outs) vs L' ∧
      L = (if (g i).isSome then [(i, b, vals, outs)] else []) ++ L'
  | [], h => by
    cases h with
    | ret a => rw [stmt] at a; cases a
    | call a => rw [stmt] at a; cases a
    | invoke a b c d e f more =>
      rw [stmt] at a; cases a
      exact ⟨_, _, _, _, _, _, b, c, d, e, f, more, rfl⟩
  | c :: cs, ⟨V', rets, L₁, L₂, a', t, len, rest, e'⟩ => by
    cases t with
    | ret a => rw [stmt] at a; cases a
    | call a => rw [stmt] at a; cases a
    | invoke a b c d e f more =>
      rw [stmt] at a; cases a
      exact ⟨_, _, _, _, _, _, b, c, d, e, f, ⟨V', rets, _, L₂, a', more, len, rest, rfl⟩, by
        rw [e', List.append_assoc]⟩

/-- A step over a library function of the class. -/
theorem Runs.library {F : Trust.AirFns} {p : V1.Sierra} {md : Meta} {sem : Sierra.ExecSem} {args : List Nat}
    {brs : List (Nat × List Nat)} (stmt : recorded True p md i = some (.invoke sem args brs)) {cs : List Caller}
    (run : Runs (code F p md) g H w cs i V vs L) :
    ∃ vals b outs t xs L', V.get args = some vals ∧ (sem H).pre vals ∧ ((sem H).rel b vals outs ∧
        ∀ G, results F p md i = some G → G H b vals outs) ∧
      brs[b]? = some (t, xs) ∧ outs.length = xs.length ∧ Runs (code F p md) g H w cs t ((V.drop args).setAll xs outs) vs L' ∧
      L = (if (g i).isSome then [(i, b, vals, outs)] else []) ++ L' := by
  obtain ⟨sem', c, spec⟩ := guarded (results F p md) stmt
  obtain ⟨vals, b, outs, t, xs, L', get, pre, rel, rest⟩ := Runs.invoke c run
  exact ⟨vals, b, outs, t, xs, L', get, (spec H b vals outs).1.mp pre, (spec H b vals outs).2.mp rel, rest⟩

theorem Runs.call {e : Nat} {ps args xs : List Nat} (stmt : P i = some (.call e ps args xs)) :
    ∀ {cs : List Caller}, Runs P g H w cs i V vs L → ∃ vals, V.get args = some vals ∧
      ∀ store : Refine.Env Cells, Tracks (V.drop args) (store.map (cellsDen w)) →
        Runs P g H w (⟨i + 1, store, xs⟩ :: cs) e (Refine.Env.ofList ps vals) vs L
  | [], h => by
    cases h with
    | ret a => rw [stmt] at a; cases a
    | invoke a => rw [stmt] at a; cases a
    | call a b c d f =>
      rw [stmt] at a; cases a
      exact ⟨_, b, fun _ tr => ⟨_, _, _, _, tr, c, d, f, rfl⟩⟩
  | c :: cs, ⟨V', rets, L₁, L₂, a', t, len, rest, e'⟩ => by
    cases t with
    | ret a => rw [stmt] at a; cases a
    | invoke a => rw [stmt] at a; cases a
    | call a b c d f =>
      rw [stmt] at a; cases a
      exact ⟨_, b, fun _ tr => ⟨_, _, _, _, tr, c, d, ⟨V', rets, _, L₂, a', f, len, rest, rfl⟩, by
        rw [e', List.append_assoc]⟩⟩

theorem Runs.ret {args : List Nat} (stmt : P i = some (.ret args)) : ∀ {cs : List Caller},
    Runs P g H w cs i V vs L → ∃ rets, V.get args = some rets ∧ match cs with
      | [] => rets = vs ∧ L = []
      | c :: cs => ∃ V', Tracks V' (c.store.map (cellsDen w)) ∧ rets.length = c.outs.length ∧
          Runs P g H w cs c.pc (V'.setAll c.outs rets) vs L
  | [], h => by
    cases h with
    | ret a b => rw [stmt] at a; cases a; exact ⟨_, b, rfl, rfl⟩
    | invoke a => rw [stmt] at a; cases a
    | call a => rw [stmt] at a; cases a
  | c :: cs, ⟨V', rets, L₁, L₂, a', t, len, rest, e'⟩ => by
    cases t with
    | ret a b => rw [stmt] at a; cases a; subst e'; exact ⟨_, b, V', a', len, rest⟩
    | invoke a => rw [stmt] at a; cases a
    | call a => rw [stmt] at a; cases a

/-! ## The claim of a path -/

/-- The list is in memory between the pointers. -/
def Region.holds (H : Heap) (w : World) (l : Lists) (r : Region) : Prop :=
  content H [Felt.ofInt (r.start.eval w), Felt.ofInt (r.stop.eval w)] = some (l r.list)

/-- The hash is that of the builtin. -/
def Digest.holds (F : Trust.AirFns) (w : World) (d : Digest) : Prop :=
  pedersen F (Felt.ofInt (d.left.eval w)) (Felt.ofInt (d.right.eval w)) = Felt.ofInt (d.out.eval w)

/-- The address is the reduced word. -/
def Base.holds (w : World) (b : Base) : Prop :=
  Felt.ofInt (b.out.eval w) = Felt.ofNat' ((Felt.ofInt (b.word.eval w)).val % Sierra.storageBound)

/-- What a path knows. -/
structure Path.Known (F : Trust.AirFns) (H : RunContext) (w : World) (l : Lists) (q : Path) : Prop where
  /-- Integers and memory. -/
  cells : SourceSierra.Known True H w q.s.facts q.s.heap
  /-- Lists in memory. -/
  regions : ∀ r ∈ q.regions, r.holds H.heap w l
  /-- Cells of lists. -/
  elems : ∀ e ∈ q.elems, e.holds w l
  /-- Hashes. -/
  hashes : ∀ d ∈ q.hashes, d.holds F w
  /-- Base addresses. -/
  bases : ∀ b ∈ q.bases, b.holds w

/-- What the code shows from there: what the source shows. Until the wrapper withdraws gas, this holds with
enough gas. With less, the code makes no system call and panics with `'Out of gas'`. -/
def Path.Shows (F : Trust.AirFns) (cx : Setup) (q : Path) (w : World) (l : Lists) (t : Trace Request EndToEnd.Reply) (e : Ending) : Prop :=
  let runs := ∃ r, q.src.Shows (pedersen F) cx.P w l t r ∧ e = r.ending
  match q.purse with
  | none => runs
  | some g => if (Felt.ofInt (g.eval w)).val < cx.price then t = [] ∧ e = .panicked [noGas] else runs

/-- **The claim.** -/
def Path.Good (F : Trust.AirFns) (cx : Setup) (q : Path) : Prop :=
  ∀ (H : RunContext), FieldMemory H.heap → (∀ a, (H.heap a).isSome) → Tabled cx.p cx.md H → ∀ w l, q.Known F H w l →
    ∀ V, Tracks V (q.s.store.map (cellsDen w)) → ∀ vs L t,
      Runs (code F cx.p cx.md) (logged cx.p cx.md) H w q.callers q.s.pc V vs L →
      events cx.p cx.md H.heap L = some t → q.Shows F cx w l t (outcomeOf H.heap vs.flatten).ending

variable {F : Trust.AirFns} {cx : Setup} {q : Path}

/-- What scoping says. -/
theorem Path.scoped (h : q.within = true) : q.s.within = true ∧ q.src.within q.s.ints q.lists = true ∧
    (∀ r ∈ q.regions, r.start.below q.s.ints = true ∧ r.stop.below q.s.ints = true ∧ r.list < q.lists) ∧
    (∀ e ∈ q.elems, e.list < q.lists ∧ e.cell.all (Term.below q.s.ints) = true) ∧
    (q.callers.all fun c => c.store.all fun x => x.2.all (Term.below q.s.ints)) = true ∧
    q.purse.all (Term.below q.s.ints) = true ∧
    (∀ d ∈ q.hashes, d.left.below q.s.ints = true ∧ d.right.below q.s.ints = true ∧ d.out.below q.s.ints = true) ∧
    (∀ b ∈ q.bases, b.word.below q.s.ints = true ∧ b.out.below q.s.ints = true) := by
  simp only [within, Bool.and_eq_true, List.all_eq_true (l := q.regions), List.all_eq_true (l := q.elems),
    List.all_eq_true (l := q.hashes), List.all_eq_true (l := q.bases),
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩ := h
  exact ⟨a, b, fun r m => ⟨(c r m).1.1, (c r m).1.2, (c r m).2⟩, d, e, f,
    fun d m => ⟨(g d m).1.1, (g d m).1.2, (g d m).2⟩, h⟩

theorem Region.agree {n m : Nat} (a : Agree n m w w' l l') {r : Region}
    (b : r.start.below n = true ∧ r.stop.below n = true ∧ r.list < m) {H : Heap} (h : r.holds H w l) :
    r.holds H w' l' := by
  unfold holds at h ⊢
  rwa [← Term.eval_congr a.ints b.1, ← Term.eval_congr a.ints b.2.1, ← a.lists _ b.2.2]

theorem Elem.agree {n m : Nat} (a : Agree n m w w' l l') {e : Elem}
    (b : e.list < m ∧ e.cell.all (Term.below n) = true) (h : e.holds w l) : e.holds w' l' := by
  obtain ⟨i, k, c⟩ := e
  cases c with
  | none => simp only [holds] at h ⊢; rwa [← a.lists _ b.1]
  | some t => simp only [holds] at h ⊢; rwa [← a.lists _ b.1, ← Term.eval_congr a.ints b.2]

theorem Digest.agree {n : Nat} (a : ∀ i < n, w i = w' i) {d : Digest}
    (b : d.left.below n = true ∧ d.right.below n = true ∧ d.out.below n = true) (h : d.holds F w) : d.holds F w' := by
  unfold holds at h ⊢
  rwa [← Term.eval_congr a b.1, ← Term.eval_congr a b.2.1, ← Term.eval_congr a b.2.2]

theorem Base.agree {n : Nat} (a : ∀ i < n, w i = w' i) {x : Base} (b : x.word.below n = true ∧ x.out.below n = true)
    (h : x.holds w) : x.holds w' := by
  unfold holds at h ⊢
  rwa [← Term.eval_congr a b.1, ← Term.eval_congr a b.2]

/-! ## Steps of the source -/

theorem source_sound {qs : List Path} (e : q.source cx = .ok qs)
    (good : ∀ q' ∈ qs, q'.Good F cx) : q.Good F cx := by
  intro H field total tab w l kn V tr vs L t run ev
  have step := Src.step_sound (hash := pedersen F) (P := cx.P) (hints := q.s.hints) kn.cells.1 kn.elems q.src
  unfold Path.source at e
  split at e
  · next s eq =>
    cases e
    rw [eq] at step
    have := good _ (.head _) H field total tab w l ⟨kn.cells, kn.regions, kn.elems, kn.hashes, kn.bases⟩ V tr vs L t run ev
    unfold Path.Shows at this ⊢
    cases hp : q.purse with
    | none =>
      simp only [hp] at this ⊢
      obtain ⟨r, sh, same⟩ := this
      exact ⟨r, step _ _ sh, same⟩
    | some g =>
      simp only [hp] at this ⊢
      split
      · next lt => simpa only [lt, ite_true] using this
      · next lt =>
        simp only [lt, ite_false] at this
        obtain ⟨r, sh, same⟩ := this
        exact ⟨r, step _ _ sh, same⟩
  · next f _ =>
    cases e
    have go : ∀ f' : Fact, f'.holds w → Path.Known F H w l { q with s := { q.s with
        facts := novel q.s.facts (f'.learn q.s.facts) ++ q.s.facts } } := fun f' t =>
      ⟨Known.append (hs := []) ⟨novel_sound (Fact.learn_sound kn.cells.1 t), nofun⟩ kn.cells, kn.regions, kn.elems, kn.hashes, kn.bases⟩
    rcases Fact.holds_or f w with t' | t'
    · exact good _ (.head _) H field total tab w l (go _ t') V tr vs L t run ev
    · exact good _ (.tail _ (.head _)) H field total tab w l (go _ t') V tr vs L t run ev
  · cases e

/-! ## Memory -/

theorem read_cells {H : Heap} {a : Felt} : ∀ {xs : List Felt},
    (∀ k x, xs[k]? = some x → H (a.val + k) = some x) → H.read a xs.length = some xs := by
  intro xs h
  have : H.Cells a.val xs := by
    generalize a.val = b at h ⊢
    induction xs generalizing b with
    | nil => trivial
    | cons x xs ih =>
      refine ⟨by simpa using h 0 x rfl, ih _ fun k y m => ?_⟩
      have := h (k + 1) y (by simpa using m)
      rwa [Nat.add_assoc, Nat.add_comm 1 k]
  exact this.readFrom

theorem stored_read {H : Heap} (field : FieldMemory H) {h : Stored} (kn : h.holds True H w) :
    H.read (Felt.ofInt (h.start.eval w)) h.cells.length = some (words w h.cells) := by
  have := read_cells (H := H) (a := Felt.ofInt (h.start.eval w)) (xs := words w h.cells) fun k x m => by
    simp only [words, List.getElem?_map, Option.map_eq_some_iff] at m
    obtain ⟨t, m, rfl⟩ := m
    rw [field]; exact kn trivial k t m
  simpa only [words, List.length_map] using this

/-- The distance of two pointers. -/
theorem distance (s : Felt) {n : Nat} (h : n < PRIME) : (s + Felt.ofNat' n - s).val = n := by
  rw [Felt.val_sub, Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_mod_mod,
    show PRIME - s.val + s.val + n = n + PRIME by have := s.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt h]

/-- The content of an array that the code built. -/
theorem built_sound {H : Heap} (field : FieldMemory H) {fs : List Fact} {hs : List Stored} (hf : Holds w fs)
    (hk : ∀ h ∈ hs, h.holds True H w) {a b : Term} {ts : List Term} (e : built fs hs a b = some ts) :
    content H [Felt.ofInt (a.eval w), Felt.ofInt (b.eval w)] = some (words w ts) := by
  obtain ⟨h, found, rfl⟩ := Option.map_eq_some_iff.mp e
  have ok := List.find?_some found
  have kn := hk _ (List.mem_of_find?_eq_some found)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have x := ofInt_eq_iff.mpr (vanishes_sound hf ok.1.2)
  have y := ofInt_eq_iff.mpr (vanishes_sound hf ok.2)
  simp only [Term.eval, ofInt_add, SourceSierra.Felt.ofInt_natCast] at y
  simp only [content]
  rw [y, x, distance _ (by have := ok.1.1; rw [PRIME_eq]; omega)]
  exact stored_read field kn

/-! ## One way of a statement -/

/-- The way describes this outcome, for these values of the new variables and lists. -/
structure Way.Of (F : Trust.AirFns) (H : Heap) (q : Path) (w w' : World) (l l' : Lists) (b : Nat) (outs : List Value) (x : Way) :
    Prop where
  /-- The branch. -/
  branch : x.exit.branch = b
  /-- Old variables keep their values. -/
  agree : Agree q.s.ints q.lists w w' l l'
  /-- New facts. -/
  facts : Holds w' x.exit.facts
  /-- New knowledge of memory. -/
  stored : ∀ s ∈ x.exit.stored, s.holds True H w'
  /-- The results. -/
  outs : outs = x.exit.outs.map (cellsDen w')
  /-- New lists in memory. -/
  regions : ∀ r ∈ x.regions, r.holds H w' l'
  /-- New knowledge of lists. -/
  elems : ∀ e ∈ x.elems, e.holds w' l'
  /-- New hashes. -/
  hashes : ∀ d ∈ x.hashes, d.holds F w'
  /-- New base addresses. -/
  bases : ∀ b ∈ x.bases, b.holds w'

/-- **The path after a way is a claim about the rest of the execution.** -/
theorem after_sound {xs : List Way} {targets : List (Nat × List Nat)} {args : List Nat} {purse : Option Term}
    (scope : q.within = true) (good : ∀ q' ∈ q.after targets args purse xs, q'.Good F cx)
    (field : FieldMemory H.heap) (total : ∀ a, (H.heap a).isSome) (tab : Tabled cx.p cx.md H) (kn : q.Known F H w l)
    (tr : Tracks V (q.s.store.map (cellsDen w))) {b : Nat} {outs : List Value} {x : Way} (mem : x ∈ xs)
    (of : x.Of F H.heap q w w' l l' b outs) {t : Nat} {ys : List Nat} (br : targets[b]? = some (t, ys))
    {tr' : Trace Request EndToEnd.Reply}
    (run : Runs (code F cx.p cx.md) (logged cx.p cx.md) H w q.callers t ((V.drop args).setAll ys outs) vs L)
    (ev : events cx.p cx.md H.heap L = some tr') :
    Path.Shows F cx { q.next args x (t, ys) with purse } w' l' tr' (outcomeOf H.heap vs.flatten).ending := by
  obtain ⟨sw, _, sr, se, sc, _, sh, sb⟩ := Path.scoped scope
  simp only [State.within, Bool.and_eq_true] at sw
  have old := of.agree.ints
  have known : SourceSierra.Known True H w' (novel q.s.facts x.exit.facts ++ q.s.facts) (x.exit.stored ++ q.s.heap) :=
    Known.append ⟨novel_sound of.facts, of.stored⟩ ⟨Holds.agree old sw.1.1.1 kn.cells.1,
      fun h m => Stored.agree old (List.all_eq_true.mp sw.1.1.2 h m) (kn.cells.2 h m)⟩
  refine good { q.next args x (t, ys) with purse }
    (List.mem_filterMap.mpr ⟨x, mem, by rw [of.branch, br]; rfl⟩) H field total tab w' l' ⟨?_, ?_, ?_, ?_, ?_⟩ _ ?_ vs L tr'
    (Runs.agree old sc run) ev
  · exact Known.append (hs := []) ⟨novel_sound fun f m => (List.mem_append.mp m).elim
      (hintFacts_sound known.1 _ _ f) (sharpened_sound known.1 f), nofun⟩ known
  · exact fun r m => (List.mem_append.mp m).elim (of.regions r) fun m => Region.agree of.agree (sr r m) (kn.regions r m)
  · exact fun e m => (List.mem_append.mp m).elim (of.elems e) fun m => Elem.agree of.agree (se e m) (kn.elems e m)
  · exact fun d m => (List.mem_append.mp m).elim (of.hashes d) fun m => Digest.agree old (sh d m) (kn.hashes d m)
  · exact fun b m => (List.mem_append.mp m).elim (of.bases b) fun m => Base.agree old (sb b m) (kn.bases b m)
  · simp only [Path.next, State.next]
    rw [map_set_all, map_drop, ← store_agree old sw.1.2, of.outs]
    exact (tr.drop _).setAll

/-- The same source with new values shows the same. -/
theorem shows_back {x : Way} {t : Nat × List Nat} {args : List Nat} (scope : q.within = true)
    (a : Agree q.s.ints q.lists w w' l l') (same : x.src = q.src) {tr : Trace Request EndToEnd.Reply} {e : Ending}
    (h : Path.Shows F cx { q.next args x t with purse := q.purse } w' l' tr e) : q.Shows F cx w l tr e := by
  obtain ⟨_, ss, _, _, _, sp, _⟩ := Path.scoped scope
  unfold Path.Shows at h ⊢
  simp only [Path.next, same] at h
  have back : ∀ r, q.src.Shows (pedersen F) cx.P w' l' tr r → q.src.Shows (pedersen F) cx.P w l tr r := fun r =>
    (Src.shows_agree a ss).mpr
  cases hp : q.purse with
  | none =>
    simp only [hp] at h ⊢
    exact h.imp fun r h => ⟨back r h.1, h.2⟩
  | some g =>
    simp only [hp, Option.all_some] at h sp ⊢
    rw [Term.eval_congr a.ints sp]
    split
    · next lt => simpa only [lt, ite_true] using h
    · next lt =>
      simp only [lt, ite_false] at h
      exact h.imp fun r h => ⟨back r h.1, h.2⟩

/-! ## Library functions -/

/-- An exit of a rule is a way. -/
theorem of_exit {x : Exit} {b : Nat} {outs : List Value} (h : x.Of True H.heap q.s.ints w b outs) :
    ∃ w', Way.Of F H.heap q w w' l l b outs { exit := x, src := q.src } := by
  obtain ⟨br, w', old, facts, stored, same⟩ := h
  exact ⟨w', br, ⟨old, fun _ _ => rfl⟩, facts, stored, same, nofun, nofun, nofun, nofun⟩

theorem ranged_sound (x : Felt) {t : Term} (h : t.eval w = x.val) : Holds w (ranged t) := by
  have := x.isLt
  intro f m
  simp only [ranged, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> simp only [Fact.holds, Term.eval, h] <;> omega

theorem offset_sound {r : Region} {a : Term} {k : Nat} (h : offset r a = some k) (w : World) :
    Felt.ofInt (a.eval w) = Felt.ofInt (r.start.eval w) + Felt.ofNat' k := by
  unfold offset at h
  split at h
  · split at h
    · next ok =>
      cases h
      rw [Term.same_sound ok.2 w]
      simp only [Term.eval, ofInt_add, SourceSierra.Felt.ofInt_natCast]
    · cases h
  · cases h

theorem reaches_sound {es : List Elem} (h : ∀ e ∈ es, e.holds w l) {i k : Nat} (ok : reaches es i k = true) :
    k ≤ (l i).length := by
  simp only [reaches, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at ok
  rcases ok with rfl | ⟨⟨j, m, c⟩, mem, ⟨a, b⟩, c'⟩
  · exact Nat.zero_le _
  · have := h _ mem
    cases c with
    | none => cases c'
    | some t =>
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp this
      simp only at a b lt; subst a; omega

/-- A list in memory: its length is the distance, and its cells are where the pointers say. -/
theorem content_cells {H : Heap} (field : FieldMemory H) {a b : Felt} {xs : List Felt}
    (h : content H [a, b] = some xs) : xs.length = (b - a).val ∧
      ∀ k (lt : k < xs.length), H (a + Felt.ofNat' k).val = some xs[k] := by
  have h : (List.range (b - a).val).mapM (fun i => H (a.val + i)) = some xs := h
  have go : ∀ {ks : List Nat} {ys : List Felt}, ks.mapM (fun i => H (a.val + i)) = some ys →
      ys.length = ks.length ∧ ∀ (j x : Nat), ks[j]? = some x → H (a.val + x) = ys[j]? := by
    intro ks
    induction ks with
    | nil => intro ys h; cases h; exact ⟨rfl, nofun⟩
    | cons k ks ih =>
      intro ys h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨y, hy, zs, hz, rfl⟩ := h
      obtain ⟨len, at_⟩ := ih hz
      refine ⟨by rw [List.length_cons, len, List.length_cons], fun j x m => ?_⟩
      cases j with
      | zero => cases m; exact hy
      | succ j => exact at_ j x m
  obtain ⟨len, at_⟩ := go h
  rw [List.length_range] at len
  refine ⟨len, fun k lt => ?_⟩
  have := at_ k k (by rw [List.getElem?_range (by omega)])
  rw [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, ← field, this, List.getElem?_eq_getElem lt]

theorem add_ofNat_succ (a : Felt) (k : Nat) : a + Felt.ofNat' k + Felt.ofNat' 1 = a + Felt.ofNat' (k + 1) := by
  refine Fin.ext ?_
  show (a + Felt.ofNat' k + Felt.ofNat' 1).val = (a + Felt.ofNat' (k + 1)).val
  simp only [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

theorem pop_sound {cells : List Cells} {xs : List Way} (field : FieldMemory H.heap) (kn : q.Known F H w l)
    (fit : (cells.all fun c => c.all (Term.below q.s.ints)) = true)
    (e : q.pop cells = some xs) {b : Nat} {outs : List Value}
    (rel : (Sierra.arrayPopFront 1 false).rel b (cells.map (cellsDen w)) outs) :
    ∃ x ∈ xs, x.src = q.src ∧ ∃ w', x.Of F H.heap q w w' l l b outs := by
  unfold Path.pop at e
  split at e
  case h_2 => cases e
  next a z =>
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨r, found, k, off, _, ok, rfl⟩ := e
  have ok : reaches q.elems r.list k = true ∧ Term.same z r.stop = true := by
    simpa [guard, Bool.and_eq_true] using ok
  obtain ⟨len, at_⟩ := content_cells field (kn.regions r (List.mem_of_find?_eq_some found))
  have most := reaches_sound kn.elems ok.1
  have ha := offset_sound off w
  have hz := congrArg Felt.ofInt (Term.same_sound ok.2 w)
  have small : (l r.list).length < PRIME := by rw [len]; exact Fin.isLt _
  have stop : Felt.ofInt (r.stop.eval w) = Felt.ofInt (r.start.eval w) + Felt.ofNat' (l r.list).length := by
    refine Fin.ext ?_
    show (Felt.ofInt (r.stop.eval w)).val = (Felt.ofInt (r.start.eval w) + Felt.ofNat' (l r.list).length).val
    rw [len, Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, Felt.val_sub]
    have p := (Felt.ofInt (r.stop.eval w)).isLt
    have q := (Felt.ofInt (r.start.eval w)).isLt
    generalize (Felt.ofInt (r.stop.eval w)).val = x at p ⊢
    generalize (Felt.ofInt (r.start.eval w)).val = y at q ⊢
    rw [PRIME_eq] at p q ⊢
    omega
  have same : Felt.ofInt (a.eval w) = Felt.ofInt (z.eval w) ↔ (l r.list).length = k := by
    rw [ha, hz, stop]
    constructor
    · intro h
      have := congrArg (fun x => (x - Felt.ofInt (r.start.eval w)).val) h
      simp only [distance _ small, distance _ (Nat.lt_of_le_of_lt most small)] at this
      exact this.symm
    · intro h; rw [h]
  obtain ⟨a', z', ins, how⟩ := rel
  simp only [List.map_cons, List.map_nil, cellsDen, words, List.cons.injEq, and_true] at ins
  obtain ⟨rfl, rfl⟩ := ins
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fit
  rcases how with ⟨rfl, ne, rfl⟩ | ⟨rfl, eq, rfl⟩
  · have lt : k < (l r.list).length := Nat.lt_of_le_of_ne most fun h => ne (same.mpr h.symm)
    let x := (l r.list)[k]
    let w' := World.extend w q.s.ints [(x.val : Int)]
    have old := World.extend_old w q.s.ints [(x.val : Int)]
    have new : w' q.s.ints = x.val := World.extend_new w q.s.ints 0 _
    have ea : a.eval w' = a.eval w := (Term.eval_congr old fit.1).symm
    have ez : z.eval w' = z.eval w := (Term.eval_congr old fit.2).symm
    refine ⟨_, .head _, rfl, w', rfl, ⟨old, fun _ _ => rfl⟩, ranged_sound x new, ?_, ?_, nofun, ?_, nofun, nofun⟩
    · intro s m _ j t e
      cases List.mem_singleton.mp m
      cases j with
      | succ j => simp at e
      | zero =>
        cases e
        simp only [Nat.add_zero, ea, Term.eval]
        rw [new, ofInt_val, ← field, ha]
        exact at_ k lt
    · simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_add, ea, ez]
      rfl
    · intro e m
      cases List.mem_singleton.mp m
      simp only [Elem.holds, Term.eval]
      rw [new, ofInt_val]
      exact List.getElem?_eq_getElem lt
  · refine ⟨_, .tail _ (.head _), rfl, w, rfl, Agree.refl, noFacts, nofun, rfl, nofun, ?_, nofun, nofun⟩
    intro e m
    cases List.mem_singleton.mp m
    exact Nat.le_of_eq (same.mp eq)

/-- Known cells of the heap, some of them. -/
theorem stored_take {h : Stored} (kn : h.holds True H.heap w) (n : Nat) :
    (Stored.mk h.start (h.cells.take n)).holds True H.heap w := fun t k x e =>
  kn t k x (by simp only [List.getElem?_take] at e; split at e <;> simp_all)

theorem open_sound {n : Nat} {cells : List Cells} {xs : List Way} (field : FieldMemory H.heap) (kn : q.Known F H w l)
    (e : q.open_ n cells = some xs) {b : Nat} {outs : List Value}
    (rel : (Sierra.unbox n H.heap).rel b (cells.map (cellsDen w)) outs) :
    ∃ x ∈ xs, x.src = q.src ∧ ∃ w', x.Of F H.heap q w w' l l b outs := by
  unfold Path.open_ at e
  split at e
  case h_2 => cases e
  next a =>
  obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp e
  have ok := List.find?_some found
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have cells := stored_read field (stored_take (kn.cells.2 _ (List.mem_of_find?_eq_some found)) n)
  obtain ⟨rfl, p, v, ins, read, rfl⟩ := rel
  simp only [List.map_cons, List.map_nil, cellsDen, words, List.cons.injEq, and_true] at ins
  subst ins
  refine ⟨_, .head _, rfl, w, rfl, Agree.refl, noFacts, nofun, ?_, nofun, nofun, nofun, nofun⟩
  simp only [List.length_take, Nat.min_eq_left ok.2, ← Term.same_sound ok.1 w] at cells
  cases cells.symm.trans read
  rfl

/-- What a step over `pedersen` gives, if the builtin computes its function there. -/
theorem digest_sound {cells : List Cells} {xs : List Way} (kn : q.Known F H w l) (e : q.digest cx cells = some xs) {b : Nat}
    (fit : (cells.all fun c => c.all (Term.below q.s.ints)) = true) {outs : List Value}
    (src : ∃ args brs, sourceAt cx.p cx.md q.s.pc = some (.builtin .pedersen, args, brs))
    (rel : (Sierra.builtin .pedersen H.heap).rel b (cells.map (cellsDen w)) outs)
    (post : ∀ G, results F cx.p cx.md q.s.pc = some G → G H b (cells.map (cellsDen w)) outs) :
    ∃ x ∈ xs, x.src = q.src ∧ ∃ w', x.Of F H.heap q w w' l l b outs := by
  unfold Path.digest at e
  split at e
  case h_2 => cases e
  next p x y =>
  split at e
  case isFalse => cases e
  next here =>
  obtain ⟨args, brs, src⟩ := src
  have post := post _ (by simp only [results, src, here, Option.isSome_some, ite_true]; rfl)
  have contract := post .pedersen 0 (by simp [Provenance.needs, Provenance.builtinKind]) (Felt.ofInt (p.eval w)) rfl 0
    (by simp [Provenance.step])
  have zero : Felt.ofInt (p.eval w) + Felt.ofNat' (0 * Trust.Kind.pedersen.width) = Felt.ofInt (p.eval w) := by
    rw [Nat.zero_mul]; exact Fin.add_zero _
  rw [zero] at contract
  obtain ⟨rfl, q', as, ys, ins, rfl, rec_⟩ := rel
  simp only [List.map_cons, List.map_nil, cellsDen, words, List.cons.injEq, and_true] at ins
  obtain ⟨rfl, ins⟩ := ins
  obtain rfl := Sierra.singles_inj (xs := [Felt.ofInt (x.eval w), Felt.ofInt (y.eval w)]) ins
  have value := contract _ _ rec_
  match ys, rec_.2.1 with
  | [h], _ =>
  split at e
  · next d found =>
    cases e
    have ok := List.find?_some found
    simp only [Bool.and_eq_true] at ok
    have one := kn.hashes d (List.mem_of_find?_eq_some found)
    unfold Digest.holds at one
    rw [ofInt_eq_iff.mpr (vanishes_sound kn.cells.1 ok.1), ofInt_eq_iff.mpr (vanishes_sound kn.cells.1 ok.2)] at one
    refine ⟨_, .head _, rfl, w, rfl, Agree.refl, noFacts, nofun, ?_, nofun, nofun, nofun, nofun⟩
    simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_add, ← one, pedersen, ← value]
    rw [SourceSierra.Felt.ofInt_natCast]
    rfl
  cases e
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fit
  let w' := World.extend w q.s.ints [(h.val : Int)]
  have old := World.extend_old w q.s.ints [(h.val : Int)]
  have new : w' q.s.ints = h.val := World.extend_new w q.s.ints 0 _
  have ep : p.eval w' = p.eval w := (Term.eval_congr old fit.1).symm
  refine ⟨_, .head _, rfl, w', rfl, ⟨old, fun _ _ => rfl⟩, noFacts, nofun, ?_, nofun, nofun, ?_, nofun⟩
  · simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_add, ep, new, ofInt_val]
    rw [SourceSierra.Felt.ofInt_natCast]
    rfl
  · intro d m
    cases List.mem_singleton.mp m
    have ex : x.eval w' = x.eval w := (Term.eval_congr old fit.2.1).symm
    have ey : y.eval w' = y.eval w := (Term.eval_congr old fit.2.2).symm
    simp only [Digest.holds, Term.eval, new, ofInt_val, ex, ey, pedersen, ← value]
    rfl

theorem reduce_sound {cells : List Cells} {xs : List Way} (kn : q.Known F H w l) (e : q.reduce cells = some xs) {b : Nat}
    (fit : (cells.all fun c => c.all (Term.below q.s.ints)) = true) {outs : List Value}
    (rel : Sierra.storageBase.rel b (cells.map (cellsDen w)) outs) :
    ∃ x ∈ xs, x.src = q.src ∧ ∃ w', x.Of F H.heap q w w' l l b outs := by
  unfold Path.reduce at e
  split at e
  case h_2 => cases e
  next p x =>
  obtain ⟨rfl, p', x', ins, rfl⟩ := rel
  simp only [List.map_cons, List.map_nil, cellsDen, words, List.cons.injEq, and_true] at ins
  obtain ⟨rfl, rfl⟩ := ins
  split at e
  · next b found =>
    cases e
    have ok := List.find?_some found
    have one := kn.bases b (List.mem_of_find?_eq_some found)
    unfold Base.holds at one
    rw [ofInt_eq_iff.mpr (vanishes_sound kn.cells.1 ok)] at one
    refine ⟨_, .head _, rfl, w, rfl, Agree.refl, noFacts, nofun, ?_, nofun, nofun, nofun, nofun⟩
    simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_add, one]
    rw [SourceSierra.Felt.ofInt_natCast]
  cases e
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fit
  let h : Felt := Felt.ofNat' ((Felt.ofInt (x.eval w)).val % Sierra.storageBound)
  let w' := World.extend w q.s.ints [(h.val : Int)]
  have old := World.extend_old w q.s.ints [(h.val : Int)]
  have new : w' q.s.ints = h.val := World.extend_new w q.s.ints 0 _
  have ep : p.eval w' = p.eval w := (Term.eval_congr old fit.1).symm
  refine ⟨_, .head _, rfl, w', rfl, ⟨old, fun _ _ => rfl⟩, noFacts, nofun, ?_, nofun, nofun, nofun, ?_⟩
  · simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_add, ep, new, ofInt_val]
    rw [SourceSierra.Felt.ofInt_natCast]
  · intro d m
    cases List.mem_singleton.mp m
    have ex : x.eval w' = x.eval w := (Term.eval_congr old fit.2).symm
    simp only [Base.holds, Term.eval, new, ofInt_val, ex]
    rfl

theorem refund_sound {k : Nat} {counts : List Nat} {cells : List Cells} {xs : List Way} (e : q.refund cells = some xs)
    {b : Nat} {outs : List Value} (rel : (Sierra.pricedRefund false k counts H).rel b (cells.map (cellsDen w)) outs) :
    ∃ x ∈ xs, x.src = q.src ∧ ∃ w', x.Of F H.heap q w w' l l b outs := by
  unfold Path.refund at e
  split at e
  case h_2 => cases e
  cases e
  obtain ⟨rfl, g, _, rfl⟩ := rel
  let h : Felt := g + Felt.ofNat' (H.charge k counts)
  refine ⟨_, .head _, rfl, World.extend w q.s.ints [(h.val : Int)], rfl,
    ⟨World.extend_old w q.s.ints _, fun _ _ => rfl⟩, noFacts, nofun, ?_, nofun, nofun, nofun, nofun⟩
  have new : World.extend w q.s.ints [(h.val : Int)] q.s.ints = h.val := World.extend_new w q.s.ints 0 _
  simp only [List.map_cons, List.map_nil, words, Term.eval, new, ofInt_val]
  rfl

theorem ways_sound {op : Impl} {cells : List Cells} {xs : List Way} (field : FieldMemory H.heap) (kn : q.Known F H w l)
    (fit : (cells.all fun c => c.all (Term.below q.s.ints)) = true) (e : q.ways cx op cells = some xs) {b : Nat}
    {outs : List Value} (src : ∃ args brs, sourceAt cx.p cx.md q.s.pc = some (op, args, brs)) (pre : (relation True op H).pre (cells.map (cellsDen w)))
    (rel : (relation True op H).rel b (cells.map (cellsDen w)) outs ∧
      ∀ G, results F cx.p cx.md q.s.pc = some G → G H b (cells.map (cellsDen w)) outs) :
    ∃ x ∈ xs, x.src = q.src ∧ ∃ w', x.Of F H.heap q w w' l l b outs := by
  unfold Path.ways at e
  split at e
  · exact pop_sound field kn fit e rel.1
  · exact open_sound field kn e rel.1
  · exact digest_sound kn e fit src rel.1 rel.2
  · exact reduce_sound kn e fit rel.1
  · exact refund_sound e rel.1
  · obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨x, mem, of⟩ := exits_sound he kn.cells fit pre rel.1
    exact ⟨_, List.mem_map.mpr ⟨x, mem, rfl⟩, rfl, of_exit of⟩

/-! ## System calls -/

theorem chain_sound {fs : List Fact} {hs : List Digest} (hf : Holds w fs) (known : ∀ d ∈ hs, d.holds F w) :
    ∀ {ts : List Term} {t u : Term}, chain fs hs t ts = some u →
      Felt.ofInt (u.eval w) = (words w ts).foldl (pedersen F) (Felt.ofInt (t.eval w))
  | [], _, _, h => by cases h; rfl
  | x :: xs, t, u, h => by
    obtain ⟨d, found, h⟩ := Option.bind_eq_some_iff.mp h
    have ok := List.find?_some found
    simp only [Bool.and_eq_true] at ok
    have one := known d (List.mem_of_find?_eq_some found)
    unfold Digest.holds at one
    rw [ofInt_eq_iff.mpr (vanishes_sound hf ok.1), ofInt_eq_iff.mpr (vanishes_sound hf ok.2)] at one
    rw [chain_sound hf known h, ← one]; rfl

/-- **An address that the walk finds is the one of the source.** -/
theorem look_sound (kn : q.Known F H w l) : q.look.Sound (pedersen F) w := by
  intro start ts t h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have ok := List.find?_some found
  rw [kn.bases b (List.mem_of_find?_eq_some found), ofInt_eq_iff.mpr (vanishes_sound kn.cells.1 ok),
    chain_sound kn.cells.1 kn.hashes hu]
  simp only [Term.eval, slot, ofInt_val]

theorem symGroups_sound {hash : Hash} {look : Lookup} (known : look.Sound hash w) {env : List SV} : ∀ {gs : List (List Arg)} {vs : List Cells}, symGroups look env gs = some vs →
    Arg.groups hash (SV.dens w env) gs = some (vs.map (cellsDen w))
  | [], _, h => by cases h; rfl
  | g :: gs, _, h => by
    simp only [symGroups, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, ht, ts, hts, rfl⟩ := h
    simp only [Arg.groups, symCells_sound known ht, symGroups_sound known hts, Option.bind_eq_bind, Option.bind_some,
      List.map_cons]

theorem asked_sound (field : FieldMemory H.heap) (kn : q.Known F H w l) : ∀ {args theirs : List Cells},
    args.mapM (asked q.s.facts q.s.heap) = some theirs →
    (args.map (cellsDen w)).mapM (content H.heap) = some (theirs.map (cellsDen w))
  | [], _, h => by cases h; rfl
  | v :: args, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, ht, ts, hts, rfl⟩ := h
    have one : content H.heap (cellsDen w v) = some (cellsDen w t) := by
      unfold asked at ht
      split at ht
      · exact built_sound field kn.cells.1 kn.cells.2 ht
      · next no =>
        cases ht
        match v, no with
        | [], _ => rfl
        | [_], _ => rfl
        | [a, b], no => exact (no a b rfl).elim
        | _ :: _ :: _ :: _, _ => rfl
    simp only [List.map_cons, List.mapM_cons, one, asked_sound field kn hts, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

private theorem one_wide {α : Type} : ∀ {v : List α}, v.length = 1 → ∃ x, v = [x]
  | [x], _ => ⟨x, rfl⟩

private theorem two_wide {α : Type} : ∀ {v : List α}, v.length = 2 → ∃ x y, v = [x, y]
  | [x, y], _ => ⟨x, y, rfl⟩

/-- The new variables stand for this data. -/
structure Reply.Of (H : Heap) (w : World) (l : Lists) (data : List Value) (r : Reply) : Prop where
  /-- The results. -/
  outs : data = r.outs.map (cellsDen w)
  /-- What holds of them. -/
  facts : Holds w r.facts
  /-- Lists in memory. -/
  regions : ∀ g ∈ r.regions, g.holds H w l
  /-- Other cells in memory. -/
  stored : ∀ s ∈ r.stored, s.holds True H w

theorem reply_sound {n m : Nat} {ws : List Nat} {r : Reply} (e : reply n m ws = some r) {H : Heap}
    (total : ∀ a, (H a).isSome) {data : List Value} (len : data.map List.length = ws) :
    ∃ (xs : List Int) (y : List Felt), ∀ w l, (∀ k, w (n + k) = xs.getD k 0) → l m = y →
      r.Of H w l data ∧ ∃ cs, data.mapM (content H) = some cs ∧ cs.flatten = dens w l r.data := by
  unfold reply at e
  split at e
  · cases e
    have : data = [] := by simpa using len
    subst this
    exact ⟨[], [], fun _ _ _ _ => ⟨⟨rfl, noFacts, nofun, nofun⟩, [], rfl, rfl⟩⟩
  · cases e
    obtain ⟨v, rfl⟩ := one_wide (by simpa using congrArg List.length len : data.length = 1)
    obtain ⟨x, rfl⟩ := one_wide (by simpa using len : v.length = 1)
    refine ⟨[(x.val : Int)], [], fun w l hw _ => ?_⟩
    have at0 : w n = x.val := hw 0
    refine ⟨⟨?_, ranged_sound x at0, nofun, nofun⟩, [[x]], rfl, ?_⟩
    · simp only [List.map_cons, List.map_nil, words, Term.eval, at0, ofInt_val]
    · simp only [dens, Piece.den, Term.eval, at0, ofInt_val]; rfl
  · cases e
    obtain ⟨v, rfl⟩ := one_wide (by simpa using congrArg List.length len : data.length = 1)
    obtain ⟨x, y, rfl⟩ := two_wide (by simpa using len : v.length = 2)
    obtain ⟨c, hc⟩ := Starknet.content_total total [x, y]
    refine ⟨[(x.val : Int), (y.val : Int)], c, fun w l hw hl => ?_⟩
    have at0 : w n = x.val := hw 0
    have at1 : w (n + 1) = y.val := hw 1
    refine ⟨⟨?_, noFacts, ?_, nofun⟩, [c], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, words, Term.eval, at0, at1, ofInt_val]
    · intro g m
      cases List.mem_singleton.mp m
      simp only [Region.holds, Term.eval, at0, at1, ofInt_val, hl]
      exact hc
    · simp only [List.mapM_cons, List.mapM_nil, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · simp only [dens, Piece.den, hl, List.drop_zero]; simp
  · cases e

/-- The cells that a read returns. -/
theorem read_at {H : Heap} {a : Felt} {n : Nat} {xs : List Felt} (h : H.read a n = some xs) :
    xs.length = n ∧ ∀ k x, xs[k]? = some x → H (a.val + k) = some x := by
  have h : (List.range n).mapM (fun i => H (a.val + i)) = some xs := h
  have go : ∀ {ks : List Nat} {ys : List Felt}, ks.mapM (fun i => H (a.val + i)) = some ys →
      ys.length = ks.length ∧ ∀ (j : Nat) (y : Felt), ys[j]? = some y → ∃ x, ks[j]? = some x ∧ H (a.val + x) = some y := by
    intro ks
    induction ks with
    | nil => intro ys h; cases h; exact ⟨rfl, nofun⟩
    | cons k ks ih =>
      intro ys h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨y, hy, zs, hz, rfl⟩ := h
      obtain ⟨len, at_⟩ := ih hz
      refine ⟨by rw [List.length_cons, len, List.length_cons], fun j x m => ?_⟩
      cases j with
      | zero => cases m; exact ⟨k, rfl, hy⟩
      | succ j => exact at_ j x m
  obtain ⟨len, at_⟩ := go h
  refine ⟨by simpa using len, fun k x m => ?_⟩
  obtain ⟨j, hj, eq⟩ := at_ k x m
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  simpa using eq

/-- Variables in a row have these values. -/
def InRow (w : World) (n : Nat) (xs : List Felt) : Prop := ∀ k x, xs[k]? = some x → w (n + k) = x.val

theorem varsFrom_get {n m k : Nat} {t : Term} (h : (varsFrom n m)[k]? = some t) : k < m ∧ t = .var (n + k) := by
  simp only [varsFrom, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  simp only [List.length_range] at lt
  exact ⟨lt, by simp⟩

theorem InRow.part {n k : Nat} {xs ys zs : List Felt} (h : InRow w n xs) (e : xs.drop k = ys ++ zs) :
    InRow w (n + k) ys := fun j x m => by
  rw [Nat.add_assoc]
  refine h (k + j) x ?_
  rw [← List.getElem?_drop, e, List.getElem?_append_left (List.getElem?_eq_some_iff.mp m).1]
  exact m

theorem InRow.words {n m : Nat} {xs : List Felt} (h : InRow w n xs) (len : xs.length = m) : words w (varsFrom n m) = xs := by
  refine List.ext_getElem? fun k => ?_
  subst len
  simp only [SourceSierra.words, List.getElem?_map]
  by_cases lt : k < xs.length
  · have at_ : (varsFrom n xs.length)[k]? = some (.var (n + k)) := by simp [varsFrom, lt]
    rw [at_, List.getElem?_eq_getElem lt, Option.map_some, Term.eval, h k _ (List.getElem?_eq_getElem lt), ofInt_val]
  · simp [varsFrom, lt]

theorem InRow.stored {H : Heap} (field : FieldMemory H) {s n m : Nat} {a : Felt} {xs : List Felt} (h : InRow w n xs)
    (start : w s = a.val) (read : H.read a m = some xs) : (Stored.mk (.var s) (varsFrom n m)).holds True H w := by
  intro _ k t e
  obtain ⟨lt, rfl⟩ := varsFrom_get e
  obtain ⟨len, at_⟩ := read_at read
  have get := List.getElem?_eq_getElem (len ▸ lt : k < xs.length)
  simp only [Term.eval, start, h k _ get, ofInt_val]
  rw [← field]
  exact at_ k _ get

private theorem three_wide {α : Type} : ∀ {v : List α}, v.length = 3 → ∃ x y z, v = [x, y, z]
  | [x, y, z], _ => ⟨x, y, z, rfl⟩

/-- The execution information. -/
theorem info_sound {n m : Nat} {part : Option Nat} {r : Reply} (e : info n part = some r) {H : Heap} (field : FieldMemory H)
    {p : Felt} {cs : List (List Felt)} (h : Starknet.infoAt H p = some cs) :
    ∃ (xs : List Int) (y : List Felt), ∀ w l, (∀ k, w (n + k) = xs.getD k 0) → l m = y →
      r.Of H w l [[p]] ∧ given part cs = dens w l r.data := by
  unfold Starknet.infoAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨five, h5, h⟩ := h
  split at h
  case h_2 => cases h
  next b t caller address selector =>
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨block, h3, nineteen, h19, h⟩ := h
  split at h
  case h_2 => cases h
  next version account fee s₀ s₁ hash chain nonce r₀ r₁ tip p₀ p₁ nonceMode feeMode d₀ d₁ f₀ f₁ =>
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨signature, _, bounds, _, paymaster, _, deployment, _, facts, _, rfl⟩ := h
  obtain ⟨b₀, b₁, b₂, rfl⟩ := three_wide (read_at h3).1
  let zs : List Felt := [p, b, t, caller, address, selector, b₀, b₁, b₂, version, account, fee, s₀, s₁, hash, chain,
    nonce, r₀, r₁, tip, p₀, p₁, nonceMode, feeMode, d₀, d₁, f₀, f₁]
  refine ⟨zs.map fun x => (x.val : Int), [], fun w l hw _ => ?_⟩
  have all : InRow w n zs := fun k x m => by
    rw [hw k, List.getD_eq_getElem?_getD, List.getElem?_map, m]; rfl
  have r5 : InRow w (n + 1) [b, t, caller, address, selector] := all.part rfl
  have r3 : InRow w (n + 6) [b₀, b₁, b₂] := all.part rfl
  have r19 : InRow w (n + 9) [version, account, fee, s₀, s₁, hash, chain, nonce, r₀, r₁, tip, p₀, p₁, nonceMode, feeMode,
    d₀, d₁, f₀, f₁] := all.part (zs := []) rfl
  have rc : InRow w (n + 3) [caller, address, selector] := all.part rfl
  have rv : InRow w (n + 9) [version, account, fee] := all.part rfl
  have rh : InRow w (n + 14) [hash, chain, nonce] := all.part rfl
  have r1 : InRow w n [p] := all.part (k := 0) rfl
  unfold info at e
  obtain ⟨data, hd, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨j, rfl, here⟩ := Option.bind_eq_some_iff.mp hd
  refine ⟨⟨?_, noFacts, nofun, ?_⟩, ?_⟩
  · exact congrArg (fun v => [v]) (r1.words rfl).symm
  · intro s mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact r5.stored field (all 0 _ rfl) h5
    · exact r3.stored field (all 1 _ rfl) h3
    · exact r19.stored field (all 2 _ rfl) h19
  · simp only [dens_cells]
    unfold infoPart at here
    split at here <;> cases here
    · exact (r3.words rfl).symm
    · exact (rv.words rfl).symm
    · exact (rh.words rfl).symm
    · exact (rc.words rfl).symm

/-- Only system calls are logged. -/
theorem silent {i : Nat} {op : Impl} {args : List Nat} {brs : List SBranch}
    (src : sourceAt cx.p cx.md i = some (op, args, brs)) (no : ∀ o, op ≠ .syscallFrame o) :
    logged cx.p cx.md i = none := by
  unfold logged callAt
  rw [src]
  split
  · next e => cases e; exact absurd rfl (no _)
  · rfl

theorem events_cons {p : V1.Sierra} {md : Meta} {h : Heap} {x : Inst} {L : List Inst}
    {t : Trace Request EndToEnd.Reply} (e : events p md h (x :: L) = some t) :
    ∃ a t', eventOf p md h x = some a ∧ events p md h L = some t' ∧ t = a :: t' := by
  simp only [events, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at e
  obtain ⟨a, ha, t', ht, rfl⟩ := e
  exact ⟨a, t', ha, ht, rfl⟩

theorem call_sound {op : SystemCall} {cells : List Cells} {xs : List Way} {targets : List (Nat × List Nat)}
    {args : List Nat} (scope : q.within = true)
    (fit : (cells.all fun c => c.all (Term.below q.s.ints)) = true)
    (good : ∀ q' ∈ q.after targets args none xs, q'.Good F cx) (e : q.call cx op cells = some xs)
    (field : FieldMemory H.heap) (total : ∀ a, (H.heap a).isSome) (tab : Tabled cx.p cx.md H) (kn : q.Known F H w l)
    (tr : Tracks V (q.s.store.map (cellsDen w))) {b : Nat} {outs : List Value}
    (rel : (Sierra.syscallFrame op H.heap).rel b (cells.map (cellsDen w)) outs) {t : Nat} {ys : List Nat}
    (br : targets[b]? = some (t, ys)) {t' : Trace Request EndToEnd.Reply}
    (run : Runs (code F cx.p cx.md) (logged cx.p cx.md) H w q.callers t ((V.drop args).setAll ys outs) vs L)
    (ev : events cx.p cx.md H.heap
      ((if (logged cx.p cx.md q.s.pc).isSome then [(q.s.pc, b, cells.map (cellsDen w), outs)] else []) ++ L) = some t') :
    q.Shows F cx w l t' (outcomeOf H.heap vs.flatten).ending := by
  unfold Path.call at e
  split at e
  case h_2 => cases e
  next g ptr sargs =>
  split at e
  case h_2 => cases e
  next op' groups part next env inp src =>
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, ok, theirs, ht, ours, ho, _, same, good_, hg, bad, hb, rfl⟩ := e
  have ok : op = op' ∧ callAt cx.p cx.md q.s.pc = some op ∧ q.purse = none := by
    simpa [guard, Bool.and_eq_true] using ok
  have same : sameValues q.s.facts ours theirs = true := by simpa [guard] using same
  obtain ⟨rfl, at_, purse⟩ := ok
  obtain ⟨gas, p, vals, a, r, ins, addr, input, ⟨_, _, len, _⟩, rfl, rfl⟩ := rel
  simp only [List.map_cons, cellsDen, words, List.map_nil, List.cons.injEq, and_true] at ins
  obtain ⟨rfl, rfl, rfl⟩ := ins
  simp only [logged, at_, Option.map_some, Option.isSome_some, ite_true, List.cons_append, List.nil_append] at ev
  obtain ⟨x, rest, one, ev', rfl⟩ := events_cons ev
  have groups_ : Arg.groups (pedersen F) (SV.dens w env) groups = some (theirs.map (cellsDen w)) := by
    rw [symGroups_sound (look_sound kn) ho, sameValues_sound kn.cells.1 same]
  simp only [eventOf, at_, List.map_cons, cellsDen, words, List.map_nil, SystemCall.results, Option.bind_eq_bind,
    Option.bind_some, exchange, Option.pure_def] at one
  rw [asked_sound field kn ht, Option.bind_some] at one
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at fit
  have fp := fit.2.1
  -- The new values: the gas that is left, and the reply.
  have way : ∀ (b : Nat) (r' : Reply) (src' : Src) (Q : World → Lists → Prop), r.branch = b →
      (∃ (xs : List Int) (y : List Felt), ∀ w l, (∀ k, w (q.s.ints + 1 + k) = xs.getD k 0) → l q.lists = y →
        r'.Of H.heap w l r.data ∧ Q w l) →
      ∃ w' l', Way.Of F H.heap q w w' l l' b (op.results (Felt.ofInt (ptr.eval w)) r)
          { exit := { branch := b, fresh := 1 + r'.ints, facts := r'.facts, stored := r'.stored
                      outs := [.var q.s.ints] :: [.add ptr (.num (op.cells b : Nat))] :: r'.outs }
            src := src', lists := r'.lists, regions := r'.regions } ∧ Q w' l' := by
    intro b r' src' Q hb hr
    subst hb
    obtain ⟨xs, y, spec⟩ := hr
    let w' := World.extend w q.s.ints ((r.gas.val : Int) :: xs)
    let l' : Lists := fun i => if i = q.lists then y else l i
    have old : ∀ i < q.s.ints, w i = w' i := World.extend_old _ _ _
    have at0 : w' q.s.ints = r.gas.val := World.extend_new w q.s.ints 0 _
    have ep : ptr.eval w' = ptr.eval w := (Term.eval_congr old fp).symm
    obtain ⟨of, holds⟩ := spec w' l' (fun k => by
      show World.extend w q.s.ints _ (q.s.ints + 1 + k) = _
      rw [Nat.add_assoc, Nat.add_comm 1 k, World.extend_new, List.getD_cons_succ]) (by simp only [l', ite_true])
    refine ⟨w', l', ⟨rfl, ⟨old, fun i lt => ?_⟩, of.facts, of.stored, ?_, of.regions, nofun, nofun, nofun⟩, holds⟩
    · simp only [l', Nat.ne_of_lt lt, ite_false]
    · simp only [SystemCall.results, List.map_cons, List.map_nil, words, Term.eval, at0, ep, ofInt_add,
        SourceSierra.Felt.ofInt_natCast, ← of.outs]
      rw [← SourceSierra.Felt.ofInt_natCast r.gas.val, ofInt_val]
  obtain ⟨_, ss, _⟩ := Path.scoped scope
  rw [src] at ss
  simp only [Src.within, Bool.and_eq_true] at ss
  unfold Path.Shows
  simp only [purse, src]
  have flag : (1 : Felt) ≠ 0 := by decide
  by_cases zero : r.branch = 0
  · have wide : r.data.map List.length = op.outputs := by simpa only [zero, SystemCall.widths, ite_true] using len
    simp only [zero, Starknet.shownFlag, ite_true] at one
    obtain ⟨_, answer, one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨cs, read, rfl⟩ := Option.map_eq_some_iff.mp answer
    simp only [Option.some.injEq] at one
    subst one
    obtain ⟨w', l', of, flat⟩ := way 0 good_ (.act next env good_.data)
      (fun w l => given part cs = dens w l good_.data) zero (by
        unfold Starknet.success at read
        unfold Contract.replyTo at hg
        split at hg
        · next name =>
          rw [ite_eq_left name] at read
          split at read
          · next p data => rw [data]; exact info_sound hg field read
          · cases read
        · next name =>
          rw [ite_eq_right name] at read
          split at hg
          case isFalse => cases hg
          next whole =>
          obtain ⟨xs, y, spec⟩ := reply_sound hg total wide
          refine ⟨xs, y, fun w l hw hl => ?_⟩
          obtain ⟨of, cs', read', flat⟩ := spec w l hw hl
          cases read.symm.trans read'
          rw [Option.isNone_iff_eq_none.mp whole]
          exact ⟨of, flat⟩)
    rw [← zero] at of
    have sh := after_sound scope good field total tab kn tr (by rw [← zero]; exact .head _) of br run ev'
    unfold Path.Shows at sh
    simp only [Path.next, Src.Shows] at sh
    obtain ⟨z, sh, same⟩ := sh
    refine ⟨z, ⟨_, _, _, _, _, groups_, rfl, ?_⟩, same⟩
    simp only
    rw [flat, SV.dens_congr of.agree.ints ss.1]
    exact sh
  · have one' : r.branch = 1 := by
      unfold SystemCall.Reply.branch at zero ⊢; split <;> simp_all
    obtain ⟨w', l', of, cs, read, flat⟩ := way 1 bad (.over false bad.data)
      (fun w l => ∃ cs, r.data.mapM (content H.heap) = some cs ∧ cs.flatten = dens w l bad.data) one'
      (reply_sound hb total (by simpa only [one', SystemCall.widths, Nat.one_ne_zero, ite_false] using len))
    rw [← one'] at of
    have sh := after_sound scope good field total tab kn tr (by rw [← one']; exact .tail _ (.head _)) of br run ev'
    obtain ⟨reason, hd⟩ : ∃ v, r.data = [v] := one_wide (by
      have := congrArg List.length len
      simpa [one', SystemCall.widths] using this)
    simp only [hd, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨c, hc, _, rfl, rfl⟩ := read
    simp only [one', Starknet.shownFlag, Nat.one_ne_zero, ite_false, flag, ite_true, hd, hc, Option.map_some,
      Option.bind_some, Option.some.injEq] at one
    subst one
    unfold Path.Shows at sh
    simp only [Path.next, Src.Shows, final, Bool.false_eq_true, ite_false] at sh
    obtain ⟨z, ⟨none, sh⟩, same⟩ := sh
    refine ⟨z, ⟨_, _, _, _, _, groups_, rfl, ?_⟩, same⟩
    simp only
    exact ⟨none, by rw [sh, ← flat]; simp⟩

/-! ## Gas -/

/-- The table fixes the amount. -/
theorem amount_eq (h : Starknet.PriceTable H) (k : Nat) (counts : List Nat) : H.charge k counts = amount k counts := by
  unfold Sierra.RunContext.charge Sierra.Price.total amount
  have slots : ∀ t ∈ Sierra.Price.terms counts, t.1 ∈ Sierra.Price.slots := fun t m =>
    (List.of_mem_zip (List.mem_filter.mp m).1).1
  generalize Sierra.Price.terms counts = ts at slots
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih =>
    have mem := slots t List.mem_cons_self
    have lt : t.1 < prices.length := by revert mem; generalize t.1 = s; revert s; decide
    have small : prices.getD t.1 0 < PRIME := by
      revert mem; generalize t.1 = s; revert s; rw [PRIME_eq]; decide
    simp only [List.foldl_cons, Sierra.Price.read, h.2 _ lt, Option.getD_some, Felt.val_ofNat', Nat.mod_eq_of_lt small]
    exact ih _ fun t m => slots t (List.mem_cons_of_mem _ m)

/-- A withdrawal withdraws a fixed amount. -/
theorem withdrawn_sound {op : Impl} {k : Nat} (tab : Tabled cx.p cx.md H) (e : withdrawn cx.p cx.md op = some k)
    {b : Nat} {xs ys : List Value} (pre : (relation True op H).pre xs) (rel : (relation True op H).rel b xs ys) :
    (relation True (.withdrawGas k) H).pre xs ∧ (relation True (.withdrawGas k) H).rel b xs ys := by
  unfold withdrawn at e
  split at e
  · cases e; exact ⟨pre, rel⟩
  · next d j counts =>
    split at e
    · next on =>
      cases e
      rw [← amount_eq (tab on)]
      exact ⟨pre.1, rel⟩
    · cases e
  · cases e

theorem pay_sound {k : Nat} {cells : List Cells} {xs : List Way} {targets : List (Nat × List Nat)} {args : List Nat}
    (scope : q.within = true) (fit : (cells.all fun c => c.all (Term.below q.s.ints)) = true)
    (good : ∀ q' ∈ q.after targets args none xs, q'.Good F cx) (e : q.pay cx k cells = some xs)
    (field : FieldMemory H.heap) (total : ∀ a, (H.heap a).isSome) (tab : Tabled cx.p cx.md H) (kn : q.Known F H w l)
    (tr : Tracks V (q.s.store.map (cellsDen w))) {b : Nat} {outs : List Value}
    (pre : (relation True (.withdrawGas k) H).pre (cells.map (cellsDen w)))
    (rel : (relation True (.withdrawGas k) H).rel b (cells.map (cellsDen w)) outs) {t : Nat} {ys : List Nat}
    (br : targets[b]? = some (t, ys)) {t' : Trace Request EndToEnd.Reply}
    (run : Runs (code F cx.p cx.md) (logged cx.p cx.md) H w q.callers t ((V.drop args).setAll ys outs) vs L)
    (ev : events cx.p cx.md H.heap L = some t') : q.Shows F cx w l t' (outcomeOf H.heap vs.flatten).ending := by
  unfold Path.pay at e
  split at e
  case h_2 => cases e
  next p g g' purse =>
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, ok, es, he, e⟩ := e
  have ok : Term.same g g' = true ∧ k = cx.price := by simpa [guard, Bool.and_eq_true] using ok
  split at e
  case h_2 => cases e
  next a c =>
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, brs, rfl⟩ := e
  have brs : a.branch = 0 ∧ c.branch = 1 := by simpa [guard, Bool.and_eq_true] using brs
  obtain ⟨x, mem, of⟩ := exits_sound he kn.cells fit pre rel
  obtain ⟨w', of⟩ := of_exit (q := q) (l := l) of
  obtain ⟨_, ss, _, _, _, _⟩ := Path.scoped scope
  obtain ⟨_, y, _, ins, _, how⟩ := rel
  simp only [List.map_cons, List.map_nil, cellsDen, words, List.cons.injEq, and_true] at ins
  have gas : (Felt.ofInt (g'.eval w)).val = y.val := by rw [← Term.same_sound ok.1 w, ins.2]
  have which := of.branch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold Path.Shows
  simp only [purse, gas, ← ok.2]
  rcases how with ⟨rfl, le, _⟩ | ⟨rfl, lt, _⟩
  · rcases mem with rfl | rfl
    case inr => simp only [brs.2] at which; cases which
    have sh := after_sound (x := { exit := x, src := q.src }) scope good field total tab kn tr (.head _) of br run ev
    unfold Path.Shows at sh
    simp only [Path.next] at sh
    rw [ite_eq_right (Nat.not_lt.mpr le)]
    exact sh.imp fun r h => ⟨(Src.shows_agree of.agree ss).mpr h.1, h.2⟩
  · rcases mem with rfl | rfl
    case inl => simp only [brs.1] at which; cases which
    have sh := after_sound (x := { exit := x, src := .over false [.word noGas] }) scope good field total tab kn tr
      (.tail _ (.head _)) ⟨of.branch, of.agree, of.facts, of.stored, of.outs, nofun, nofun, nofun, nofun⟩ br run ev
    unfold Path.Shows at sh
    simp only [Path.next, Src.Shows, dens_word, final, Bool.false_eq_true, ite_false] at sh
    obtain ⟨_, ⟨rfl, rfl⟩, same⟩ := sh
    rw [ite_eq_left lt]
    exact ⟨rfl, same⟩

/-! ## The end -/

theorem samePieces_sound {fs : List Fact} (h : Holds w fs) : ∀ {as bs : List Piece}, samePieces fs as bs = true →
    dens w l as = dens w l bs
  | [], [], _ => rfl
  | .cell a :: as, .cell b :: bs, e => by
    simp only [samePieces, Bool.and_eq_true] at e
    simp only [dens, Piece.den, samePieces_sound h e.2, ofInt_eq_iff.mpr (vanishes_sound h e.1)]
  | .rest i k :: as, .rest j m :: bs, e => by
    simp only [samePieces, Bool.and_eq_true, beq_iff_eq] at e
    simp only [dens, e.1.1, e.1.2, samePieces_sound h e.2]
  | [], _ :: _, e | .cell _ :: _, [], e | .rest .. :: _, [], e | .cell _ :: _, .rest .. :: _, e
  | .rest .. :: _, .cell _ :: _, e => by simp [samePieces] at e

theorem shown_sound (field : FieldMemory H.heap) (kn : q.Known F H w l) {a b : Term} {ps : List Piece}
    (e : shown q a b = some ps) : content H.heap [Felt.ofInt (a.eval w), Felt.ofInt (b.eval w)] = some (dens w l ps) := by
  unfold shown at e
  split at e
  · next r found =>
    cases e
    have ok := List.find?_some found
    simp only [Bool.and_eq_true] at ok
    rw [Term.same_sound ok.1 w, Term.same_sound ok.2 w]
    have := kn.regions r (List.mem_of_find?_eq_some found)
    simp only [dens, Piece.den, List.drop_zero, List.append_nil]
    exact this
  · obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [dens_cells]
    exact built_sound field kn.cells.1 kn.cells.2 ht

theorem ends_sound {outs : List Cells} (e : q.ends outs = true) (field : FieldMemory H.heap) (kn : q.Known F H w l) :
    q.Shows F cx w l [] (outcomeOf H.heap (outs.map (cellsDen w)).flatten).ending := by
  unfold Path.ends at e
  split at e
  case h_2 => cases e
  next ok d g₀ s₀ flag a b src last =>
  simp only [Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at e
  obtain ⟨⟨purse, sign⟩, ps, hp, same⟩ := e
  have read := shown_sound field kn hp
  have flat : (outs.map (cellsDen w)).flatten = words w outs.flatten := by
    simp only [words, List.map_flatten]; rfl
  have five : (words w outs.flatten).drop ((words w outs.flatten).length - 5) = words w [g₀, s₀, flag, a, b] := by
    rw [← last]; simp only [words, List.length_map, List.map_drop]
  unfold Path.Shows
  simp only [purse, src, Src.Shows]
  refine ⟨_, ⟨by trivial, rfl⟩, ?_⟩
  rw [flat]
  unfold outcomeOf
  rw [five]
  simp only [words, List.map_cons, List.map_nil, read, samePieces_sound kn.cells.1 same]
  cases ok with
  | true =>
    simp only [ite_true] at sign
    simp only [vanishes_sound kn.cells.1 sign, ite_true, final]; rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false] at sign
    simp only [apart_sound kn.cells.1 sign, ite_false, final, Bool.false_eq_true]; rfl

/-! ## Steps -/

/-- The statement of a library function that the walk accepts. -/
theorem code_of {i : Nat} {op : Impl} {args : List Nat} {brs : List SBranch}
    (src : sourceAt cx.p cx.md i = some (op, args, brs)) (plain : unverified cx.p cx.md i op = false) :
    recorded True cx.p cx.md i = some (.invoke (relation True op) args (branchTargets i brs)) := by
  have free : checkedSem op = none → op ≠ .inverse ∧ deferredAt cx.p cx.md i = none := fun no =>
    ⟨by rintro rfl; exact (nomatch no), by simpa [unverified, no] using plain⟩
  unfold relation
  split
  · next q => subst q; exact recorded_append src (free rfl).2
  · next q =>
    split
    · next m => exact recorded_checked m src
    · next m => exact recorded_invoke src (free m).2 (free m).1 q

/-- **A path is good if its next paths are.** -/
theorem step_sound {qs : List Path} (e : q.step cx = .ok qs) (good : ∀ q' ∈ qs, q'.Good F cx) : q.Good F cx := by
  unfold Path.step at e
  split at e
  · cases e
  · next args stmt =>
    split at e
    · cases e
    next outs got =>
    split at e
    · next c cs callers =>
      split at e
      case isFalse => cases e
      next len =>
      cases e
      intro H field total tab w l kn V tr vs L t run ev
      obtain ⟨rets, have_, rest⟩ := Runs.ret (guarded_ret (recorded_ret stmt)) run
      rw [callers] at rest
      obtain ⟨V', tr', _, more⟩ := rest
      cases have_.symm.trans (tr.get (get_map (cellsDen w) got))
      refine good _ (.head _) H field total tab w l ⟨kn.cells, kn.regions, kn.elems, kn.hashes, kn.bases⟩ _ ?_ vs L t more ev
      simp only [map_set_all]
      exact tr'.setAll
    · next callers =>
      split at e
      · split at e
        · next done =>
          cases e
          intro H field total tab w l kn V tr vs L t run ev
          obtain ⟨rets, have_, rest⟩ := Runs.ret (guarded_ret (recorded_ret stmt)) run
          rw [callers] at rest
          obtain ⟨rfl, rfl⟩ := rest
          cases have_.symm.trans (tr.get (get_map (cellsDen w) got))
          cases ev
          exact ends_sound done field kn
        · cases e
      · exact source_sound e good
  · split at e
    · next op args brs src =>
      split at e
      · cases e
      next cells got =>
      split at e
      · cases e
      next scope =>
      split at e
      · cases e
      next plain =>
      have scope : q.within = true ∧ (cells.all fun c => c.all (Term.below q.s.ints)) = true := by
        simpa [Bool.and_eq_true] using scope
      have stmt' := code_of (cx := cx) src (by simpa using plain)
      split at e
      · next op =>
        split at e
        · split at e
          · next xs call =>
            cases e
            intro H field total tab w l kn V tr vs L t run ev
            obtain ⟨vals, b, outs, t', ys, L', have_, pre, rel, br, _, more, rfl⟩ := Runs.library stmt' run
            cases have_.symm.trans (tr.get (get_map (cellsDen w) got))
            exact call_sound scope.1 scope.2 good call field total tab kn tr rel.1 br more ev
          · cases e
        · cases e
        · exact source_sound e good
      next no =>
      split at e
      · next k drawn =>
        split at e
        · next xs pay =>
          cases e
          intro H field total tab w l kn V tr vs L t run ev
          obtain ⟨vals, b, outs, t', ys, L', have_, pre, rel, br, _, more, rfl⟩ := Runs.library stmt' run
          cases have_.symm.trans (tr.get (get_map (cellsDen w) got))
          rw [silent src no] at ev
          obtain ⟨pre, rel⟩ := withdrawn_sound tab drawn pre rel.1
          exact pay_sound scope.1 scope.2 good pay field total tab kn tr pre rel br more ev
        · cases e
      · split at e
        · next xs ways =>
          cases e
          intro H field total tab w l kn V tr vs L t run ev
          obtain ⟨vals, b, outs, t', ys, L', have_, pre, rel, br, _, more, rfl⟩ := Runs.library stmt' run
          cases have_.symm.trans (tr.get (get_map (cellsDen w) got))
          rw [silent src no] at ev
          obtain ⟨x, mem, same, w', of⟩ := ways_sound field kn scope.2 ways ⟨_, _, src⟩ pre rel
          exact shows_back scope.1 of.agree same (after_sound scope.1 good field total tab kn tr mem of br more ev)
        · cases e
    · next src =>
      split at e
      · cases e
      next f args xs call =>
      split at e
      · cases e
      next cells got =>
      cases e
      intro H field total tab w l kn V tr vs L t run ev
      obtain ⟨vals, have_, more⟩ := Runs.call (guarded_call (recorded_call src call)) run
      cases have_.symm.trans (tr.get (get_map (cellsDen w) got))
      refine good _ (.head _) H field total tab w l ⟨kn.cells, kn.regions, kn.elems, kn.hashes, kn.bases⟩ _ ?_ vs L t
        (more _ (by rw [map_drop]; exact tr.drop _)) ev
      intro x v h
      simp only [Refine.Env.ofList, map_set_all] at h
      exact h

theorem impossible_sound {q : Path} {w : World} (ok : q.impossible = true) : ¬ Holds w q.s.facts := by
  intro h
  simp only [Path.impossible, Bool.or_eq_true, List.any_eq_true] at ok
  rcases ok with ⟨f, mem, ok⟩ | ok
  · split at ok
    · exact h _ mem (sameResidue_sound h ok)
    · cases ok
  · exact refuted_sound ok h

theorem followAll_sound {f : Path → Except String Nat} {alone : Bool} (all : ∀ q n, f q = .ok n → q.Good F cx) :
    ∀ {qs : List Path} {n : Nat}, followAll f alone qs = .ok n → ∀ q ∈ qs, q.Good F cx
  | [], _, _ => nofun
  | q :: qs, n, e => by
    unfold followAll at e
    split at e
    · next no =>
      simp only [Bool.and_eq_true] at no
      intro q' m
      rcases List.mem_cons.mp m with rfl | m
      · exact fun _ _ _ _ _ _ kn => (impossible_sound no.2 kn.cells.1).elim
      · exact followAll_sound all e q' m
    · split at e
      · cases e
      next one =>
      split at e
      · cases e
      next more =>
      intro q' m
      rcases List.mem_cons.mp m with rfl | m
      · exact all _ _ one
      · exact followAll_sound all more q' m

/-- **An accepted walk proves the claim of its path.** -/
theorem walk_sound : ∀ {n : Nat} {q : Path} {k : Nat}, walk cx n q = .ok k → q.Good F cx
  | 0, _, _, e => by cases e
  | n + 1, q, k, e => by
    unfold walk at e
    split at e
    · cases e
    next qs step =>
    refine step_sound step fun q' m => ?_
    cases h : followAll (walk cx n) (qs.length == 1) qs with
    | error => rw [h] at e; cases e
    | ok j => exact followAll_sound (fun _ _ => walk_sound) h q' m

end HairyCairoChecker.V1.Contract
