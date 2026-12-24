import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.SierraCasm.ArenaControls
import HairyCairoChecker.SierraCasm.Dictionaries
import HairyCairoChecker.SierraCasm.OwnershipFlow
import HairyCairoChecker.SierraCasm.OwnershipTrace

/-! # The dictionary theorem on a recorded run

`Dictionaries.run_sound` has premises about a machine run and a premise about
the list of its invocations, `Trust.ArenaCondition`. This file decides all of
them on one recorded run. `tools/check_dictionary_runs.lean` applies it to runs
of the Cairo VM behind the wrapper of `cairo-lang-runnable-utils`.

The list of invocations is not part of a recording, and nobody has to guess it.
`run_seen` says where in the run the arguments and results of each invocation
are read, so conditions on the visited states bound every invocation
(`Annot.Arrives`, `Annot.Visit`).

* `Recorded` is an untrusted recording: an image, the registers of every step
  of the whole execution, wrapper included, and three positions in it.
* `clauses` lists the tests by name. One trace covers the entry of the function
  up to its return and, later in the same memory, the wrapper's arena check from
  its first word to its end. The last test is `typed`: each invocation the run
  arrives at has well-typed arguments. It excludes the theorem's other outcome.
* `enforced` is the result. If all tests pass, `Automatic.Run` and
  `ArenaCondition` hold together, and the run is consistent: each read returned
  the last value written to its key in its own dictionary, or zero.

The memory is the image, read at addresses modulo the prime, with 0 in the
cells the run left empty. The tests do not know which segment a cell belongs to,
and nothing here assumes an honest allocator.
-/

namespace HairyCairoChecker.V1.Dictionaries

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.DictFlow
open HairyCairoSpec.Refine.WriteOnce (arenaCheck)
open HairyCairoSpec.Refine.Squash (Checked)
open HairyCairoSpec.Trust (ArenaCondition RealCells)
open HairyCairoChecker.V1.Traced (rowsAt traceB traceB_sound)

/-! ## The arguments of an invocation -/

/-- The selector names a variant of an enum with `n > 2` variants. -/
def selectorB (n : Nat) (sel : Felt) : Bool :=
  (List.range n).any fun k => sel == Felt.ofInt (Sierra.longSelector n k)

private theorem selectorB_sound {n : Nat} {sel : Felt} (h : selectorB n sel = true) :
    ∃ k, k < n ∧ sel = Felt.ofInt (Sierra.longSelector n k) := by
  simpa [selectorB, List.any_eq_true] using h

/-- The typing precondition of an implementation as a test. An implementation that is not listed fails. -/
def typedB (impl : Impl) (ctx : Sierra.RunContext) (vals : List Refine.Value) : Bool :=
  match impl, vals with
  | .feltBinOp _, [[_], [_]] | .eq, [[_], [_]] => true
  | .const _, [] | .constCells _, [] | .jump, [] | .branchAlign _, [] | .allocLocal _ _, []
  | .finalizeLocals _, [] | .arrayNew, [] | .getBuiltinCosts _, [] => true
  | .rename, [_] | .dup, [_] | .drop, [_] | .storeTemp, [_] | .enumInit _ _, [_] => true
  | .feltIsZero, [[_]] | .trim _, [[_]] | .unbox _, [[_]] | .dictNew, [[_]] => true
  | .doubleIsZero, [[_, _]] | .arrayPopFront _ _, [[_, _]] | .arrayLen _, [[_, _]] => true
  | .uint128sFromFelt, [[_], [_]] | .dictGet, [[_], [_]] | .dictFinalize, [[_], [_]] => true
  | .arrayAppend, [[_, _], _] => true
  | .passthrough, _ | .revokeAp, _ | .structConstruct, _ => true
  | .structDeconstruct sizes, [v] => v.length == sizes.sum
  | .storeLocal, [u, a] => u.length == a.length
  | .redepositGas _, [_] | .pricedRefund _ _ _ _, [_] => true
  | .u128Add, [[_], [a], [b]] => decide (a.val < 2 ^ 128 ∧ b.val < 2 ^ 128)
  | .smallAdd limit, [[_], [a], [b]] | .sub limit, [[_], [a], [b]] => decide (a.val < limit ∧ b.val < limit)
  | .wideMul limit, [[a], [b]] => decide (a.val < limit ∧ b.val < limit)
  | .divmod limit, [[_], [a], [b]] => decide (a.val < limit ∧ b.val < limit ∧ 0 < b.val)
  | .downcast source _, [[_], [x]] => decide (x.val < source)
  | .enumMatch n _ _, [sel :: inner] => decide (inner.length = n ∧ (sel = 0 ∨ sel = 1))
  | .enumMatchOne n, [sel :: inner] => decide (sel = 0 ∧ inner.length = n)
  | .withdrawGas _, [[_], [g]] => decide (g.val < 2 ^ 128)
  | .withdrawGasAll k counts, [[_], [g], [p]] =>
    decide (g.val < 2 ^ 128 ∧ Sierra.Price.total ctx.heap p k (Sierra.Price.terms counts) < 2 ^ 128)
  | .dictSquash, [[_], [_], [_], [_]] => true
  | .doubleDiv, [[_], [x, y], [d, e]] => decide (x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ d.val < 2 ^ 128 ∧
      e.val < 2 ^ 128 ∧ 0 < Sierra.wideValue d e)
  | .mulWitness, [[a], [b]] => decide (a.val < 2 ^ 128 ∧ b.val < 2 ^ 128)
  | .verifyMul, [_, [a, b, _, _]] | .compactMul, [_, [a, b, _, _]] => decide (a.val < 2 ^ 128 ∧ b.val < 2 ^ 128)
  | .pricedWithdrawal _ k counts, [[_], [g]] => decide (g.val < 2 ^ 128 ∧ ctx.charge k counts < 2 ^ 128)
  | .builtin op, [_] :: rest => rest == Sierra.singles rest.flatten && rest.flatten.length == op.inputs
  | .enumMatchN n sizes _, [sel :: inner] => inner.length == n && selectorB sizes.length sel
  | .enumV2 false [n] _, [sel :: inner] => decide (sel = 0 ∧ inner.length = n)
  | .enumV2 false [a, b] _, [sel :: inner] => decide (inner.length = max a b ∧ (sel = 0 ∨ sel = 1))
  | .enumV2 false (a :: b :: c :: sizes) _, [sel :: inner] =>
    inner.length == (a :: b :: c :: sizes).foldl max 0 && selectorB (sizes.length + 3) sel
  | _, _ => false

/-- The test is sound. -/
theorem typedB_sound {impl : Impl} {ctx : Sierra.RunContext} {vals : List Refine.Value}
    (h : typedB impl ctx vals = true) : (impl.sem ctx).pre vals := by
  unfold typedB at h
  split at h
  all_goals first
    | contradiction
    | trivial
    | exact rfl
    | exact ⟨_, rfl⟩
    | exact ⟨_, _, rfl⟩
    | exact ⟨_, _, _, rfl⟩
    | exact ⟨_, _, _, _, rfl⟩
    | exact ⟨_, rfl, by simpa using h⟩
    | exact ⟨_, _, rfl, by simpa using h⟩
    | exact ⟨_, _, _, rfl, by simpa using h⟩
    | skip
  · next n _ _ =>
    show (Sierra.arrayLength n).pre _
    unfold Sierra.arrayLength
    split <;> exact ⟨_, _, rfl⟩
  · obtain ⟨rfl, len⟩ := of_decide_eq_true h
    exact ⟨_, rfl, len⟩
  · exact ⟨_, _, _, rfl, by simpa [Sierra.Price.affordableInput] using h⟩
  · exact ⟨_, _, _, _, _, rfl, by simpa using h⟩
  · exact ⟨_, _, _, _, _, rfl, by simpa using h⟩
  · exact ⟨_, _, _, _, _, rfl, by simpa using h⟩
  · obtain ⟨gas, price⟩ := of_decide_eq_true h
    exact ⟨⟨_, _, rfl, gas⟩, price⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, congrArg _ h.1, h.2⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, rfl, h.1, selectorB_sound h.2⟩
  · obtain ⟨rfl, len⟩ := of_decide_eq_true h
    exact ⟨_, rfl, len⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, rfl, h.1, selectorB_sound h.2⟩

/-! ## A recording -/

/-- An untrusted recording of a whole execution, of which the program is one part. -/
structure Recorded where
  /-- The memory from address 0, with 0 in empty cells. -/
  image : Array Felt
  /-- The registers before every step, and after the last. -/
  rows : Array Registers
  /-- The address of the program's first word. -/
  base : Nat
  /-- The row at the entry of the function. -/
  first : Nat
  /-- The number of steps to its return. -/
  steps : Nat
  /-- The row at the first word of the wrapper's arena check. -/
  checked : Nat
  /-- The number of steps of that check. -/
  checkSteps : Nat
  /-- The check reads the returned arena pointer at `[ap - k]`. -/
  k : Nat
  /-- The arguments, one value for each parameter. -/
  args : List Refine.Value

/-- The memory, indexed by field elements. -/
def Recorded.memory (x : Recorded) : Memory := fun a => some (x.image[a % PRIME]?.getD 0)

/-- The state after `j` steps of the function. -/
def Recorded.at (x : Recorded) (j : Nat) : Registers := rowsAt x.rows (x.first + j)

/-- The state after `j` steps of the arena check. -/
def Recorded.late (x : Recorded) (j : Nat) : Registers := rowsAt x.rows (x.checked + j)

/-- The number of steps of the whole execution. -/
def Recorded.total (x : Recorded) : Nat := x.rows.size - 1

/-! ## Statements at a word -/

/-- The statements at each word of the code. Several statements may share a word. -/
def places (A : Annot) : Array (List Nat) :=
  (List.range A.n).foldl (init := Array.replicate (A.words.length + 1) []) fun T i =>
    T.modify (A.pcOf i) (i :: ·)

/-- The statements a table gives for a word. -/
def placed (T : Array (List Nat)) (o : Nat) : List Nat := T[o]?.getD []

/-- The table has every statement. -/
def placesB (A : Annot) (T : Array (List Nat)) : Bool :=
  (List.range A.n).all fun i => (placed T (A.pcOf i)).contains i

private theorem placed_mem {A : Annot} {T : Array (List Nat)} (h : placesB A T = true) {i : Nat} (hi : i < A.n)
    {base pc : Nat} (e : pc = base + A.pcOf i) : i ∈ placed T (pc - base) := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [e, Nat.add_sub_cancel_left]
  simpa using this

private def isRet : Option PStmt → Bool
  | some (.ret _) => true
  | _ => false

private def isInvoke : Option PStmt → Bool
  | some (.invoke _ _ _) => true
  | _ => false

/-- `Annot.RetPc` as a test. -/
def returnB (A : Annot) (T : Array (List Nat)) (base pc : Nat) : Bool :=
  (placed T (pc - base)).any fun i => decide (i < A.n ∧ pc = base + A.pcOf i) && isRet (A.stmt i)

private theorem returnB_iff {A : Annot} {T : Array (List Nat)} (h : placesB A T = true) {base pc : Nat} :
    returnB A T base pc = true ↔ A.RetPc base pc := by
  simp only [returnB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, -, ⟨hi, e⟩, ret⟩
    refine ⟨i, hi, ?_, e⟩
    unfold isRet at ret
    split at ret
    · next args hs => exact ⟨args, hs⟩
    · cases ret
  · rintro ⟨i, hi, ⟨args, hs⟩, e⟩
    exact ⟨i, placed_mem h hi e, ⟨hi, e⟩, by rw [hs]; rfl⟩

/-! ## The tests on one state -/

/-- `Annot.Live` as a test, with the runner's helper `ret` behind the code. -/
def liveB (A : Annot) (T : Array (List Nat)) (mem : Memory) (base F : Nat) (u : Registers) : Bool :=
  (decide (base ≤ u.pc ∧ u.pc < base + A.pcOf A.n) ||
    decide (base + A.pcOf A.n ≤ u.pc ∧ u.pc ≤ base + A.words.length) && Automatic.loadTest mem u.pc retInstr.words) &&
  !(returnB A T base u.pc && u.fp == F)

private theorem liveB_sound {A : Annot} {T : Array (List Nat)} (ht : placesB A T = true) {mem : Memory}
    {base F : Nat} {u : Registers} (h : liveB A T mem base F u = true) : A.Live mem true base F u := by
  simp only [liveB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  refine ⟨h.1.imp id fun g => ⟨rfl, g.1.1, g.1.2, Automatic.loaded g.2⟩, fun ⟨ret, fp⟩ => ?_⟩
  rcases h.2 with no | no
  · rw [(returnB_iff ht).mpr ret] at no; cases no
  · exact no fp

/-- `RcHyp` as a test. -/
def rangeB (mem : Memory) (u : Registers) (c : Compiled) : Bool :=
  match c.rcBase with
  | none => true
  | some (cell, k) => (cell.read mem u).all fun p =>
    (List.range (k + c.rcUses.eval mem u)).all fun j => (mem (p.val + j)).all fun v => decide (v.val < 2 ^ 128)

private theorem rangeB_sound {mem : Memory} {u : Registers} {c : Compiled} (h : rangeB mem u c = true) :
    RcHyp mem u c := by
  intro cell k base p hp j hj v hv
  simp only [rangeB, base, hp, Option.all_some, List.all_eq_true, List.mem_range] at h
  simpa [hv] using h j hj

/-- `Squash.Checked` as a test. The bound keeps a forged pointer from making it run for long. -/
def checkedB (H : Memory) (lo hi : Nat) : Bool :=
  decide (hi - lo ≤ 2 ^ 20) && (List.range (hi - lo)).all fun j =>
    (H (lo + j)).all fun v => decide (v.val < 2 ^ 128)

private theorem checkedB_sound {H : Memory} {lo hi : Nat} (h : checkedB H lo hi = true) : Checked H lo hi := by
  simp only [checkedB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  intro i l u x hx
  have := h.2 (i - lo) (by omega)
  rw [Nat.add_sub_cancel' l, hx] at this
  simpa using this

/-- `Trust.RealCells` as a test. -/
def realB (H : Memory) : Op → List Refine.Value → List Refine.Value → Bool
  | .new, [[p]], [_, [start]] => decide (p.val < 2 ^ 64 ∧ start.val < 2 ^ 64)
  | .get, [[p], _], _ => decide (p.val < 2 ^ 64)
  | .squash, [[rc], [gas], [p], _], [[rc'], _, _, [out, _]] =>
    decide (rc.val < 2 ^ 64 ∧ p.val < 2 ^ 64 ∧ out.val < 2 ^ 64 ∧ gas.val < 2 ^ 128) && checkedB H rc.val rc'.val
  | _, _, _ => true

private theorem realB_sound {H : Memory} {o : Op} {vals outs : List Refine.Value} (h : realB H o vals outs = true) :
    RealCells H o vals outs := by
  unfold RealCells
  split
  · simpa [realB] using h
  · simpa [realB] using h
  · simp only [realB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨a, b, c, d⟩, e⟩ := h
    exact ⟨a, b, c, d, checkedB_sound e⟩
  · trivial

/-- The arguments and results of the invocations of statement `i` that a run of `n` steps can hold:
the arguments at an arrival, and the results at any later arrival at a branch target. -/
def visitsB (A : Annot) (mem : Memory) (base n : Nat) (tr : Nat → Registers) (o : Op) (i : Nat) : Bool :=
  match A.stmt i, A.env i, A.comp i with
  | some (.invoke _ args brs), some E, some c => (Refine.Env.get E args).all fun ins =>
    let here := (List.range (n + 1)).filter fun j => (tr j).pc == base + A.pcOf i
    (c.branches.zip brs).all fun (br, t, _) =>
      let there := (List.range (n + 1)).filter fun j => (tr j).pc == base + A.pcOf t
      here.all fun j => (evalRefs mem (tr j) ins).all fun vals =>
        there.all fun l => decide (l < j) || (evalRefs mem (tr l) br.outs).all (realB mem o vals)
  | _, _, _ => true

/-! ## The whole check -/

/-- The first arena record of the caller. -/
def openedB (H : Memory) (p : Felt) : Bool :=
  decide (3 ≤ p.val) && (H (p.val - 3)).any (fun info => decide (info.val < 2 ^ 64)) &&
    H (p.val - 2) == some 0 && H (p.val - 1) == some 0

/-- Split cells into values of these widths. -/
def group : List Nat → List Felt → List Refine.Value
  | [], _ => []
  | n :: ns, xs => xs.take n :: group ns (xs.drop n)

private theorem group_fits : ∀ {ss : List Slot} {vs : List Refine.Value}, Fits ss vs →
    (ss.map Prod.fst).sum = vs.flatten.length ∧ group (ss.map Prod.fst) vs.flatten = vs
  | [], [], _ => ⟨rfl, rfl⟩
  | s :: ss, v :: vs, h => by
    obtain ⟨a, b⟩ := group_fits h.2
    have len : v.length = s.1 := h.1
    refine ⟨by simp [← a, len], ?_⟩
    simp only [List.map_cons, group, List.flatten_cons]
    rw [← len, List.take_left' rfl, List.drop_left' rfl, b]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The arena pointer among the values of these slots. -/
def arenaOf (ss : List Slot) (vs : List Refine.Value) : Option Felt :=
  match toks ss vs with
  | [(.arena, a)] => some a
  | _ => none

/-- **The tests, by name.** `e` is the entry offset of the function, `F` the analysis of the program
and `T` a table of its statements. -/
def Recorded.clauses (x : Recorded) (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (f : SFunc) (e : Nat) (F : Plan) (T : Array (List Nat)) : List (String × Bool) :=
  let A := annot p c cert md envs
  let mem := x.memory
  let s := x.at 0
  let t := x.at x.steps
  let states := List.range (x.steps + 1)
  let rets := F.ret f.entry
  [ ("image", Automatic.loadTest mem x.base c.bytecode.toList && decide (x.base + c.bytecode.size < 2 ^ 64)),
    ("trace", traceB mem (rowsAt x.rows) x.total && decide (x.first + x.steps ≤ x.checked ∧
      x.checked + x.checkSteps ≤ x.total)),
    ("entry", s.pc == x.base + e && s.ap == s.fp &&
      (paramCells x.args.flatten.length).eval mem s == some x.args.flatten &&
      match p.sizesOf (f.params.map (·.2)) with
      | .ok sizes => sizes == x.args.map List.length
      | .error _ => false),
    ("table", placesB A T),
    ("return", returnB A T x.base t.pc && t.fp == s.fp),
    ("live", (List.range x.steps).all fun j => liveB A T mem x.base s.fp (x.at j)),
    ("bounded", states.all fun j => decide ((x.at j).ap < 2 ^ 64)),
    ("range checks", states.all fun j => (placed T ((x.at j).pc - x.base)).all fun i =>
      (A.comp i).all (rangeB mem (x.at j))),
    ("typed", states.all fun j => (placed T ((x.at j).pc - x.base)).all fun i =>
      match instAt p c cert md i, A.env i with
      | some (impl, args, _), some E => (Refine.Env.get E args).all fun ins =>
        (evalRefs mem (x.at j) ins).all (typedB impl ⟨mem, x.base + c.bytecode.toList.length⟩)
      | _, _ => !isInvoke (A.stmt i)),
    ("opened", (arenaOf (slotsOf p (shapes p) (f.params.map (·.2))) x.args).any (openedB mem)),
    ("accepted", Automatic.loadTest mem (x.late 0).pc (wordsOf (arenaCheck x.k)) &&
      (arenaCheck x.k).all Instr.valid && decide ((x.late 0).pc + 24 < 2 ^ 64 ∧ x.checkSteps < 2 ^ 64) &&
      (List.range x.checkSteps).all (fun j => decide (InRange (x.late 0).pc 24 (x.late j).pc)) &&
      decide (¬InRange (x.late 0).pc 24 (x.late x.checkSteps).pc)),
    ("returned arena", ((stackRef (rets.map Prod.fst).sum).eval mem t).any fun cells =>
      match arenaOf rets (group (rets.map Prod.fst) cells) with
      | some q => CellRef.read mem (x.late 0) ⟨.ap, -(x.k : Int)⟩ == some q
      | none => false),
    ("real", (List.range p.stmts.size).all fun i => match ops p c cert md i with
      | none | some (.move _) => true
      | some o => visitsB A mem x.base x.steps x.at o i) ]

/-- All tests pass. -/
def Recorded.passes (x : Recorded) (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (f : SFunc) (e : Nat) (F : Plan) (T : Array (List Nat)) : Bool :=
  (x.clauses p c cert md envs f e F T).all Prod.snd

/-! ## Soundness -/

/-- The states of a listed run are the only ones: `n` steps from `tr 0`, and it stops there. -/
private theorem states_of {mem : Memory} {live : Registers → Prop} {tr : Nat → Registers} {n : Nat}
    (ht : Trace mem n tr) (stop : ¬live (tr n)) {m k : Nat} {s u : Registers} (run : RunS mem live m s u) :
    s = tr k → k ≤ n → k + m ≤ n ∧ u = tr (k + m) := by
  induction run generalizing k with
  | done => exact fun e hk => ⟨hk, e⟩
  | @step m s v u hin hs _ ih =>
    rintro rfl hk
    have lt : k < n := Nat.lt_of_le_of_ne hk fun e => stop (e ▸ hin)
    obtain ⟨a, b⟩ := ih (Automatic.uniqueStep hs (ht k lt)) lt
    exact ⟨by omega, by rw [b]; congr 1; omega⟩

private theorem live_weaken {A : Annot} {mem : Memory} {enabled : Bool} {base F : Nat} {u : Registers}
    (h : A.Live mem enabled base F u) : A.Live mem true base F u :=
  ⟨h.1.imp id fun g => ⟨rfl, g.2⟩, h.2⟩

private theorem arenaOf_eq {ss : List Slot} {vs : List Refine.Value} {a : Felt} (h : arenaOf ss vs = some a) :
    toks ss vs = [(.arena, a)] := by
  unfold arenaOf at h
  split at h
  · next hs => cases h; exact hs
  · cases h

/-- Where the invocations of an execution are read, for each of its invocations. -/
private theorem traced_visits {A : Annot} {mem : Memory} {enabled : Bool} {base : Nat} {s₀ : Registers}
    {H : HairyCairoSpec.Sierra.RunContext} {i : Nat} {V : Refine.Env Refine.Value} {vs : List Refine.Value} {es : List Call}
    (h : Traced (A.seen mem enabled base s₀) H i V vs es) :
    Traced A.stmt H i V vs es ∧ ∀ e ∈ es, ∃ b, A.Visit mem enabled base s₀ e.site b e.ins e.outs := by
  induction h with
  | ret hp hv => exact ⟨.ret (Annot.seen_ret hp) hv, by simp⟩
  | invoke hp hv rel hb len _ ih =>
    obtain ⟨_, hs, rfl⟩ := Annot.seen_invoke hp
    refine ⟨.invoke hs hv rel.1 hb len ih.1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, rel.2⟩
    · exact ih.2 e he
  | call hp hv _ len _ l r =>
    refine ⟨.call (Annot.seen_call hp) hv l.1 len r.1, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact l.2 e he
    · exact r.2 e he

private theorem visitsB_sound {A : Annot} {mem : Memory} {base n : Nat} {tr : Nat → Registers} {o : Op} {i b : Nat}
    {enabled : Bool} {vals outs : List Refine.Value} (h : visitsB A mem base n tr o i = true)
    (states : ∀ m u, RunS mem (A.Live mem enabled base (tr 0).fp) m (tr 0) u → m ≤ n ∧ u = tr m)
    (visit : A.Visit mem enabled base (tr 0) i b vals outs) : RealCells mem o vals outs := by
  obtain ⟨m, u, k, w, c, br, sem, args, brs, t, xs, ⟨run, hi, pc, E, sem', args', brs', ins, hE, hs', hins, hv⟩,
    run', hc, hb, hs, hbrs, pc', ho⟩ := visit
  cases hs.symm.trans hs'
  obtain ⟨hm, rfl⟩ := states _ _ run
  obtain ⟨hk, rfl⟩ := states _ _ run'
  simp only [visitsB, hs, hE, hc, hins, Option.all_some, List.all_eq_true, List.mem_filter, List.mem_range,
    beq_iff_eq] at h
  have pair : (br, t, xs) ∈ c.branches.zip brs := by
    refine List.mem_of_getElem? (i := b) ?_
    rw [List.getElem?_zip_eq_some]
    exact ⟨hb, hbrs⟩
  have := h _ pair m ⟨by omega, pc⟩
  rw [hv, Option.all_some, List.all_eq_true] at this
  have := this (m + k) (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using pc'⟩)
  rw [ho] at this
  simp only [Option.all_some, Bool.or_eq_true, decide_eq_true_eq] at this
  exact realB_sound (this.resolve_left (by omega))

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}

/-- **A recorded run meets every premise, and the theorem applies to it.** If the tests pass, the
function's part of the recording is an `Automatic.Run`. It is an execution with a list `es` of
invocations for which the arena condition holds, and so each read of each dictionary returned the
last value written to that key in that dictionary, or zero (`Consistent`). There is no second
outcome: the run arrives at no ill-typed invocation. -/
theorem enforced {r : Report} {f : SFunc} {x : Recorded} {e : Nat} {T : Array (List Nat)}
    (accepted : check p c cert md = .ok r) (ok : verify p c cert md r.envs = true) (entry : f ∈ entries p)
    (offset : (f, some e) ∈ p.funcs.zip cert.entries)
    (pass : x.passes p c cert md r.envs f e (propose p c cert md r.envs) T = true) :
    Automatic.Run p c cert md r f x.args x.memory x.base (x.at 0) (x.at x.steps) ∧
    ∃ vs es a q, Traced (program p c cert md r.envs) ⟨x.memory, x.base + c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map (·.1)) x.args) vs es ∧
      (stackRef vs.flatten.length).eval x.memory (x.at x.steps) = some vs.flatten ∧
      ArenaCondition (ops p c cert md) x.memory es a q ∧ Consistent (ops p c cert md) x.memory es a q := by
  have complete : cert.complete = true := by
    simp only [verify, Bool.and_eq_true] at ok
    exact ok.1.2
  simp only [Recorded.passes, Recorded.clauses, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at pass
  obtain ⟨⟨image, bound⟩, ⟨trace, within, inside⟩, ⟨⟨⟨pc, frame⟩, params⟩, sizes⟩, table, ⟨ret, fp⟩, live, bounded,
    ranges, typed, opened, ⟨⟨⟨⟨code, valid⟩, small, short⟩, stay⟩, leave⟩, back, real⟩ := pass
  have sizes : p.sizesOf (f.params.map (·.2)) = .ok (x.args.map List.length) := by
    split at sizes
    · next hs => rw [hs, beq_iff_eq.mp sizes]
    · cases sizes
  have whole := traceB_sound trace
  have here : Trace x.memory x.steps x.at := fun j hj => whole (x.first + j) (by omega)
  have there : Trace x.memory x.checkSteps x.late := fun j hj => whole (x.checked + j) (by omega)
  have retPc := (returnB_iff table).mp ret
  have stop : ¬(annot p c cert md r.envs).Live x.memory true x.base (x.at 0).fp (x.at x.steps) :=
    fun h => h.2 ⟨retPc, fp⟩
  have liveAt : ∀ j, j < x.steps → (annot p c cert md r.envs).Live x.memory true x.base (x.at 0).fp (x.at j) :=
    fun j hj => liveB_sound table (List.all_eq_true.mp live j (List.mem_range.mpr hj))
  have states : ∀ (enabled : Bool) m u,
      RunS x.memory ((annot p c cert md r.envs).Live x.memory enabled x.base (x.at 0).fp) m (x.at 0) u →
      m ≤ x.steps ∧ u = x.at m := fun enabled m u run => by
    simpa using states_of here stop (k := 0) (run.mono fun _ h => live_weaken h) rfl (Nat.zero_le _)
  have machine : Automatic.Run p c cert md r f x.args x.memory x.base (x.at 0) (x.at x.steps) := by
    refine ⟨⟨e, offset, pc⟩, Automatic.loaded image, bound, fun _ => rfl, frame, params,
      by rw [← annot_retPc]; exact retPc, fp, true, x.steps, ?_, ?_, ?_⟩
    · rw [← annot_live]
      exact Flow.RunS.of_trace here liveAt x.steps (Nat.le_refl _)
    · intro m u run
      rw [← annot_live] at run
      obtain ⟨hm, rfl⟩ := states true m u run
      simpa using List.all_eq_true.mp bounded m (List.mem_range.mpr (by omega))
    · intro m u i comp run hpc hi hc
      rw [← annot_live] at run
      obtain ⟨hm, rfl⟩ := states true m u run
      have := List.all_eq_true.mp (List.all_eq_true.mp ranges m (List.mem_range.mpr (by omega))) i
        (placed_mem (A := annot p c cert md r.envs) table hi hpc)
      rw [show (annot p c cert md r.envs).comp i = some comp from hc] at this
      exact rangeB_sound this
  refine ⟨machine, ?_⟩
  obtain ⟨enabled, ⟨vs, returns, stack⟩ | bad⟩ := run_seen accepted complete sizes machine
  · obtain ⟨es, traced⟩ := traced returns
    obtain ⟨traced, visits⟩ := traced_visits traced
    obtain ⟨a, q, ha, hq, fits, all⟩ := traced_sound ok entry sizes traced
    have condition : ArenaCondition (ops p c cert md) x.memory es a q := by
      refine ⟨fun a => by simp [Recorded.memory], ?_, ?_, fun e he o ho => ?_⟩
      · obtain ⟨a', ha', h⟩ := Option.any_eq_true _ _ |>.mp opened
        cases (arenaOf_eq ha').symm.trans ha
        simp only [openedB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at h
        obtain ⟨⟨⟨low, info, hi, lt⟩, zero⟩, one⟩ := h
        exact ⟨info, lt, low, hi, zero, one⟩
      · obtain ⟨cells, hcells, h⟩ := Option.any_eq_true _ _ |>.mp back
        obtain ⟨width, split⟩ := group_fits fits
        rw [width, stack] at hcells
        cases hcells
        rw [split] at h
        have same : arenaOf ((propose p c cert md r.envs).ret f.entry) vs = some q := by simp [arenaOf, hq]
        rw [same] at h
        exact ⟨x.k, x.checkSteps, x.late 0, x.late x.checkSteps, Automatic.loaded code, valid, small,
          Adversary.runIn_of_trace there fun j hj => by
            simpa using List.all_eq_true.mp stay j (List.mem_range.mpr hj), leave, short, by simpa using h⟩
      · obtain ⟨b, visit⟩ := visits e he
        have lt : e.site < p.stmts.size := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, lt, _⟩, _⟩ := visit
          exact lt
        have := List.all_eq_true.mp real e.site (List.mem_range.mpr lt)
        rw [ho] at this
        cases o with
        | move => trivial
        | _ => exact visitsB_sound this (states enabled) visit
    exact ⟨vs, es, a, q, traced, stack, condition, all condition⟩
  · exfalso
    obtain ⟨i, m, u, vals, sem, args, brs, ⟨run, hi, hpc, E, sem', args', brs', ins, hE, hs', hins, hv⟩, hs, bad⟩ :=
      bad.arrives
    cases hs.symm.trans hs'
    obtain ⟨hm, rfl⟩ := states enabled m u run
    have := List.all_eq_true.mp (List.all_eq_true.mp typed m (List.mem_range.mpr (by omega))) i
      (placed_mem (A := annot p c cert md r.envs) table hi hpc)
    split at this
    · next impl args₁ brs₁ E₁ hi₁ hE₁ =>
      cases hE.symm.trans hE₁
      obtain ⟨sem₁, hm₁, rfl⟩ := program_invoke hs
      cases hm₁.symm.trans (meaning_of_instAt hi₁)
      rw [hins, Option.all_some, hv, Option.all_some] at this
      exact bad (typedB_sound this)
    · rw [hs] at this
      cases this

end HairyCairoChecker.V1.Dictionaries
