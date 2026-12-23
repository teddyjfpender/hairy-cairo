import HairyCairoSpec.Refine.OwnershipArray

/-! # Append ownership of a composed execution

A `Prog` is a Sierra control-flow graph seen through its types: statements
over numbered variables, functions with parameter and return shapes, and one
type environment per statement. `Prog.check` decides that it is linear:

* a statement's arguments and the variables it leaves alone are, as a
  multiset, exactly its environment, so no variable is used twice and none is
  lost;
* each branch target's environment is exactly the results and the variables
  left alone. A join or a loop head has one environment, so all its
  predecessors must agree with it;
* a call passes the callee's parameters and binds its return shapes; a return
  hands back exactly the function's return shapes and holds nothing else.

`StmtStep` is one statement of a run: an `array_new`, an `array_append` (both
with the registry's code, at the states of the trace), an operation given by
a `Flow` over a `Quiet` stretch of steps, a call or a return. `Reach` is any
number of them, so it covers branches, joins, loop iterations and nested or
recursive calls in one execution.

**Main results.** `Reach.good`: in every configuration a checked program
reaches, the current frame and all suspended frames together carry an `Owned`
set of tokens. `Reach.append_provenance` and `Reach.append_fresh`: at every
`array_append` it reaches, `AppendProvenance` holds and each store is the
first access of its cell. `Reach.one_owner`: no two live arrays share an
allocation.

What is assumed: `Heap.Valid` (the trace and the contracts `alloc.segments`
and `alloc.provenance`), the start configuration carries no array, and each
`StmtStep`. For `array_new`, `array_append`, that is that the code is loaded; for
the other statements it is the `Quiet` and `Flow.rel` facts, which a checked
program's libfunc certificates must supply. This file does not supply them,
so no obligation of an artifact is discharged here.
-/

namespace HairyCairoSpec.Refine.Ownership.Composed

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust

/-! ## Programs -/

/-- A type environment: variables and their shapes. -/
abbrev TyEnv := List (Nat × Shape)

/-- The ownership meaning of a libfunc. -/
inductive Op where
  /-- `array_new<T>`. -/
  | new (elem : Shape)
  /-- `array_append<T>`. -/
  | append (elem : Shape)
  /-- Any other libfunc. -/
  | flow (F : Flow)

/-- Input shapes. -/
def Op.ins : Op → List Shape
  | .new _ => []
  | .append t => [.array t, t]
  | .flow F => F.ins

/-- Output shapes, per branch. -/
def Op.outs : Op → List (List Shape)
  | .new t | .append t => [[.array t]]
  | .flow F => F.outs

/-- A branch: the target statement and the variables it binds. -/
structure Target where
  /-- The next statement. -/
  stmt : Nat
  /-- The result variables. -/
  results : List Nat
  deriving DecidableEq, Repr

/-- A statement. -/
inductive Stmt where
  /-- Invoke a libfunc. -/
  | invoke (op : Op) (args : List Nat) (branches : List Target)
  /-- Call function `fn` and continue at `next`. -/
  | call (fn : Nat) (args : List Nat) (next : Target)
  /-- Return. -/
  | ret (args : List Nat)

/-- A function. -/
structure Fn where
  /-- The entry statement. -/
  entry : Nat
  /-- Parameters. -/
  params : TyEnv
  /-- Return shapes. -/
  rets : List Shape
  deriving DecidableEq, Repr

/-- What is known at a statement: the return shapes of its function and its
type environment. -/
structure Ctx where
  /-- The function's return shapes. -/
  rets : List Shape
  /-- The live variables. -/
  env : TyEnv
  deriving DecidableEq, Repr

/-- A program with its environments. -/
structure Prog where
  /-- Statements. -/
  stmts : List Stmt
  /-- Functions. -/
  fns : List Fn
  /-- One context per reachable statement. -/
  ctx : List (Option Ctx)

namespace Prog

/-- The context of statement `pc`. -/
def at? (P : Prog) (pc : Nat) : Option Ctx := (P.ctx[pc]?).join

/-- The variables of `env` that `args` does not use. -/
def unused (env : TyEnv) (args : List Nat) : TyEnv := env.filter fun p => !args.contains p.1

/-- `env` is exactly `args`, with these shapes, and the unused variables. -/
def usesB (env : TyEnv) (args : List Nat) (shapes : List Shape) : Bool :=
  args.length == shapes.length && env.isPerm (args.zip shapes ++ unused env args)

/-- The environment at `t` is exactly its results, with these shapes, and
`rest`, and its variables are distinct. -/
def targetB (P : Prog) (rets : List Shape) (t : Target) (shapes : List Shape) (rest : TyEnv) : Bool :=
  t.results.length == shapes.length &&
    match P.at? t.stmt with
    | some c => c.rets == rets && c.env.isPerm (t.results.zip shapes ++ rest) &&
        decide (c.env.map Prod.fst).Nodup
    | none => false

/-- One statement is linear. -/
def stmtB (P : Prog) (s : Stmt) (c : Ctx) : Bool :=
  match s with
  | .invoke op args brs => usesB c.env args op.ins && brs.length == op.outs.length &&
      (brs.zip op.outs).all fun p => P.targetB c.rets p.1 p.2 (unused c.env args)
  | .call f args next =>
    match P.fns[f]? with
    | some fn => usesB c.env args (fn.params.map Prod.snd) &&
        P.targetB c.rets next fn.rets (unused c.env args)
    | none => false
  | .ret args => usesB c.env args c.rets && (unused c.env args).isEmpty

/-- A function's entry statement has exactly its parameters. -/
def fnB (P : Prog) (f : Fn) : Bool := P.at? f.entry == some ⟨f.rets, f.params⟩

/-- The program is linear. -/
def check (P : Prog) : Bool :=
  P.fns.all P.fnB && (List.range P.stmts.length).all fun pc =>
    match P.stmts[pc]?, P.at? pc with
    | some s, some c => P.stmtB s c
    | _, _ => true

theorem check_fn {P : Prog} (ok : P.check = true) {f : Fn} (h : f ∈ P.fns) :
    P.at? f.entry = some ⟨f.rets, f.params⟩ := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at ok
  simpa [fnB] using ok.1 f h

theorem check_stmt {P : Prog} (ok : P.check = true) {pc : Nat} {s : Stmt} {c : Ctx}
    (hs : P.stmts[pc]? = some s) (hc : P.at? pc = some c) : P.stmtB s c = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  have := ok.2 pc (List.getElem?_eq_some_iff.mp hs).1
  simpa [hs, hc] using this

theorem uses_iff {env : TyEnv} {args : List Nat} {shapes : List Shape} (h : usesB env args shapes = true) :
    args.length = shapes.length ∧ env.Perm (args.zip shapes ++ unused env args) := by
  simp only [usesB, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff] at h
  exact h

theorem target_iff {P : Prog} {rets shapes : List Shape} {t : Target} {rest : TyEnv}
    (h : P.targetB rets t shapes rest = true) : t.results.length = shapes.length ∧
      ∃ env, P.at? t.stmt = some ⟨rets, env⟩ ∧ env.Perm (t.results.zip shapes ++ rest) ∧
        (env.map Prod.fst).Nodup := by
  simp only [targetB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨len, h⟩ := h
  refine ⟨len, ?_⟩
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.isPerm_iff, decide_eq_true_eq] at h
    exact ⟨c.env, by rw [hc, ← h.1.1], h.1.2, h.2⟩
  · contradiction

end Prog

/-! ## Values of the variables -/

/-- The words of each variable. -/
abbrev Vals := Nat → List Word

/-- The variables of `env` hold values of their shapes, carrying `ts`. -/
def EnvHas (H : Heap) (k : Nat) (env : TyEnv) (vals : Vals) (ts : List Token) : Prop :=
  HasAll H k (env.map Prod.snd) (env.map fun p => vals p.1) ts

variable {H : Heap} {k k' : Nat} {env env' rest : TyEnv} {vals vals' : Vals} {ts : List Token}

theorem EnvHas.perm (p : env.Perm env') : ∀ {ts : List Token}, EnvHas H k env vals ts →
    ∃ ts', ts.Perm ts' ∧ EnvHas H k env' vals ts' := by
  induction p with
  | nil => exact fun h => ⟨_, .refl _, h⟩
  | cons x _ ih =>
    rintro _ ⟨a, b, rfl, hx, h⟩
    obtain ⟨b', pb, h⟩ := ih h
    exact ⟨a ++ b', pb.append_left a, a, b', rfl, hx, h⟩
  | swap x y l =>
    rintro _ ⟨a, _, rfl, hy, b, c, rfl, hx, h⟩
    refine ⟨b ++ (a ++ c), ?_, b, _, rfl, hx, a, c, rfl, hy, h⟩
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right c
  | trans _ _ ih₁ ih₂ =>
    intro ts h
    obtain ⟨t₁, p₁, h⟩ := ih₁ h
    obtain ⟨t₂, p₂, h⟩ := ih₂ h
    exact ⟨t₂, p₁.trans p₂, h⟩

theorem env_zip {xs : List Nat} {ss : List Shape} (len : xs.length = ss.length) :
    (xs.zip ss).map Prod.snd = ss ∧ (xs.zip ss).map (fun p => vals p.1) = xs.map vals := by
  refine ⟨List.map_snd_zip (by omega), ?_⟩
  have : (fun p : Nat × Shape => vals p.1) = vals ∘ Prod.fst := rfl
  rw [this, ← List.map_map, List.map_fst_zip (by omega)]

/-- Take the arguments out of an environment. -/
theorem EnvHas.take {xs : List Nat} {ss : List Shape} (len : xs.length = ss.length)
    (p : env.Perm (xs.zip ss ++ rest)) (h : EnvHas H k env vals ts) :
    ∃ a b, ts.Perm (a ++ b) ∧ HasAll H k ss (xs.map vals) a ∧ EnvHas H k rest vals b := by
  obtain ⟨ts', pt, h⟩ := h.perm p
  unfold EnvHas at h
  rw [List.map_append, List.map_append, (env_zip (vals := vals) len).1, (env_zip len).2] at h
  obtain ⟨a, b, rfl, ha, hb⟩ := h.split (by simp [len])
  exact ⟨a, b, pt, ha, hb⟩

/-- Variables outside `xs` keep their contents and at least their provenance. -/
def Keeps (vals vals' : Vals) (xs : List Nat) : Prop := ∀ y, y ∉ xs → Les (vals y) (vals' y)

/-- Put the results into the environment of a target. -/
theorem EnvHas.put {xs : List Nat} {ss : List Shape} (len : xs.length = ss.length)
    (p : env.Perm (xs.zip ss ++ rest)) (nd : (env.map Prod.fst).Nodup) {a b : List Token}
    (ha : HasAll H k ss (xs.map vals') a) (hb : EnvHas H k rest vals b) (keep : Keeps vals vals' xs) :
    ∃ ts, (a ++ b).Perm ts ∧ EnvHas H k env vals' ts := by
  have nd' := (p.map Prod.fst).nodup_iff.mp nd
  rw [List.map_append, List.map_fst_zip (by omega)] at nd'
  have out : ∀ q ∈ rest, q.1 ∉ xs := fun q hq hx =>
    (List.nodup_append.mp nd').2.2 _ hx _ (List.mem_map_of_mem hq) rfl
  have copies : ∀ {l : TyEnv}, (∀ q ∈ l, q.1 ∉ xs) →
      Copies (l.map fun q => vals q.1) (l.map fun q => vals' q.1) := by
    intro l
    induction l with
    | nil => exact fun _ => .nil
    | cons q l ih =>
      exact fun h => .cons (keep _ (h q List.mem_cons_self)) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))
  have hb' : EnvHas H k rest vals' b := HasAll.le hb (copies out)
  have joined : EnvHas H k (xs.zip ss ++ rest) vals' (a ++ b) := by
    unfold EnvHas
    rw [List.map_append, List.map_append, (env_zip (vals := vals') len).1, (env_zip len).2]
    exact ha.append hb'
  exact joined.perm p.symm

/-! ## Configurations and steps -/

/-- A suspended caller. -/
structure Frame where
  /-- Where to continue, and the variables the call binds. -/
  next : Target
  /-- The caller's variables. -/
  vals : Vals

/-- A configuration at a statement boundary. -/
structure Config where
  /-- The step of the trace. -/
  k : Nat
  /-- The statement. -/
  pc : Nat
  /-- The variables. -/
  vals : Vals
  /-- The suspended callers, innermost first. -/
  stack : List Frame

/-- One statement of the run. -/
inductive StmtStep (P : Prog) (H : Heap) : Config → Config → Prop
  /-- `array_new`, with its real code. -/
  | new {k pc x : Nat} {vals vals' : Vals} {fs : List Frame} {t : Shape} {to : Nat} :
      P.stmts[pc]? = some (.invoke (.new t) [] [⟨to, [x]⟩]) → NewSite H k →
      vals' x = refWords H (H.tr (k + 1)) newOut → Keeps vals vals' [x] →
      StmtStep P H ⟨k, pc, vals, fs⟩ ⟨k + 1, to, vals', fs⟩
  /-- `array_append`, with its real code. -/
  | append {k pc a e x : Nat} {vals vals' : Vals} {fs : List Frame} {t : Shape} {to : Nat}
      {es ee : CellExpr} {er : RefExpr} {c : Compiled} {ce : CellRef} {ke : Nat} {pe : Felt}
      {br : BranchImpl} {out : RefExpr} :
      P.stmts[pc]? = some (.invoke (.append t) [a, e] [⟨to, [x]⟩]) →
      AppendSite H k (vals a) (vals e) es ee er c ce ke pe → k + c.code.length ≤ H.n →
      br ∈ c.branches → out ∈ br.outs → vals' x = refWords H (H.tr (k + c.code.length)) out →
      Keeps vals vals' [x] → StmtStep P H ⟨k, pc, vals, fs⟩ ⟨k + c.code.length, to, vals', fs⟩
  /-- Any other libfunc, leaving through branch `b`. -/
  | flow {k k' pc b : Nat} {vals vals' : Vals} {fs : List Frame} {F : Flow} {args : List Nat}
      {brs : List Target} {t : Target} :
      P.stmts[pc]? = some (.invoke (.flow F) args brs) → brs[b]? = some t → Quiet H k k' →
      F.rel H k' (args.map vals) b (t.results.map vals') → Keeps vals vals' t.results →
      StmtStep P H ⟨k, pc, vals, fs⟩ ⟨k', t.stmt, vals', fs⟩
  /-- A call: the callee's parameters hold the arguments. -/
  | call {k k' pc f : Nat} {vals vals' : Vals} {fs : List Frame} {args : List Nat} {next : Target}
      {fn : Fn} : P.stmts[pc]? = some (.call f args next) → P.fns[f]? = some fn → Quiet H k k' →
      Copies (args.map vals) (fn.params.map fun p => vals' p.1) →
      StmtStep P H ⟨k, pc, vals, fs⟩ ⟨k', fn.entry, vals', ⟨next, vals⟩ :: fs⟩
  /-- A return: the caller's result variables hold the returned values. -/
  | ret {k k' pc : Nat} {vals vals' : Vals} {f : Frame} {fs : List Frame} {args : List Nat} :
      P.stmts[pc]? = some (.ret args) → Quiet H k k' →
      Copies (args.map vals) (f.next.results.map vals') → Keeps f.vals vals' f.next.results →
      StmtStep P H ⟨k, pc, vals, f :: fs⟩ ⟨k', f.next.stmt, vals', fs⟩

/-- `Reach P H s t`: the run goes from `s` to `t` in any number of statements. -/
inductive Reach (P : Prog) (H : Heap) (s : Config) : Config → Prop
  /-- None. -/
  | refl : Reach P H s s
  /-- One more. -/
  | tail {t u : Config} : Reach P H s t → StmtStep P H t u → Reach P H s u

/-! ## The invariant -/

/-- The suspended frames wait for values of shapes `rets` and carry `ts`. -/
def StackHas (P : Prog) (H : Heap) (k : Nat) : List Shape → List Frame → List Token → Prop
  | _, [], ts => ts = []
  | rets, f :: fs, ts => ∃ out rest a b, ts = a ++ b ∧ P.targetB out f.next rets rest = true ∧
      EnvHas H k rest f.vals a ∧ StackHas P H k out fs b

theorem StackHas.mono {P : Prog} (le : k ≤ k') : ∀ {fs : List Frame} {rets : List Shape}
    {ts : List Token}, StackHas P H k rets fs ts → StackHas P H k' rets fs ts
  | [], _, _, h => h
  | _ :: _, _, _, ⟨out, rest, a, b, e, ok, he, h⟩ => ⟨out, rest, a, b, e, ok, HasAll.mono he le, h.mono le⟩

/-- **The ownership invariant.** The current frame carries `ts`, the suspended
frames carry `us`, and together these rights are live and exclusive. -/
def Good (P : Prog) (H : Heap) (c : Config) : Prop :=
  ∃ ctx ts us, P.at? c.pc = some ctx ∧ EnvHas H c.k ctx.env c.vals ts ∧
    StackHas P H c.k ctx.rets c.stack us ∧ Owned H c.k (ts ++ us)

/-- What an invocation leaves behind re-enters the invariant at its target. -/
private theorem Good.enter {P : Prog} {t : Target} {shapes rets : List Shape} {fs : List Frame}
    (ok : P.targetB rets t shapes rest = true) {a b us : List Token}
    (ha : HasAll H k' shapes (t.results.map vals') a) (hb : EnvHas H k' rest vals b)
    (keep : Keeps vals vals' t.results) (hs : StackHas P H k' rets fs us)
    (own : Owned H k' (a ++ b ++ us)) : Good P H ⟨k', t.stmt, vals', fs⟩ := by
  obtain ⟨len, env, hc, p, nd⟩ := Prog.target_iff ok
  obtain ⟨ts, pt, h⟩ := EnvHas.put len p nd ha hb keep
  exact ⟨_, ts, us, hc, h, hs, own.perm (pt.append_right us)⟩

/-- The rest of an invocation's branch targets are checked. -/
private theorem branch_ok {P : Prog} {rets : List Shape} {brs : List Target} {outs : List (List Shape)}
    (len : brs.length = outs.length)
    (all : (brs.zip outs).all (fun p => P.targetB rets p.1 p.2 rest) = true) {b : Nat} {t : Target}
    (hb : brs[b]? = some t) : ∃ ss, outs[b]? = some ss ∧ P.targetB rets t ss rest = true := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have lt' : b < outs.length := by omega
  refine ⟨outs[b], List.getElem?_eq_getElem lt', ?_⟩
  refine List.all_eq_true.mp all (brs[b], outs[b]) ?_
  have : (brs.zip outs)[b]'(by simp; omega) = (brs[b], outs[b]) := List.getElem_zip
  exact this ▸ List.getElem_mem _

/-- Take the arguments of the statement at a good configuration. -/
private theorem Good.args {ctx : Ctx} {args : List Nat} {shapes : List Shape}
    {us : List Token} (uses : Prog.usesB ctx.env args shapes = true)
    (h : EnvHas H k ctx.env vals ts) (own : Owned H k (ts ++ us)) :
    ∃ a b, HasAll H k shapes (args.map vals) a ∧ EnvHas H k (Prog.unused ctx.env args) vals b ∧
      Owned H k (a ++ (b ++ us)) := by
  obtain ⟨len, p⟩ := Prog.uses_iff uses
  obtain ⟨a, b, pt, ha, hb⟩ := h.take len p
  exact ⟨a, b, ha, hb, by simpa using own.perm (pt.append_right us)⟩

/-- **Preservation.** Every statement of a checked program keeps the
invariant: `array_new` creates a right, `array_append` advances one, and
moves, branches, joins, loop back edges, calls and returns carry them. -/
theorem Good.step {P : Prog} (ok : P.check = true) (v : H.Valid) {c d : Config} (g : Good P H c)
    (s : StmtStep P H c d) : Good P H d := by
  obtain ⟨ctx, ts, us, hc, env, stack, own⟩ := g
  cases s with
  | new hs site out keep =>
    have row := Prog.check_stmt ok hs hc
    simp only [Prog.stmtB, Bool.and_eq_true, beq_iff_eq] at row
    obtain ⟨⟨uses, len⟩, all⟩ := row
    obtain ⟨a, b, ha, hb, own⟩ := Good.args uses env own
    cases ha
    obtain ⟨ss, hss, tgt⟩ := branch_ok len all (b := 0) rfl
    cases hss
    obtain ⟨tok, has, own⟩ := site.owned v own _
    exact Good.enter tgt (a := [tok]) (HasAll.one.mpr (out ▸ has)) (HasAll.mono hb (Nat.le_succ _)) keep
      (stack.mono (Nat.le_succ _)) (by simpa using own)
  | append hs site hn hbr ho out keep =>
    have row := Prog.check_stmt ok hs hc
    simp only [Prog.stmtB, Bool.and_eq_true, beq_iff_eq] at row
    obtain ⟨⟨uses, len⟩, all⟩ := row
    obtain ⟨a, b, ha, hb, own⟩ := Good.args uses env own
    obtain ⟨ss, hss, tgt⟩ := branch_ok len all (b := 0) rfl
    cases hss
    obtain ⟨ta, te, rfl, harr, helem⟩ := ha
    have helem := HasAll.one.mp helem
    obtain ⟨ts', has, own⟩ := site.owned v harr helem own hn hbr ho
    exact Good.enter tgt (HasAll.one.mpr (out ▸ has)) (HasAll.mono hb (Nat.le_add_right _ _)) keep
      (stack.mono (Nat.le_add_right _ _)) (by simpa using own)
  | flow hs hb quiet rel keep =>
    have row := Prog.check_stmt ok hs hc
    simp only [Prog.stmtB, Bool.and_eq_true, beq_iff_eq] at row
    obtain ⟨⟨uses, len⟩, all⟩ := row
    obtain ⟨a, b, ha, hrest, own⟩ := Good.args uses env own
    obtain ⟨ss, hss, tgt⟩ := branch_ok len all hb
    obtain ⟨a', lost, ha', p⟩ := Flow.sound _ (ha.mono quiet.le) rel hss
    have own := (own.quiet v quiet).perm (p.append_right (b ++ us))
    have reorder : (a' ++ lost ++ (b ++ us)).Perm (a' ++ b ++ us ++ lost) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left a' ?_
      rw [← List.append_assoc b us lost]
      exact List.perm_append_comm
    exact Good.enter tgt ha' (HasAll.mono hrest quiet.le) keep (stack.mono quiet.le)
      (own.perm reorder).weaken
  | call hs hf quiet copies =>
    have row := Prog.check_stmt ok hs hc
    simp only [Prog.stmtB, hf, Bool.and_eq_true] at row
    obtain ⟨uses, tgt⟩ := row
    obtain ⟨a, b, ha, hb, own⟩ := Good.args uses env own
    refine ⟨_, a, b ++ us, Prog.check_fn ok (List.mem_of_getElem? hf), (ha.le copies).mono quiet.le,
      ⟨_, _, b, us, rfl, tgt, HasAll.mono hb quiet.le, stack.mono quiet.le⟩, own.quiet v quiet⟩
  | ret hs quiet copies keep =>
    have row := Prog.check_stmt ok hs hc
    simp only [Prog.stmtB, Bool.and_eq_true, List.isEmpty_iff] at row
    obtain ⟨uses, none⟩ := row
    obtain ⟨a, b, ha, hb, own⟩ := Good.args uses env own
    rw [none] at hb
    cases hb
    obtain ⟨out, rest, a', b', rfl, tgt, hrest, stack⟩ := stack
    exact Good.enter tgt ((ha.le copies).mono quiet.le) (HasAll.mono hrest quiet.le) keep
      (stack.mono quiet.le) (by simpa using own.quiet v quiet)

/-- An entry configuration of function `f`: its parameters carry no array. A
function that takes an owned array from outside the run has no start here,
because no allocation of the run backs that array's right. -/
def Start (P : Prog) (H : Heap) (f : Fn) (c : Config) : Prop :=
  f ∈ P.fns ∧ c.pc = f.entry ∧ c.stack = [] ∧ EnvHas H c.k f.params c.vals []

theorem Start.good {P : Prog} (ok : P.check = true) {f : Fn} {c : Config} (s : Start P H f c) :
    Good P H c := by
  obtain ⟨mem, pc, stack, env⟩ := s
  exact ⟨_, [], [], pc ▸ Prog.check_fn ok mem, env, by rw [stack]; exact rfl, .nil⟩

namespace Reach

variable {P : Prog} {f : Fn} {s c : Config}

/-- **The invariant holds in every reachable configuration.** -/
theorem good (r : Reach P H s c) (ok : P.check = true) (v : H.Valid) (st : Start P H f s) :
    Good P H c := by
  induction r with
  | refl => exact st.good ok
  | tail _ step ih => exact ih.step ok v step

/-- At an `array_append`, the array's token and every other token are owned. -/
theorem append_owned (r : Reach P H s c) (ok : P.check = true) (v : H.Valid) (st : Start P H f s)
    {t : Shape} {a e : Nat} {brs : List Target}
    (hs : P.stmts[c.pc]? = some (.invoke (.append t) [a, e] brs)) :
    ∃ ta R, Has H c.k (.array t) true (c.vals a) ta ∧ Owned H c.k (ta ++ R) := by
  obtain ⟨ctx, ts, us, hc, env, _, own⟩ := r.good ok v st
  have row := Prog.check_stmt ok hs hc
  simp only [Prog.stmtB, Bool.and_eq_true, beq_iff_eq] at row
  obtain ⟨x, b, hx, _, own⟩ := Good.args row.1.1 env own
  obtain ⟨ta, te, rfl, harr, _⟩ := hx
  exact ⟨ta, te ++ (b ++ us), harr, by simpa using own⟩

variable {es ee : CellExpr} {er : RefExpr} {code : Compiled} {ce : CellRef} {ke : Nat} {pe : Felt}

/-- **Append provenance in composed runs.** At every `array_append` a checked
program reaches, through any branches, joins, loops and calls, the stores the
run executes write cells of the array's own allocation that no earlier step
read. -/
theorem append_provenance (r : Reach P H s c) (ok : P.check = true) (v : H.Valid) (st : Start P H f s)
    {t : Shape} {a e : Nat} {brs : List Target}
    (hs : P.stmts[c.pc]? = some (.invoke (.append t) [a, e] brs))
    (site : AppendSite H c.k (c.vals a) (c.vals e) es ee er code ce ke pe) {len : Nat} (pos : 0 < len)
    (hlen : len ≤ code.code.length) (hn : c.k + len ≤ H.n) :
    AppendProvenance H.allocs H.mem H.tr c.k (pe.val + ke) len := by
  obtain ⟨_, _, harr, own⟩ := r.append_owned ok v st hs
  exact site.provenance v harr own pos hlen hn

/-- **Every array append writes to a fresh cell.** -/
theorem append_fresh (r : Reach P H s c) (ok : P.check = true) (v : H.Valid) (st : Start P H f s)
    {t : Shape} {a e : Nat} {brs : List Target}
    (hs : P.stmts[c.pc]? = some (.invoke (.append t) [a, e] brs))
    (site : AppendSite H c.k (c.vals a) (c.vals e) es ee er code ce ke pe) {j : Nat}
    (hj : j < code.code.length) (hn : c.k + j < H.n) :
    HeapFirst H.mem H.tr H.n H.layout (pe.val + (ke + j)) (c.k + j) := by
  obtain ⟨_, _, harr, own⟩ := r.append_owned ok v st hs
  exact site.fresh v harr own hj hn

/-- **One owner.** Two different array variables of a reachable configuration
hold rights to different allocations. -/
theorem one_owner (r : Reach P H s c) (ok : P.check = true) (v : H.Valid) (st : Start P H f s)
    {ctx : Ctx} (hc : P.at? c.pc = some ctx) {x y : Nat} {t u : Shape} {rest : TyEnv}
    (p : ctx.env.Perm ((x, .array t) :: (y, .array u) :: rest)) :
    ∃ i j a b, Live H c.k ⟨i, a⟩ ∧ Live H c.k ⟨j, b⟩ ∧ i ≠ j ∧
      (∃ s e, c.vals x = [s, e] ∧ e.owner i ∧ e.val.val = a) ∧
      ∃ s e, c.vals y = [s, e] ∧ e.owner j ∧ e.val.val = b := by
  obtain ⟨ctx', ts, us, hc', env, _, own⟩ := r.good ok v st
  rw [hc] at hc'
  cases hc'
  obtain ⟨ts', pt, env⟩ := env.perm p
  obtain ⟨_, _, rfl, hx, _, _, rfl, hy, _⟩ := env
  obtain ⟨s₁, e₁, _, _, w₁, _, _, _, i, o₁, rfl⟩ := hx
  obtain ⟨s₂, e₂, _, _, w₂, _, _, _, j, o₂, rfl⟩ := hy
  have own := own.perm (pt.append_right us)
  refine ⟨i, j, _, _, own.live _ (by simp), own.live _ (by simp), fun e => ?_,
    ⟨s₁, e₁, w₁, o₁, rfl⟩, s₂, e₂, w₂, o₂, rfl⟩
  subst e
  have := own.exclusive
  simp at this

end Reach

/-! ## The check refuses what is not linear -/

/-- **No descriptor is used twice.** A checked statement whose arguments name
one variable twice has an environment that lists it twice, which no checked
target has. In particular `f(a, a)` never copies an append right. -/
theorem Prog.no_reuse {env : TyEnv} {args : List Nat} {shapes : List Shape}
    (nd : (env.map Prod.fst).Nodup) (h : usesB env args shapes = true) : args.Nodup := by
  obtain ⟨len, p⟩ := uses_iff h
  have := (p.map Prod.fst).nodup_iff.mp nd
  rw [List.map_append, List.map_fst_zip (by omega)] at this
  exact (List.nodup_append.mp this).1

/-- The `dup` flow of a type, if the type has one. -/
def Flow.dup? (t : Shape) : Option Flow :=
  if nl : t.linear = false then some (Flow.dup t nl) else none

/-- **`dup<Array<T>>` has no operation**, whatever the element type. -/
theorem Flow.dup?_array (t : Shape) : Flow.dup? (.array t) = none := by simp [Flow.dup?, Shape.linear]

/-- Snapshots of arrays can be duplicated. -/
theorem Flow.dup?_snapshot (t : Shape) : (Flow.dup? (.snap (.array t))).isSome = true := by
  simp [Flow.dup?, Shape.linear]

end HairyCairoSpec.Refine.Ownership.Composed
