import HairyCairoChecker.Math.LocalStore
import HairyCairoSpec.Refine.MathLocalBox

/-! # Typed local initialization from a verified unbox result

Recover both the producer and the store from the same verifier receipt.
Source memory is still supplied under a separate placement and typing
contract. No ownership of a box or of its original array is inferred.
-/

namespace HairyCairoChecker.Math.LocalBox

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.LocalBox MathLocalBox TypedFlow V1
open LocalStore (Token Source Bound binding Balanced Provenance)

/-- Both nominal endpoints and the two FP-relative locations. -/
structure Instance where
  /-- The authorized allocation and the store using it. -/
  key : Token
  /-- The unbox statement and result. -/
  source : Source
  /-- Input to the unbox statement. -/
  ptrVar : Nat
  /-- Depth of that pointer below FP. -/
  depth : Nat
  /-- Nominal box declaration. -/
  box : Nat
  /-- Exact semantic payload type. -/
  ty : Ty

/-- Offsets and width are derived from the same checked frame. -/
def Instance.access (q : Instance) : Access :=
  ⟨Math.Frame.size q.key.plan.slots, q.key.slot, q.key.item.width, q.depth⟩

/-- Statement carrying the deferred source expression. -/
def Instance.origin (q : Instance) (s : Site) : Site :=
  ⟨s.image, s.cert, q.source.producer, [q.ptrVar], [⟨none,[q.source.var]⟩]⟩

private def candidate (p : V1.Sierra) (s : Site) (r : Report) : Option Instance := do
  let [v, x] := s.args | none
  let .doubleDeref ⟨.fp,off⟩ 0 :: _ ← binding r s.index x | none
  let k ← LocalStore.allocationFor p s v
  let src ← LocalStore.sourceFor p k x
  let .invoke _ [ptrVar] _ ← p.stmts[src.producer]? | none
  return ⟨k, src, ptrVar, (-off).toNat, ← Frame.boxId p k.item.ty, ← Automatic.domain p k.item.ty⟩

private def opening (p : V1.Sierra) (ctx : ImplCtx) (i : Nat) :
    Option (Nat × Nat × String × Option Nat × Option Impl) := do
  let .invoke lf [v] [⟨none,[x]⟩] ← p.stmts[i]? | none
  let d ← p.libfuncs.lookup lf
  return (v,x,d.generic,Frame.argument d,p.implFor d ctx)

private def produced (p : V1.Sierra) (md : Meta) (s : Site) (i : Nat) :
    Option (String × Option Nat × Option Impl) := do
  let .invoke lf _ _ ← p.stmts[i]? | none
  let d ← p.libfuncs.lookup lf
  return (d.generic, Frame.argument d, p.implFor d (implCtx md s.image s.cert i))

/-- Require a nominally typed source for the pointer itself. A parameter
may only be used directly after reservation. A deferred boxed result must
come from a copyable element on the successful snapshot-pop edge. -/
def PointerSource (p : V1.Sierra) (md : Meta) (s : Site) (r : Report) (q : Instance) : Prop :=
  let k := {q.key with store := q.source.producer}
  (q.source.producer = q.key.plan.stop+1 ∧ q.depth = 3 ∧
    (p.funcs.find? (·.entry == q.key.plan.start)).map (·.params) = some [(q.ptrVar,q.box)]) ∨
  (LocalStore.sourceFor p k q.ptrVar).any (fun src =>
    decide (src.var = q.ptrVar ∧ src.position = 1 ∧
      produced p md s src.producer = some ("array_snapshot_pop_front", some q.key.item.ty,
        some (.arrayPopFront q.access.width false)) ∧ Provenance p s.cert r k src q.box))

instance (p : V1.Sierra) (md : Meta) (s : Site) (r : Report) (q : Instance) :
    Decidable (PointerSource p md s r q) := by
  unfold PointerSource
  infer_instance

/-- The actual producer, layout, unboxed expression and pointer operand. -/
def Opened (p : V1.Sierra) (md : Meta) (s : Site) (r : Report) (q : Instance) : Prop :=
  let i := q.source.producer
  q.source.position = 0 ∧ Frame.boxId p q.key.item.ty = some q.box ∧
    (p.types.lookup q.box).map (fun d => (d.generic, Frame.argument d)) =
      some ("Box", some q.key.item.ty) ∧
    opening p (implCtx md s.image s.cert i) i =
      some (q.ptrVar,q.source.var,"unbox",some q.key.item.ty,some (.unbox q.access.width)) ∧
    ((envAt r.envs i).bind fun e => Refine.Env.get e [q.ptrVar]) =
      some [[.deref (pointer q.access)]] ∧
    (q.origin s).Fallthrough p (.unbox q.access.width) 1 0 (some 0)
      [unboxRef (pointer q.access) q.access.width] ∧ PointerSource p md s r q

instance (p : V1.Sierra) (md : Meta) (s : Site) (r : Report) (q : Instance) :
    Decidable (Opened p md s r q) := by
  unfold Opened
  infer_instance

/-- Use the entire declared payload, the same owner and the same token
accounting as a single cell. Every reference is checked in order. -/
def Ready (p : V1.Sierra) (d : V1.Decl) (md : Meta) (s : Site) (r : Report) (q : Instance) : Prop :=
  d.generic = "store_local" ∧ Frame.argument d = some q.key.item.ty ∧
    q.key.store = s.index ∧ q.key.item.result ≠ q.source.var ∧
    s.args = [q.key.item.result,q.source.var] ∧ Fits q.access ∧
    Automatic.domain p q.key.item.ty = some q.ty ∧ q.ty.cells.length = q.access.width ∧
    Store.checkedTree p 64 4096 q.key.item.ty ∧
    Frame.Certified p s q.key.plan ∧ Balanced p r q.key ∧
    Provenance p s.cert r q.key q.source ∧ Opened p md s r q

instance (p : V1.Sierra) (d : V1.Decl) (md : Meta) (s : Site) (r : Report) (q : Instance) :
    Decidable (Ready p d md s r q) := by
  unfold Ready
  infer_instance

/-- The verified store occupies exactly its width in signed words. -/
def PlacedAt (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report)
    (q : Instance) : Prop :=
  let a := q.access
  p.implFor d ctx = some .storeLocal ∧
    ((envAt r.envs s.index).bind fun e => Refine.Env.get e s.args) = some (refs a) ∧
    s.Fallthrough p .storeLocal 2 a.width (some 0) [localCells a.slot a.width] ∧
    ctx.outs = [[localCells a.slot a.width]] ∧
    s.image.slice s.pc a.width = wordsOf (fragment a).code ∧
    (ctx.code ()).take a.width = wordsOf (fragment a).code ∧
    s.image.hintsIn s.pc (s.pc+a.width) = []

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report) (q : Instance) :
    Decidable (PlacedAt p d ctx s r q) := by
  unfold PlacedAt
  infer_instance

/-- Require one complete report to discharge every statement claim. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : Bound p site) :
    Option {q // Ready p d b.md b.site b.checked.val q ∧ PlacedAt p d ctx b.site b.checked.val q} := do
  let q ← candidate p b.site b.checked.val
  if h : Ready p d b.md b.site b.checked.val q ∧ PlacedAt p d ctx b.site b.checked.val q then
    return ⟨q,h⟩
  else none

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {md : Meta} {s : Site}
  {r : Report} {q : Instance}

/-- Exact nominal box and actual producer expression at this index. -/
theorem source (h : Opened p md s r q) :
    let i := q.source.producer
    (∃ ty, p.types.lookup q.box = some ty ∧ ty.generic = "Box" ∧
      Frame.argument ty = some q.key.item.ty) ∧
    ∃ lf decl, p.stmts[i]? = some (.invoke lf [q.ptrVar] [⟨none,[q.source.var]⟩]) ∧
      p.libfuncs.lookup lf = some decl ∧ decl.generic = "unbox" ∧
      Frame.argument decl = some q.key.item.ty ∧
      p.implFor decl (implCtx md s.image s.cert i) = some (.unbox q.access.width) := by
  obtain ⟨_, _, box, selected, _⟩ := h
  constructor
  · obtain ⟨t, found, same⟩ := Option.map_eq_some_iff.mp box
    exact ⟨t, found, Prod.mk.inj same⟩
  · unfold opening at selected
    obtain ⟨st, atIndex, part⟩ := Option.bind_eq_some_iff.mp selected
    split at part <;> try contradiction
    next lf v x =>
      obtain ⟨decl, name, eq⟩ := Option.bind_eq_some_iff.mp part
      have same := Option.some.inj eq
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, sig⟩ := same
      exact ⟨lf, decl, atIndex, name, sig⟩

/-- Recover the exact input parameter or the result of the specific
snapshot-pop declaration, with a checked reference path to the unbox. -/
theorem pointer_type (h : Opened p md s r q) :
    (q.source.producer = q.key.plan.stop+1 ∧ q.depth = 3 ∧
      ∃ f ∈ p.funcs, f.entry = q.key.plan.start ∧ f.params = [(q.ptrVar,q.box)]) ∨
    ∃ src : Source, ∃ lf args bs decl, src.var = q.ptrVar ∧ src.position = 1 ∧
      p.stmts[src.producer]? = some (.invoke lf args bs) ∧ p.libfuncs.lookup lf = some decl ∧
      decl.generic = "array_snapshot_pop_front" ∧ Frame.argument decl = some q.key.item.ty ∧
      p.implFor decl (implCtx md s.image s.cert src.producer) = some (.arrayPopFront q.access.width false) ∧
      Provenance p s.cert r {q.key with store := q.source.producer} src q.box := by
  obtain ⟨_, _, _, _, _, _, inp⟩ := h
  rcases inp with ⟨next, depth, supplied⟩ | computed
  · obtain ⟨f, found, params⟩ := Option.map_eq_some_iff.mp supplied
    have hit := List.find?_some found
    exact .inl ⟨next, depth, f, List.mem_of_find?_eq_some found,
      eq_of_beq hit, params⟩
  · let k := {q.key with store := q.source.producer}
    cases pick : LocalStore.sourceFor p k q.ptrVar with
    | none => simp [k] at pick; simp [pick] at computed
    | some src =>
      simp only [k] at pick
      simp only [pick, Option.any_some, decide_eq_true_eq] at computed
      obtain ⟨same, pos, signature, chain⟩ := computed
      unfold produced at signature
      obtain ⟨st, inv, part⟩ := Option.bind_eq_some_iff.mp signature
      split at part <;> try contradiction
      next lf args bs =>
        obtain ⟨decl, tag, eq⟩ := Option.bind_eq_some_iff.mp part
        have info := Option.some.inj eq
        simp only [Prod.mk.injEq] at info
        exact .inr ⟨src,lf,args,bs,decl,same,pos,inv,tag,info.1,info.2.1,info.2.2,chain⟩

/-- The actual kernel emits no code at the box opening and keeps its
ordered expression for subsequent use. -/
def deferred (a : Access) : Compiled :=
  ⟨[], [⟨.fallthrough,0,0,[unboxRef (pointer a) a.width]⟩], 0, none⟩

theorem opening_at (h : Opened p md s r q) :
    compAt p s.image s.cert md r.envs q.source.producer = some (deferred q.access) := by
  obtain ⟨lf, decl, inv, found, _, _, impl⟩ := (source h).2
  obtain ⟨_, _, _, _, refsOk, _⟩ := h
  refine LocalStore.from_env (s := q.origin s) (inst := .unbox q.access.width)
    (brs := [⟨none,[q.source.var]⟩]) ?_ refsOk (fun _ => rfl)
  change instAt p s.image s.cert md q.source.producer = _
  simp only [instAt, inv, found, impl, Option.map_some]

/-- Simultaneously recover all ownership and source obligations. -/
theorem guarantees (h : Ready p d md s r q) :
    d.generic = "store_local" ∧ Frame.argument d = some q.key.item.ty ∧
    q.key.store = s.index ∧ q.key.item.result ≠ q.source.var ∧
    s.args = [q.key.item.result,q.source.var] ∧
    Automatic.domain p q.key.item.ty = some q.ty ∧ q.ty.cells.length = q.key.item.width ∧
    Frame.Certified p s q.key.plan ∧ Balanced p r q.key ∧
    Provenance p s.cert r q.key q.source ∧
    compAt p s.image s.cert md r.envs q.source.producer = some (deferred q.access) := by
  obtain ⟨name, ty, here, distinct, args, _, dom, width, _, own, balance, src, opened⟩ := h
  exact ⟨name, ty, here, distinct, args, dom, width, own, balance, src, opening_at opened⟩

/-- The concrete signed words, destination references and AP behavior. -/
theorem physical (h : PlacedAt p d ctx s r q) :
    let a := q.access
    s.Fallthrough p .storeLocal 2 a.width (some 0) [localCells a.slot a.width] ∧
    ctx.outs = [[localCells a.slot a.width]] ∧
    s.image.slice s.pc a.width = wordsOf (fragment a).code ∧
    (ctx.code ()).take a.width = wordsOf (fragment a).code ∧
    s.image.hintsIn s.pc (s.pc+a.width) = [] := h.2.2

theorem compiled {lf : Nat} (ok : Ready p d md s r q)
    (place : PlacedAt p d (implCtx md s.image s.cert s.index) s r q)
    (inv : p.stmts[s.index]? = some (.invoke lf s.args s.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    compAt p s.image s.cert md r.envs s.index = some (fragment q.access) := by
  refine LocalStore.from_env (inst := .storeLocal) (brs := s.branches) ?_ place.2.1
    (fun _ => built ok.2.2.2.2.2.1)
  simp only [instAt, inv, decl, place.1, Option.map_some]

/-- An observation of the initialized array of cells, including the
actual input pointer, nominal declaration, step count and registers. -/
def check (rules : String) (q : Instance) (ptr : Felt) (xs : List (Nat × Sierra.Value))
    (answer : Nat × List (Nat × Sierra.Value)) (s t : Registers) (n : Nat) : Bool :=
  match xs with
  | [(u,old),(id,x)] =>
    decide (rules = Math.LocalStore.version ∧ u = q.key.item.wrapper ∧ id = q.key.item.ty ∧
      q.ty.Valid x ∧ old = x ∧ answer = result id x ∧ Placed q.access s.pc s.ap s.fp ptr.val ∧
      (t.pc,t.ap,t.fp,n) = transfer q.access s.pc s.ap s.fp)
  | _ => false

theorem check_iff {rules : String} {ptr : Felt} {u id : Nat} {old x : Sierra.Value}
    {a : Nat × List (Nat × Sierra.Value)} {v w : Registers} {n : Nat} :
    check rules q ptr [(u,old),(id,x)] a v w n ↔
      rules = Math.LocalStore.version ∧ u = q.key.item.wrapper ∧ id = q.key.item.ty ∧
      q.ty.Valid x ∧ old = x ∧ a = (0,[(id,x)]) ∧ Placed q.access v.pc v.ap v.fp ptr.val ∧
      w.pc = v.pc + q.access.width ∧ w.ap = v.ap ∧ w.fp = v.fp ∧ n = q.access.width := by
  simp [check, result, transfer]

private theorem mapped {α β : Type} {p : Prop} [Decidable p]
    (f : p → α) (g : α → β) (ok : p) :
    (if h : p then some (f h) else none).map g = some (g (f ok)) := by
  rw [dite_eq_left ok]
  rfl

theorem evaluator (R : Sierra.RunContext) (fresh : Felt) (old x : Sierra.Value) (shape : old.length = x.length) :
    Executable.run R fresh .storeLocal [old,x] = some (0,[x]) := by
  let witness := fun h : old.length = x.length =>
    (⟨0,[x],⟨old,x,rfl,h⟩,⟨rfl,old,x,rfl,rfl⟩⟩ :
      Executable.Witness (Impl.storeLocal.sem R) [old,x])
  exact mapped witness (fun w => (w.branch,w.outputs)) shape

/-- A checked multi-cell specialization includes execution for all
ordinary values, together with both directions of the Sierra relation. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : Bound p site) (q : Instance) : Prop :=
  Ready p d b.md b.site b.checked.val q ∧ PlacedAt p d ctx b.site b.checked.val q ∧
    (∃ x, q.ty.Valid x) ∧
    (∀ target, Impl.storeLocal.build target (refs q.access) = some (fragment q.access)) ∧
    (∀ R fresh old x, old.length = x.length →
      Executable.run R fresh .storeLocal [old,x] = some (0,[x]) ∧
      ∀ branch ys, (Impl.storeLocal.sem R).rel branch [old,x] ys ↔
        (branch, ys.map fun v => (q.key.item.ty,v)) = result q.key.item.ty x) ∧
    ∀ x, q.ty.Valid x →
      Realized q.key.plan.slots q.access x ∧
      check Math.LocalStore.version q (Felt.ofNat' (base q.access))
        [(q.key.item.wrapper,x),(q.key.item.ty,x)] (result q.key.item.ty x)
        (state q.access 0) (state q.access q.access.width) q.access.width

theorem complete {site : Option Site} {b : Bound p site}
    (ok : Ready p d b.md b.site b.checked.val q) (place : PlacedAt p d ctx b.site b.checked.val q) :
    Evidence p d ctx b q := by
  obtain ⟨_, _, _, _, _, fit, _, width, _, own, _⟩ := id ok
  refine ⟨ok, place, Store.inhabited ⟨q.key.item.ty,q.ty⟩, fun _ => built fit,
    fun _ _ _ _ eq => ⟨evaluator _ _ _ _ eq, exact_result _ _ _⟩, ?_⟩
  intro x valid
  have run := realized own.1 rfl fit (valid.good.length.trans width)
  exact ⟨run, check_iff.mpr ⟨rfl, rfl, rfl, valid, rfl, rfl, run.2.2.1, rfl, rfl, rfl, rfl⟩⟩

/-- Universal copy soundness over the actual source heap and all
valid returning machine runs. No assumption on the old filler. -/
theorem all_exits {site : Option Site} {b : Bound p site} {mem : Memory} {v w : Registers}
    {x old : Sierra.Value} {ptr : Felt} {n : Nat}
    (e : Evidence p d ctx b q) (typed : q.ty.Valid x)
    (pos : Placed q.access v.pc v.ap v.fp ptr.val) (read : (pointer q.access).read mem v = some ptr)
    (setting : (fragment q.access).Setting Sierra.storeLocal (refs q.access) mem v [old,x])
    (run : RunIn mem (InRange v.pc (fragment q.access).size) n v w)
    (exit : ¬ InRange v.pc (fragment q.access).size w.pc) :
    check Math.LocalStore.version q ptr [(q.key.item.wrapper,old),(q.key.item.ty,x)]
      (result q.key.item.ty x) v w n ∧
    Block mem (v.fp+q.key.slot) q.access.width x ∧ Block mem ptr.val q.access.width x ∧
    (Sierra.unbox q.access.width mem).rel 0 [[ptr]] [x] ∧
    (fragment q.access).Outcome Sierra.storeLocal mem v w n [old,x] 0 [x] := by
  have fit := e.1.2.2.2.2.2.1
  obtain ⟨equal, regs, out⟩ := exited fit setting run exit
  obtain ⟨dst, src, opened, _⟩ := simultaneous fit pos read setting run exit
  exact ⟨decide_eq_true ⟨rfl, rfl, rfl, typed, equal, rfl, pos, regs⟩, dst, src, opened, out⟩

end HairyCairoChecker.Math.LocalBox
