import HairyCairoChecker.Math.LocalSource

/-! # One-cell initialization at the actual checked stack reference

This rule requires a complete verified environment. A matching operation
name, certificate claim, or layout in isolation cannot authorize a store.
-/

namespace HairyCairoChecker.Math.LocalStore

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm
open HairyCairoSpec.Math.LocalStore MathLocalStore TypedFlow V1

/-- The nominal cell type, source and destination bound together. -/
structure Instance where
  /-- Owning frame and allocation position. -/
  key : Token
  /-- Exact source definition. -/
  source : Source
  /-- Depth of the source below AP. -/
  depth : Nat
  /-- Ordinary semantic domain of the stored operand. -/
  ty : Ty

/-- Both offsets and the frame size used in the machine proof. -/
def Instance.access (q : Instance) : Access :=
  ⟨Math.Frame.size q.key.plan.slots, q.key.slot, q.depth⟩

/-- Find the owner's allocation by the actual token argument. The caller
must still prove the frame and every use of the resulting token. -/
def allocationFor (p : V1.Sierra) (s : Site) (v : Nat) : Option Token := do
  let u ← Frame.containing p s
  let i := u.slots.findIdx (fun a => a.result == v)
  if hi : i < u.slots.length then some ⟨u, ⟨i, hi⟩, s.index⟩ else none

private def candidate (p : V1.Sierra) (s : Site) (r : Report) : Option Instance := do
  let [v, x] := s.args | none
  let [.deref ⟨.ap, off⟩] ← binding r s.index x | none
  let k ← allocationFor p s v
  return ⟨k, ← sourceFor p k x, (-off).toNat, ← Automatic.domain p k.item.ty⟩

/-- Full frame, nominal operand, current token and branch accounting. -/
def Ready (p : V1.Sierra) (d : V1.Decl) (s : Site) (r : Report) (q : Instance) : Prop :=
  d.generic = "store_local" ∧ Frame.argument d = some q.key.item.ty ∧
    q.key.store = s.index ∧ q.key.item.width = 1 ∧ q.key.item.result ≠ q.source.var ∧
    s.args = [q.key.item.result, q.source.var] ∧ Fits q.access ∧
    Automatic.domain p q.key.item.ty = some q.ty ∧ q.ty.cells.length = 1 ∧
    Store.checkedTree p 64 4096 q.key.item.ty ∧
    Frame.Certified p s q.key.plan ∧ Balanced p r q.key ∧
    Provenance p s.cert r q.key q.source

instance (p : V1.Sierra) (d : V1.Decl) (s : Site) (r : Report) (q : Instance) :
    Decidable (Ready p d s r q) := by
  unfold Ready
  infer_instance

/-- The actual two input references and destination, and the single
unhinted instruction, at the exact certified word position. -/
def PlacedAt (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report)
    (q : Instance) : Prop :=
  p.implFor d ctx = some .storeLocal ∧
    ((envAt r.envs s.index).bind fun e => Refine.Env.get e s.args) = some (refs q.access) ∧
    s.Fallthrough p .storeLocal 2 1 (some 0) [localCells q.key.slot 1] ∧
    ctx.outs = [[localCells q.key.slot 1]] ∧
    s.image.slice s.pc 1 = wordsOf (fragment q.access).code ∧
    (ctx.code ()).take 1 = wordsOf (fragment q.access).code ∧
    s.image.hintsIn s.pc (s.pc+1) = []

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report) (q : Instance) :
    Decidable (PlacedAt p d ctx s r q) := by
  unfold PlacedAt
  infer_instance

/-- Failed declarations, paths or references yield no coverage. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : Bound p site) :
    Option {q // Ready p d b.site b.checked.val q ∧ PlacedAt p d ctx b.site b.checked.val q} := do
  let q ← candidate p b.site b.checked.val
  if h : Ready p d b.site b.checked.val q ∧ PlacedAt p d ctx b.site b.checked.val q then
    return ⟨q, h⟩
  else none

/-- Check a physical execution claim. The evaluator ignores the filler
but the immutable memory of a successful machine run enforces equality. -/
def check (rules : String) (q : Instance) (xs : List (Nat × Sierra.Value))
    (a : Nat × List (Nat × Sierra.Value)) (s t : Registers) (n : Nat) : Bool :=
  match xs with
  | [(u,[old]), (id,[x])] =>
    decide (rules = version ∧ u = q.key.item.wrapper ∧ id = q.key.item.ty ∧ q.ty.Valid [x] ∧
      old = x ∧ a = result id x ∧ Placed q.access s.pc s.ap s.fp ∧
      (t.pc, t.ap, t.fp, n) = transfer s.pc s.ap s.fp)
  | _ => false

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {s : Site} {r : Report} {q : Instance}

theorem check_iff {rules : String} {u id : Nat} {old x : Felt}
    {a : Nat × List (Nat × Sierra.Value)} {v w : Registers} {n : Nat} :
    check rules q [(u,[old]), (id,[x])] a v w n ↔ rules = version ∧ u = q.key.item.wrapper ∧
      id = q.key.item.ty ∧ q.ty.Valid [x] ∧ old = x ∧ a = (0, [(id, [x])]) ∧
      Placed q.access v.pc v.ap v.fp ∧ w.pc = v.pc+1 ∧ w.ap = v.ap ∧ w.fp = v.fp ∧ n = 1 := by
  simp [check, result, transfer]

theorem inhabited (ok : Ready p d s r q) : ∃ x : Felt, q.ty.Valid [x] := by
  obtain ⟨_, _, _, _, _, _, _, _, width, _⟩ := ok
  obtain ⟨v, h⟩ := Store.inhabited ⟨q.key.item.ty, q.ty⟩
  have len : v.length = 1 := h.good.length.trans width
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  exact ⟨x, h⟩

theorem owner (h : Ready p d s r q) :
    Frame.Certified p s q.key.plan ∧ Balanced p r q.key ∧
    Provenance p s.cert r q.key q.source ∧
    Math.Frame.offset q.key.plan.slots q.key.index.val + 1 ≤ q.access.frame := by
  obtain ⟨_, _, _, width, _, _, _, _, _, _, auth, balance, source⟩ := h
  have bound := Math.Frame.inside q.key.index.isLt
  change _ + q.key.item.width ≤ _ at bound
  rw [width] at bound
  exact ⟨auth, balance, source, bound⟩

/-- Reconstruct the original allocation, exact token and input names,
and the declared semantic domain from the store evidence. -/
theorem identity (h : Ready p d s r q) :
    let k := q.key
    let i := k.plan.start+k.index.val
    d.generic = "store_local" ∧ Frame.argument d = some k.item.ty ∧ k.store = s.index ∧
    k.item.width = 1 ∧ k.item.result ≠ q.source.var ∧ s.args = [k.item.result, q.source.var] ∧
    Automatic.domain p k.item.ty = some q.ty ∧ Store.checkedTree p 64 4096 k.item.ty ∧
    binding r s.index k.item.result = some (localCells k.slot 1) ∧
    ∃ lf args brs alloc, p.stmts[i]? = some (.invoke lf args brs) ∧
      p.libfuncs.lookup lf = some alloc ∧
      Frame.Allocated p alloc (implCtx {} s.image s.cert i) ⟨s.image, s.cert, i, args, brs⟩
        k.item k.slot := by
  obtain ⟨name, ty, here, width, diff, args, _, dom, _, tree, auth, balance, _⟩ := h
  have ref := token_reference balance balance.1 balance.2.2.1
  rw [here, width] at ref
  exact ⟨name, ty, here, width, diff, args, dom, tree, ref,
    Frame.allocation_at auth q.key.index.val q.key.index.isLt⟩

/-- The named store consumes exactly one occurrence of this allocation.
No successor can still own its uninitialized token. -/
theorem spent {lf : Nat} (h : Ready p d s r q)
    (inv : p.stmts[s.index]? = some (.invoke lf s.args s.branches)) :
    uses p q.key s.index = 1 ∧ ∀ j, Edge p s.index j → live r q.key j = false := by
  obtain ⟨_, _, here, _, distinct, args, _, _, _, _, _, bal, _⟩ := h
  have count : uses p q.key s.index = 1 := by
    simp [uses, inv, args, Ne.symm distinct]
  refine ⟨count, fun j step => ?_⟩
  have own := bal.1
  rw [here] at own
  have eq := (edge_balance bal own step).2
  rw [count] at eq
  have active := bal.2.2.1
  rw [here] at active
  rw [active] at eq
  cases next : live r q.key j <;> simp_all only [Bool.toNat_true, Nat.reduceAdd, Nat.reduceEqDiff]

/-- Recover the physical operands and exact signed instruction word. -/
theorem physical (ok : PlacedAt p d ctx s r q) :
    s.Fallthrough p .storeLocal 2 1 (some 0) [localCells q.key.slot 1] ∧
    ctx.outs = [[localCells q.key.slot 1]] ∧
    s.image.slice s.pc 1 = wordsOf [instruction q.access] ∧
    (ctx.code ()).take 1 = wordsOf [instruction q.access] ∧
    s.image.hintsIn s.pc (s.pc+1) = [] := ok.2.2

/-- Recover the actual kernel fragment independently of the source form. -/
theorem from_env {md : Meta} {inst : Impl} {args : List Nat} {brs : List SBranch}
    {ins : List RefExpr} {code : Compiled}
    (atSite : instAt p s.image s.cert md s.index = some (inst, args, brs))
    (operands : ((envAt r.envs s.index).bind fun e => Refine.Env.get e args) = some ins)
    (build : ∀ target, inst.build target ins = some code) :
    compAt p s.image s.cert md r.envs s.index = some code := by
  obtain ⟨env, found, refsOk⟩ := Option.bind_eq_some_iff.mp operands
  simp only [compAt, atSite, Option.bind_eq_bind, Option.bind_some, found, refsOk, build]

/-- A matching claim uses the implementation and references chosen at
this exact index by the kernel, including the source operand. -/
theorem compiled {lf : Nat} {md : Meta} (ok : Ready p d s r q)
    (checked : PlacedAt p d (implCtx md s.image s.cert s.index) s r q)
    (inv : p.stmts[s.index]? = some (.invoke lf s.args s.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    compAt p s.image s.cert md r.envs s.index = some (fragment q.access) := by
  refine from_env (inst := .storeLocal) (brs := s.branches) ?_ checked.2.1
    (fun _ => built ok.2.2.2.2.2.2.1)
  simp only [instAt, inv, decl, checked.1, Option.map_some]

/-- Successful operation coverage keeps its complete verifier receipt. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : Bound p site) (q : Instance) : Prop :=
  Ready p d b.site b.checked.val q ∧ PlacedAt p d ctx b.site b.checked.val q ∧
    (∃ x : Felt, q.ty.Valid [x]) ∧
    (∀ target, Impl.storeLocal.build target (refs q.access) = some (fragment q.access)) ∧
    (∀ R fresh old x, Executable.run R fresh .storeLocal [[old],[x]] = some (0,[[x]]) ∧
      ∀ branch ys, (Impl.storeLocal.sem R).rel branch [[old],[x]] ys ↔
        (branch, ys.map fun v => (q.key.item.ty, v)) = result q.key.item.ty x) ∧
    ∀ x : Felt, q.ty.Valid [x] →
      Realized q.key.plan.slots q.access x ∧
      check version q [(q.key.item.wrapper,[x]), (q.key.item.ty,[x])] (result q.key.item.ty x)
        (start q.access) {(start q.access) with pc := 3} 1

theorem complete {site : Option Site} {b : Bound p site}
    (ok : Ready p d b.site b.checked.val q) (placedAt : PlacedAt p d ctx b.site b.checked.val q) :
    Evidence p d ctx b q := by
  have fit := ok.2.2.2.2.2.2.1
  refine ⟨ok, placedAt, inhabited ok, fun _ => built fit, fun _ _ _ _ =>
    ⟨rfl, exact_result _ _ _⟩, fun x typed => ⟨realized (owner ok).1.1 rfl fit x, ?_⟩⟩
  exact check_iff.mpr ⟨rfl, rfl, rfl, typed, rfl, rfl, placed fit, rfl, rfl, rfl, rfl⟩

/-- Every exit in the admitted domain is a checked execution with the
same nominal result and actual source and destination cells. -/
theorem all_exits {site : Option Site} {b : Bound p site} {mem : Memory} {v w : Registers}
    {old x : Felt} {n : Nat} (e : Evidence p d ctx b q) (typed : q.ty.Valid [x])
    (pos : Placed q.access v.pc v.ap v.fp)
    (setting : (fragment q.access).Setting Sierra.storeLocal (refs q.access) mem v [[old],[x]])
    (run : RunIn mem (InRange v.pc (fragment q.access).size) n v w)
    (exit : ¬ InRange v.pc (fragment q.access).size w.pc) :
    check version q [(q.key.item.wrapper,[old]), (q.key.item.ty,[x])] (result q.key.item.ty x) v w n ∧
    mem (v.fp+q.key.slot) = some x ∧ mem (v.ap-q.depth) = some x ∧
    (fragment q.access).Outcome Sierra.storeLocal mem v w n [[old],[x]] 0 [[x]] := by
  have fit := e.1.2.2.2.2.2.2.1
  obtain ⟨equal, regs, out⟩ := exited fit setting run exit
  obtain ⟨_, dst, src⟩ := stored fit pos setting run exit
  exact ⟨decide_eq_true ⟨rfl, rfl, rfl, typed, equal, rfl, pos, regs⟩, dst, src, out⟩

end HairyCairoChecker.Math.LocalStore
