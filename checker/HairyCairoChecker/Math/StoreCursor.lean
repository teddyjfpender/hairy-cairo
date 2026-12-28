import HairyCairoChecker.Math.CursorOrigin
import HairyCairoChecker.Math.LocalStore

/-! # Materializing a one-cell linear builtin cursor

The store consumes one typed cursor and supplies one replacement. The
input is traced to a matching parameter and the next use is checked.
The address must be admissible. This rule grants no permission to create
a cursor, use a builtin or infer the correctness of an earlier producer.
-/

namespace HairyCairoChecker.Math.StoreCursor

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm V1
open HairyCairoSpec.Math.StoreCursor MathStoreCursor

private def slot (c : CellRef) : Slot :=
  match c.register with
  | .ap => .stack c.offset
  | .fp => .frame c.offset

private def parse : RefExpr → Option Access
  | [.deref c] => some (.cell (slot c))
  | [.binOp .add c (.imm k)] => if 0 ≤ k then some (.literal (slot c) k.toNat) else none
  | [.binOp .add ⟨.fp,f⟩ (.deref ⟨.ap,i⟩)] => some (.indexed f i)
  | _ => none

private def invocation (p : V1.Sierra) (i : Nat) : Option (Nat × Nat × Nat) := do
  let .invoke lf [x] [⟨none, [y]⟩] ← p.stmts[i]? | none
  return (lf,x,y)

/-- Every recognized cursor goes through its own receipt-bound rule.
A rejected specialization cannot fall back to a generic one-cell store. -/
def applies (p : V1.Sierra) (d : V1.Decl) : Bool :=
  d.generic == "store_temp" &&
    ((Frame.argument d).bind (fun id => p.types.lookup id)).any (fun k => names.contains k.generic)

private def candidate (p : V1.Sierra) (d : V1.Decl) (s : Site) (r : Report) :
    Option Instance := do
  let (lf,x,y) ← invocation p s.index
  let ty ← Frame.argument d
  let k ← p.types.lookup ty
  guard (names.contains k.generic)
  return ⟨lf, ty, k.generic, x, y, ← parse (← LocalStore.binding r s.index x)⟩

/-- The type, its exact layout and permissions, and this unique concrete
store specialization. Matching only the number of cells is insufficient. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (q : Instance) : Prop :=
  d.generic = "store_temp" ∧ Frame.argument d = some q.ty ∧
    q.kind ∈ names ∧ q.ty < 2^64 ∧ q.libfunc < 2^64 ∧
    (p.types.lookup q.ty).map (fun k => (k.generic, k.args.length)) = some (q.kind,0) ∧
    (p.types.filter fun (j,k) => j == q.ty || k.generic == q.kind).map Prod.fst = [q.ty] ∧
    p.sizes.lookup q.ty = some ⟨1,true⟩ ∧
    p.declared.filter (·.1 == q.ty) = [(q.ty, [true,false,false,false])] ∧
    (p.libfuncs.lookup q.libfunc).map (fun k => (k.generic, Frame.argument k)) =
      some ("store_temp", some q.ty) ∧
    (p.libfuncs.filter fun (j,k) => j == q.libfunc ||
      (k.generic == "store_temp" && Frame.argument k == some q.ty)).map Prod.fst = [q.libfunc]

instance (p : V1.Sierra) (d : V1.Decl) (q : Instance) : Decidable (Declared p d q) := by
  unfold Declared
  infer_instance

private def occurrences (r : Report) (i id : Nat) : List RefExpr :=
  ((envAt r.envs i).getD []).filterMap fun (x, ref) => if x = id then some ref else none

/-- Consume one argument, introduce one result, and follow that result
to the first matching use, including the case where the name is reused. -/
def Live (p : V1.Sierra) (s : Site) (r : Report) (q : Instance) : Prop :=
  invocation p s.index = some (q.libfunc,q.input,q.output) ∧
    s.args = [q.input] ∧ s.branches.map (fun b => (b.target, b.results)) = [(none,[q.output])] ∧
    Messages.owner p s.index = Messages.owner p (s.index+1) ∧
    occurrences r s.index q.input = refs q.access ∧
    occurrences r (s.index+1) q.output = [stackRef 1] ∧
    (q.input = q.output ∨
      (occurrences r s.index q.output = [] ∧ occurrences r (s.index+1) q.input = [])) ∧
    (findUse p s.cert r q p.stmts.size (s.index+1)).isSome

instance (p : V1.Sierra) (s : Site) (r : Report) (q : Instance) : Decidable (Live p s r q) := by
  unfold Live
  infer_instance

/-- Reconstruct the precise physical fragment, including the immediate
word in signed form, branch, AP change, outputs and absence of hints. -/
def Placed (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report)
    (q : Instance) : Prop :=
  Fits q.access ∧ p.implFor d ctx = some .storeTemp ∧
    ((envAt r.envs s.index).bind fun e => Refine.Env.get e s.args) = some (refs q.access) ∧
    s.Fallthrough p .storeTemp 1 (width q.access) (some 1) [stackRef 1] ∧
    ctx.outs = [[stackRef 1]] ∧
    s.image.slice s.pc (width q.access) = wordsOf [instruction q.access] ∧
    (ctx.code ()).take (width q.access) = wordsOf [instruction q.access] ∧
    s.image.hintsIn s.pc (s.pc + width q.access) = []

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report) (q : Instance) :
    Decidable (Placed p d ctx s r q) := by
  unfold Placed
  infer_instance

/-- Include all original artifacts and the exact complete kernel report. -/
abbrev scope {p : V1.Sierra} {site : Option Site} (b : LocalStore.Bound p site) (q : Instance) :
    Origin.Scope := ⟨p, b.site, b.md, b.checked.val, q⟩

/-- All incoming branches must support the same rooted nominal provenance. -/
abbrev Provenance {p : V1.Sierra} {site : Option Site} (b : LocalStore.Bound p site) (q : Instance) :=
  Origin.Verified (scope b q) (Origin.candidate (scope b q))

/-- A complete kernel receipt is mandatory for this specialization. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : LocalStore.Bound p site) :
    Option {q // Declared p d q ∧ Live p b.site b.checked.val q ∧
      Placed p d ctx b.site b.checked.val q ∧ Provenance b q} := do
  let q ← candidate p d b.site b.checked.val
  if h : Declared p d q ∧ Live p b.site b.checked.val q ∧
      Placed p d ctx b.site b.checked.val q ∧ Provenance b q
  then return ⟨q, h⟩ else none

/-- Receipt-bound rules version. The declaration-only stack rule keeps
`hc-math/store/v1`, so the two kinds of evidence stay apart in every report. -/
def version := "hc-math/cursor-store/v1"

/-- Nominal and value-level assertion, with the exact replacement,
write, branch and register transition. The caller supplies natural operands. -/
def check (rules : String) (q : Instance) (b d : Nat) (xs : List (Math.Store.Packet Felt))
    (out : Math.Store.Effect Felt) (v w : Registers) (n : Nat) : Bool :=
  decide (rules = version ∧ q.kind ∈ names ∧ Fits q.access ∧ Admitted q.access b d ∧
    xs = [(q.ty,[Felt.ofNat' (b+d)])] ∧
    Math.Store.run ⟨q.ty,1,true,false⟩ xs = some out ∧
    (w.pc,w.ap,w.fp,n) = (v.pc + width q.access,v.ap+1,v.fp,1))

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {s : Site} {r : Report} {q : Instance}

theorem check_iff {rules : String} {b delta n : Nat} {xs : List (Math.Store.Packet Felt)}
    {out : Math.Store.Effect Felt} {v w : Registers} :
    check rules q b delta xs out v w n ↔
      rules = version ∧ q.kind ∈ names ∧ Fits q.access ∧ Admitted q.access b delta ∧
      xs = [(q.ty,[Felt.ofNat' (b+delta)])] ∧ out = MathStore.answer q.ty [Felt.ofNat' (b+delta)] ∧
      w.pc = v.pc + width q.access ∧ w.ap = v.ap+1 ∧ w.fp = v.fp ∧ n = 1 := by
  simp only [check, decide_eq_true_eq, Prod.mk.injEq]
  by_cases hx : xs = [(q.ty,[Felt.ofNat' (b+delta)])]
  · rw [hx]
    simp [Math.Store.run, Math.Store.Legal, MathStore.answer, eq_comm]
  · simp [hx]

/-- Recover the permission vector and exact nominal declaration.
Additional declarations with the same builtin name cannot alias it. -/
theorem nominal (h : Declared p d q) :
    d.generic = "store_temp" ∧ Frame.argument d = some q.ty ∧
    q.kind ∈ ["System", "SegmentArena", "Poseidon", "Pedersen", "Bitwise", "RangeCheck96",
      "AddMod", "MulMod", "EcOp"] ∧
    p.types.lookup q.ty = some ⟨q.kind,[]⟩ ∧ p.sizes.lookup q.ty = some ⟨1,true⟩ ∧
    p.declared.filter (·.1 == q.ty) = [(q.ty, [true,false,false,false])] ∧
    ∀ j k, (j,k) ∈ p.types → k.generic = q.kind → j = q.ty := by
  obtain ⟨op, arg, kind, _, _, ty, distinct, size, flags, _⟩ := h
  obtain ⟨⟨name, args⟩, found, eq⟩ := Option.map_eq_some_iff.mp ty
  obtain ⟨hName, hArgs⟩ := Prod.mk.inj eq
  have key : name = q.kind := hName
  have empty : args = [] := List.length_eq_zero_iff.mp hArgs
  rw [key, empty] at found
  refine ⟨op, arg, kind, found, size, flags, ?_⟩
  intro j k mem same
  have matching : j ∈ (p.types.filter fun (i,t) => i == q.ty || t.generic == q.kind).map Prod.fst :=
    List.mem_map.mpr ⟨(j,k), List.mem_filter.mpr ⟨mem, by simp [same]⟩, rfl⟩
  rw [distinct] at matching
  exact List.mem_singleton.mp matching

theorem consumed (h : Live p s r q) :
    ∃ j, Path p s.cert r q (s.index+1) j ∧
      ∃ xs, consumer p q j = some xs ∧ xs.count q.output = 1 := by
  obtain ⟨j, found⟩ := Option.isSome_iff_exists.mp h.2.2.2.2.2.2.2
  exact ⟨j, reaches found⟩

theorem compiled {lf : Nat} {md : Meta}
    (h : Placed p d (implCtx md s.image s.cert s.index) s r q)
    (inv : p.stmts[s.index]? = some (.invoke lf s.args s.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    compAt p s.image s.cert md r.envs s.index = some (fragment q.access) := by
  refine LocalStore.from_env (inst := .storeTemp) (brs := s.branches) ?_ h.2.2.1
    (fun _ => built h.1)
  simp only [instAt, inv, decl, h.2.1, Option.map_some]

/-- The independent natural result and the actual evaluator agree on
every admissible assignment, with a verified witness for the same access. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (receipt : LocalStore.Bound p site) (q : Instance) : Prop :=
  Declared p d q ∧ Live p receipt.site receipt.checked.val q ∧
    Placed p d ctx receipt.site receipt.checked.val q ∧
    Provenance receipt q ∧ Origin.FromEntry (scope receipt q) receipt.site.index q.input ∧
    (∃ j, Path p receipt.site.cert receipt.checked.val q (receipt.site.index+1) j ∧
      ∃ xs, consumer p q j = some xs ∧ xs.count q.output = 1) ∧
    (∃ b delta, Admitted q.access b delta) ∧
    (∀ target, Impl.storeTemp.build target (refs q.access) = some (fragment q.access)) ∧
    ∀ b delta, Admitted q.access b delta →
      let x := Felt.ofNat' (b+delta)
      let e := MathStore.answer q.ty [x]
      Math.Store.run ⟨q.ty,1,true,false⟩ [(q.ty,[b+delta])] =
        some ⟨0,[(q.ty,[b+delta])],[b+delta],1,1⟩ ∧
      (∀ R fresh, (Impl.storeTemp.sem R).pre [[x]] ∧
        Executable.run R fresh .storeTemp [[x]] = some (0,[[x]]) ∧
        ∀ branch ys, (Impl.storeTemp.sem R).rel branch [[x]] ys ↔
          branch = e.branch ∧ ys = e.outputs.map Prod.snd) ∧
      Realized q.ty q.access b delta ∧
      check version q b delta [(q.ty,[x])] e start (finish q.access) 1

theorem complete {site : Option Site} {receipt : LocalStore.Bound p site}
    (h : Declared p d q ∧ Live p receipt.site receipt.checked.val q ∧
      Placed p d ctx receipt.site receipt.checked.val q ∧ Provenance receipt q) :
    Evidence p d ctx receipt q := by
  obtain ⟨decl, use, placed, prev⟩ := h
  refine ⟨decl, use, placed, prev, Origin.rooted prev prev.1 prev.2.1, consumed use,
    inhabited placed.1, fun _ => built placed.1,
    fun b delta legal => ⟨(materialize legal ..).mpr ⟨legal.1, rfl⟩,
      fun _ _ => ⟨⟨_,rfl⟩, rfl, fun _ _ => MathStore.relation_iff q.ty ..⟩,
      realized q.ty placed.1 legal, ?_⟩⟩
  exact check_iff.mpr ⟨rfl, decl.2.2.1, placed.1, legal, rfl, rfl, Nat.zero_add _ |>.symm,
    rfl, rfl, rfl⟩

/-- Recover the exact entry parameter and its one-cell physical reference.
The variable name and address may have changed along the checked path. -/
theorem input_parameter {site : Option Site} {receipt : LocalStore.Bound p site}
    (ev : Evidence p d ctx receipt q) :
    ∃ f rs x e, (f,rs) ∈ p.funcs.zip receipt.site.cert.params ∧
      f.entry = Messages.owner p receipt.site.index ∧ (x,q.ty) ∈ f.params ∧
      rs[(f.params.map Prod.fst).idxOf x]? = some [e] ∧
      LocalStore.binding receipt.checked.val f.entry x = some [e] :=
  Origin.parameter ev.2.2.2.2.1

/-- On arbitrary actual memory, a legal assignment to the raw operands
fixes the full output and the cell at the old AP on every exiting run. -/
theorem all_exits {site : Option Site} {receipt : LocalStore.Bound p site} {mem : Memory}
    {v w : Registers} {n b delta : Nat} {x : Felt}
    (ev : Evidence p d ctx receipt q) (legal : Admitted q.access b delta)
    (reads : Reads q.access mem v b delta)
    (pre : (fragment q.access).Setting Sierra.identity (refs q.access) mem v [[x]])
    (run : RunIn mem (InRange v.pc (fragment q.access).size) n v w)
    (exit : ¬ InRange v.pc (fragment q.access).size w.pc) :
    x.val = b+delta ∧ mem v.ap = some x ∧
      MathStore.Corresponds (fragment q.access) mem v w n [x] (MathStore.answer q.ty [x]) ∧
      check version q b delta [(q.ty,[x])] (MathStore.answer q.ty [x]) v w n := by
  have equal := Option.some.inj (pre.inputs.symm.trans (evaluate legal reads))
  simp only [List.cons.injEq] at equal
  have fit := ev.2.2.1.1
  obtain ⟨out, regs, atAP⟩ := MathStoreCursor.all_exits q.ty fit pre run exit
  have hx : x = Felt.ofNat' (b+delta) := equal.1.1
  subst x
  exact ⟨MathStoreCursor.exact_address legal, atAP, out, decide_eq_true
    ⟨rfl, ev.1.2.2.1, fit, legal, rfl, by simp [Math.Store.run, Math.Store.Legal, MathStore.answer], regs⟩⟩

end HairyCairoChecker.Math.StoreCursor
