import HairyCairoChecker.Math.Redeposit
import HairyCairoSpec.Refine.MathGasRead

/-! # Checked read-only gas observations

The implicit token belongs to a checked linear flow. Its ordinary u128
projection cannot become a second gas token. Unspent gas uses the actual
wallet solved at this statement. Runtime builtin prices remain outside
the scope of this constant-reserve proof.
-/

namespace HairyCairoChecker.Math.GasRead

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine V1
open HairyCairoSpec.Math.GasRead MathGasRead
open Redeposit (Pricing Bound)
open MathRedeposit (refs Placed start start_placed)
open TypedFlow (scalar Typed Cell)

/-- The exact nominal and physical specialization. -/
structure Instance where
  /-- Unique gas type. -/
  gas : Nat
  /-- Unique u128 type. -/
  word : Nat
  /-- Query and any reserve. -/
  op : Op
  /-- Direct input reference. -/
  cell : CellRef
  /-- Variable holding the incoming token. -/
  input : Nat
  /-- Variable holding the returned token. -/
  token : Nat
  /-- Ordinary observation. -/
  value : Nat

/-- The nominal operation determines the builder. -/
def impl : Op → Impl
  | .available => .dup
  | .unspent n => .unspentGas n

/-- Only an unspent-gas read takes a reserve. -/
def amount : Op → Option Nat
  | .available => none
  | .unspent n => some n

/-- Exact typed rule signature, not inferred from field-value equality. -/
def signature (p : V1.Sierra) (d : V1.Decl) (op : Op) : Bool :=
  (Automatic.ruleFor p d (impl op)).any fun u =>
    decide (u.inputs = [scalar .gas] ∧ u.outputs = [[scalar .gas, scalar (.word 128)]])

/-- Require an uncharged edge and the exact token usage entry for the query. -/
def Indexed {p : V1.Sierra} {md : Meta} (a : Pricing p md) (i : Nat) (op : Op) : Prop :=
  md.usages.lookup i = none ∧ md.gas.lookup i = amount op ∧
    match op with
    | .available => a.table.usages.lookup i = none ∧
        a.settlement.graph[i]? = some (some [(i+1,.regular 0)])
    | .unspent n => a.table.usages.lookup i = some (List.replicate 7 0) ∧
        a.settlement.graph[i]? = some (some [(i+1,.unspent 0)]) ∧
        a.settlement.solution.amount i = (n : Int)

instance {p : V1.Sierra} {md : Meta} (a : Pricing p md) (i : Nat) (op : Op) :
    Decidable (Indexed a i op) := by
  cases op <;> unfold Indexed <;> infer_instance

/-- A visible reserve is the actual wallet value. No cost table or
certificate can choose the observation independently of funding. -/
theorem paid {p : V1.Sierra} {md : Meta} {a : Pricing p md} {i n : Nat}
    (ok : Indexed a i (.unspent n)) :
    a.settlement.solution.reserve i = (n : Int) := by
  obtain ⟨_,_,_,edge,credit⟩ := ok
  have here := (Array.getElem?_eq_some_iff.mp edge).choose
  have funded := HairyCairoChecker.Gas.solve_funded a.settlement.solved
  have eq := (HairyCairoSpec.Gas.funded.edge funded here edge (List.mem_singleton_self _)).1
  simp only [HairyCairoSpec.Gas.priced,beq_iff_eq,credit] at eq
  exact eq.symm

/-- The observation has an unrestricted u128 domain, distinct from gas. -/
def wordId (p : V1.Sierra) : Option Nat := do
  let id ← Automatic.uniqueType p "u128" typeArg []
  guard (Automatic.domain p id == some (scalar (.word 128)) && Automatic.propertiesMatch p id)
  return id

/-- Bind the nominal input and outputs, typed rule, pricing scope,
and the exact live references on both sides of the read. -/
def PlacedAt (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report)
    (q : Instance) : Prop :=
  d.generic = q.op.name ∧ d.args.length = 0 ∧ Automatic.gasId p = some q.gas ∧
    wordId p = some q.word ∧ q.gas ≠ q.word ∧ q.token ≠ q.value ∧
    Fits q.op ∧ MathRedeposit.Fits q.cell ∧ ctx.gas = amount q.op ∧ ctx.tokens = [] ∧
    p.implFor d ctx = some (impl q.op) ∧ signature p d q.op ∧
    s.args = [q.input] ∧ s.branches.map (fun b => (b.target,b.results)) = [(none,[q.token,q.value])] ∧
    ((envAt r.envs s.index).bind fun e => Refine.Env.get e s.args) = some (refs q.cell) ∧
    ((envAt r.envs (s.index+1)).bind fun e => Refine.Env.get e [q.token,q.value]) =
      some (output q.cell q.op) ∧
    s.Fallthrough p (impl q.op) 1 0 (some 0) (output q.cell q.op) ∧
    ctx.outs = [output q.cell q.op] ∧
    ((s.index,.gas_metadata) ∈ r.uses ↔ (amount q.op).isSome) ∧
    GasFlow.checked p r s.index q.gas q.input q.token

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report) (q : Instance) :
    Decidable (PlacedAt p d ctx s r q) := by
  unfold PlacedAt
  infer_instance

/-- The two implementations and the funded graph coincide. -/
def Ready (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : Bound p site) (q : Instance) :=
  Indexed b.pricing b.env.site.index q.op ∧ PlacedAt p d ctx b.env.site b.env.checked.val q ∧
    p.implFor d (metaCtx b.env.md b.env.site.index) = some (impl q.op)

/-- A receipt for this exact statement, unique token and solved reserve. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site} (b : Bound p site) :
    Option {q // Ready p d ctx b q} := do
  let gas ← Automatic.gasId p
  let word ← wordId p
  let [x] := b.env.site.args | none
  let [⟨none,[y,z]⟩] := b.env.site.branches | none
  let [.deref cell] ← LocalStore.binding b.env.checked.val b.env.site.index x | none
  let op := (ctx.gas.map Op.unspent).getD .available
  let q : Instance := ⟨gas,word,op,cell,x,y,z⟩
  if h : Indexed b.pricing b.env.site.index q.op ∧ PlacedAt p d ctx b.env.site b.env.checked.val q ∧
      p.implFor d (metaCtx b.env.md b.env.site.index) = some (impl q.op) then
    return ⟨q,h⟩
  else none

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {s : Site} {r : Report}
  {q : Instance} {op : Op} {site : Option Site} {b : Bound p site}

private theorem builds (op : Op) (cell : CellRef) (target : Int) :
    (impl op).build target (refs cell) = some (fragment cell op) := by
  cases op <;> rfl

/-- Kernel compilation, without replacement of the replayed cell. -/
theorem compiled {lf : Nat} {md : Meta}
    (checked : PlacedAt p d (implCtx md s.image s.cert s.index) s r q)
    (inv : p.stmts[s.index]? = some (.invoke lf s.args s.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    compAt p s.image s.cert md r.envs s.index = some (fragment q.cell q.op) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,selected,_,_,_,operands,_⟩ := checked
  refine LocalStore.from_env (inst := impl q.op) (brs := s.branches) ?_ operands
    (builds q.op q.cell)
  simp only [instAt,inv,decl,selected,Option.map_some]

/-- Independent Sierra interpretation of this nominal read. -/
theorem source {lf : Nat} {md : Meta}
    (checked : PlacedAt p d ctx s r q)
    (selected : p.implFor d (metaCtx md s.index) = some (impl q.op))
    (inv : p.stmts[s.index]? = some (.invoke lf s.args s.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    strictMeaning p md s.index = some (.invoke (fun _ => sem q.op)
      [q.input] [(s.index+1,[q.token,q.value])]) := by
  have src : sourceAt p md s.index = some (impl q.op,s.args,s.branches) := by
    simp only [sourceAt,inv,decl,selected,Option.bind_eq_bind,Option.bind_some,pure]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,args,brs,_⟩ := checked
  obtain ⟨⟨target,results⟩,eq,matchBr⟩ := List.map_eq_singleton_iff.mp brs
  simp only [Prod.mk.injEq] at matchBr
  simp only [strictMeaning,exportsAt,arithmeticMeaning,deferredAt,withInversion,src,
    meaning_of_sourceAt src,args,eq,matchBr.1,matchBr.2]
  cases q.op <;> rfl

/-- The actual automatic evaluator must compute both mathematically
specified cells with exactly these two output domains. -/
theorem evaluator (ok : signature p d op) (fits : Fits op) :
    ∃ u, Automatic.ruleFor p d (impl op) = some u ∧ u.inputs = [scalar .gas] ∧
      u.outputs = [[scalar .gas,scalar (.word 128)]] ∧
      ∀ g : Felt, Cell.gas.ok g → u.eval [[g]] = (0,(answer op g).outputs) := by
  obtain ⟨u,select,types⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨ins,outs⟩ := of_decide_eq_true types
  refine ⟨u,select,ins,outs,fun g h => ?_⟩
  obtain ⟨_,_,_,valid⟩ := u.valid [[g]] (ins.symm ▸ (typed fits h).1)
  have rel := (valid ⟨fun _ => none,0⟩).2.2
  have meaning : (impl op).sem ⟨fun _ => none,0⟩ = sem op := by cases op <;> rfl
  rw [meaning] at rel
  exact Prod.ext_iff.mpr (((exact_result fits h).iff ..).mp rel)

local instance (q : Op) (g y z : Nat) : Decidable (Law q g y z) := by
  unfold Law
  infer_instance

/-- Independent output validator. Check nominal identities even when
both cells contain the identical field element. -/
def check (rules : String) (q : Instance) (xs : List (Nat × Sierra.Value))
    (a : Nat × List (Nat × Sierra.Value)) (s t : Registers) (n : Nat) : Bool :=
  match xs, a with
  | [(x,[g])], (branch,[(y,[token]),(z,[value])]) =>
    decide (rules = version ∧ x = q.gas ∧ branch = 0 ∧ y = q.gas ∧ z = q.word ∧
      q.gas ≠ q.word ∧ Fits q.op ∧ Law q.op g.val token.val value.val ∧
      Placed q.cell s ∧ t = s ∧ n = 0)
  | _,_ => false

theorem check_iff {rules : String} {x y z branch : Nat} {g token value : Felt}
    {v w : Registers} {n : Nat} :
    check rules q [(x,[g])] (branch,[(y,[token]),(z,[value])]) v w n ↔
      rules = version ∧ x = q.gas ∧ branch = 0 ∧ y = q.gas ∧ z = q.word ∧
      q.gas ≠ q.word ∧ Fits q.op ∧ g.val < 2^64 ∧ token = g ∧
      value.val = observe q.op g.val ∧ Placed q.cell v ∧ w = v ∧ n = 0 := by
  by_cases fit : Fits q.op
  · simp only [check,decide_eq_true_eq,exact_read fit,Fin.val_inj,and_assoc]
  · simp [check,fit]

/-- The ordinary observation is returned in a separate group. -/
def result (q : Instance) (g : Felt) : Nat × List (Nat × Sierra.Value) :=
  (0,[(q.gas,[g]),(q.word,[Felt.ofNat' (observe q.op g.val)])])

/-- The complete local theorem at the exact program counter, including
the rule that is actually selected by the automatic typer. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : Bound p site) (q : Instance) : Prop :=
  let i := b.env.site.index
  let v := start b.env.site.pc
  Ready p d ctx b q ∧
    HairyCairoChecker.Gas.solveMeta p b.pricing.table b.pricing.digest = .ok b.env.md.gas ∧
    (∀ k, q.op = .unspent k → b.pricing.settlement.solution.reserve i = (k : Int)) ∧
    (∀ target, (impl q.op).build target (refs q.cell) = some (fragment q.cell q.op)) ∧
    ∃ u, Automatic.ruleFor p d (impl q.op) = some u ∧ u.inputs = [scalar .gas] ∧
      u.outputs = [[scalar .gas,scalar (.word 128)]] ∧
      ∀ g : Felt, Cell.gas.ok g →
        MathUnsigned.Exact (sem q.op) [[g]] (answer q.op g) ∧
        u.eval [[g]] = (0,(answer q.op g).outputs) ∧
        Typed [scalar .gas] [[g]] ∧
        Typed [scalar .gas, scalar (.word 128)] (answer q.op g).outputs ∧
        Law q.op g.val g.val (Felt.ofNat' (observe q.op g.val)).val ∧
        Realized q.cell q.op g v ∧ check version q [(q.gas,[g])] (result q g) v v 0

theorem complete (ok : Ready p d ctx b q) : Evidence p d ctx b q := by
  obtain ⟨_,_,_,_,distinct,_,fits,fit,_,_,_,sig,_,_,_,_,fall,_⟩ := ok.2.1
  obtain ⟨_,_,_,size,pc,_⟩ := fall
  have pos := start_placed (show b.env.site.pc < 2^64 from Nat.lt_of_lt_of_le pc size) fit
  obtain ⟨u,select,ins,outs,eval⟩ := evaluator sig fits
  refine ⟨ok,b.pricing.solved,fun k eq => paid (eq ▸ ok.1),builds q.op q.cell,
    u,select,ins,outs,fun g h => ?_⟩
  obtain ⟨input,output,law,_⟩ := typed fits h
  exact ⟨exact_result fits h,eval g h,input,output,law,realized pos fits h,
    check_iff.mpr ⟨rfl,rfl,rfl,rfl,rfl,distinct,fits,h,rfl,(no_wrap fits h).1,pos,rfl,rfl⟩⟩

/-- Retain all external assumptions at their original statement.
In particular an unspent query needs seven zero builtin usages. -/
theorem binding (e : Evidence p d ctx b q) :
    let i := b.env.site.index
    d.generic = q.op.name ∧ d.args = [] ∧ Automatic.gasId p = some q.gas ∧ wordId p = some q.word ∧
      q.gas ≠ q.word ∧ q.token ≠ q.value ∧ Fits q.op ∧
      b.env.md.usages.lookup i = none ∧ ctx.tokens = [] ∧ ctx.gas = amount q.op ∧
      b.env.md.gas.lookup i = amount q.op ∧
      ((i,.gas_metadata) ∈ b.env.checked.val.uses ↔ (amount q.op).isSome) ∧
      (∀ k, q.op = .unspent k → b.pricing.table.usages.lookup i = some (List.replicate 7 0) ∧
        b.pricing.settlement.solution.amount i = (k : Int) ∧
        b.pricing.settlement.solution.reserve i = (k : Int)) ∧
      ((envAt b.env.checked.val.envs (i+1)).bind fun env =>
        Refine.Env.get env [q.token,q.value]) = some (output q.cell q.op) ∧
      b.env.site.Fallthrough p (impl q.op) 1 0 (some 0) (output q.cell q.op) ∧
      ctx.outs = [output q.cell q.op] := by
  obtain ⟨indexed,⟨name,args,gas,word,distinct,separate,fit,_,credit,tokens,_,_,_,_,_,next,fall,
    outs,scope,_⟩,_⟩ := e.1
  refine ⟨name,List.length_eq_zero_iff.mp args,gas,word,distinct,separate,fit,indexed.1,tokens,
    credit,indexed.2.1,scope,fun k eq => ?_,next,fall,outs⟩
  rw [eq] at indexed
  exact ⟨indexed.2.2.1,indexed.2.2.2.2,paid indexed⟩

/-- The selected operation yields these cells and no instruction
or register change, on every actual run under its checked setup. -/
theorem all_exits {mem : Memory} {v w : Registers} {g : Felt} {n : Nat}
    (e : Evidence p d ctx b q) (h : Cell.gas.ok g)
    (setup : (fragment q.cell q.op).Setting (sem q.op) (refs q.cell) mem v [[g]])
    (run : RunIn mem (InRange v.pc (fragment q.cell q.op).size) n v w) :
    check version q [(q.gas,[g])] (result q g) v w n ∧
    evalRefs mem w (output q.cell q.op) = some (answer q.op g).outputs ∧
    (fragment q.cell q.op).Outcome (sem q.op) mem v w n [[g]] 0 (answer q.op g).outputs := by
  obtain ⟨_,_,_,_,distinct,_,fits,_⟩ := e.1.2.1
  obtain ⟨rfl,rfl,read,actual⟩ := exited fits h setup run
  exact ⟨check_iff.mpr ⟨rfl,rfl,rfl,rfl,rfl,distinct,fits,h,rfl,(no_wrap fits h).1,
    setting_placed setup,rfl,rfl⟩,read,actual⟩

/-- Neither read can increase the wallet on its checked edge. -/
theorem wallet (e : Evidence p d ctx b q) :
    let i := b.env.site.index
    let w := b.pricing.settlement.solution.reserve
    0 ≤ w (i+1) ∧ w (i+1) ≤ w i := by
  have h := e.1.1
  have funded := HairyCairoChecker.Gas.solve_funded b.pricing.settlement.solved
  have yes (x : HairyCairoSpec.Gas.BCost)
      (edge : b.pricing.settlement.graph[b.env.site.index]? = some (some [(b.env.site.index+1,x)])) :
      b.env.site.index+1 < b.pricing.settlement.graph.size := by
    have here := (Array.getElem?_eq_some_iff.mp edge).choose
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp funded).2 _ (List.mem_range.mpr here)
    rw [edge] at row
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at row
    exact row.2.1.1
  cases eq : q.op with
  | available =>
    rw [eq] at h
    have edge := h.2.2.2
    have here := (Array.getElem?_eq_some_iff.mp edge).choose
    have step := (HairyCairoSpec.Gas.funded.edge funded here edge (List.mem_singleton_self _)).2
    exact ⟨HairyCairoSpec.Gas.funded.statement funded (yes _ edge),by
      simpa [HairyCairoSpec.Gas.net,HairyCairoSpec.Gas.fee,HairyCairoSpec.Gas.transfer] using step⟩
  | unspent n =>
    rw [eq] at h
    have edge := h.2.2.2.1
    have here := (Array.getElem?_eq_some_iff.mp edge).choose
    have step := (HairyCairoSpec.Gas.funded.edge funded here edge (List.mem_singleton_self _)).2
    exact ⟨HairyCairoSpec.Gas.funded.statement funded (yes _ edge),by
      simpa [HairyCairoSpec.Gas.net,HairyCairoSpec.Gas.fee,HairyCairoSpec.Gas.transfer] using step⟩

/-- A unique gas lineage crosses the read. Its projection excludes the
ordinary output even when the two cells were physically identical. -/
theorem provenance {lf : Nat} (e : Evidence p d ctx b q)
    (inv : p.stmts[b.env.site.index]? = some (.invoke lf b.env.site.args b.env.site.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    let i := b.env.site.index
    let r := b.env.checked.val
    ∃ k, k.ty = q.gas ∧ GasFlow.Verified p r k ∧
      GasFlow.Owns p r k i q.input ∧ GasFlow.Owns p r k (i+1) q.token ∧
      k.project [q.input] = [q.input] ∧ k.project [q.token,q.value] = [q.token] ∧
      (∃ steps, GasFlow.Trace p k.start steps i) ∧
      (∀ steps, GasFlow.Trace p k.start steps i →
        HairyCairoSpec.Math.Redeposit.Lineage k.initial (k.events steps) q.input) ∧
      ∀ j steps xs, GasFlow.Trace p (i+1) steps j → p.stmts[j]? = some (.ret xs) →
        ∃ z, HairyCairoSpec.Math.Redeposit.Lineage q.token (k.events steps) z ∧
          xs[k.rets.idxOf q.gas]? = some z ∧ k.project xs = [z] := by
  obtain ⟨name,args,_,_,_,_,_,_,_,_,_,_,inputs,brs,_,_,_,_,_,flow⟩ := e.1.2.1
  obtain ⟨k,ty,valid,live,next⟩ := GasFlow.witness flow
  obtain ⟨⟨target,results⟩,eq,matchBr⟩ := List.map_eq_singleton_iff.mp brs
  simp only [Prod.mk.injEq] at matchBr
  rw [inputs,eq,matchBr.1,matchBr.2] at inv
  obtain ⟨v,d',a,lookup,abi,_,held⟩ := GasFlow.edge valid live inv (List.mem_singleton_self _)
  rw [decl,Option.some.injEq] at lookup
  subst d'
  have shape : d = ⟨q.op.name,[]⟩ := by
    cases d
    exact V1.Decl.mk.injEq .. |>.mpr ⟨name,List.length_eq_zero_iff.mp args⟩
  rw [shape] at abi
  have role : a = .move 0 0 := by
    cases h : q.op <;> rw [h] at abi <;>
      change some (GasFlow.Role.move 0 0) = some a at abi <;> exact (Option.some.inj abi).symm
  subst a
  have same : q.token = v := Option.some.inj held.2.2.2
  subst v
  refine ⟨k,ty,valid,live,next,held.1,held.2.1,GasFlow.reachable valid live.1,
    fun _ run => ?_,fun _ _ _ path ret => ?_⟩
  · obtain ⟨z,before,lineage,_⟩ := GasFlow.from_entry valid run
    have same := Option.some.inj (before.2.symm.trans live.2)
    exact same ▸ lineage
  · obtain ⟨z,last,lineage⟩ := GasFlow.advance valid next path
    exact ⟨z,lineage,ty ▸ (GasFlow.returned valid last ret).2⟩

end HairyCairoChecker.Math.GasRead
