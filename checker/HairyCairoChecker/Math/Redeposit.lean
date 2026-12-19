import HairyCairoChecker.Math.LocalStore
import HairyCairoChecker.Math.GasFlow
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.SierraCasm.AutomaticRegistry
import HairyCairoChecker.SierraCasm.Executable
import HairyCairoSpec.Refine.MathRedeposit

/-! # Metered constant gas transfers

Both receipts must belong to this program and metadata. The statement
is a funded refund with seven zero builtin counts, the actual checked
source cell and the exact reference on the next edge. A mathematical
specialization still requires an input with sufficient headroom.
-/

namespace HairyCairoChecker.Math.Redeposit

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.Redeposit MathRedeposit TypedFlow V1

/-- The solution and costs used to generate the metadata. -/
structure Pricing (p : V1.Sierra) (md : Meta) where
  /-- External tariff and entry budgets. -/
  table : HairyCairoChecker.Gas.Costs
  /-- Digest of the checked Sierra file. -/
  digest : String
  /-- Keep the actual graph and wallet. -/
  settlement : HairyCairoChecker.Gas.Settlement p table
  /-- This exact solution comes from the checked solver. -/
  checked : HairyCairoChecker.Gas.settle p table digest = .ok settlement
  /-- All amounts agree in statement order. -/
  amounts : settlement.rows = md.gas
  /-- Runtime token counts come from the same tariff. -/
  tokens : md.usages = table.usages.filter (fun row => row.2.any (· != 0))

/-- Solve once. Bare metadata and unmetered mode have no such receipt. -/
def price (p : V1.Sierra) (t : HairyCairoChecker.Gas.Costs) (digest : String) :
    Except String (Σ md, Pricing p md) :=
  match h : HairyCairoChecker.Gas.settle p t digest with
  | .error reason => .error reason
  | .ok paid => .ok ⟨⟨paid.rows,t.usages.filter (fun row => row.2.any (· != 0))⟩,
      ⟨t,digest,paid,h,rfl,rfl⟩⟩

/-- Retaining the wallet agrees with the metadata-only solver. -/
theorem Pricing.solved {p : V1.Sierra} {md : Meta} (a : Pricing p md) :
    HairyCairoChecker.Gas.solveMeta p a.table a.digest = .ok md.gas := by
  rw [HairyCairoChecker.Gas.solveMeta, a.checked, ← a.amounts]
  rfl

/-- Bind replay, exact statement, and solver pricing to one metadata value. -/
structure Bound (p : V1.Sierra) (site : Option Site) where
  /-- Kernel-checked references. -/
  env : LocalStore.Bound p site
  /-- Funded gas schedule. -/
  pricing : Pricing p env.md

/-- The exact specialization at the statement. -/
structure Instance where
  /-- Unique GasBuiltin type. -/
  id : Nat
  /-- Constant prepaid credit. -/
  amount : Nat
  /-- Operand reference chosen by replay. -/
  cell : CellRef
  /-- Gas variable on entry. -/
  input : Nat
  /-- Gas variable on the only outgoing edge. -/
  result : Nat

/-- This credit occurs on a single, unpriced fallthrough edge. -/
def Indexed {p : V1.Sierra} {md : Meta} (a : Pricing p md) (i k : Nat) : Prop :=
  a.table.usages.lookup i = some (List.replicate 7 0) ∧
    md.usages.lookup i = none ∧ md.gas.lookup i = some k ∧
    a.settlement.graph[i]? = some (some [(i+1,.redeposit 0)]) ∧
    a.settlement.solution.amount i = (k : Int)

instance {p : V1.Sierra} {md : Meta} (a : Pricing p md) (i k : Nat) :
    Decidable (Indexed a i k) := by
  unfold Indexed
  infer_instance

/-- This decrement is entailed by the exact solved graph and funding
check. It is independent of the CASM certificate's proposed output. -/
theorem transfer {p : V1.Sierra} {md : Meta} {a : Pricing p md} {i k : Nat}
    (ok : Indexed a i k) :
    let wallet := a.settlement.solution.reserve
    0 ≤ wallet (i+1) ∧ wallet i = wallet (i+1) + k := by
  obtain ⟨_, _, _, edge, amount⟩ := ok
  have here := (Array.getElem?_eq_some_iff.mp edge).choose
  have paid := HairyCairoChecker.Gas.solve_funded a.settlement.solved
  have priceEq := (HairyCairoSpec.Gas.funded.edge paid here edge (List.mem_singleton_self _)).1
  simp only [HairyCairoSpec.Gas.priced, HairyCairoSpec.Gas.fee, beq_iff_eq, amount] at priceEq
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp paid).2 i (List.mem_range.mpr here)
  rw [edge] at row
  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at row
  exact ⟨HairyCairoSpec.Gas.funded.statement paid row.2.1.1, by omega⟩

/-- Nominal type, machine operand, and exact checked result variable. -/
def PlacedAt (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report)
    (q : Instance) : Prop :=
  d.generic = name ∧ d.args.length = 0 ∧ Automatic.gasId p = some q.id ∧
    q.amount < 2^64 ∧ Fits q.cell ∧ ctx.gas = some q.amount ∧ ctx.tokens = [] ∧
    p.implFor d ctx = some (.redepositGas q.amount) ∧
    s.args = [q.input] ∧ s.branches.map (fun b => (b.target,b.results)) = [(none,[q.result])] ∧
    ((envAt r.envs s.index).bind fun e => Refine.Env.get e s.args) = some (refs q.cell) ∧
    ((envAt r.envs (s.index+1)).bind fun e => Refine.Env.get e [q.result]) =
      some (output q.cell q.amount) ∧
    s.Fallthrough p (.redepositGas q.amount) 1 0 (some 0) (output q.cell q.amount) ∧
    ctx.outs = [output q.cell q.amount] ∧ (s.index,.gas_metadata) ∈ r.uses ∧
    GasFlow.checked p r s.index q.id q.input q.result

instance (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (s : Site) (r : Report) (q : Instance) :
    Decidable (PlacedAt p d ctx s r q) := by
  unfold PlacedAt
  infer_instance

/-- Both views of the specialization must agree on the amount. -/
def Ready (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : Bound p site) (q : Instance) :=
  Indexed b.pricing b.env.site.index q.amount ∧ PlacedAt p d ctx b.env.site b.env.checked.val q ∧
    p.implFor d (metaCtx b.env.md b.env.site.index) = some (.redepositGas q.amount)

/-- Only checked statements at this index with full metered evidence qualify. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site} (b : Bound p site) :
    Option {q // Ready p d ctx b q} := do
  let k ← ctx.gas
  let id ← Automatic.gasId p
  let [x] := b.env.site.args | none
  let [⟨none,[y]⟩] := b.env.site.branches | none
  let [.deref cell] ← LocalStore.binding b.env.checked.val b.env.site.index x | none
  let q : Instance := ⟨id,k,cell,x,y⟩
  if h : Indexed b.pricing b.env.site.index k ∧ PlacedAt p d ctx b.env.site b.env.checked.val q ∧
      p.implFor d (metaCtx b.env.md b.env.site.index) = some (.redepositGas k) then
    return ⟨q,h⟩
  else none

variable {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {s : Site} {r : Report} {q : Instance}

/-- The kernel's compiled fragment consumes the exact checked input. -/
theorem compiled {lf : Nat} {md : Meta}
    (checked : PlacedAt p d (implCtx md s.image s.cert s.index) s r q)
    (inv : p.stmts[s.index]? = some (.invoke lf s.args s.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    compAt p s.image s.cert md r.envs s.index = some (fragment q.cell q.amount) := by
  obtain ⟨_,_,_,_,_,_,_,selected,_,_,operands,_⟩ := checked
  refine LocalStore.from_env (inst := .redepositGas q.amount) (brs := s.branches) ?_ operands
    (fun _ => built q.cell q.amount)
  simp only [instAt, inv, decl, selected, Option.map_some]

theorem evaluator (R : Sierra.RunContext) (fresh g : Felt) {k : Nat} (h : Admits k g.val) :
    Executable.run R fresh (.redepositGas k) [[g]] = some (0,(answer k g).outputs) := by
  have ok : g.val + k < 2^128 := Nat.lt_trans h (by decide)
  have code : Executable.step R fresh (.redepositGas k) [[g]] =
      if g.val + k < 2^128 then
        some ⟨0, [[g + Felt.ofNat' k]], ⟨[g],rfl⟩, ⟨rfl,g,rfl,rfl⟩⟩
      else none := rfl
  simp only [Executable.run, code, ite_eq_left ok, Option.map_some, answer, (no_wrap h).2]

/-- Independently of CASM, the statement has the selected gas semantics
and returns precisely this variable at the next statement. -/
theorem source {lf : Nat} {md : Meta}
    (checked : PlacedAt p d ctx s r q)
    (selected : p.implFor d (metaCtx md s.index) = some (.redepositGas q.amount))
    (inv : p.stmts[s.index]? = some (.invoke lf s.args s.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    strictMeaning p md s.index = some (.invoke (fun _ => Sierra.redepositGas q.amount)
      [q.input] [(s.index+1,[q.result])]) := by
  have src : sourceAt p md s.index = some (.redepositGas q.amount,s.args,s.branches) := by
    simp only [sourceAt, inv, decl, selected, Option.bind_eq_bind, Option.bind_some, pure]
  obtain ⟨_,_,_,_,_,_,_,_,args,brs,_⟩ := checked
  obtain ⟨⟨target,results⟩, eq, matchBr⟩ := List.map_eq_singleton_iff.mp brs
  simp only [Prod.mk.injEq] at matchBr
  simp only [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, src,
    meaning_of_sourceAt src, args, eq, matchBr.1, matchBr.2]
  rfl

local instance (k g z : Nat) : Decidable (Balance k g z) := by
  unfold Balance
  infer_instance

/-- The independent checker reads the actual result cell, including its
nominal type and branch. Headroom follows from exact integer balance. -/
def check (rules : String) (q : Instance) (xs : List (Nat × Sierra.Value))
    (a : Nat × List (Nat × Sierra.Value)) (s t : Registers) (n : Nat) : Bool :=
  match xs, a with
  | [(id,[g])], (branch,[(out,[z])]) =>
    decide (rules = version ∧ id = q.id ∧ branch = 0 ∧ out = q.id ∧
      Balance q.amount g.val z.val ∧ Placed q.cell s ∧ t = s ∧ n = 0)
  | _, _ => false

theorem check_iff {rules : String} {id out branch : Nat} {g z : Felt}
    {v w : Registers} {n : Nat} :
    check rules q [(id,[g])] (branch,[(out,[z])]) v w n ↔ rules = version ∧
      id = q.id ∧ branch = 0 ∧ out = q.id ∧ Admits q.amount g.val ∧
      z.val = credit q.amount g.val ∧ Placed q.cell v ∧ w = v ∧ n = 0 := by
  simp only [check, decide_eq_true_eq, exact_credit, and_assoc]

/-- Neither the broader execution guard nor a modular field equality
admits an overflow in the gas domain. -/
theorem overflow {g : Felt} (tooLarge : ¬ Admits q.amount g.val)
    (a : Nat × List (Nat × Sierra.Value)) (v w : Registers) (n : Nat) :
    check version q [(q.id,[g])] a v w n = false := by
  unfold check
  split
  next eq =>
    cases eq
    simp [exact_credit,tooLarge]
  · rfl

/-- The exact result valid on the admitted inputs, labelled by its gas type. -/
def result (q : Instance) (g : Felt) : Nat × List (Nat × Sierra.Value) :=
  (0,[(q.id,[g + Felt.ofNat' q.amount])])

/-- A nonempty specialization with the actual funded wallet decrement,
the exact implementation result and a standalone execution at the reported PC. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : Bound p site) (q : Instance) : Prop :=
  let wallet := b.pricing.settlement.solution.reserve
  let i := b.env.site.index
  let v := start b.env.site.pc
  Ready p d ctx b q ∧
    HairyCairoChecker.Gas.solveMeta p b.pricing.table b.pricing.digest = .ok b.env.md.gas ∧
    0 ≤ wallet (i+1) ∧ wallet i = wallet (i+1) + q.amount ∧
    (∃ g : Felt, Admits q.amount g.val) ∧
    (∀ target, (Impl.redepositGas q.amount).build target (refs q.cell) =
      some (fragment q.cell q.amount)) ∧
    ∀ g : Felt, Admits q.amount g.val →
      MathUnsigned.Exact (Sierra.redepositGas q.amount) [[g]] (answer q.amount g) ∧
      (∀ R fresh, Executable.run R fresh (.redepositGas q.amount) [[g]] =
        some (0,(answer q.amount g).outputs)) ∧
      Typed [scalar .gas] [[g]] ∧ Typed [scalar .gas] (answer q.amount g).outputs ∧
      Balance q.amount g.val (g + Felt.ofNat' q.amount).val ∧
      (g.val : Int) + wallet i = (↑(g + Felt.ofNat' q.amount).val : Int) + wallet (i+1) ∧
      Realized q.cell q.amount g v ∧ check version q [(q.id,[g])] (result q g) v v 0

theorem complete {site : Option Site} {b : Bound p site} (ok : Ready p d ctx b q) :
    Evidence p d ctx b q := by
  obtain ⟨_,_,_,small,fit,_,_,_,_,_,_,_,fall,_⟩ := ok.2.1
  obtain ⟨_,_,_,size,pc,_⟩ := fall
  have pos := start_placed (show b.env.site.pc < 2^64 from Nat.lt_of_lt_of_le pc size) fit
  obtain ⟨funded,refund⟩ := transfer ok.1
  refine ⟨ok,b.pricing.solved,funded,refund,⟨0,?_⟩,fun _ => built _ _,fun g h => ?_⟩
  · change 0 + q.amount < 2^64
    omega
  obtain ⟨input,output,bal⟩ := typed h
  refine ⟨exact_result h, fun R fresh => evaluator R fresh g h, input, output, bal, ?_,
    realized pos h, check_iff.mpr ⟨rfl,rfl,rfl,rfl,h,(no_wrap h).1,pos,rfl,rfl⟩⟩
  simpa using conservation (before := b.pricing.settlement.solution.reserve b.env.site.index)
    (after := b.pricing.settlement.solution.reserve (b.env.site.index + 1)) (fee := 0)
    bal (by omega)

/-- A coverage claim exposes all pricing inputs, the ABI, exact successor
reference, and the continuing external gas obligation. -/
theorem binding {site : Option Site} {b : Bound p site} (e : Evidence p d ctx b q) :
    let i := b.env.site.index
    d.generic = "redeposit_gas" ∧ d.args = [] ∧ Automatic.gasId p = some q.id ∧
    b.pricing.table.usages.lookup i = some (List.replicate 7 0) ∧
    b.env.md.usages.lookup i = none ∧ b.env.md.gas.lookup i = some q.amount ∧
    ctx.tokens = [] ∧ ctx.gas = some q.amount ∧
    ((envAt b.env.checked.val.envs (i+1)).bind fun env => Refine.Env.get env [q.result]) =
      some (output q.cell q.amount) ∧
    b.env.site.Fallthrough p (.redepositGas q.amount) 1 0 (some 0) (output q.cell q.amount) ∧
    ctx.outs = [output q.cell q.amount] ∧ (i,.gas_metadata) ∈ b.env.checked.val.uses := by
  obtain ⟨⟨counts,rates,amount,_⟩,⟨name,args,ty,_,_,gas,tokens,_,_,_,_,next,fall,outs,obl,_⟩,_⟩ := e.1
  exact ⟨name,List.length_eq_zero_iff.mp args,ty,counts,rates,amount,tokens,gas,next,fall,outs,obl⟩

/-- The coverage receipt carries nominal ownership from the unique gas
parameter, across every branch of the containing function and through
the selected invocation. A syntactic path to that invocation exists. -/
theorem provenance {site : Option Site} {b : Bound p site} {lf : Nat}
    (e : Evidence p d ctx b q)
    (inv : p.stmts[b.env.site.index]? = some (.invoke lf b.env.site.args b.env.site.branches))
    (decl : p.libfuncs.lookup lf = some d) :
    let i := b.env.site.index
    let r := b.env.checked.val
    ∃ k, k.ty = q.id ∧ GasFlow.Verified p r k ∧
      GasFlow.Owns p r k i q.input ∧ GasFlow.Owns p r k (i+1) q.result ∧
      k.project [q.input] = [q.input] ∧ k.project [q.result] = [q.result] ∧
      (∃ steps, GasFlow.Trace p k.start steps i) ∧
      (∀ steps, GasFlow.Trace p k.start steps i → Lineage k.initial (k.events steps) q.input) ∧
      ∀ j steps xs, GasFlow.Trace p (i+1) steps j → p.stmts[j]? = some (.ret xs) →
        ∃ z, Lineage q.result (k.events steps) z ∧ xs[k.rets.idxOf q.id]? = some z ∧
          k.project xs = [z] := by
  obtain ⟨name,args,_,_,_,_,_,_,inputs,brs,_,_,_,_,_,flow⟩ := e.1.2.1
  obtain ⟨k,ty,valid,live,next⟩ := GasFlow.witness flow
  obtain ⟨⟨target,results⟩,eq,matchBr⟩ := List.map_eq_singleton_iff.mp brs
  simp only [Prod.mk.injEq] at matchBr
  rw [inputs, eq, matchBr.1, matchBr.2] at inv
  have abi : d = ⟨"redeposit_gas",[]⟩ := by
    cases d
    exact V1.Decl.mk.injEq .. |>.mpr ⟨name,List.length_eq_zero_iff.mp args⟩
  rw [abi] at decl
  obtain ⟨prefixPath,reachable⟩ := GasFlow.reachable valid live.1
  obtain ⟨_,before,after,_⟩ := GasFlow.refund valid live inv decl reachable
  refine ⟨k,ty,valid,live,next,before,after,⟨prefixPath,reachable⟩,fun _ run =>
    (GasFlow.refund valid live inv decl run).1, fun _ _ _ path ret => ?_⟩
  obtain ⟨z,last,lineage⟩ := GasFlow.advance valid next path
  exact ⟨z,lineage,ty ▸ (GasFlow.returned valid last ret).2⟩

private theorem ledger (w amount : Nat → Int) (es : List HairyCairoSpec.Gas.Edge) :
    (es.map (HairyCairoSpec.Gas.net w amount)).sum =
      (es.map fun e => HairyCairoSpec.Gas.fee w e.2.2).sum -
        (es.map (HairyCairoSpec.Gas.transfer amount)).sum := by
  induction es with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold HairyCairoSpec.Gas.net
    omega

/-- A sufficient path invariant for positive credits. The input bound
includes the entry's prepaid wallet. Cumulative modeled fees cannot be
negative, and unmodeled operations cannot increase the available counter
beyond the net transfers. Neither condition is inferred from metadata. -/
theorem funded_headroom {site : Option Site} {b : Bound p site}
    {entry initial : Nat} {es : List HairyCairoSpec.Gas.Edge} {g : Felt}
    (e : Evidence p d ctx b q)
    (path : HairyCairoSpec.Gas.Path b.pricing.settlement.graph entry es b.env.site.index)
    (budget : (initial : Int) + b.pricing.settlement.solution.reserve entry < 2^64)
    (fees : 0 ≤ (es.map fun edge =>
      HairyCairoSpec.Gas.fee b.pricing.settlement.solution.reserve edge.2.2).sum)
    (counter : (g.val : Int) +
      (es.map (HairyCairoSpec.Gas.transfer b.pricing.settlement.solution.amount)).sum ≤ initial) :
    Admits q.amount g.val ∧
    (↑(g + Felt.ofNat' q.amount).val : Int) +
      b.pricing.settlement.solution.reserve (b.env.site.index+1) < 2^64 := by
  have limit := (HairyCairoChecker.Gas.solve_path b.pricing.settlement.solved path).1
  rw [ledger] at limit
  have nonnegative := e.2.2.1
  have step := e.2.2.2.1
  have fit : Admits q.amount g.val := by unfold Admits; omega
  have balance := (e.2.2.2.2.2.2 g fit).2.2.2.2.2.1
  exact ⟨fit,by omega⟩

/-- Every actual exit has the checked branch, registers and nominal
counter value. This theorem assumes headroom at this exact statement. -/
theorem all_exits {site : Option Site} {b : Bound p site} {mem : Memory} {v w : Registers}
    {g : Felt} {n : Nat} (e : Evidence p d ctx b q) (h : Admits q.amount g.val)
    (setup : (fragment q.cell q.amount).Setting (Sierra.redepositGas q.amount)
      (refs q.cell) mem v [[g]])
    (run : RunIn mem (InRange v.pc (fragment q.cell q.amount).size) n v w) :
    check version q [(q.id,[g])] (result q g) v w n ∧
    evalRefs mem w (output q.cell q.amount) = some [[g + Felt.ofNat' q.amount]] ∧
    (fragment q.cell q.amount).Outcome (Sierra.redepositGas q.amount) mem v w n [[g]]
      0 [[g + Felt.ofNat' q.amount]] ∧
    (g.val : Int) + b.pricing.settlement.solution.reserve b.env.site.index =
      (↑(g + Felt.ofNat' q.amount).val : Int) +
        b.pricing.settlement.solution.reserve (b.env.site.index + 1) := by
  obtain ⟨rfl,rfl,read,actual⟩ := exited h setup run
  have eq : (answer q.amount g).outputs = [[g + Felt.ofNat' q.amount]] := by
    rw [(no_wrap h).2]; rfl
  rw [eq] at read actual
  exact ⟨check_iff.mpr ⟨rfl,rfl,rfl,rfl,h,(no_wrap h).1,setting_placed setup,rfl,rfl⟩,
    read, actual, (e.2.2.2.2.2.2 g h).2.2.2.2.2.1⟩

end HairyCairoChecker.Math.Redeposit
