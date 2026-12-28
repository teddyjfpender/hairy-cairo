import HairyCairoChecker.Source.ProgramProof
import HairyCairoChecker.Source.CompiledGas
import HairyCairoChecker.SierraCasm.EntryRuns
import HairyCairoChecker.Math.Coverage

/-!
# Validating `gas_balance`

The source model fixes all three result cells by its own law of the wallet. `check` compares the ABI, the sequence
of operations, the local prices and the whole wallet of the solver with that law, and keeps the statement index of
the open obligation about gas metadata. The native route also needs evidence for the metered LIR.
-/

namespace HairyCairoChecker.Source.GasBalance

open HairyCairoSpec HairyCairoSpec.Source HairyCairoSpec.Refine
open HairyCairoChecker.V1 HairyCairoChecker.Math.Redeposit ProgramProof
open HairyCairoSpec.Source.GasBalance (Input text reserve store)
open Lean (Json)

/-- Arguments fixed by the source ABI, independent of the translation. -/
abbrev args := CompiledGas.args

/-- The gas token and both u128 observations. -/
abbrev answer := CompiledGas.answer

/-- Independent semantics of the exact source. -/
abbrev model := CompiledGas.model

/-- Machine layout bound to one checked main entry. -/
abbrev Layout := CompiledGas.Layout

/-- The one metadata-dependent read must occur at this statement. -/
def required : ScopeUses := [(1,.gas_metadata)]

private def row (p : V1.Sierra) (i : Nat) :
    Option (String × List Nat × List Nat × List (Option Nat × List Nat)) := do
  let .invoke lf xs bs ← p.stmts[i]? | none
  let d ← p.libfuncs.lookup lf
  return (d.generic, ← d.args.mapM typeArg, xs, bs.map (fun b => (b.target,b.results)))

/-- Exact declarations and argument order, independent of sparse or
dense type and libfunc ids. This includes the user type of the tuple. -/
def abi (p : V1.Sierra) (f : SFunc) : Bool := Id.run do
  let [(0,g)] := f.params | return false
  let [token,pair] := f.rets | return false
  let some [a,b] := fields p pair "Struct" tupleId | return false
  let some (.ret [3,5]) := p.stmts[5]? | return false
  return p.stmts.size == 6 && p.types.length == 3 && p.libfuncs.length == 5 &&
    decide (p.types.map Prod.fst).Nodup && decide (p.libfuncs.map Prod.fst).Nodup &&
    token == g && Automatic.gasId p == some g && a == b && plainType p a "u128" &&
    [g,a,pair].mapM p.typeSize == some [1,1,2] &&
    p.declared.lookup g == some [true,false,false,false] &&
    p.declared.lookup a == some [true,true,true,false] &&
    p.declared.lookup pair == some [true,true,true,false] &&
    row p 0 == some ("get_available_gas",[],[0],[(none,[1,2])]) &&
    row p 1 == some ("get_unspent_gas",[],[1],[(none,[3,4])]) &&
    row p 2 == some ("struct_construct",[pair],[2,4],[(none,[5])]) &&
    row p 3 == some ("store_temp",[g],[3],[(none,[3])]) &&
    row p 4 == some ("store_temp",[pair],[5],[(none,[5])])

private def idAt (p : V1.Sierra) (i : Nat) : Option Nat := do
  let .invoke lf _ _ ← p.stmts[i]? | none
  return lf

/-- The source's local tariffs are assigned to the real nominal operations. -/
def tariffs (p : V1.Sierra) : Option (List (Nat × String × List Int)) := do
  return [(← idAt p 0,"get_available_gas",[0]),(← idAt p 2,"struct_construct",[0]),
    (← idAt p 3,"store_temp",[store 1]),(← idAt p 4,"store_temp",[store 2])]

/-- Exact funded graph, including both zero-cost reads, both stores and the return. -/
def graph : Array HairyCairoSpec.Gas.GStmt :=
  #[some [(1,.regular 0)],some [(2,.unspent 0)],some [(3,.regular 0)],
    some [(4,.regular (store 1))],some [(5,.regular (store 2))],none]

/-- Both metadata and the underlying solution come from this exact graph.
Matching the total alone does not fix either of the two store prices. -/
def Funded {p : V1.Sierra} {m : Meta} (a : Pricing p m) : Prop :=
  tariffs p = some a.table.libfuncs ∧ a.table.entries = [] ∧ a.table.apChanges = [] ∧
    a.table.usages = [(1,List.replicate 7 0)] ∧ m.usages = [] ∧ m.gas = [(1,reserve)] ∧
    a.settlement.graph = graph ∧ a.settlement.solution.amount 1 = reserve ∧
    a.settlement.solution.wallet = #[↑reserve,↑reserve,↑reserve,↑reserve,↑(store 2),0]

instance {p : V1.Sierra} {m : Meta} (a : Pricing p m) : Decidable (Funded a) := by
  unfold Funded
  infer_instance

/-- Query the actual checked solver once, require exact file bindings,
and check every variable and branch against the independent tariff. -/
def price (version : Upstream) (p : V1.Sierra) (t : Cert) (s m k : Json) (digest : String) :
    Except String (Σ md : Meta, Pricing p md) := do
  unless t.upstream == version do throw "gas profile"
  certFields s "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
  unless (← s.getObjValAs? Nat "version") == 1 do throw "Sierra version"
  LirSierra.typedShape s
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  version.require m "metadata profile"
  unless (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == digest do throw "gas metadata binding"
  let [entry] := (← m.getObjValAs? (Array Json) "gas").toList | throw "gas row count"
  certFields entry "gas row" ["statement","amount"]
  let i ← entry.getObjValAs? Nat "statement"
  let n ← entry.getObjValAs? Nat "amount"
  certFields k "local costs" ["format","sierra_sha256","upstream","libfuncs","ap_changes","token_usages"]
  unless (← k.getObjValAs? String "format") == "hc-meta/gas-costs/v1" do throw "gas cost schema"
  for d in ← k.getObjValAs? (Array Json) "libfuncs" do
    certFields d "gas charge" ["id","generic","branches"]
  for u in ← k.getObjValAs? (Array Json) "token_usages" do
    certFields u "gas tokens" ["statement","usages"]
  let table ← HairyCairoChecker.Gas.Costs.parse k version
  let ⟨md,a⟩ ← HairyCairoChecker.Math.Redeposit.price p table digest
  discard <| HairyCairoChecker.Gas.checkAmounts md.gas [(i,n)]
  unless decide (Funded a) do throw "unexpected gas tariff, wallet or reserve"
  return ⟨md,a⟩

/-- Metadata projection for the uniform metered proof interface. -/
def metered (v : Upstream) (p : V1.Sierra) (t : Cert) (s m k : Json) (digest : String) :
    Except String Meta :=
  (price v p t s m k digest).map (·.1)

/-- Exact semantics and symbolic execution through the final RET. -/
def policy (p : V1.Sierra) (c : V1.Casm) (t : Cert) (m : Meta) (r : Report) :
    Policy Input (Layout p c t m r) where
  source := model
  args := args
  result := answer
  exactResult := CompiledGas.possible_iff
  image := CompiledGas.image
  steps _ := 3
  offset _ := 0
  function l _ := l.main
  nominal l := abi p l.main

/-- Both reads occur before any instruction and consume the same
direct FP-relative argument. -/
def Front (t : Cert) (r : Report) : Prop :=
  pcOfCert t 0 = 0 ∧ pcOfCert t 1 = 0 ∧
    ((envAt r.envs 0).bind fun e => Refine.Env.get e [0]) = some (MathRedeposit.refs ⟨.fp,-3⟩) ∧
    ((envAt r.envs 1).bind fun e => Refine.Env.get e [1]) = some (MathRedeposit.refs ⟨.fp,-3⟩)

instance (t : Cert) (r : Report) : Decidable (Front t r) := by
  unfold Front
  infer_instance

/-- Release, metering, semantic typing and execution of the exact source. -/
structure Bound (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) where
  /-- Exact source bytes. -/
  legal : bytes = text
  /-- Reference label or metered placed-LIR replay, as appropriate. -/
  profile : t.upstream = v ∧ Release v p c
  /-- Retain the same solution for reporting the gas read. -/
  pricing : Pricing p md
  /-- Every price is authorized by the source profile. -/
  funded : Funded pricing
  /-- Checker report for the entire artifact. -/
  report : Report
  /-- Successful whole-program typing. -/
  accepted : Automatic.check p c t md = .ok report
  /-- Machine execution layout. -/
  layout : Layout p c t md report
  /-- Exact nominal declarations and use sites. -/
  nominal : abi p layout.main
  /-- No external premise can be silently inserted, deleted, or moved. -/
  complete : t.complete ∧ report.kernel ∧ report.uncertified = [] ∧ report.uses = required
  /-- Read directly at the original machine entry. -/
  front : Front t report
  /-- Every site has an independent witness for the checked solution. -/
  locals : (Math.Coverage.rows p c t md (some ⟨report,Automatic.complete accepted⟩)
    (some pricing)).all Math.Coverage.Row.covered = true

/-- Expose the equality of pricing witnesses for the common metered receipt. -/
def bind (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) (release : Release v p c) (paid : Pricing p md) :
    Except String {b : Bound v bytes p c t md // b.pricing = paid} := do
  let ⟨file⟩ ← verify (bytes = text) "source bytes"
  let ⟨profile⟩ ← verify (t.upstream = v) "certificate profile"
  let ⟨funded⟩ ← verify (Funded paid) "gas schedule"
  let ⟨r,accepted⟩ ← Automatic.attach (Automatic.check p c t md)
  let layout ← CompiledGas.layout p c t md r
  let ⟨nominal⟩ ← verify (abi p layout.main) "gas nominal signature or body"
  let ⟨scope⟩ ← verify (t.complete ∧ r.kernel ∧ r.uncertified = [] ∧ r.uses = required)
    "unexpected gas proof scope"
  let ⟨front⟩ ← verify (Front t r) "noncanonical gas references"
  let ⟨locals⟩ ← verify
    ((Math.Coverage.rows p c t md (some ⟨r,Automatic.complete accepted⟩)
      (some paid)).all Math.Coverage.Row.covered = true) "missing local operation proof"
  return ⟨⟨file,⟨profile,release⟩,paid,funded,r,accepted,layout,nominal,scope,front,locals⟩,rfl⟩

/-- The final parameter must be supplied by the actual gas solver. -/
def validate (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (md : Meta) (release : Release v p c) (paid : Pricing p md) :
    Except String (Bound v bytes p c t md) :=
  (bind v bytes p c t md release paid).map (·.val)

/-- Bind the full translation to the same parsed Sierra file and pricing solution. -/
structure Receipt (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (t : Cert) (s m k : Json) (digest : String) where
  /-- The Sierra parsed for metering is the one verified for execution. -/
  parsed : V1.Sierra.parse s = .ok p
  /-- Solved metadata used by the checker. -/
  metadata : Meta
  /-- Evidence for this artifact. -/
  checked : Bound v bytes p c t metadata
  /-- The same pricing was used throughout. -/
  solved : price v p t s m k digest = .ok ⟨metadata,checked.pricing⟩

/-- Exact inputs and release evidence for the two supported routes. -/
def check (v : Upstream) (bytes : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert)
    (s m k : Json) (digest : String) (parsed : V1.Sierra.parse s = .ok p)
    (pin : Release v p c) : Except String (Receipt v bytes p c t s m k digest) := do
  let ⟨⟨md,a⟩,solved⟩ ← (Automatic.attach (price v p t s m k digest)).mapError
    fun msg => s!"OBL-SRC-META: {msg}"
  let ⟨b,same⟩ ← (bind v bytes p c t md pin a).mapError fun msg => s!"OBL-SRC-TRANSLATION: {msg}"
  return ⟨parsed,md,b,by rw [same]; exact solved⟩

variable {v : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

theorem possible_iff (g : Input) (vs : List Sierra.Value) :
    model.possible bytes g vs ↔ vs = answer g :=
  CompiledGas.possible_iff g vs

theorem distinct (x y : Input) (eq : (args x).flatten = (args y).flatten) : x = y :=
  CompiledGas.distinct x y eq

/-- Metering and the source obligation use the same site and the same
reserve, including the actual token counts and the solver's wallet. -/
theorem Bound.obligations (b : Bound v bytes p c t md) :
    obligationsFor p c t md b.report.envs = [(1,.gas_metadata)] ∧
    b.report.scopes = [("gas_metadata",1)] ∧
    HairyCairoChecker.Gas.solveMeta p b.pricing.table b.pricing.digest = .ok [(1,300)] ∧
    md.gas = [(1,300)] ∧ md.usages = [] ∧
    b.pricing.table.usages = [(1,List.replicate 7 0)] ∧
    b.pricing.settlement.solution.reserve 0 = 300 ∧
    b.pricing.settlement.solution.reserve 1 = 300 ∧
    b.pricing.settlement.solution.amount 1 = 300 := by
  obtain ⟨ok,full⟩ := checkComplete_ok (Automatic.complete b.accepted)
  obtain ⟨_,_,_,tokens,usage,amount,_,credit,wallet⟩ := b.funded
  have solved := b.pricing.solved
  rw [amount] at solved
  refine ⟨(check_obligations ok full).symm.trans b.complete.2.2.2,?_,solved,amount,usage,tokens,
    ?_,?_,credit⟩
  · rw [Report.scopes,b.complete.2.2.2]
    rfl
  · rw [HairyCairoChecker.Gas.Solution.reserve,wallet]
    rfl
  · rw [HairyCairoChecker.Gas.Solution.reserve,wallet]
    rfl

/-- Every input is realized through the final RET in the exact image. -/
theorem Bound.evidence (b : Bound v bytes p c t md) :
    Evidence (policy p c t md b.report) bytes p c t md b.report b.layout :=
  ⟨CompiledGas.defined b.legal,b.nominal,fun g => ⟨_,b.layout.execution b.accepted g⟩⟩

/-- This is the entire set of legal machine inputs, including zero and
the top 64-bit counter. There are no other declared entries. -/
theorem Bound.all_inputs (b : Bound v bytes p c t md) (f : SFunc) (hf : f ∈ p.funcs)
    (xs : List Sierra.Value) :
    Automatic.Admissible p f xs ↔ ∃ g : Input, xs = args g ∧
      Automatic.Execution p c t md f xs (CompiledGas.image c g) 3 (answer g) b.report 0 CompiledGas.final :=
  by
    rw [b.layout.funcs,List.mem_singleton] at hf
    subst f
    rw [b.layout.admissible]
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g,rfl,b.layout.execution b.accepted g⟩
    · rintro ⟨g,eq,_⟩
      exact ⟨g,eq⟩

/-- Give every entry its execution witness without restricting the
universal input theorem to a sample. -/
theorem Bound.entries (b : Bound v bytes p c t md) :
    EntryRuns.Covered p c t md b.report .deterministic := by
  intro f hf
  rw [b.layout.funcs,List.mem_singleton] at hf
  subst f
  exact ⟨_,_,_,_,_,_,EntryRuns.deterministic (b.layout.execution b.accepted 0)⟩

/-- Sierra safety and agreement for every invocation context. -/
theorem Bound.sierra (b : Bound v bytes p c t md) (H : Sierra.RunContext) :
    Preserves model ((policy p c t md b.report).sierra p md H) bytes b.layout :=
  b.evidence.sierra H

/-- The same statement for the actual metered native lowering. -/
theorem Bound.lowered {l s k : Json} {lh sh : String} {tr : LirSierra.Translation}
    (b : Bound v bytes tr.target c t md) (replay : LirSierra.check l s k lh sh = .ok tr)
    (H : Sierra.RunContext) :
    Preserves model ((policy tr.target c t md b.report).lowered tr md H) bytes b.layout :=
  b.evidence.lowered replay H

/-- The returning-image quantifier includes arbitrary permitted memory witnesses. -/
abbrev Bound.machine (b : Bound v bytes p c t md) :=
  (policy p c t md b.report).machine p c t md b.report

theorem Bound.preserves (b : Bound v bytes p c t md) : Preserves model b.machine bytes b.layout :=
  b.evidence.preserves

theorem Bound.exact_return (b : Bound v bytes p c t md) (g : Input) (vs : List Sierra.Value) :
    b.machine.possible b.layout g vs ↔ vs = answer g :=
  (b.preserves.possible_iff g vs).trans (possible_iff g vs)

theorem Bound.exact_execution (b : Bound v bytes p c t md) (g : Input)
    (o : Option (List Sierra.Value)) :
    b.machine.honest b.layout g o ↔ o = some (answer g) := by
  rw [b.preserves.honest_iff]
  simp only [possible_iff, exists_eq_right]

/-- Agreement is independent of sparse IDs, producer and target release. -/
theorem Bound.compatible {w : Upstream} {other : V1.Sierra} {code : V1.Casm} {cert : Cert} {m : Meta}
    (left : Bound v bytes p c t md) (right : Bound w bytes other code cert m) :
    Preserves left.machine right.machine left.layout right.layout :=
  left.preserves.parallel right.preserves

open HairyCairoSpec.Math.GasRead (Op Law observe)
open HairyCairoChecker.Math

private theorem rows_of_nominal {f : SFunc} (ok : abi p f) :
    row p 0 = some ("get_available_gas",[],[0],[(none,[1,2])]) ∧
    row p 1 = some ("get_unspent_gas",[],[1],[(none,[3,4])]) := by
  unfold abi at ok
  simp only [Id.run] at ok
  repeat' first | split at ok | contradiction
  simp only [pure,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.1.1.2,ok.1.1.1.2⟩

private theorem reads_at {i : Nat} {op : Op} {x y z : Nat}
    (ok : row p i = some (op.name,[],[x],[(none,[y,z])])) :
    ∃ lf d brs, p.stmts[i]? = some (.invoke lf [x] brs) ∧ p.libfuncs.lookup lf = some d ∧
      d.generic = op.name ∧ brs = [⟨none,[y,z]⟩] := by
  simp only [row,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨stmt,inv,k⟩ := ok
  cases stmt with
  | ret => contradiction
  | invoke lf args brs =>
    simp only [Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at k
    obtain ⟨d,decl,_,_,name,_,rfl,br⟩ := k
    obtain ⟨⟨target,results⟩,eq,pair⟩ := List.map_eq_singleton_iff.mp br
    simp only [Prod.mk.injEq] at pair
    exact ⟨lf,d,brs,inv,decl,name,by rw [eq,pair.1,pair.2]⟩

/-- The exact invocation, verifiably priced fragment, and Sierra meaning
of one read in the artifact of this translation receipt. -/
def CheckedRead (b : Bound v bytes p c t md) (i : Nat) (op : Op) (x y z : Nat) : Prop :=
  let bs : List SBranch := [⟨none,[y,z]⟩]
  let site : Math.Site := ⟨c,t,i,[x],bs⟩
  let checked : LocalStore.Checked p c t md := ⟨b.report,Automatic.complete b.accepted⟩
  let proof : Redeposit.Bound p (some site) := ⟨⟨site,rfl,md,checked⟩,b.pricing⟩
  ∃ lf d q, p.stmts[i]? = some (.invoke lf [x] bs) ∧
    p.libfuncs.lookup lf = some d ∧ d.generic = op.name ∧
    GasRead.Evidence p d (implCtx md c t i) proof q ∧ q.op = op ∧
    pcOfCert t i = 0 ∧ q.cell = ⟨.fp,-3⟩ ∧ q.input = x ∧ q.token = y ∧ q.value = z ∧
    compAt p c t md b.report.envs i = some (MathGasRead.fragment q.cell op) ∧
    strictMeaning p md i = some (.invoke (fun _ => MathGasRead.sem op) [x] [(i+1,[y,z])])

private theorem unique_amount {a b : Op} (eq : GasRead.amount a = GasRead.amount b) : a = b := by
  cases a <;> cases b <;> simp_all only [GasRead.amount,Option.some.injEq,reduceCtorEq]

private theorem extract {i x y z : Nat} {op : Op} (b : Bound v bytes p c t md)
    (site : row p i = some (op.name,[],[x],[(none,[y,z])]))
    (amount : md.gas.lookup i = GasRead.amount op) (pc : pcOfCert t i = 0)
    (input : ((envAt b.report.envs i).bind fun e => Refine.Env.get e [x]) =
      some (MathRedeposit.refs ⟨.fp,-3⟩)) :
    CheckedRead b i op x y z := by
  obtain ⟨lf,d,bs,inv,decl,name,rfl⟩ := reads_at (op := op) site
  have inRange := (Array.getElem?_eq_some_iff.mp inv).choose
  let checked : LocalStore.Checked p c t md := ⟨b.report,Automatic.complete b.accepted⟩
  let rows := Coverage.rows p c t md (some checked) (some b.pricing)
  have hi : i < rows.length := by rw [show rows.length = _ from Coverage.length]; exact inRange
  have ok := List.all_eq_true.mp b.locals _ (List.getElem_mem (l := rows) hi)
  have atRow := List.getElem?_eq_getElem hi
  change Coverage.Row.covered rows[i] = true at ok
  generalize rows[i] = r at ok atRow
  have reported : ∃ version, rows[i]? = some (.invoked lf d.generic (some version)) := by
    cases r with
    | returned => exact False.elim (Coverage.returned inv atRow)
    | invalid => contradiction
    | invoked j n ver =>
      cases ver with
      | none => contradiction
      | some ver =>
        obtain ⟨_,_,_,statement,found,eq,_⟩ := Coverage.supported atRow
        rw [inv] at statement
        cases statement
        rw [decl] at found
        cases found
        exact ⟨ver,eq.symm ▸ atRow⟩
  obtain ⟨_,hit⟩ := reported
  have names : d.generic = "get_available_gas" ∨ d.generic = "get_unspent_gas" := by
    rw [name]; cases op
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨_,_,h,_,u,q,proof,fragment,source⟩ := Coverage.gas_read_at inv decl names hit
  cases h
  cases u
  have same : q.op = op := by
    have amount' := proof.1.1.2.1
    change md.gas.lookup i = GasRead.amount q.op at amount'
    exact unique_amount (amount'.symm.trans amount)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,arg,targets,src,_⟩ := proof.1.2.1
  change [x] = [q.input] at arg
  have args := (List.cons.inj arg).1
  have cell := Option.some.inj (src.symm.trans input)
  simp only [MathRedeposit.refs,List.cons.injEq,CellExpr.deref.injEq,and_true] at cell
  change [(none,[y,z])] = [(none,[q.token,q.value])] at targets
  simp only [List.cons.injEq,Prod.mk.injEq,true_and,and_true] at targets
  rw [same] at fragment source
  rw [← args,← targets.1,← targets.2] at source
  exact ⟨lf,d,q,inv,decl,name,proof,same,pc,cell,args.symm,targets.1.symm,targets.2.symm,fragment,source⟩

/-- Both witnesses share the same solved reserve, backend and source input. -/
theorem Bound.read_sites (b : Bound v bytes p c t md) :
    CheckedRead b 0 .available 0 1 2 ∧ CheckedRead b 1 (.unspent reserve) 1 3 4 := by
  obtain ⟨first,second⟩ := rows_of_nominal b.nominal
  have gas := b.obligations.2.2.2.1
  obtain ⟨pc₀,pc₁,in₀,in₁⟩ := b.front
  exact ⟨extract b first (by rw [gas]; rfl) pc₀ in₀,extract b second (by rw [gas]; rfl) pc₁ in₁⟩

open HairyCairoSpec.Casm

/-- The actual zero-step read, on the same memory and at the same
registers used to prove the execution of all stores and RET. -/
def ReadIn (b : Bound v bytes p c t md) (i : Nat) (op : Op) (g : Input) (value : Felt) : Prop :=
  let s := Automatic.start c 0 (args g)
  let m := Automatic.memoryAt (CompiledGas.image c g)
  let x := CompiledGas.gas g
  let cell : CellRef := ⟨.fp,-3⟩
  let f := MathGasRead.fragment cell op
  compAt p c t md b.report.envs i = some f ∧ s.pc = 1 + pcOfCert t i ∧
    f.Setting (MathGasRead.sem op) (MathRedeposit.refs cell) m s [[x]] ∧
    RunIn m (InRange s.pc f.size) 0 s s ∧ ¬ InRange s.pc f.size s.pc ∧
    f.Outcome (MathGasRead.sem op) m s s 0 [[x]] 0 [[x],[value]] ∧
    Law op g.val x.val value.val

private theorem CheckedRead.inside {b : Bound v bytes p c t md} {i x y z : Nat} {op : Op}
    (h : CheckedRead b i op x y z) (g : Input) :
    ReadIn b i op g (Felt.ofNat' (observe op g.val)) := by
  obtain ⟨_,_,q,_,_,_,cert,eq,pc,cell,_,_,_,compiled,_⟩ := h
  obtain ⟨_,_,_,_,_,_,fit,_⟩ := GasRead.binding cert
  rw [eq] at fit
  rw [cell] at compiled
  let f := MathGasRead.fragment ⟨.fp,-3⟩ op
  let mem := Automatic.memoryAt (CompiledGas.image c g)
  let s := Automatic.start c 0 (args g)
  let a := CompiledGas.gas g
  have size : c.bytecode.size = 5 := by rw [← Array.length_toList,b.layout.code.1]; rfl
  have entry : s = ⟨1,9,9⟩ := by unfold s Automatic.start; rw [size]; rfl
  have outside (j : Nat) : ¬ InRange s.pc f.size j := by
    simp only [f,MathGasRead.fragment,Compiled.size,codeSize_nil,InRange]
    omega
  have setup : f.Setting (MathGasRead.sem op) (MathRedeposit.refs ⟨.fp,-3⟩) mem s [[a]] := by
    refine ⟨?_,by rw [entry]; decide,by rw [entry]; decide,fun _ _ => outside _,?_,
      (MathGasRead.exact_result fit (CompiledGas.valid g)).1,?_,fun _ => rfl⟩
    · intro j hj
      cases hj
    · rw [entry]
      rfl
    · intro _ _ impossible
      cases impossible
  have exit := (MathGasRead.exited fit (CompiledGas.valid g) setup (.done _)).2.2.2
  have law := (MathGasRead.typed fit (CompiledGas.valid g)).2.2.1
  unfold MathGasRead.answer at exit
  rw [CompiledGas.gas_val] at exit
  rw [CompiledGas.gas_val] at law
  exact ⟨compiled,by rw [pc]; rfl,setup,.done _,outside _,exit,by rw [CompiledGas.gas_val]; exact law⟩

/-- Full composition for every legal input. The two reads share the
original frame, preserve the only token, and observe the actual solved
reserve. The complete source result is present after the stores and RET. -/
theorem Bound.composed (b : Bound v bytes p c t md) (g : Input) :
    let m := Automatic.memoryAt (CompiledGas.image c g)
    let s := Automatic.start c 0 (args g)
    let solution := b.pricing.settlement.solution
    let x := CompiledGas.gas g
    ∃ a u, ReadIn b 0 .available g a ∧ ReadIn b 1 (.unspent reserve) g u ∧
      solution.amount 1 = solution.reserve 1 ∧ solution.reserve 1 = 300 ∧
      (u.val : Int) - a.val = solution.reserve 1 ∧
      HairyCairoSpec.Source.GasBalance.Reads g.val x.val a.val u.val ∧
      Casm.Run m 4 s (Automatic.exit CompiledGas.final) ∧
      (stackRef 3).eval m (Automatic.exit CompiledGas.final) = some [x,a,u] := by
  intro m s solution x
  obtain ⟨first,second⟩ := b.read_sites
  have fst := first.inside g
  have snd := second.inside g
  have result := (b.layout.execution b.accepted g).result
  have run := (b.layout.total b.accepted g).1
  have equal : Felt.ofNat' (observe .available g.val) = x := rfl
  rw [equal] at fst
  obtain ⟨_,_,_,_,_,_,_,wallet,credit⟩ := b.obligations
  refine ⟨x,Felt.ofNat' (g.val + reserve),fst,snd,credit.trans wallet.symm,wallet,?_,?_,run,result⟩
  · unfold x solution
    rw [CompiledGas.gas_val,(CompiledGas.unspent g).2,wallet]
    change (↑(g.val + 300) : Int) - ↑g.val = 300
    omega
  · unfold x
    rw [CompiledGas.gas_val,(CompiledGas.unspent g).2]
    exact HairyCairoSpec.Source.GasBalance.evaluates g

end HairyCairoChecker.Source.GasBalance
