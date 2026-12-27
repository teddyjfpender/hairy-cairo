import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoChecker.SierraCasm.MeteredPath

/-! # The funded path to the counter's actual StorageRead

The total-family gate quantifies over all heaps, including an empty one.
A storage read needs a System record. This cut exposes the **exact**
remaining continuation in both directions and proves why a total-family
check cannot succeed on the getter with these inputs. -/

namespace HairyCairoChecker.V1.MeteredRead

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

/-- Original address constant used by the Cairo 2.22.0 test counter. -/
def key : Int := 223925651276572801467025322450506123433664924558092583619131301620304795732

/-- The System operation with a one-word domain, key and result. -/
def op : SystemCall := ⟨"StorageRead",[1,1],[1]⟩

private abbrev Targets := List (Nat × List Nat)

/-- StorageRead destinations for its success and revert replies. -/
def routes : Targets := [(28,[22,23,24]),(57,[25,26,27])]

private def row : Nat → Impl × List Nat × Targets
  | 0 => (.revokeAp,[],[(1,[])])
  | 1 => (.withdrawGas 4480,[0,1],[(2,[4,5]),(66,[6,7])])
  | 2 => (.branchAlign 0,[],[(3,[])])
  | 3 => (.structDeconstruct [2],[3],[(4,[8])])
  | 4 => (.arrayPopFront 1 false,[8],[(5,[9,10]),(15,[11])])
  | 15 => (.branchAlign 0,[],[(16,[])])
  | 16 => (.drop,[11],[(17,[])])
  | 17 => (.const key,[],[(18,[14])])
  | 18 => (.structConstruct,[14],[(19,[15])])
  | 19 => (.dup,[15],[(20,[16,17])])
  | 20 => (.drop,[16],[(21,[])])
  | 21 => (.structDeconstruct [1],[17],[(22,[18])])
  | 22 => (.rename,[18],[(23,[19])])
  | 23 => (.passthrough,[19],[(24,[20])])
  | 24 => (.const 0,[],[(25,[21])])
  | 25 => (.storeTemp,[21],[(26,[21])])
  | 26 => (.storeTemp,[20],[(27,[20])])
  | 27 => (.syscallFrame op,[5,2,21,20],routes)
  | 28 => (.branchAlign 0,[],[(29,[])])
  | 29 => (.storeTemp,[24],[(30,[24])])
  | 30 => (.uint128sFromFelt,[4,24],[(31,[28,29]),(47,[30,31,32])])
  | 31 => (.branchAlign 0,[],[(32,[])])
  | 32 => (.storeTemp,[22],[(33,[22])])
  | 33 => (.redepositGas 1640,[22],[(34,[33])])
  | 34 => (.passthrough,[29],[(35,[34])])
  | 35 => (.arrayNew,[],[(36,[35])])
  | 36 => (.arrayAppend,[35,34],[(37,[36])])
  | 37 => (.dup,[36],[(38,[37,38])])
  | 38 => (.drop,[37],[(39,[])])
  | 39 => (.structConstruct,[38],[(40,[39])])
  | 40 => (.structConstruct,[39],[(41,[40])])
  | 41 => (.enumInit 0 0,[40],[(42,[41])])
  | 42 => (.storeTemp,[28],[(43,[28])])
  | 43 => (.storeTemp,[33],[(44,[33])])
  | 44 => (.storeTemp,[23],[(45,[23])])
  | _ => (.storeTemp,[41],[(46,[41])])

private def path := [0,1,2,3,4,15,16,17,18,19,20,21,22,23,24,25,26,27]

private def site (i : Nat) : PStmt := .invoke (row i).1.sem (row i).2.1 (row i).2.2

/-- Precisely the sites executed with empty calldata and at least 4,480 gas
after the precharge. No constraint on the remaining body is assumed. -/
def Matches (P : Nat → Option PStmt) := ∀ i ∈ path, P i = some (site i)

private def inspectAt (p : Sierra) (md : Meta) (i : Nat) :
    Option (PLift (strictMeaning p md i = some (site i))) :=
  match h : sourceAt p md i with
  | some (action,args,brs) =>
    if ok : action = (row i).1 ∧ args = (row i).2.1 ∧ branchTargets i brs = (row i).2.2 ∧
        (deferredAt p md i).isNone ∧ action ≠ .inverse then
      some ⟨by
        obtain ⟨rfl,rfl,eq,hd,hi⟩ := ok
        rw [site, ← eq]
        exact Automatic.ordinary h (Option.isNone_iff_eq_none.mp hd) hi⟩
    else none
  | none => none

private def inspectPath (p : Sierra) (md : Meta) (path : List Nat) :
    Except String (PLift (∀ i ∈ path, strictMeaning p md i = some (site i))) := do
  match h : path.find? (fun i => (inspectAt p md i).isNone) with
  | some i => throw s!"counter getter differs at statement {i}"
  | none =>
    return ⟨fun i hi => by
      have someSite : (inspectAt p md i).isSome := by
        have := List.find?_eq_none.mp h i hi
        cases g : inspectAt p md i <;> simp_all
      exact (Option.get _ someSite).down⟩

/-- Recover the proof from the actual strict Sierra operations, gas and targets. -/
def inspect (p : Sierra) (md : Meta) : Except String (PLift (Matches (strictMeaning p md))) :=
  inspectPath p md path

private def suffix := [28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]

/-- A match on both sides of a successful, narrow StorageRead. -/
structure Success (P : Nat → Option PStmt) : Prop where
  /-- Through the actual syscall. -/
  start : Matches P
  /-- From the reply to the enum wrapper and final stores. -/
  resume : ∀ i ∈ suffix, P i = some (site i)
  /-- Exact order of all six return cells. -/
  done : P 46 = some (.ret [28,33,23,41])

/-- Validate the return and the continuation as well as the request. -/
def inspectSuccess (p : Sierra) (md : Meta) :
    Except String (PLift (Success (strictMeaning p md))) := do
  let ⟨start⟩ ← inspect p md
  let ⟨resume⟩ ← inspectPath p md suffix
  match h : p.stmts[46]? with
  | some (SStmt.ret ys) =>
    if eq : ys = [28,33,23,41] then
      return ⟨⟨start,resume,by rw [← eq]; exact strictRet h⟩⟩
    else throw "counter getter return order"
  | _ => throw "missing getter return"

variable {P : Nat → Option PStmt} {H : RunContext} {vs : List Sierra.Value}

/-- Live values immediately before the syscall. -/
def request (rc gas sys : Felt) : Refine.Env Sierra.Value :=
  [(20,[Felt.ofInt key]),(21,[0]),(5,[gas]),(4,[rc+1]),(2,[sys])]

private theorem address (m : Matches P) (rc gas sys a : Felt) :
    Forced P H 15 [(11,[a,a]),(5,[gas]),(4,[rc+1]),(2,[sys])] 27 (request rc gas sys) := by
  let x := Felt.ofInt key
  refine (next (s := nothing) (args := []) (xs := []) (ins := []) (ys := [])
    (m 15 (by decide)) rfl rfl nothing_det ⟨rfl,rfl,rfl⟩ rfl).trans ?_
  refine (next (s := dropValue) (args := [11]) (xs := []) (ins := [[a,a]]) (ys := [])
    (m 16 (by decide)) rfl ⟨_,rfl⟩ dropValue_det ⟨rfl,⟨_,rfl⟩,rfl⟩ rfl).trans ?_
  refine (next (s := felt252Const key) (args := []) (xs := [14]) (ins := []) (ys := [[x]])
    (m 17 (by decide)) rfl rfl (felt252Const_det _) ⟨rfl,rfl,rfl⟩ rfl).trans ?_
  refine (next (s := structConstruct) (args := [14]) (xs := [15]) (ins := [[x]]) (ys := [[x]])
    (m 18 (by decide)) rfl trivial structConstruct_det ⟨rfl,rfl⟩ rfl).trans ?_
  refine (next (s := duplicate) (args := [15]) (xs := [16,17]) (ins := [[x]]) (ys := [[x],[x]])
    (m 19 (by decide)) rfl ⟨_,rfl⟩ duplicate_det ⟨rfl,_,rfl,rfl⟩ rfl).trans ?_
  refine (next (s := dropValue) (args := [16]) (xs := []) (ins := [[x]]) (ys := [])
    (m 20 (by decide)) rfl ⟨_,rfl⟩ dropValue_det ⟨rfl,⟨_,rfl⟩,rfl⟩ rfl).trans ?_
  refine (next (s := structDeconstruct [1]) (args := [17]) (xs := [18]) (ins := [[x]]) (ys := [[x]])
    (m 21 (by decide)) rfl ⟨_,rfl,rfl⟩ (structDeconstruct_det _) ⟨rfl,_,rfl,rfl⟩ rfl).trans ?_
  refine (keep (x := 18) (y := 19) [x] (m 22 (by decide)) rfl).trans ?_
  refine (next (s := passthrough) (args := [19]) (xs := [20]) (ins := [[x]]) (ys := [[x]])
    (m 23 (by decide)) rfl trivial passthrough_det ⟨rfl,rfl⟩ rfl).trans ?_
  refine (next (s := felt252Const 0) (args := []) (xs := [21]) (ins := []) (ys := [[0]])
    (m 24 (by decide)) rfl rfl (felt252Const_det _) ⟨rfl,rfl,rfl⟩ rfl).trans ?_
  refine (keep (x := 21) (y := 21) [0] (m 25 (by decide)) rfl).trans ?_
  exact keep (x := 20) (y := 20) [x] (m 26 (by decide)) rfl

/-- Entry variable bindings for an empty calldata span. -/
def args (rc gas sys a : Felt) : Refine.Env Sierra.Value :=
  Refine.Env.ofList [0,1,2,3] [[rc],[gas],[sys],[a,a]]

/-- The entire funded prefix forces exactly one storage request. -/
theorem funded (m : Matches P) (rc gas sys a rest : Felt) (bound : gas.val < 2^64)
    (paid : 4480 ≤ gas.val) (diff : rest.val = gas.val - 4480) :
    Forced P H 0 (args rc gas sys a) 27 (request rc rest sys) := by
  refine (next (s := passthrough) (args := []) (xs := []) (ins := []) (ys := [])
    (m 0 (by decide)) rfl trivial passthrough_det ⟨rfl,rfl⟩ rfl).trans ?_
  have withdraw : P 1 = some (.invoke (fun _ => withdrawGas 4480) [0,1] [(2,[4,5]),(66,[6,7])]) :=
    m 1 (by decide)
  refine (advance (ins := [[rc],[gas]]) (ys := [[rc+1],[rest]]) (b := 0) (t := 2) (xs := [4,5])
    withdraw rfl ⟨rc,gas,rfl,Nat.lt_trans bound (by decide)⟩ (withdrawGas_det 4480)
    ⟨rc,gas,rest,rfl,rfl,.inl ⟨rfl,paid,diff⟩⟩ rfl rfl).trans ?_
  refine (next (s := nothing) (args := []) (xs := []) (ins := []) (ys := [])
    (m 2 (by decide)) rfl rfl nothing_det ⟨rfl,rfl,rfl⟩ rfl).trans ?_
  refine (next (s := structDeconstruct [2]) (args := [3]) (xs := [8]) (ins := [[a,a]]) (ys := [[a,a]])
    (m 3 (by decide)) rfl ⟨_,rfl,rfl⟩ (structDeconstruct_det _) ⟨rfl,_,rfl,rfl⟩ rfl).trans ?_
  have pop : P 4 = some (.invoke (fun _ => arrayPopFront 1 false) [8] [(5,[9,10]),(15,[11])]) :=
    m 4 (by decide)
  refine (advance (ins := [[a,a]]) (ys := [[a,a]]) (b := 1) (t := 15) (xs := [11])
    pop rfl ⟨_,_,rfl⟩ (arrayPopFront_det 1 false)
    ⟨_,_,rfl,.inr ⟨rfl,rfl,rfl⟩⟩ rfl rfl).trans ?_
  exact address m rc rest sys a

/-- Execution of exactly the continuation selected by a read reply. -/
def Resume (P : Nat → Option PStmt) (H : RunContext) (rc sys : Felt) (r : SystemCall.Reply)
    (vs : List Sierra.Value) : Prop :=
  ∃ t xs, routes[r.branch]? = some (t,xs) ∧ (op.results sys r).length = xs.length ∧
    Returns P H t (Refine.Env.setAll [(4,[rc+1])] xs (op.results sys r)) vs

/-- A funded invocation returns exactly when the actual System record contains
the precise request including the key, a reply, and the selected continuation
returns. No claim about which reply the host will provide is assumed. -/
theorem read_iff (m : Matches P) (rc gas sys a rest : Felt) (bound : gas.val < 2^64)
    (paid : 4480 ≤ gas.val) (diff : rest.val = gas.val - 4480) :
    Returns P H 0 (args rc gas sys a) vs ↔
      ∃ addr reply, op.Address sys addr ∧ op.InputAt H.heap addr rest [[0],[Felt.ofInt key]] ∧
        op.OutputAt H.heap addr reply ∧ Resume P H rc sys reply vs := by
  rw [(funded m rc gas sys a rest bound paid diff).raw]
  have code : P 27 = some (.invoke (syscallFrame op).atRun [5,2,21,20] routes) := m 27 (by decide)
  constructor
  · intro run
    cases run with
    | invoke hp hv _ rel route len tail =>
      cases Option.some.inj (hp.symm.trans code)
      have get : (request rc rest sys).get [5,2,21,20] = some [[rest],[sys],[0],[Felt.ofInt key]] := rfl
      cases Option.some.inj (hv.symm.trans get)
      obtain ⟨g,p,xs,addr,reply,eq,ha,input,output,rfl,rfl⟩ := rel
      simp only [List.cons.injEq, and_true] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨addr,reply,ha,input,output,_,_,route,len,tail⟩
    | _ => simp [code] at *
  · rintro ⟨addr,reply,ha,input,output,t,xs,route,len,tail⟩
    exact .invoke (vals := [[rest],[sys],[0],[Felt.ofInt key]]) code rfl ⟨_,_,_,rfl,rfl⟩
      ⟨_,_,_,addr,reply,rfl,ha,input,output,rfl,rfl⟩ route len tail

/-- Even at gas 9,480 (19,480 before charging the call), a storage record
cannot be omitted. This falsifies the all-context totality obligation. -/
theorem no_family (m : Matches P) (rc sys a : Felt) (o : Outcome) :
    ¬ ∀ H, TypedFlow.Family P H 0 (args rc 9480 sys a) o := by
  intro total
  let H : RunContext := ⟨fun _ => none,0⟩
  have run := ((total H).exact (o.render 0)).mpr ⟨0,rfl⟩
  obtain ⟨addr,_,_,input,_⟩ :=
    (read_iff m rc 9480 sys a 5000 (by decide) (by decide) (by decide)).mp run
  have bad : (none : Option Felt) = some (Felt.ofInt op.selector) := input.2.1
  contradiction

end HairyCairoChecker.V1.MeteredRead
