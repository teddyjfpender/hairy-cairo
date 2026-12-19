import HairyCairoChecker.SierraCasm.ChargedLayout
import HairyCairoChecker.LirSierra

/-! # Exhaustive checked traversal of one charged round

Every edge is forward within the function except the separately checked
self-tail call. No loop unrolling is used for the all-input theorem.
-/

namespace HairyCairoChecker.V1.Charged

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow (Ty Rule scalar successTy)
open HairyCairoSpec.Refine.Charged
open AutomaticOutcome (bindAt saveAt retAt alignAt matchAt)

private def reject {α : Type} (i : Nat) (reason : String) : Except String α :=
  .error s!"OBL-CHARGED: statement {i}: {reason}"

private def bind {α : Type} [DecidableEq α] (i : Nat) (x y : α) :
    Except String (PLift (x = y)) :=
  if h : x = y then .ok ⟨h⟩ else reject i "incorrect bindings"

private abbrev Visit (P : Nat → Option PStmt) (s : Signature) :=
  (i : Nat) → (T : Refine.Env Ty) → (g : Nat) → (d : Int) →
    Except String (Refine.Charged.Flow P s i T g d × List Nat)

/-- Check the exact terminal sequence for propagating a panic on both resource channels. -/
def wrapAt (p : Sierra) (md : Meta) (l : Layout) (s : Signature) (i r g x : Nat) :
    Except String {y // Wrap (strictMeaning p md) i r g x y (s.data.cells.length-2)} := do
  let ⟨y,init⟩ ← bindAt p md i (.enumInit 1 (s.data.cells.length-2)) "enum_init" s.id [x]
  let ⟨rc⟩ ← saveAt p md (i+1) l.rc r
  let ⟨gas⟩ ← saveAt p md (i+2) l.gas g
  let ⟨store⟩ ← saveAt p md (i+3) s.id y
  let ⟨ret⟩ ← retAt p md (i+4) [r,g,y]
  if h : r ≠ g ∧ r ≠ x ∧ r ≠ y ∧ g ≠ x ∧ g ≠ y then return ⟨y,h,init,rc,gas,store,ret⟩
  else reject i "overlapping panic bindings"

private def branches {P : Nat → Option PStmt} {s : Signature} (go : Nat → Visit P s)
    (i budget : Nat) (T : Refine.Env Ty) (g : Nat) (d : Int) :
    (brs : List (Nat × List Nat)) → (types : List (List Ty)) →
    Except String (Arms P s T g d brs types × List Nat)
  | [], [] => .ok (.nil,[])
  | (j,xs)::brs,ts::types => do
    unless i < j && Automatic.fresh T xs do reject i "back edge or live result"
    if h : ts.length = xs.length ∧ g ∉ xs then
      let (first,seen) ← go budget j (T.setAll xs ts) g d
      let (rest,more) ← branches go i (budget-seen.length) T g d brs types
      return (.cons h.1 h.2 first rest,seen ++ more)
    else reject i "incorrect branch result or shadowed gas"
  | _, _ => reject i "branch count"

private abbrev Prior (P : Nat → Option PStmt) := Option (Σ s, Program P s)

private def callAt (p : Sierra) (md : Meta) (l : Layout) (s : Signature)
    (prior : Prior (strictMeaning p md)) (go : Nat → Visit (strictMeaning p md) s)
    (budget i : Nat) (T : Refine.Env Ty) (g : Nat) (d : Int)
    (f : SFunc) (args xs : List Nat)
    (hp : strictMeaning p md i = some (.call f.entry (f.params.map Prod.fst) args xs)) :
    Except String (Refine.Charged.Flow (strictMeaning p md) s i T g d × List Nat) := do
  unless decide args.Nodup && Automatic.fresh (T.drop args) xs do reject i "aliased call"
  if let some (_,word) := l.wrappers.find? (fun (w,_) => decide (w = f)) then
    let some (r,_) := List.find? (·.2 == scalar .rc) T | reject i "missing range token"
    unless (T.drop [r,g]).isEmpty do reject i "live data at panic"
    let [x] := xs | reject i "panic return"
    let ⟨hx⟩ ← bind i xs [x]
    let ⟨payload⟩ ← payloadAt p md l f word
    let ⟨_,wrap⟩ ← wrapAt p md l s (i+1) r g x
    if h : args = [] ∧ f.params.map Prod.fst = [] ∧
        T.find? r = some (scalar .rc) ∧ T.find? g = some (scalar .gas) ∧ d ≤ s.room then
      return (.panic (by rw [h.1,h.2.1,hx] at hp; exact hp) payload wrap h.2.2.1 h.2.2.2.1 h.2.2.2.2,List.range' i 6)
    else reject i "wrong panic signature or budget"
  unless (T.drop args).isEmpty do reject i "saved data across a charged call"
  let r :: owner :: rest := args | reject i "missing caller resources"
  let ⟨ha⟩ ← bind i args (r::owner::rest)
  if same : owner = g ∧ T.find? g = some (scalar .gas) then
    have token := same.2
    if f = l.loop ∧ s.entry = l.loop.entry then
      let ⟨ret⟩ ← retAt p md (i+1) xs
      if h : f.entry = s.entry ∧ f.params.map Prod.fst = s.ps ∧ xs.Nodup ∧
          xs.length = 3 ∧ T.get (r::g::rest) = some s.ins ∧ d < 0 then
        return (.recur (by rw [h.1,h.2.1,ha,same.1] at hp; exact hp) ret h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 token h.2.2.2.2.2,[i,i+1])
      else reject i "self call lacks strict gas descent, signature or tail return"
    let some ⟨child,callee⟩ := prior | reject i "unproved non-tail dependency"
    unless signature p l f == some child do reject i "unexpected charged callee"
    if h : f.entry = child.entry ∧ f.params.map Prod.fst = child.ps ∧
        T.get (r::g::rest) = some child.ins ∧ d ≤ 0 ∧ child.room ≤ s.room then
      if owned : child.id = s.id ∧ child.data = s.data then
        let ⟨ret⟩ ← retAt p md (i+1) xs
        if names : xs.Nodup ∧ xs.length = 3 then
          return (.forward (by rw [h.1,h.2.1,ha,same.1] at hp; exact hp) ret names.1 names.2 h.2.2.1 token callee owned h.2.2.2,[i,i+1])
        else reject i "tail results"
      let [a,b,x] := xs | reject i "callee needs three result groups"
      let ⟨hx⟩ ← bind i xs [a,b,x]
      let ⟨(good,j,bad),test⟩ ← matchAt p md (i+1) child.id x child.data.cells.length
      unless i+2 < j && good != a && bad != a && bad != b do reject i "match arms"
      discard <| alignAt p md (i+2)
      let ⟨align⟩ ← alignAt p md j
      let ⟨_,wrap⟩ ← wrapAt p md l s (j+1) a b bad
      if valid : child.data.flat ∧ a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ b ≠ good then
        let live := after T (r::g::rest) a b x (scalar .rc) (scalar .gas)
        let (success,seen) ← go (budget-8) (i+2) (live.set good child.data) b s.room
        return (.project (by rw [h.1,h.2.1,ha,same.1,hx] at hp; exact hp) h.2.2.1 token callee h.2.2.2 valid.1 valid.2 test align wrap success,
          i :: (i+1) :: seen ++ List.range' j 6)
      else reject i "invalid charged match bindings"
    else reject i "wrong charged signature or caller budget"
  else reject i "missing or substituted gas"

/-- Only the nullary tracking operation can use this no-op rule. -/
def enable : Rule (fun _ => Sierra.passthrough) :=
  TypedFlow.single _ [] [] (fun _ => []) passthrough_det fun _ h => by
    cases h
    exact ⟨.nil,trivial,rfl,rfl⟩

private def visit (p : Sierra) (md : Meta) (l : Layout) (s : Signature)
    (prior : Prior (strictMeaning p md)) (stop : Nat) :
    Nat → Nat → Visit (strictMeaning p md) s
  | 0, _, i, _, _, _ => reject i "round depth exhausted"
  | depth+1, budget, i, T, g, d => do
    unless budget > 0 && s.entry ≤ i && i < stop do reject i "function boundary or round size"
    let go := visit p md l s prior stop depth
    match hs : p.stmts[i]? with
    | none => reject i "no statement"
    | some (.ret args) =>
      unless decide args.Nodup && (T.drop args).isEmpty do reject i "live or repeated return value"
      let [r,_,x] := args | reject i "result groups"
      let ⟨eq⟩ ← bind i args [r,g,x]
      if h : T.find? r = some (scalar .rc) ∧ T.find? g = some (scalar .gas) ∧
          T.find? x = some (successTy s.id s.data) ∧ d ≤ s.room then
        return (.ret (strictRet (by rw [hs,eq])) h.1 h.2.1 h.2.2.1 h.2.2.2,[i])
      else reject i "incorrect return types or budget"
    | some (.invoke lf args _) =>
      unless args.Nodup do reject i "reused argument"
      let some decl := p.libfuncs.lookup lf | reject i "missing declaration"
      match src : sourceAt p md i with
      | none =>
        unless decl.generic == "function_call" do reject i "unresolved operation"
        match hc : directCallAt p md i with
        | none => reject i "unresolved call"
        | some (f,actual,xs) =>
          callAt p md l s prior go budget i T g d f actual xs (Automatic.direct src hc)
      | some (op,actual,targets) =>
        if let .withdrawGas k := op then
          let [r,_] := actual | reject i "withdrawal arguments"
          let [⟨none,[a,b]⟩,⟨some j,[u,v]⟩] := targets | reject i "withdrawal arms"
          let rest := T.drop [r,g]
          unless i == l.loop.entry+1 && decl.args.isEmpty && k > 0 && i+1 < j &&
              Automatic.fresh rest [a,b] && Automatic.fresh rest [u,v] do
            reject i "withdrawal position, amount or outputs"
          let ⟨step⟩ ← OutcomeSteps.invoke p md i "withdraw_gas" (.withdrawGas k)
            [r,g] [(i+1,[a,b]),(j,[u,v])]
          if h : T.find? r = some (scalar .rc) ∧ T.find? g = some (scalar .gas) then
            let types := [scalar .rc,scalar .gas]
            let (paid,seen) ← go (budget-1) (i+1) (rest.setAll [a,b] types) b (d-k)
            let (low,more) ← go (budget-1-seen.length) j (rest.setAll [u,v] types) v d
            return (.debit step h.1 h.2 paid low,i::seen ++ more)
          else reject i "withdrawal tokens"
        if let .redepositGas k := op then
          let [⟨none,[y]⟩] := targets | reject i "refund outputs"
          unless decl.args.isEmpty && Automatic.fresh (T.drop [g]) [y] do reject i "refund bindings"
          let ⟨step⟩ ← OutcomeSteps.step p md i "redeposit_gas" (.redepositGas k) [g] [y]
          if h : T.find? g = some (scalar .gas) ∧ d + k ≤ s.room then
            let (tail,seen) ← go (budget-1) (i+1) ((T.drop [g]).set y (scalar .gas)) y (d+k)
            return (.credit step h.1 h.2 tail,i::seen)
          else reject i "refund token or funded headroom exceeded"
        if op == .storeTemp && actual == [g] then
          let ⟨y,step⟩ ← bindAt p md i .storeTemp "store_temp" l.gas [g]
          unless Automatic.fresh (T.drop [g]) [y] do reject i "shadowed gas store"
          if h : T.find? g = some (scalar .gas) then
            let (tail,seen) ← go (budget-1) (i+1) ((T.drop [g]).set y (scalar .gas)) y d
            return (.store step h tail,i::seen)
          else reject i "wrong gas store"
        let advance {sem : ExecSem} (rule : Rule sem)
            (step : strictMeaning p md i = some (.invoke sem actual (branchTargets i targets))) :
            Except String (Refine.Charged.Flow (strictMeaning p md) s i T g d × List Nat) := do
          if h : T.get actual = some rule.inputs ∧ g ∉ actual then
            let (tail,seen) ← branches go i (budget-1) (T.drop actual) g d
              (branchTargets i targets) rule.outputs
            return (.invoke step rule h.1 h.2 tail,i::seen)
          else reject i s!"incorrect inputs or gas use for {decl.generic}"
        if decl.generic == "enable_ap_tracking" then
          unless decl.args.isEmpty do reject i "tracking arguments"
          if h : op = .passthrough ∧ deferredAt p md i = none then
            return ← advance enable (by rw [h.1] at src; exact Automatic.ordinary src h.2 (by simp))
          else reject i "tracking operation"
        Automatic.applyRule decl src advance

/-- Every statement must be covered by the checked flow, including all
failure paths and the instructions after tail calls. -/
private def compile (p : Sierra) (md : Meta) (l : Layout) (f : SFunc)
    (prior : Prior (strictMeaning p md)) (stop : Nat) :
    Except String (Σ s, Program (strictMeaning p md) s) := do
  let some s := signature p l f | reject f.entry "unsupported signature"
  let r :: g :: ps := s.ps | reject s.entry "missing resource arguments"
  let _ :: _ :: ts := s.ins | reject s.entry "missing resource types"
  unless s.ps.Nodup do reject s.entry "repeated formal"
  if h : g ∉ ps ∧ s.ps = r::g::ps ∧ s.ins = scalar .rc :: scalar .gas :: ts then
    let (flow,seen) ← visit p md l s prior stop 256 2048 s.entry (Refine.Env.ofList s.ps s.ins) g 0
    unless seen.eraseDups.mergeSort (· ≤ ·) == List.range' s.entry (stop-s.entry) do
      reject s.entry "unreached statement or crossed function boundary"
    return ⟨s,close flow (initial h.1 h.2.1 h.2.2)⟩
  else reject s.entry "range and gas must lead the signature"

/-- Extract a closed proof along the actual dependency chain. -/
def user (p : Sierra) (md : Meta) (l : Layout) (f : SFunc) :
    Except String (Σ s, Program (strictMeaning p md) s) := do
  let some (first,_) := l.wrappers.head? | reject f.entry "missing panic helpers"
  let loop ← compile p md l l.loop none first.entry
  if f = l.loop then return loop
  let caller ← compile p md l l.caller (some loop) l.main.entry
  if f = l.caller then return caller
  unless f = l.main do reject f.entry "unknown charged user function"
  compile p md l l.main (some caller) l.loop.entry

end HairyCairoChecker.V1.Charged
