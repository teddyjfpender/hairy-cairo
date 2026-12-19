import HairyCairoChecker.SierraCasm.ChargedNetworkLayout

/-! # Checked traversal for all charged declarations

Calls may recurse in any direction. Their signatures and funded rank are
checked at every site. Other edges must be strictly forward and inside
the same function. The traversal checks both arms of every result match.
-/

namespace HairyCairoChecker.V1.Charged.Network

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow (Ty Rule scalar successTy)
open HairyCairoSpec.Refine.Charged
open HairyCairoSpec.Refine.Charged.Network (Bodies Failure slot readable)
open AutomaticOutcome (bindAt retAt alignAt matchAt)

private def reject {α : Type} (i : Nat) (reason : String) : Except String α :=
  .error s!"OBL-CHARGED-NETWORK: statement {i}: {reason}"

private def bind {α : Type} [DecidableEq α] (i : Nat) (x y : α) :
    Except String (PLift (x = y)) :=
  if h : x = y then .ok ⟨h⟩ else reject i "incorrect bindings"

private abbrev Visit (P : Nat → Option PStmt) (book : List Signature) (s : Signature) :=
  (i : Nat) → (T : Refine.Env Ty) → (g : Nat) → (d : Int) →
    Except String (Refine.Charged.Network.Flow P book s i T g d × List Nat)

private def branches {P : Nat → Option PStmt} {s : Signature} {book : List Signature} (go : Nat → Visit P book s)
    (i budget : Nat) (T : Refine.Env Ty) (g : Nat) (d : Int) :
    (brs : List (Nat × List Nat)) → (types : List (List Ty)) →
    Except String (Refine.Charged.Network.Arms P book s T g d brs types × List Nat)
  | [], [] => .ok (.nil,[])
  | (j,xs)::brs,ts::types => do
    unless i < j && Automatic.fresh T xs do reject i "back edge or live result"
    if h : ts.length = xs.length ∧ g ∉ xs then
      let (first,seen) ← go budget j (T.setAll xs ts) g d
      let (rest,more) ← branches go i (budget-seen.length) T g d brs types
      return (.cons h.1 h.2 first rest,seen ++ more)
    else reject i "incorrect branch result or shadowed gas"
  | _, _ => reject i "branch count"


private def pending (p : Sierra) (decl : Decl) : Option Nat := do
  guard (decl.generic == "drop")
  let [n] ← decl.args.mapM typeArg | none
  let d ← p.types.lookup n
  guard (d.generic == "Uninitialized")
  let [id] ← d.args.mapM typeArg | none
  guard (Automatic.fieldLocal p id == some n && Automatic.propertiesMatch p n)
  return n

private def dropTy (p : Sierra) (d : Decl) : Option Ty := do
  if let some n := pending p d then return slot n
  let rule ← Automatic.ruleFor p d .drop
  let [t] := rule.inputs | none
  return t

private def cleanup (p : Sierra) (md : Meta) (l : Layout) (s : Signature) (r g bad : Nat) :
    Nat → (i : Nat) → (T : Refine.Env Ty) →
    Except String (PLift (Failure (strictMeaning p md) i T r g bad (s.data.cells.length-2)))
  | 0, i, T => do
    unless (T.drop [r,g]).isEmpty && T.find? r == some (scalar .rc) &&
        T.find? g == some (scalar .gas) do reject i "leftover data on failure"
    let ⟨_,wrap⟩ ← wrapAt p md l.common s i r g bad
    return ⟨.wrap wrap⟩
  | n+1, i, T => do
    let some (.invoke lf [z] _) := p.stmts[i]? | reject i "missing saved drop"
    let some decl := p.libfuncs.lookup lf | reject i "missing saved declaration"
    let some t := dropTy p decl | reject i "missing drop permission"
    let ⟨hp⟩ ← OutcomeSteps.step p md i "drop" .drop [z] []
    if h : T.find? z = some t ∧ r ≠ z ∧ g ≠ z ∧ bad ≠ z then
      let ⟨tail⟩ ← cleanup p md l s r g bad n (i+1) (T.drop [z])
      return ⟨.drop hp h.1 h.2 tail⟩
    else reject i "wrong saved drop or discarded resource"

private def callAt (p : Sierra) (md : Meta) (l : Layout) (s : Signature)
    (rates : Pricing p md) (go : Nat → Visit (strictMeaning p md) l.book s)
    (budget i : Nat) (T : Refine.Env Ty) (g : Nat) (d : Int)
    (f : SFunc) (args xs : List Nat)
    (hp : strictMeaning p md i = some (.call f.entry (f.params.map Prod.fst) args xs)) :
    Except String (Refine.Charged.Network.Flow (strictMeaning p md) l.book s i T g d × List Nat) := do
  unless decide args.Nodup && Automatic.fresh (T.drop args) xs do reject i "aliased call"
  if let some (_,word) := l.common.wrappers.find? (fun (w,_) => decide (w = f)) then
    let some (r,_) := List.find? (·.2 == scalar .rc) T | reject i "missing range token"
    unless (T.drop [r,g]).isEmpty do reject i "live data at panic"
    let [x] := xs | reject i "panic return"
    let ⟨hx⟩ ← bind i xs [x]
    let ⟨payload⟩ ← payloadAt p md l.common f word
    let ⟨_,wrap⟩ ← wrapAt p md l.common s (i+1) r g x
    if h : args = [] ∧ f.params.map Prod.fst = [] ∧
        T.find? r = some (scalar .rc) ∧ T.find? g = some (scalar .gas) ∧ d ≤ s.room then
      return (.panic (by rw [h.1,h.2.1,hx] at hp; exact hp) payload wrap h.2.2.1 h.2.2.2.1 h.2.2.2.2,List.range' i 6)
    else reject i "wrong panic signature or budget"

  let r :: _ :: rest := args | reject i "missing argument resources"
  let ⟨ha⟩ ← bind i args (r::g::rest)
  let some child := signature rates l.common f | reject i "unsupported callee"
  if h : f.entry = child.entry ∧ f.params.map Prod.fst = child.ps ∧
      T.get (r::g::rest) = some child.ins ∧ T.find? g = some (scalar .gas) ∧
      child ∈ l.book ∧ d + child.room < s.room ∧ child.ins.all readable then
    let token := h.2.2.2.1
    let member := h.2.2.2.2.1
    let strict := h.2.2.2.2.2.1
    let read := h.2.2.2.2.2.2
    if let some (.ret _) := p.stmts[i+1]? then
      unless (T.drop args).isEmpty do reject i "live data at tail call"
      let ⟨ret⟩ ← retAt p md (i+1) xs
      if names : xs.Nodup ∧ xs.length = 3 ∧ child.id = s.id ∧ child.data = s.data then
        return (.forward (by rw [h.1,h.2.1,ha] at hp; exact hp) ret names.1 names.2.1
          h.2.2.1 token read member names.2.2 strict,[i,i+1])
      else reject i "different nominal tail result or repeated outputs"
    let [a,b,x] := xs | reject i "callee needs three result groups"
    let ⟨hx⟩ ← bind i xs [a,b,x]
    let ⟨(good,j,bad),test⟩ ← matchAt p md (i+1) child.id x child.data.cells.length
    let live := after T (r::g::rest) a b x (scalar .rc) (scalar .gas)
    unless i+2 < j && Automatic.fresh live [good] && Automatic.fresh live [bad] do
      reject i "match arms or shadowed data"
    discard <| alignAt p md (i+2)
    let ⟨align⟩ ← alignAt p md j
    let count := live.length-2
    let ⟨cleanupProof⟩ ← cleanup p md l s a b bad count (j+1) live
    if valid : child.data.flat ∧ a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ b ≠ good then
      let (success,seen) ← go (budget-8-count) (i+2) (live.set good child.data) b (d+child.room)
      return (.project (by rw [h.1,h.2.1,ha,hx] at hp; exact hp)
        h.2.2.1 token read member strict valid.1 valid.2 test (.align align cleanupProof) success,
        i :: (i+1) :: seen ++ List.range' j (6+count))
    else reject i "invalid charged match bindings"
  else reject i "undeclared signature, gas substitution or non-decreasing prepaid rank"

private def visit (p : Sierra) (md : Meta) (l : Layout) (s : Signature)
    (rates : Pricing p md) (stop : Nat) :
    Nat → Nat → Visit (strictMeaning p md) l.book s
  | 0, _, i, _, _, _ => reject i "round depth exhausted"
  | depth+1, budget, i, T, g, d => do
    unless budget > 0 && s.entry ≤ i && i < stop do reject i "function boundary or round size"
    let go := visit p md l s rates stop depth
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
          callAt p md l s rates go budget i T g d f actual xs (Automatic.direct src hc)
      | some (op,actual,targets) =>
        if let .allocLocal idx 1 := op then
          let some [ty] := decl.args.mapM typeArg | reject i "allocation type"
          let some id := Automatic.fieldLocal p ty | reject i "unknown uninitialized tuple"
          let [⟨none,[x]⟩] := targets | reject i "allocation outputs"
          unless decl.args.length == 1 && Automatic.fresh T [x] && i < s.entry + 2 do
            reject i "allocation scope or outputs"
          let ⟨step⟩ ← OutcomeSteps.step p md i "alloc_local" (.allocLocal idx 1) [] [x]
          if h : g ∉ [x] then
            let (tail,seen) ← go (budget-1) (i+1) ((T.drop []).set x (slot id)) g d
            return (.alloc step h tail,i::seen)
          else reject i "shadowed gas at allocation"
        if let some id := pending p decl then
          let [x] := actual | reject i "slot disposal arguments"
          let ⟨step⟩ ← OutcomeSteps.step p md i "drop" .drop [x] []
          if h : T.find? x = some (slot id) ∧ g ∉ [x] then
            let (tail,seen) ← go (budget-1) (i+1) (T.drop [x]) g d
            return (.discard step h.1 h.2 tail,i::seen)
          else reject i "wrong uninitialized tuple"
        if let .storeLocal := op then
          let some [ty] := decl.args.mapM typeArg | reject i "store type"
          let some id := Automatic.fieldLocal p ty | reject i "unknown uninitialized tuple"
          let [x,y] := actual | reject i "store arguments"
          let [⟨none,[z]⟩] := targets | reject i "store outputs"
          unless Automatic.fresh (T.drop [x,y]) [z] do reject i "store shadowing"
          let ⟨step⟩ ← OutcomeSteps.step p md i "store_local" .storeLocal [x,y] [z]
          let t := Ty.mk (some ty) [.field]
          if h : T.find? x = some (slot id) ∧ T.find? y = some t ∧ g ∉ [x,y] ∧ g ∉ [z] then
            let (tail,seen) ← go (budget-1) (i+1) ((T.drop [x,y]).set z t) g d
            return (.initialize step h.1 h.2.1 rfl rfl h.2.2.1 h.2.2.2 tail,i::seen)
          else reject i "slot or value mismatch"
        if let .withdrawGas k := op then
          let [r,_] := actual | reject i "withdrawal arguments"
          let [⟨none,[a,b]⟩,⟨some j,[u,v]⟩] := targets | reject i "withdrawal arms"
          let rest := T.drop [r,g]
          unless decl.args.isEmpty && k > 0 && i+1 < j &&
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
          let ⟨y,step⟩ ← bindAt p md i .storeTemp "store_temp" l.common.gas [g]
          unless Automatic.fresh (T.drop [g]) [y] do reject i "shadowed gas store"
          if h : T.find? g = some (scalar .gas) then
            let (tail,seen) ← go (budget-1) (i+1) ((T.drop [g]).set y (scalar .gas)) y d
            return (.store step h tail,i::seen)
          else reject i "wrong gas store"
        let advance {sem : ExecSem} (rule : Rule sem)
            (step : strictMeaning p md i = some (.invoke sem actual (branchTargets i targets))) :
            Except String (Refine.Charged.Network.Flow (strictMeaning p md) l.book s i T g d × List Nat) := do
          if h : T.get actual = some rule.inputs ∧ g ∉ actual ∧ rule.inputs.all readable then
            let (tail,seen) ← branches go i (budget-1) (T.drop actual) g d
              (branchTargets i targets) rule.outputs
            return (.invoke step rule h.1 h.2.1 h.2.2 tail,i::seen)
          else reject i s!"incorrect inputs or gas use for {decl.generic}"
        if let .finalizeLocals k := op then
          unless decl.generic == "finalize_locals" && decl.args.isEmpty &&
              (i == s.entry+1 || i == s.entry+2) do reject i "finalization"
          if h : op = .finalizeLocals k ∧ deferredAt p md i = none then
            return ← advance TypedFlow.skip (by rw [h.1] at src; exact Automatic.ordinary src h.2 (by simp))
          else reject i "deferred local finalization"
        if decl.generic == "enable_ap_tracking" then
          unless decl.args.isEmpty do reject i "tracking arguments"
          if h : op = .passthrough ∧ deferredAt p md i = none then
            return ← advance enable (by rw [h.1] at src; exact Automatic.ordinary src h.2 (by simp))
          else reject i "tracking operation"
        if let some rule := extra p decl op then
          if h : deferredAt p md i = none ∧ op ≠ .inverse then
            return ← advance rule (Automatic.ordinary src h.1 h.2)
          else reject i "deferred or unchecked interval operation"
        Automatic.applyRule decl src advance


/-- No hidden body and no unresolved entry. The concrete statement extent
is checked on each declaration, even where callers skip an arm. -/
private def collect (p : Sierra) (md : Meta) (rates : Pricing p md) (l : Layout) :
    (ss : List Signature) → Except String (Bodies (strictMeaning p md) l.book ss)
  | [] => .ok .nil
  | s :: rest => do
    let some stop := l.ends.lookup s.entry | reject s.entry "unknown function boundary"
    let r :: g :: ps := s.ps | reject s.entry "missing resource arguments"
    let _ :: _ :: ts := s.ins | reject s.entry "missing resource types"
    if h : g ∉ ps ∧ s.ps = r::g::ps ∧ s.ins = scalar .rc :: scalar .gas :: ts then
      let (flow,seen) ← visit p md l s rates stop 512 4096 s.entry (Refine.Env.ofList s.ps s.ins) g 0
      unless seen.eraseDups.mergeSort (· ≤ ·) == List.range' s.entry (stop-s.entry) do
        reject s.entry "unreached statement or crossed function boundary"
      let more ← collect p md rates l rest
      return .cons flow (initial h.1 h.2.1 h.2.2) more
    else reject s.entry "range and gas must lead the signature"

/-- Construct the complete recursive graph once per analysis. -/
def compile {p : Sierra} {md : Meta} (rates : Pricing p md) (l : Layout) :=
  collect p md rates l l.book

end HairyCairoChecker.V1.Charged.Network
