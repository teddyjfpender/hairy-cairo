import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoSpec.Refine.AutomaticOutcome

/-! # Certified arithmetic outcomes

This policy checks the one-element panic helper as a terminal allocation.
A caller can only return the exact callee result or wrap its error tuple as
the second variant. No array type enters the ordinary type environment.
-/

namespace HairyCairoChecker.V1.AutomaticOutcome

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

private def reject {α : Type} (i : Nat) (reason : String) : Except String α :=
  .error s!"OBL-AUTO-OUTCOME: statement {i}: {reason}"

-- Concrete UserType ids of core::panics::PanicResult<(T,)> in both pinned
-- releases. Check the success tuple against the very same T.
private def resultTag (p : Sierra) (t : Nat) : Option (List Nat) := do
  if plainType p t "u32" then
    return [3312682938,806230876,2089360932,2994379634,832942750,2503675423,3437472202,61571115]
  if plainType p t "u64" then
    return [3969743382,3544830239,2759806925,1208203740,1135699262,1974466481,3934784731,32392991]
  if plainType p t "u128" then
    return [938926249,2720819133,2261374497,1894482614,431649072,1096303158,3428861517,49427478]
  guard (Automatic.pairId p == some t)
  return [30477868,3404106661,975814687,1335476931,1169069601,2874068884,3942277235,47072082]

private structure Layout where
  result : Nat
  data : Ty
  tuple : Nat
  marker : Nat
  field : Nat
  rc : Nat
  helper : Nat

private def layout (p : Sierra) : Option Layout := do
  let [(id,d)] := p.types.filter (fun (id,_) => (Automatic.successLayout p id).isSome) | none
  let (data, tuple, array) ← Automatic.successLayout p id
  let [ok,_] ← Automatic.members d "Enum" | none
  let good ← p.types.lookup ok
  let bad ← p.types.lookup tuple
  let [t] ← Automatic.members good "Struct" | none
  let [marker,_] ← Automatic.members bad "Struct" | none
  let tag ← resultTag p t
  guard (Automatic.userId d == some tag && Automatic.userId good == Automatic.userId bad)
  let field ← Automatic.uniqueType p "felt252" typeArg []
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  guard ((← Automatic.uniqueType p "Array" typeArg [field] 2) == array)
  -- Neither the result nor its components can have a second nominal alias.
  for n in [id,ok,tuple,marker,t] do
    let decl ← p.types.lookup n
    let aliases := p.types.filter fun (_,other) =>
      other.generic == decl.generic && Automatic.userId other == Automatic.userId decl &&
        (decl.generic != "Struct" || Automatic.members other "Struct" == Automatic.members decl "Struct")
    guard (aliases.length == 1)
  let [helper] := p.funcs.filter fun f => f.rets == [tuple] && f.params.map Prod.snd == [field]
    | none
  guard (p.funcs.any fun f => f.rets == [id] || f.rets == [rc,id])
  let some (.invoke lf _ _) := p.stmts[helper.entry]? | none
  guard ((p.libfuncs.lookup lf).any fun op => op.generic == "array_new")
  for name in ["u32","u64","u128"] do
    guard ((p.types.filter fun (_,op) => op.generic == name).length ≤ 1)
  guard (p.funcs.all fun f =>
    f.params.all fun (_,n) => n == field || n == rc || (resultTag p n).isSome)
  return ⟨id,data,tuple,marker,field,rc,helper.entry⟩

private def signature (l : Layout) (f : SFunc) : Option Post := do
  let ins := f.params.map Prod.snd
  if f.rets == [l.tuple] then
    guard (if f.entry == l.helper then ins == [l.field] else ins.isEmpty)
    return .payload
  if f.rets == [l.result] && ins.isEmpty then return .result l.result l.data false
  guard (f.rets == [l.rc,l.result] && ins.head? == some l.rc && !ins.tail.contains l.rc)
  return .result l.result l.data true

/-- The observable postcondition for a declared signature, never an input domain. -/
def post (p : Sierra) (f : SFunc) : Option Post := do
  signature (← layout p) f

private def matchesDecl (d : Decl) (name : String) (ty : Nat) : Bool :=
  d.generic == name &&
  if name == "enum_init" then
    match d.args with
    | [a,b] => typeArg a == some ty && valueArg b == some 1
    | _ => false
  else d.args.mapM typeArg == some [ty]

private def bindAt (p : Sierra) (md : Meta) (i : Nat) (op : Impl) (name : String)
    (ty : Nat) (args : List Nat) :
    Except String {x // strictMeaning p md i = some (.invoke op.sem args [(i+1,[x])])} := do
  let some (.invoke lf _ _) := p.stmts[i]? | reject i s!"missing {name}"
  let some d := p.libfuncs.lookup lf | reject i "missing declaration"
  unless matchesDecl d name ty do reject i s!"expected {name} on {ty}"
  match src : sourceAt p md i with
  | some (actual, vs, [⟨none,[x]⟩]) =>
    if eq : actual = op ∧ vs = args ∧ deferredAt p md i = none ∧ actual ≠ .inverse then
      return ⟨x, by
        obtain ⟨rfl,rfl,hd,hi⟩ := eq
        exact Automatic.ordinary src hd hi⟩
    else reject i s!"wrong {name} invocation"
  | _ => reject i s!"expected a single {name} fallthrough"

private def saveAt (p : Sierra) (md : Meta) (i ty x : Nat) :
    Except String (PLift (Bind (strictMeaning p md) i Sierra.identity [x] x)) := do
  let ⟨y,h⟩ ← bindAt p md i .storeTemp "store_temp" ty [x]
  if eq : y = x then return ⟨eq ▸ h⟩
  else reject i "unexpected store result"

private def retAt (p : Sierra) (md : Meta) (i : Nat) (args : List Nat) :
    Except String (PLift (strictMeaning p md i = some (.ret args))) := do
  match src : p.stmts[i]? with
  | some (.ret actual) =>
    if h : actual = args then return ⟨h ▸ strictRet src⟩
    else reject i "wrong final bindings"
  | _ => reject i "expected terminal return"

private def helper (p : Sierra) (md : Meta) (l : Layout) (i : Nat) (T : Refine.Env Ty) :
    Except String (TypedFlow.Flow (strictMeaning p md) i T .payload) := do
  unless i == l.helper do reject i "allocation outside the helper"
  let [(a,_)] := T | reject i "unexpected live bindings at allocation"
  let ⟨b, alloc⟩ ← bindAt p md i .arrayNew "array_new" l.field []
  let ⟨c, append⟩ ← bindAt p md (i+1) .arrayAppend "array_append" l.field [b,a]
  let ⟨d, marker⟩ ← bindAt p md (i+2) .structConstruct "struct_construct" l.marker []
  let ⟨e, pack⟩ ← bindAt p md (i+3) .structConstruct "struct_construct" l.tuple [d,c]
  let ⟨store⟩ ← saveAt p md (i+4) l.tuple e
  let ⟨ret⟩ ← retAt p md (i+5) [e]
  if h : (a ≠ b ∧ c ≠ d) ∧ T.find? a = some (scalar .field) then
    return .helper (b := b) (c := c) (d := d) (e := e) ⟨h.1,alloc,append,marker,pack,store,ret⟩ h.2
  else reject i "wrong field or overlapping payload bindings"


private def wrapAt (p : Sierra) (md : Meta) (l : Layout) (i x pad : Nat) (r : Option Nat) :
    Except String {y // Wrap (strictMeaning p md) i x y pad r} := do
  let ⟨y,init⟩ ← bindAt p md i (.enumInit 1 pad) "enum_init" l.result [x]
  match hr : r with
  | none =>
    let ⟨store⟩ ← saveAt p md (i+1) l.result y
    let ⟨ret⟩ ← retAt p md (i+2) [y]
    return ⟨y, hr.symm ▸ Wrap.plain init store ret⟩
  | some k =>
    let ⟨rc⟩ ← saveAt p md (i+1) l.rc k
    let ⟨store⟩ ← saveAt p md (i+2) l.result y
    let ⟨ret⟩ ← retAt p md (i+3) [k,y]
    if h : k ≠ x ∧ k ≠ y then return ⟨y, hr.symm ▸ Wrap.checked h.1 h.2 init rc store ret⟩
    else reject i "shadowed range pointer"

private def finishCall {p : Sierra} {md : Meta} (l : Layout) {i : Nat} {T : Refine.Env Ty}
    (goal : Post) {entry : Nat} {ps args xs : List Nat} {ins : List Ty} {target : Post}
    (hp : strictMeaning p md i = some (.call entry ps args xs)) (ht : T.get args = some ins)
    (callee : TypedFlow.Flow (strictMeaning p md) entry (Refine.Env.ofList ps ins) target) :
    Except String (TypedFlow.Flow (strictMeaning p md) i T goal) := do
  if eq : target = goal ∧ target.arity = xs.length ∧ xs.Nodup ∧ T.drop args = [] then
    let ⟨ret⟩ ← retAt p md (i+1) xs
    return eq.1 ▸ TypedFlow.Flow.forward hp ht callee eq.2.1 eq.2.2.1 ret
  let .result id t _ := goal | reject i "bad payload forwarding"
  let [x] := xs | reject i "expected one payload"
  let r := (T.drop args).head?.map Prod.fst
  if ok : target = .payload ∧ xs = [x] ∧ goal = .result id t r.isSome ∧
      T.drop args = resources r then
    let ⟨_,w⟩ ← wrapAt p md l (i+1) x (t.cells.length-2) r
    return (by
      obtain ⟨htgt,hx,hg,rest⟩ := ok
      rw [hg]
      rw [htgt] at callee
      rw [hx] at hp
      exact .wrap hp ht callee rest w)
  else reject i "only a terminal error wrap or a direct return is allowed"

private abbrev Visit (P : Nat → Option PStmt) :=
  (i : Nat) → (T : Refine.Env Ty) → (goal : Post) → Except String (TypedFlow.Flow P i T goal × Nat)

private def branches {P : Nat → Option PStmt} (go : Nat → Visit P) (i : Nat) (T : Refine.Env Ty)
    (goal : Post) (budget : Nat) : (brs : List (Nat × List Nat)) → (sigs : List (List Ty)) →
    Except String (Arms P T goal brs sigs × Nat)
  | [], [] => .ok (.nil, budget)
  | (t,xs) :: brs, ts :: sigs => do
    unless Automatic.fresh T xs do reject i "conflicting branch bindings"
    if h : ts.length = xs.length then
      let (head,left) ← go budget t (T.setAll xs ts) goal
      let (tail,rest) ← branches go i T goal left brs sigs
      return (.cons h head tail,rest)
    else reject i "branch result count"
  | _, _ => reject i "branch count"

private def visit (p : Sierra) (md : Meta) (l : Layout) :
    Nat → Nat → Visit (strictMeaning p md)
  | 0, _, i, _, _ => reject i "path depth exhausted"
  | depth + 1, budget, i, T, goal => do
    unless budget > 0 do reject i "branch or call budget exhausted"
    match hs : p.stmts[i]? with
    | none => reject i "missing statement"
    | some (.ret args) =>
      unless decide args.Nodup && (T.drop args).isEmpty do reject i "unused or repeated return binding"
      match hg : goal with
      | .payload => reject i "unexpected raw tuple"
      | .result id data rc =>
        if ht : T.get args = some (successPost id data rc) then
          return (hg.symm ▸ TypedFlow.Flow.ret (strictRet (md := md) hs) ht, budget - 1)
        else reject i "incorrect success return"
    | some (.invoke lf args _) =>
      unless args.Nodup do reject i "reused argument"
      match src : sourceAt p md i with
      | some (op, actual, targets) =>
        if h : op = .arrayNew ∧ goal = .payload then
          let body ← helper p md l i T
          return (h.2.symm ▸ body, budget - 1)
        let some d := p.libfuncs.lookup lf | reject i "missing declaration"
        Automatic.applyRule d src fun rule step => do
          if ht : T.get actual = some rule.inputs then
            let (tail,rest) ← branches (visit p md l depth) i
              (T.drop actual) goal budget (branchTargets i targets) rule.outputs
            return (.invoke step rule ht tail,rest)
          else reject i s!"incorrect inputs for {d.generic}"
      | none =>
        match call : directCallAt p md i with
        | none => reject i "unresolved invocation"
        | some (f,actual,xs) =>
          let some ins := Automatic.inputDomains p f | reject i "parameter type"
          let some target := signature l f | reject i "callee result type"
          let ps := f.params.map Prod.fst
          unless Automatic.fresh (T.drop actual) xs && decide ps.Nodup do reject i "call binding conflict"
          if ht : T.get actual = some ins then
            let (callee,rest) ← visit p md l depth budget f.entry (Refine.Env.ofList ps ins) target
            return (← finishCall l goal (Automatic.direct src call) ht callee, rest)
          else reject i "call arguments"


private structure Analysis (p : Sierra) (md : Meta) (f : SFunc) where
  ins : List Ty
  goal : Post
  params : Automatic.inputDomains p f = some ins
  rets : post p f = some goal
  sizes : p.sizesOf (f.params.map Prod.snd) = .ok (ins.map (·.cells.length))
  flow : TypedFlow.Flow (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) ins) goal

private def analyse (p : Sierra) (md : Meta) (f : SFunc) : Except String (Analysis p md f) := do
  let ps := f.params.map Prod.fst
  unless ps.Nodup do reject f.entry "duplicate parameter"
  match hl : layout p, hi : Automatic.inputDomains p f with
  | some l, some ins =>
    match ho : signature l f, hs : p.sizesOf (f.params.map Prod.snd) with
    | some goal, .ok sizes =>
      if h : sizes = ins.map (·.cells.length) then
        let (flow,_) ← visit p md l 1024 4096 f.entry (Refine.Env.ofList ps ins) goal
        return ⟨ins,goal,hi,by simp [post,hl,ho],h ▸ hs,flow⟩
      else reject f.entry "parameter layout mismatch"
    | _, _ => reject f.entry "unsupported signature"
  | _, _ => reject f.entry "unsupported result layout or parameter type"

/-- Evaluate without instantiating any of the address choices. -/
def evaluate (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value) : Except String Outcome :=
  match analyse p md f with
  | .ok a =>
    if Typed a.ins args then .ok (a.flow.run (Refine.Env.ofList (f.params.map Prod.fst) args))
    else reject f.entry "arguments outside semantic domain"
  | .error e => .error e

variable {p : Sierra} {md : Meta} {f : SFunc} {args : List Sierra.Value} {o : Outcome}

theorem evaluate_sound (h : evaluate p md f args = .ok o) (H : RunContext) :
    Automatic.Admissible p f args ∧ (∃ goal, post p f = some goal ∧ goal.Admit o) ∧
    TypedFlow.Family (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) o := by
  unfold evaluate at h
  split at h
  · rename_i a _
    split at h
    · rename_i ht
      cases h
      obtain ⟨allowed,runs⟩ := a.flow.valid _ (ht.env _)
      exact ⟨⟨_,a.params,ht⟩, ⟨_,a.rets,allowed⟩, runs H⟩
    · cases h
  · cases h

/-- All entries are checked against the same complete certificate and declarations.
This is separate from Automatic.check, which requires unique raw values. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Except String Report :=
  (Automatic.validateWith p c cert md (analyse p md)).map (·.val)

variable {c : Casm} {cert : Cert} {r : Report}

private theorem accepted (h : check p c cert md = .ok r) :
    Automatic.Acceptance p c cert md (analyse p md) r :=
  Automatic.evidence (Automatic.validateWith p c cert md (analyse p md)) h

theorem complete (h : check p c cert md = .ok r) : checkComplete p c cert md = .ok r :=
  (accepted h).complete

theorem declared_properties (h : check p c cert md = .ok r) {n : Nat} {d : Decl}
    (hd : (n,d) ∈ p.types) : Automatic.propertiesMatch p n :=
  (accepted h).consistent _ hd

theorem nonvacuous (h : check p c cert md = .ok r) :
    p.funcs ≠ [] ∧ ∀ g ∈ p.funcs, ∃ xs, Automatic.Admissible p g xs := by
  refine ⟨(accepted h).nonempty, fun g hg => ?_⟩
  obtain ⟨a,_⟩ := (accepted h).entries g hg
  obtain ⟨xs,hx⟩ := Typed.inhabited a.ins
  exact ⟨xs, a.ins, a.params, hx⟩

/-- For each legal input, cover all choices in all contexts, including error paths.
Every choice actually realizes a Sierra return. -/
theorem progress (h : check p c cert md = .ok r) (hf : f ∈ p.funcs)
    (ha : Automatic.Admissible p f args) (H : RunContext) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (f.params.map Prod.fst) args
    p.sizesOf (f.params.map Prod.snd) = .ok (args.map List.length) ∧ ¬ IllTyped P H f.entry V ∧
    ∃ o, evaluate p md f args = .ok o ∧ (∃ goal, post p f = some goal ∧ goal.Admit o) ∧
      (∀ ptr, Returns P H f.entry V (o.render ptr)) ∧
      ∀ ys, Returns P H f.entry V ys → ∃ ptr, ys = o.render ptr := by
  obtain ⟨a,ok⟩ := (accepted h).entries f hf
  obtain ⟨ins,hi,ht⟩ := ha
  rw [a.params] at hi
  cases hi
  obtain ⟨allowed,runs⟩ := a.flow.valid _ (ht.env _)
  have family := runs H
  exact ⟨by rw [ht.sizes]; exact a.sizes, family.safe, _, by simp [evaluate,ok,ht],
    ⟨_,a.rets,allowed⟩, fun ptr => (family.exact _).mpr ⟨ptr,rfl⟩, fun ys => (family.exact ys).mp⟩

/-- Conditional only on the same machine run as the deterministic checker.
A real machine trace selects one of the raw returns. It need not realize
every address permitted by the Sierra relation. -/
theorem check_sound {mem : Memory} {base : Nat} {s₀ t : Registers}
    (h : check p c cert md = .ok r) (ha : Automatic.Admissible p f args)
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ∃ o ptr, evaluate p md f args = .ok o ∧
      Returns (strictMeaning p md) ⟨mem,base+c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) args) (o.render ptr) ∧
      (stackRef (o.render ptr).flatten.length).eval mem t = some (o.render ptr).flatten ∧
      t.fp = s₀.fp := by
  obtain ⟨e,hfe,pc⟩ := run.entry
  obtain ⟨enabled,N,hr,ap,rc⟩ := run.trace
  obtain ⟨size,safe,o,eval,_,_,covers⟩ :=
    progress h (List.of_mem_zip hfe).1 ha ⟨mem,base+c.bytecode.toList.length⟩
  obtain ⟨vs,ret,stack,fp⟩ :=
    check_sound_typed p c cert md r (complete h) f e hfe args size mem base s₀ t N
      run.loaded run.bound run.total pc run.frame run.params enabled hr run.ret run.fp ap rc
      (safeTyping _ _) safe
  obtain ⟨ptr,rfl⟩ := covers vs ret
  exact ⟨o,ptr,eval,ret,stack,fp⟩

end HairyCairoChecker.V1.AutomaticOutcome
