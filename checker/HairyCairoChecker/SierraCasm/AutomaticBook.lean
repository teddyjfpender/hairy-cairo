import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoChecker.SierraCasm.Keccak
import HairyCairoSpec.Refine.AutomaticBookMoves

/-! # Checked outcomes of loops and recursive functions

This policy checks each function body once, against a book of all functions. The
book gives every function a postcondition and a measure. A recursive call is
accepted only with a proof that its measure is smaller, so nothing is unrolled.

The levels, ranks, credits and measures are inferred here without proof. They only
select a book. `TypedFlow.Book` checks every call against it, so a wrong value
leads to a refusal and never to a wrong theorem.
-/

namespace HairyCairoChecker.V1.AutomaticBook

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Book

private def reject {α : Type} (i : Nat) (reason : String) : Except String α :=
  .error s!"OBL-AUTO-OUTCOME: statement {i}: {reason}"

/-! ## Declared panic results -/

/-- The user type of every corelib tuple. -/
def tupleTag :=
  [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]

-- A corelib panic result. Its declared name hashes to its identifier and
-- lies in core::panics, which no other crate can extend. The value
-- relations never read this name: it only labels the structural result.
private def corePanicResult (d : Decl) : Bool := Option.isSome (do
  let u ← ((← d.args.head?).getObjVal? "UserType").toOption
  let name ← (u.getObjValAs? String "debug_name").toOption
  guard (name.startsWith "core::panics::PanicResult::<" && Automatic.userId d == some (Keccak.userId name))
  : Option Unit)

-- Every nominal identifier is the Starknet Keccak of its declared name.
-- A relabelled core type, such as a forged Boolean or u256, has no layout.
private def namedId (d : Decl) : Bool :=
  match Automatic.userId d with
  | none => true
  | some id => Option.isSome (do
      let u ← ((← d.args.head?).getObjVal? "UserType").toOption
      let name ← (u.getObjValAs? String "debug_name").toOption
      guard (Keccak.userId name == id)
      : Option Unit)

/-- The declarations that describe a panic, shared by all panic results. -/
structure Panics where
  /-- Every `PanicResult<(T, ...)>` with its success tuple. -/
  results : List (Nat × Ty)
  /-- The tuple of the marker and the array. -/
  tuple : Nat
  /-- The empty marker. -/
  marker : Nat
  /-- `felt252`. -/
  field : Nat
  /-- `RangeCheck`. -/
  rc : Nat
  /-- `Array<felt252>`. -/
  array : Nat

/-- Decode every declared panic result. The success tuple must decode, and all
results must share one payload tuple. A program without panic results gets an
identifier that no type has, so none of its values is ever read as a panic. -/
def panics (p : Sierra) : Option Panics := do
  let entries := p.types.filter (fun (id,_) => (Automatic.successLayout p id).isSome)
  -- No declaration may have a second, identical nominal alias. Ordinary
  -- helper results and parameters are as exact as the panic results.
  let key := fun (d : Decl) => (d.generic, (Automatic.userId d).getD [],
    (Automatic.userId d).isSome, d.args.drop (if (Automatic.userId d).isSome then 1 else 0))
  guard (p.types.all fun (_,d) => (p.types.filter fun (_,e) => key e == key d).length == 1)
  guard (p.types.all fun (_,d) => namedId d)
  -- Forged permissions remove the layout, also for one entry evaluated alone.
  guard (p.types.all fun (n,_) => Automatic.propertiesMatch p n)
  if entries.isEmpty then
    let unused := 1 + (p.types.map (·.1)).foldl max 0
    return ⟨[],unused,unused,unused,unused,unused⟩
  let field ← Automatic.uniqueType p "felt252" typeArg []
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  let array ← Automatic.uniqueType p "Array" typeArg [field] 2
  let mut results := []
  let mut failures := []
  for (id,d) in entries do
    let (data,tuple,arr) ← Automatic.successLayout p id
    let [ok,_] ← Automatic.members d "Enum" | none
    let good ← p.types.lookup ok
    let bad ← p.types.lookup tuple
    let parts ← Automatic.members good "Struct"
    let [marker,_] ← Automatic.members bad "Struct" | none
    guard (arr == array && corePanicResult d && Automatic.userId good == some tupleTag &&
      Automatic.userId bad == some tupleTag)
    -- `successLayout` compares the sizes of the result and its failure. These are the
    -- success tuple and its members.
    let widths ← (p.sizesOf parts).toOption
    guard (p.typeSize ok == some data.cells.length && widths.sum == data.cells.length)
    for n in id :: ok :: tuple :: marker :: parts do
      let decl ← p.types.lookup n
      let aliases := p.types.filter fun (_,other) =>
        other.generic == decl.generic && Automatic.userId other == Automatic.userId decl &&
          (decl.generic != "Struct" || Automatic.members other "Struct" == Automatic.members decl "Struct")
      guard (aliases.length == 1)
    results := (id,data) :: results
    failures := (tuple,marker) :: failures
  let [(tuple,marker)] := failures.eraseDups | none
  return ⟨results,tuple,marker,field,rc,array⟩

/-! ## The call graph -/

private def calleeAt (p : Sierra) (i : Nat) : Option SFunc := do
  let .invoke lf _ _ ← p.stmts[i]? | none
  let d ← p.libfuncs.lookup lf
  guard (d.generic == "function_call")
  calleeOf p d

private def next (p : Sierra) (i : Nat) : List Nat :=
  match p.stmts[i]? with
  | some (.invoke _ _ brs) => (branchTargets i brs).map (·.1)
  | _ => []

-- Depth-first search. The fuel only bounds a malformed graph.
private def closure (step : Nat → List Nat) : Nat → List Nat → Array Bool → Array Bool
  | 0, _, seen => seen
  | _, [], seen => seen
  | n+1, i :: rest, seen =>
    if seen[i]?.getD true then closure step n rest seen
    else closure step n (step i ++ rest) (seen.setIfInBounds i true)

private def marked (seen : Array Bool) : List Nat :=
  (List.range seen.size).filter fun i => seen[i]?.getD false

/-- The statements of a function body, in program order. -/
private def bodyOf (p : Sierra) (f : SFunc) : List Nat :=
  marked (closure (next p) (64 * p.stmts.size + 64) [f.entry] (Array.replicate p.stmts.size false))

/-- For every function, the functions that a call can reach. -/
private def calledFrom (p : Sierra) : Array (List Nat) :=
  let direct := p.funcs.toArray.map fun f =>
    ((bodyOf p f).filterMap (calleeAt p)).filterMap (fun g => p.funcs.findIdx? (·.entry == g.entry)) |>.eraseDups
  let n := p.funcs.length
  direct.map fun start =>
    marked (closure (fun k => direct[k]?.getD []) (n * n + 2 * n + 64) start (Array.replicate n false))

/-- Programs that no terminal allocation policy accepts: a cycle in the call graph,
or more than one allocation site. -/
def wanted (p : Sierra) : Bool :=
  let graph := calledFrom p
  (List.range graph.size).any (fun k => (graph[k]?.getD []).contains k) ||
    1 < (p.stmts.toList.filter fun
      | .invoke lf _ _ => (p.libfuncs.lookup lf).any (·.generic == "array_new")
      | _ => false).length

/-! ## Signatures -/

private def gas (p : Sierra) : Nat := (Automatic.gasId p).getD 0

/-- The postcondition of a declared signature. It depends on the types only. The
declared sizes must be those of the data. -/
private def outcomeOf (p : Sierra) (x : Panics) (rets : List Nat) : Option Post := do
  let decode := fun ts : List Nat => do
    let data ← ts.mapM (Automatic.domain p)
    guard ((p.sizesOf ts).toOption == some (data.map (·.cells.length)))
    return data.map (widen (gas p))
  let last ← rets.getLast?
  if last == x.tuple then return .panicking (← decode rets.dropLast) none
  if let some t := x.results.lookup last then
    return .panicking (← decode rets.dropLast) (some (last,t))
  return .ordinary (← decode rets)

/-- The observable postcondition of a function. -/
def post (p : Sierra) (f : SFunc) : Option Post := do
  outcomeOf p (← panics p) f.rets

private structure Fn where
  func : SFunc
  body : List Nat
  sig : Sig
  recursive : Bool

private def Fn.metered (f : Fn) : Bool := f.sig.measure.any (·.2 == .gas)

/-! ## Inference of the measures -/

-- The gas that must be spare before each statement, computed backwards.
private def needs (p : Sierra) (md : Meta) (credit : Nat → Nat) (body : List Nat) : Array Nat :=
  body.reverse.foldl (init := Array.replicate p.stmts.size 0) fun need i =>
    let at' := fun j => need[j]?.getD 0
    let amount := match sourceAt p md i with
      | some (.withdrawGas k,_,brs) => match branchTargets i brs with
        | [(a,_),(b,_)] => max (at' a - k) (at' b)
        | _ => 0
      | some (.redepositGas k,_,_) => k + at' (i+1)
      | some _ => ((next p i).map at').foldl max 0
      | none => match calleeAt p i with
        | some g => credit g.entry + at' (i+1)
        | none => 0
    need.setIfInBounds i amount

-- The spare gas before each statement, as the least over all paths.
private def spares (p : Sierra) (md : Meta) (credit : Nat → Nat) (entry : Nat) (body : List Nat) :
    Array (Option Nat) :=
  body.foldl (init := (Array.replicate p.stmts.size none).setIfInBounds entry (some (credit entry)))
    fun have' i => match have'[i]? with
      | some (some a) =>
        let lower := fun (t : Array (Option Nat)) (jb : Nat × Nat) =>
          t.setIfInBounds jb.1 (some (min jb.2 (((t[jb.1]?).join).getD jb.2)))
        match sourceAt p md i with
        | some (.withdrawGas k,_,brs) => match branchTargets i brs with
          | [(x,_),(y,_)] => [(x,a+k),(y,a)].foldl lower have'
          | _ => have'
        | some (.redepositGas k,_,_) => lower have' (i+1,a-k)
        | some _ => ((next p i).map (·,a)).foldl lower have'
        | none => match calleeAt p i with
          | some g => lower have' (i+1,a - credit g.entry)
          | none => have'
      | _ => have'

private def iterate {α : Type} [BEq α] (step : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => let y := step x; if y == x then x else iterate step n y

private def inferGas (p : Sierra) (md : Meta) (fs : List Fn) : List Fn :=
  let rounds := 4 * fs.length + 16
  let look := fun (t : List (Nat × Nat)) (e : Nat) => (t.lookup e).getD 0
  let credits := iterate (fun t => fs.map fun f => (f.sig.entry,
      if f.metered then ((needs p md (look t) f.body)[f.sig.entry]?).getD 0 else 0))
    rounds (fs.map fun f => (f.sig.entry,0))
  -- A call that keeps nothing above the callee's credit must lower the rank.
  let tight := fs.map fun f =>
    let have' := spares p md (look credits) f.sig.entry f.body
    (f.sig.entry, f.body.filterMap fun i => do
      let g ← calleeAt p i
      let c ← fs.find? (·.sig.entry == g.entry)
      let a ← (have'[i]?).join
      guard (f.metered && c.sig.level == f.sig.level && a ≤ look credits g.entry)
      return g.entry)
  let ranks := iterate (fun t => tight.map fun (e,gs) => (e, (gs.map fun g => look t g + 1).foldl max 0))
    (fs.length + 1) (fs.map fun f => (f.sig.entry,0))
  fs.map fun f => { f with sig := { f.sig with
    credit := look credits f.sig.entry, rank := look ranks f.sig.entry } }

/-- Arguments that may fall, or rise to the top of their type. -/
private def candidates (s : Sig) : List (Nat × Gauge) :=
  s.ins.zipIdx.flatMap fun (t,k) => match range t with
    | some (_,hi) => [(k,.falls),(k,.rises hi)]
    | none => []

private def functions (p : Sierra) (x : Panics) : Option (List Fn) := do
  let graph := calledFrom p
  p.funcs.zipIdx.mapM fun (f,k) => do
    let ins ← Automatic.inputDomains p f
    let goal ← outcomeOf p x f.rets
    let reached := graph[k]?.getD []
    let measure := (ins.findIdx? (· == scalar .gas)).map (·,Gauge.gas)
    let refund := if measure.isSome then
        f.rets.findIdx? fun n => Automatic.domain p n == some (scalar .gas) else none
    return ⟨f, bodyOf p f, ⟨f.entry, f.params.map (·.1), ins.map (widen (gas p)), goal, measure, 0,
      refund, (k :: reached).eraseDups.length, 0⟩, reached.contains k⟩

/-! ## Checking a body -/

section Check

variable {P : Nat → Option PStmt} {book : List Sig} {R : Nat} {s : Sig}

-- Each cached entry carries the checked suffix for one statement and state.
private structure Suffix (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (s : Sig) where
  index : Nat
  state : State
  body : Body P book R s index state

private structure Work (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (s : Sig) where
  left : Nat
  cache : Array (Option (Suffix P book R s))

private abbrev Visit (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (s : Sig) :=
  Work P book R s → (i : Nat) → (S : State) → Except String (Body P book R s i S × Work P book R s)

private def arms (go : Visit P book R s) (i : Nat) (S : State) (args : List Nat) :
    (sigs : List (List Ty)) → (brs : List (Nat × List Nat)) → (gs : Nat → List Fact) →
    Work P book R s → Except String (Arms P book R s brs (S.arms args sigs brs gs) × Work P book R s)
  | ts :: sigs, (t,xs) :: brs, gs, w => do
    unless Automatic.fresh (S.types.drop args) xs do reject i "conflicting branch bindings"
    let (head,w) ← go w t ⟨(S.types.drop args).setAll xs ts, gs 0, S.held⟩
    let (tail,w) ← arms go i S args sigs brs (fun b => gs (b+1)) w
    return (.cons head tail, w)
  | [], brs, _, w => return (by simpa only [State.arms] using Book.Arms.nil, w)
  | _ :: _, [], _, w => return (by simpa only [State.arms] using Book.Arms.nil, w)

private def take {sem : ExecSem} {i : Nat} {args : List Nat} {brs : List (Nat × List Nat)}
    (go : Visit P book R s) (w : Work P book R s) (S : State) (name : String)
    (hp : P i = some (.invoke sem args brs)) (r : Step sem) (gs : Nat → List Fact)
    (moves : Moves sem s.gauge r.inputs r.outputs args brs S.facts gs) :
    Except String (Body P book R s i S × Work P book R s) := do
  if h : S.types.get args = some r.inputs then
    if ok : Cover r.outputs brs ∧ S.Apart args ∧ ∀ br ∈ brs, S.Apart br.2 then
      let (tail,w) ← arms go i S args r.outputs brs gs w
      return (.take hp r h ok.1 ok.2.1 ok.2.2 moves tail, w)
    else reject i s!"branches of {name}"
  else reject i s!"incorrect inputs for {name}"

private def spareOf (x : Nat) : (fs : List Fact) → Option {a // Fact.spare x a ∈ fs}
  | [] => none
  | f :: fs => match f with
    | .spare y a => if h : y = x then some ⟨a, by simp [h]⟩
        else (spareOf x fs).map fun a => ⟨a.1, List.mem_cons_of_mem _ a.2⟩
    | .value _ _ => (spareOf x fs).map fun a => ⟨a.1, List.mem_cons_of_mem _ a.2⟩

private def valueOf (x : Nat) : (fs : List Fact) → Option {d : Felt // Fact.value x [d] ∈ fs}
  | [] => none
  | f :: fs => match f with
    | .value y [d] => if h : y = x then some ⟨d, by simp [h]⟩
        else (valueOf x fs).map fun a => ⟨a.1, List.mem_cons_of_mem _ a.2⟩
    | _ => (valueOf x fs).map fun a => ⟨a.1, List.mem_cons_of_mem _ a.2⟩

private abbrev Moved (sem : ExecSem) (G : Gauge) (ins : List Ty) (outs : List (List Ty))
    (args : List Nat) (brs : List (Nat × List Nat)) (fs : List Fact) :=
  {gs : Nat → List Fact // Moves sem G ins outs args brs fs gs}

private def keep {sem : ExecSem} {G : Gauge} {ins : List Ty} {outs : List (List Ty)}
    {args : List Nat} {brs : List (Nat × List Nat)} {fs : List Fact} :
    Moved sem G ins outs args brs fs := ⟨_, Moves.keep sem G ins outs args brs fs⟩

private def movedSub {limit : Nat} {G : Gauge} {ins : List Ty} {outs : List (List Ty)} {fs : List Fact} :
    (args : List Nat) → (brs : List (Nat × List Nat)) →
    Moved (fun _ => uintOverflowingSub limit) G ins outs args brs fs
  | [_,x,c], [(_,[_,_]),(_,[_,_])] =>
    match spareOf x fs, valueOf c fs with
    | some a, some d => if h : G = .falls then ⟨_, h ▸ Moves.lower a.2 d.2⟩ else keep
    | _, _ => keep
  | _, _ => keep

private def movedAdd {limit : Nat} {G : Gauge} {ins : List Ty} {outs : List (List Ty)} {fs : List Fact} :
    (args : List Nat) → (brs : List (Nat × List Nat)) →
    Moved (fun _ => uintOverflowingAdd limit) G ins outs args brs fs
  | [_,x,c], [(_,[_,_]),(_,[_,_])] =>
    match G, spareOf x fs, valueOf c fs with
    | .rises top, some a, some d => if h : limit ≤ top + 1 then ⟨_, Moves.raise a.2 d.2 h⟩ else keep
    | _, _, _ => keep
  | _, _ => keep

private def movedField {G : Gauge} {outs : List (List Ty)} {fs : List Fact} (op : CellOp) :
    (ins : List Ty) → (args : List Nat) → (brs : List (Nat × List Nat)) →
    Moved (fun _ => felt252BinOp op.fn) G ins outs args brs fs
  | [u,_], [x,c], [(_,[_])] =>
    match op, G, spareOf x fs, valueOf c fs, hr : range u with
    | .sub, .falls, some a, some d, some (lo,_) =>
      if h : d.1.val ≤ lo then ⟨_, Moves.lowerInterval a.2 d.2 hr h⟩ else keep
    | .add, .rises top, some a, some d, some (_,hi) =>
      if h : hi + d.1.val ≤ top ∧ top < PRIME then ⟨_, Moves.raiseInterval a.2 d.2 hr h.1 h.2⟩ else keep
    | _, _, _, _, _ => keep
  | _, _, _ => keep

/-- Follow the measured value through one statement. Constants matter only for a
measure without gas. -/
private def moved (G : Gauge) (ins : List Ty) (outs : List (List Ty)) (fs : List Fact) :
    (op : Impl) → (args : List Nat) → (brs : List (Nat × List Nat)) →
    Moved op.sem G ins outs args brs fs
  | .storeTemp, [_], [(_,[_])] | .rename, [_], [(_,[_])] => ⟨_, Moves.move⟩
  | .dup, [_], [(_,[y,z])] => if h : y ≠ z then ⟨_, Moves.copy h⟩ else keep
  | .passthrough, [_], [(_,[_])] => ⟨_, Moves.cast⟩
  | .trim _, [_], [(_,[]),(_,[_])] => ⟨_, Moves.trim⟩
  | .const _, [], [(_,[_])] => if G = .gas then keep else ⟨_, Moves.constant⟩
  | .sub _, args, brs => movedSub args brs
  | .smallAdd _, args, brs => movedAdd args brs
  | .u128Add, args, brs => movedAdd args brs
  | .feltBinOp op, args, brs => movedField op ins args brs
  | _, _, _ => keep

private def movedWithdraw {k : Nat} {G : Gauge} {ins : List Ty} {outs : List (List Ty)}
    {fs : List Fact} : (args : List Nat) → (brs : List (Nat × List Nat)) →
    Moved (fun _ => withdrawGas k) G ins outs args brs fs
  | [_,x], [(_,[_,_]),(_,[_,_])] => match spareOf x fs with
    | some a => if h : G = .gas then ⟨_, h ▸ Moves.withdraw a.2⟩ else keep
    | none => keep
  | _, _ => keep

/-- Position of the panic value among the operands. -/
private def splitAt (x : Nat) : (args : List Nat) → Option {lr : List Nat × List Nat // args = lr.1 ++ x :: lr.2}
  | [] => none
  | y :: ys => if h : y = x then some ⟨([],ys), by simp [h]⟩
      else (splitAt x ys).map fun ⟨lr,e⟩ => ⟨(y :: lr.1, lr.2), by rw [e]; rfl⟩

private structure Handled (sem : ExecSem) (ls rs : List Ty) (h : Held) where
  branch : Nat
  result : Held
  grow : Nat
  does : Handles sem branch ls rs h result grow

/-- The statements that may touch the panic value, with their exact declared types. -/
private def handled (x : Panics) (d : Decl) (ls rs : List Ty) (h : Held) :
    (op : Impl) → Option (Handled op.sem ls rs h)
  | .arrayAppend =>
    if e : ls = [] ∧ rs = [scalar .field] ∧ h = ⟨x.array,none⟩ ∧ d.generic = "array_append" ∧
        d.args.mapM typeArg = some [x.field] then
      some ⟨0, ⟨x.array,none⟩, _, by obtain ⟨rfl,rfl,rfl,_⟩ := e; exact .append⟩
    else none
  | .structConstruct =>
    if e : ls = [.mk (some x.marker) []] ∧ rs = [] ∧ h = ⟨x.array,none⟩ ∧
        d.generic = "struct_construct" ∧ d.args.mapM typeArg = some [x.tuple] then
      some ⟨0, ⟨x.tuple,none⟩, _, by obtain ⟨rfl,rfl,rfl,_⟩ := e; exact .tuple⟩
    else none
  | .enumInit 1 pad => do
    let [a,b] := d.args | none
    let id ← typeArg a
    let t ← x.results.lookup id
    if e : ls = [] ∧ rs = [] ∧ h = ⟨x.tuple,none⟩ ∧ d.generic = "enum_init" ∧ valueArg b = some 1 ∧
        pad = t.cells.length - 2 then
      some ⟨0, ⟨id,some pad⟩, _, by obtain ⟨rfl,rfl,rfl,_⟩ := e; exact .wrap⟩
    else none
  | .storeTemp =>
    if e : ls = [] ∧ rs = [] ∧ d.generic = "store_temp" ∧ d.args.mapM typeArg = some [h.id] then
      some ⟨0, h, _, by obtain ⟨rfl,rfl,_⟩ := e; exact .move⟩
    else none
  | .rename =>
    if e : ls = [] ∧ rs = [] ∧ d.generic = "rename" ∧ d.args.mapM typeArg = some [h.id] then
      some ⟨0, h, _, by obtain ⟨rfl,rfl,_⟩ := e; exact .move⟩
    else none
  | .enumMatch n w e =>
    if e : ls = [] ∧ rs = [] ∧ n = max w 2 ∧ e = 2 ∧ h.pad = some (w-2) ∧ d.generic = "enum_match" ∧
        d.args.mapM typeArg = some [h.id] ∧ (x.results.lookup h.id).any (·.cells.length == w) then
      some ⟨1, ⟨x.tuple,none⟩, 0, by
        obtain ⟨i,pad⟩ := h
        obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := e
        exact .unwrap⟩
    else none
  | .enumV2 false [w,2] _ =>
    if e : ls = [] ∧ rs = [] ∧ h.pad = some (w-2) ∧ d.generic = "enum_match_v2" ∧
        d.args.mapM typeArg = some [h.id] ∧ (x.results.lookup h.id).any (·.cells.length == w) then
      some ⟨1, ⟨x.tuple,none⟩, 0, by
        obtain ⟨i,pad⟩ := h
        obtain ⟨rfl,rfl,rfl,_⟩ := e
        exact .unwrap⟩
    else none
  | _ => none

/-- The success arm of a result that is known to be a success. -/
private def opened (x : Panics) (d : Decl) : (op : Impl) → Option (Step op.sem)
  | .enumMatch n w e => do
    let [id] ← d.args.mapM typeArg | none
    let t ← x.results.lookup id
    guard (d.generic == "enum_match")
    if h : (n = max t.cells.length 2 ∧ w = t.cells.length ∧ e = 2) ∧ t.flat = true ∧
        [successTy id t].all Ty.readable = true then
      return (by
        obtain ⟨⟨rfl,rfl,rfl⟩,flat,read⟩ := h
        exact (openSuccess id t flat).step read)
    else none
  | .enumV2 false [w,2] _ => do
    let [id] ← d.args.mapM typeArg | none
    let t ← x.results.lookup id
    guard (d.generic == "enum_match_v2")
    if h : w = t.cells.length ∧ t.flat = true ∧ [successTy id t].all Ty.readable = true then
      return (by
        obtain ⟨rfl,flat,read⟩ := h
        exact (openSuccess id t flat).step read)
    else none
  | _ => none

private def Gauge.fits : Gauge → Bool
  | .rises top => decide (top < PRIME)
  | _ => true

private theorem fits_top {g : Gauge} (h : Gauge.fits g = true) : ∀ m, g = .rises m → m < PRIME := by
  rintro m rfl
  simpa [Gauge.fits] using h

/-- Find a reason why the callee is smaller than the caller. -/
private def funded (R : Nat) (s c : Sig) (args : List Nat) (fs : List Fact) :
    Option {spare : Option Nat // Funded R s c args fs spare} :=
  let below := fun (_ : Unit) =>
    if h : c.level < s.level ∧ c.rank < R ∧ c.credit = 0 ∧ (c.measure = none ∨ c.gauge ≠ .gas) ∧
        Gauge.fits c.gauge = true then
      some ⟨none, .lower h.1 h.2.1 h.2.2.1 h.2.2.2.1 (fits_top h.2.2.2.2)⟩
    else none
  match hm : c.measure with
  | none => below ()
  | some (k,g) =>
    match hx : args[k]? with
    | none => below ()
    | some x => match spareOf x fs with
      | none => below ()
      | some a =>
        if h : c.rank < R ∧ g = s.gauge ∧ c.credit ≤ a.1 ∧
            (c.level < s.level ∨ (c.level = s.level ∧ (c.credit < a.1 ∨ c.rank < s.rank))) then
          some ⟨_, .spend h.1 hm hx a.2 h.2.1 h.2.2.1 h.2.2.2⟩
        else below ()

private def recover (go : Visit P book R s) (w : Work P book R s) {i : Nat} (S : State)
    {c : Sig} {args xs : List Nat} {spare : Option Nat} (site : Site P book R s c i S args xs spare)
    {ts : List Ty} : (r : Option (Nat × Ty)) → c.post = .panicking ts r →
    Rescue P book R s c i S args xs spare ts (r.map fun x => x.2.cells.length - 2) →
    Except String (Body P book R s i S × Work P book R s)
  | none, post, rescue => return (.callPanic site post (fun _ e => nomatch e) rescue, w)
  | some t, post, rescue => do
    let (ok,w) ← go w (i+1) (S.called c args xs (ts ++ [successTy t.1 t.2]) spare)
    return (.callPanic site post (fun _ e => Option.some.inj e ▸ ok) rescue, w)

/-- Follow a call. Both the ordinary and the panicking continuation are checked. -/
private def call (go : Visit P book R s) (w : Work P book R s) (x : Panics) {i : Nat} (S : State)
    {c : Sig} {args xs : List Nat} {spare : Option Nat} (site : Site P book R s c i S args xs spare) :
    Except String (Body P book R s i S × Work P book R s) := do
  match post : c.post with
  | .ordinary ts =>
    let (rest,w) ← go w (i+1) (S.called c args xs ts spare)
    return (.callOrdinary site post rest, w)
  | .panicking ts r =>
    let some y := xs.getLast? | reject i "expected a panic result"
    if h : xs = xs.dropLast ++ [y] ∧ S.held = none then
      let id := (r.map Prod.fst).getD x.tuple
      let (bad,w) ← go w (i+1) (S.failed c args xs.dropLast y ts spare
        ⟨id, r.map fun x => x.2.cells.length - 2⟩)
      recover go w S site r post ⟨xs.dropLast, y, id, h.1, h.2, bad⟩
    else reject i "second panic value"
  | _ => reject i "unexpected postcondition"

private def finish (x : Panics) {i : Nat} (S : State) {args : List Nat}
    (hp : P i = some (.ret args)) : Except String (Body P book R s i S) := do
  unless decide args.Nodup && (S.types.drop args).isEmpty do reject i "unused or repeated return binding"
  match held : S.held with
  | none =>
    let some ts := s.post.success? | reject i "the function can only panic"
    if h : S.types.get args = some ts ∧ s.post.success? = some ts ∧ ts.all Ty.readable ∧
        (s.refund.isSome → s.gauge = .gas) ∧ Accounted s args S.facts then
      return .ret hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    else reject i "incorrect success return"
  | some (y,k) =>
    match post : s.post with
    | .panicking ts r =>
      unless k.id == (r.map Prod.fst).getD x.tuple do reject i "wrong panic type"
      if h : args = args.dropLast ++ [y] ∧ S.types.get args.dropLast = some ts ∧ ts.all Ty.readable ∧
          k.pad = r.map (fun x => x.2.cells.length - 2) ∧ (s.refund.isSome → s.gauge = .gas) ∧
          Accounted s args.dropLast S.facts then
        return .fail (h.1 ▸ hp) h.2.1 h.2.2.1 held post h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      else reject i "incorrect panic return"
    | _ => reject i "unexpected panic"

end Check

section Visit

variable {p : Sierra} {md : Meta} {book : List Sig} {R : Nat} {s : Sig}

private def redeposit (go : Visit (strictMeaning p md) book R s) (w : Work (strictMeaning p md) book R s)
    (gid : Nat) {i k : Nat} (S : State) : {args : List Nat} → {brs : List (Nat × List Nat)} →
    strictMeaning p md i = some (.invoke (fun _ => redepositGas k) args brs) →
    Except String (Body (strictMeaning p md) book R s i S × Work (strictMeaning p md) book R s)
  | [x], [(t,[y])], hp => do
    let some a := spareOf x S.facts | reject i "refund without a measured counter"
    unless Automatic.fresh (S.types.drop [x]) [y] do reject i "conflicting branch bindings"
    if h : S.types.find? x = some (counter gid) ∧ s.gauge = .gas ∧ k ≤ a.1 ∧ S.Apart [x] ∧ S.Apart [y] then
      let (tail,w) ← go w t _
      return (.redeposit hp h.1 h.2.1 a.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2 tail, w)
    else reject i "refund above the withdrawn and prepaid gas"
  | _, _, _ => reject i "refund shape"

private def allocate (go : Visit (strictMeaning p md) book R s) (w : Work (strictMeaning p md) book R s)
    (x : Panics) {i : Nat} (S : State) : {args : List Nat} → {brs : List (Nat × List Nat)} →
    strictMeaning p md i = some (.invoke (fun _ => arrayNew) args brs) →
    Except String (Body (strictMeaning p md) book R s i S × Work (strictMeaning p md) book R s)
  | [], [(t,[y])], hp => do
    unless Automatic.fresh S.types [y] do reject i "conflicting branch bindings"
    if free : S.held = none then
      let (tail,w) ← go w t _
      return (.allocate hp free x.array tail, w)
    else reject i "second panic value"
  | _, _, _ => reject i "allocation shape"

private def handle (go : Visit (strictMeaning p md) book R s) (w : Work (strictMeaning p md) book R s)
    (x : Panics) {i : Nat} (S : State) (d : Decl) {op : Impl} {args : List Nat}
    {brs : List (Nat × List Nat)} {y : Nat} {k : Held} (held : S.held = some (y,k))
    (hp : strictMeaning p md i = some (.invoke op.sem args brs)) :
    Except String (Body (strictMeaning p md) book R s i S × Work (strictMeaning p md) book R s) := do
  let some ⟨(l,r),split⟩ := splitAt y args | reject i "expected the panic value"
  match hl : S.types.get l, hr : S.types.get r with
  | some ls, some rs =>
    let some a := handled x d ls rs k op | reject i s!"unsupported use of a panic value by {d.generic}"
    match hb : brs[a.branch]? with
    | some (t,[z]) =>
      unless Automatic.fresh (S.types.drop args) [z] do reject i "conflicting branch bindings"
      let (tail,w) ← go w t (S.without (l ++ y :: r) [z] (some (z,a.result)))
      return (.handle (split ▸ hp) held hl hr hb a.does tail, w)
    | _ => reject i "panic value branch"
  | _, _ => reject i "operands next to a panic value"

private def expand (p : Sierra) (md : Meta) (x : Panics) (book : List Sig) (R : Nat) (s : Sig)
    (go : Visit (strictMeaning p md) book R s) : Visit (strictMeaning p md) book R s := fun w i S => do
  match hs : p.stmts[i]? with
  | none => reject i "missing statement"
  | some (.ret _) => return (← finish x S (strictRet (md := md) hs), w)
  | some (.invoke lf args _) =>
    unless args.Nodup do reject i "reused argument"
    match src : sourceAt p md i with
    | some (op, actual, targets) =>
      let some d := p.libfuncs.lookup lf | reject i "missing declaration"
      if plain : deferredAt p md i = none ∧ op ≠ .inverse then
        have hp := Automatic.ordinary src plain.1 plain.2
        match op, hp with
        | .arrayNew, hp =>
          unless d.generic == "array_new" && d.args.mapM typeArg == some [x.field] do
            reject i "allocation outside a panic"
          allocate go w x S hp
        | .withdrawGas k, hp =>
          unless d.generic == "withdraw_gas" && d.args.isEmpty do reject i "withdrawal declaration"
          let r := (withdraw (gas p) k).step (by simp [withdraw, counter, scalar, Ty.readable, Ty.cells])
          take go w S d.generic hp r _ (movedWithdraw actual (branchTargets i targets)).2
        | .redepositGas _, hp =>
          unless d.generic == "redeposit_gas" && d.args.isEmpty do reject i "redeposit declaration"
          redeposit go w (gas p) S hp
        | op, hp =>
          match held : S.held with
          | some (y,k) =>
            if actual.contains y then return ← handle go w x S d held hp
          | none => pure ()
          if let some r := opened x d op then
            return ← take go w S d.generic hp r _ (keep (sem := op.sem)).2
          let moving := op == .storeTemp || op == .rename
          if moving && (Automatic.ruleFor p d op).any (fun r => r.inputs == [scalar .gas]) then
            match op, hp with
            | .storeTemp, hp | .rename, hp =>
              let r := (forward (counter (gas p))).step (by simp [forward, single, counter, Ty.readable, Ty.cells])
              return ← take go w S d.generic hp r _ (moved s.gauge _ _ S.facts .storeTemp actual _).2
            | _, _ => reject i "counter move"
          let some r := (Automatic.stepFor p d op) <|> (do
              let r ← Automatic.ruleFor p d op
              if read : r.inputs.all Ty.readable then return r.step read else none)
            | reject i s!"no typing rule for {d.generic} or its arguments"
          take go w S d.generic hp r _ (moved s.gauge r.inputs r.outputs S.facts op actual _).2
      else
        Automatic.applyStep d src fun {sem} r hp => take go w S d.generic hp r _ (keep (sem := sem)).2
    | none =>
      match direct : directCallAt p md i with
      | none => reject i "unresolved invocation"
      | some (f,actual,xs) =>
        let some c := book.find? (fun c => c.entry == f.entry) | reject i "callee outside the book"
        unless Automatic.fresh (S.types.drop actual) xs do reject i "call binding conflict"
        let some ⟨spare,fund⟩ := funded R s c actual S.facts | reject i "recursive call: needs gas measure"
        if h : (c.entry = f.entry ∧ c.params = f.params.map (·.1)) ∧ c ∈ book ∧
            S.types.get actual = some c.ins ∧ c.ins.all Ty.readable ∧ xs.Nodup ∧
            c.post.arity = xs.length ∧ S.Apart actual ∧ S.Apart xs then
          call go w x S (spare := spare) (c := c) {
            code := by rw [h.1.1, h.1.2]; exact Automatic.direct src direct
            member := h.2.1
            types := h.2.2.1
            read := h.2.2.2.1
            fund := fund
            nodup := h.2.2.2.2.1
            arity := h.2.2.2.2.2.1
            outside := h.2.2.2.2.2.2.1
            fresh := h.2.2.2.2.2.2.2 }
        else reject i "call arguments"

private def visit (p : Sierra) (md : Meta) (x : Panics) (book : List Sig) (R : Nat) (s : Sig) :
    Nat → Visit (strictMeaning p md) book R s
  | 0 => fun _ i _ => reject i "path depth exhausted"
  | depth+1 => fun w i S => do
    unless w.left > 0 do reject i "branch or call budget exhausted"
    let w := { w with left := w.left - 1 }
    if let some (some done) := w.cache[i]? then
      if h : done.index = i ∧ done.state = S then
        return (h.1 ▸ h.2 ▸ done.body, w)
    let (body,w) ← expand p md x book R s (visit p md x book R s depth) w i S
    return (body, { w with cache := w.cache.setIfInBounds i (some ⟨i,S,body⟩) })

private def checkBody (p : Sierra) (md : Meta) (x : Panics) (book : List Sig) (R : Nat) (s : Sig) :
    Except String (Body (strictMeaning p md) book R s s.entry s.state) :=
  (visit p md x book R s (p.stmts.size + 1) ⟨65536, Array.replicate p.stmts.size none⟩ s.entry s.state).map (·.1)

private def checkBodies (p : Sierra) (md : Meta) (x : Panics) (book : List Sig) (R : Nat) :
    (ss : List Sig) → Except String (Bodies (strictMeaning p md) book R ss)
  | [] => return .nil
  | s :: ss => do
    if sound : s.Sound then
      let body ← checkBody p md x book R s
      return .cons sound body (← checkBodies p md x book R ss)
    else reject s.entry "malformed parameters or measure"

end Visit

/-! ## Measures without gas -/

-- Choose a falling or rising argument for each cycle that has no gas counter.
-- Every combination is tried on the bodies of that cycle, up to a fixed number.
private def assignments : List Fn → List (List Fn)
  | [] => [[]]
  | f :: fs => (candidates f.sig).flatMap fun m =>
      (assignments fs).map fun rest => { f with sig := { f.sig with measure := some m } } :: rest

private def replaceAll (fs new : List Fn) : List Fn :=
  fs.map fun f => (new.find? (·.sig.entry == f.sig.entry)).getD f

private def inferArguments (p : Sierra) (md : Meta) (x : Panics) (R : Nat) (fs : List Fn) : List Fn :=
  let open' := fs.filter fun f => f.recursive && !f.metered
  let levels := (open'.map (·.sig.level)).eraseDups
  levels.foldl (init := fs) fun fs level =>
    -- Equal levels can also come from unrelated cycles. Each one is tried with the other.
    let group := open'.filter (·.sig.level == level)
    if 4 < group.length then fs else
    let found := ((assignments group).take 256).find? fun new =>
      let book := (replaceAll fs new).map (·.sig)
      new.all fun f => (checkBody p md x book R f.sig).toOption.isSome
    match found with
    | some new => replaceAll fs new
    | none => fs

/-! ## The checked program -/

/-- A book whose bodies are all checked. -/
structure Program (p : Sierra) (md : Meta) where
  /-- Signatures and measures. -/
  book : List Sig
  /-- Bound on the ranks. -/
  ranks : Nat
  /-- One checked body per function. -/
  bodies : Bodies (strictMeaning p md) book ranks book

/-- Infer a book, without any proof. -/
def infer (p : Sierra) (md : Meta) : Except String (List Sig × Nat) := do
  let some x := panics p | reject 0 "unsupported result layout"
  let some fs := functions p x | reject 0 "unsupported signature"
  let R := fs.length + 1
  return ((inferArguments p md x R (inferGas p md fs)).map (·.sig), R)

/-- Check every body against any proposed book. A forged book is refused here. -/
def checkBook (p : Sierra) (md : Meta) (book : List Sig) (R : Nat) : Except String (Program p md) := do
  let some x := panics p | reject 0 "unsupported result layout"
  return ⟨book, R, ← checkBodies p md x book R book⟩

/-- Infer a book and check every body against it. -/
def compile (p : Sierra) (md : Meta) : Except String (Program p md) := do
  let (book, R) ← infer p md
  checkBook p md book R

/-- An entry argument leaves room for the credit. -/
private def Room (s : Sig) (ins : List Ty) : Prop :=
  match s.measure with
  | none => s.credit < 2 ^ 128
  | some (k,.gas) => ins[k]? = some (scalar .gas) ∧ 2 ^ 64 + s.credit ≤ 2 ^ 128
  | some (_,g) => s.credit = 0 ∧ Gauge.fits g = true

private instance (s : Sig) (ins : List Ty) : Decidable (Room s ins) := by
  unfold Room
  split <;> infer_instance

private theorem Room.legal {s : Sig} {ins : List Ty} {args : List Sierra.Value} (h : Room s ins)
    (typed : Typed ins args) : s.cost args + s.credit < s.gauge.room := by
  unfold Room at h
  unfold Sig.cost Sig.gauge
  split at h
  · rename_i hm
    simpa [hm, Gauge.room] using h
  · rename_i k hm
    obtain ⟨v,hv,ok⟩ := Aligned.index typed h.1
    obtain ⟨g,rfl,hg⟩ := gas_value ok
    simp only [hm, Option.map_some, Option.getD_some, Gauge.size, Gauge.room,
      List.getD_eq_getElem?_getD, hv, part, List.getElem?_cons_zero]
    omega
  · rename_i k g ng hm
    simp only [hm, Option.map_some, Option.getD_some, h.1, Nat.add_zero]
    have := size_lt (fits_top h.2) (part (args.getD k []) 0)
    cases g with
    | gas => exact (ng rfl).elim
    | _ => exact this

/-- The checked evaluator of one entry, on its declared input domain. -/
def Program.entry {p : Sierra} {md : Meta} (x : Program p md) (f : SFunc) (ins : List Ty) (goal : Post) :
    Except String {run : List Sierra.Value → Outcome // ∀ args, Typed ins args →
      goal.Admit (run args) ∧ ∀ H, TypedFlow.Family (strictMeaning p md) H f.entry
        (Refine.Env.ofList (f.params.map (·.1)) args) (run args)} :=
  match found : x.book.find? (fun c => c.entry == f.entry) with
  | none => reject f.entry "entry outside the book"
  | some c =>
    if h : (c.entry = f.entry ∧ c.params = f.params.map (·.1)) ∧ c.ins = ins.map (widen (gas p)) ∧
        c.post = goal ∧ Room c ins then
      .ok ⟨x.bodies.program c, by
        intro args typed
        have legal : c.Legal args := ⟨by rw [h.2.1]; exact widen_typed typed, h.2.2.2.legal typed⟩
        obtain ⟨good,runs⟩ := x.bodies.correct (List.mem_of_find?_eq_some found) legal
        rw [h.1.1, h.1.2] at runs
        exact ⟨h.2.2.1 ▸ good.1, runs⟩⟩
    else reject f.entry "entry signature or gas range"

end HairyCairoChecker.V1.AutomaticBook
