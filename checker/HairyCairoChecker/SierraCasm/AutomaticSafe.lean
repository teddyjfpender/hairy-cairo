import HairyCairoChecker.SierraCasm.Semantic
import HairyCairoSpec.Refine.AutomaticSafeRules
import HairyCairoSpec.Refine.AutomaticSafeCalls

/-! # Safe typed returns for complete certificates

This mode applies the relational contract of `AutomaticSafe` to every declared
function. For every admissible input in a context meeting the requested
conditions, no invocation is ill-typed and every return has the declared
shapes. It is weaker than both modes of
`Semantic`: it does not show that a return exists or that it is unique, and a
shape records only the number of cells of an array, a box or a dictionary.

An untrusted search proposes one row of static types for each reachable statement.
`localAt` then checks each row once against the actual `strictMeaning`, with rules
whose proofs are attached. Nothing about the search is assumed.
-/

namespace HairyCairoChecker.V1.AutomaticSafe

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Safe

private def reject {α : Type} (i : Nat) (reason : String) : Except String α :=
  .error s!"OBL-AUTO-SAFE: statement {i}: {reason}"

/-! ## Declared shapes -/

/-- Types whose values are pointers, or records of pointers and raw cells. The
claim about them is their number of cells and nothing else. -/
def opaqueTypes : List String :=
  ["Array", "Box", "Nullable", "Uninitialized", "Felt252Dict", "Felt252DictEntry",
   "SquashedFelt252Dict", "CircuitModulus", "CircuitData", "CircuitInputAccumulator",
   "CircuitDescriptor", "CircuitPartialOutputs", "CircuitOutputs", "CircuitFailureGuarantee",
   "U96Guarantee", "U96LimbsLtGuarantee", "BoundedIntGuarantee", "StorageBaseAddress",
   "GasReserve", "System", "EcPoint", "EcState", "Secp256k1Point", "Secp256r1Point",
   "Sha256StateHandle", "Sha512StateHandle"]

/-- One alternative for each variant, with the selector and padding of the code. -/
def alternatives (count size : Nat) : Nat → List Shape → Shape
  | _, [] => .none
  | k, s :: ss => .alt (tag count k) (size - s.size) s (alternatives count size (k + 1) ss)

/-- An enum with these payloads. Every variant is padded to the largest one. -/
def oneOf (ss : List Shape) : Shape :=
  alternatives ss.length ((ss.map Shape.size).foldl max 0) 0 ss

/-- Whether a value of this type contains one of these types, without following pointers. -/
def mentions (p : Sierra) (raw : List String) : Nat → Nat → Bool
  | 0, _ => false
  | depth + 1, n => match p.types.lookup n with
    | none => false
    | some d => raw.contains d.generic || (match d.generic with
      | "Snapshot" => (d.args.head?.bind typeArg).any (mentions p raw depth)
      | "Struct" | "Enum" => ((Automatic.members d d.generic).getD []).any (mentions p raw depth)
      | _ => false)

/-- Cells of the types in `raw` have no known range. -/
private def decode (p : Sierra) (raw : List String) : Nat → Nat → Nat → Option Shape
  | 0, _, _ => none
  | depth + 1, budget, n => do
    guard (budget > 0)
    let d ← p.types.lookup n
    if d.generic == "GasBuiltin" && d.args.isEmpty then return .gas 0
    if raw.contains d.generic then return .cells (← p.typeSize n)
    let exact := raw.isEmpty || !mentions p raw 64 n
    if let some t := (if exact then Automatic.domain p n else none) then return .ty t
    if let some k := Automatic.orderedRange p n then return .ty (.orderedRange n k)
    if Automatic.productToken p == some n then return .ty (.product n)
    let size ← p.typeSize n
    if opaqueTypes.contains d.generic then return .cells size
    let s ← match d.generic, d.args with
      | "Snapshot", [a] => decode p raw depth (budget - 1) (← typeArg a)
      | "Struct", _ => do
        let ids ← Automatic.members d "Struct"
        guard (ids.length ≤ budget)
        return row (← ids.mapM (decode p raw depth (budget / ids.length)))
      | "Enum", _ => do
        let ids ← Automatic.members d "Enum"
        guard (ids.length ≤ budget)
        return oneOf (← ids.mapM (decode p raw depth (budget / ids.length)))
      -- Only for a point: that it is not zero is not recorded.
      | "NonZero", [a] => do
        let inner ← typeArg a
        guard ((p.types.lookup inner).any (·.generic == "EcPoint"))
        return .cells (← p.typeSize inner)
      | _, _ => none
    guard (s.uniform && (s == .none || s.size == size))
    return s

/-- The declared shape of a type. A gas counter has no slack of its own. Types in `raw` promise no range.
The release check has no such types. -/
def shape (p : Sierra) (n : Nat) (raw : List String := []) : Option Shape := decode p raw 64 4096 n

/-- Shapes of the parameters. -/
def inputs (p : Sierra) (f : SFunc) (raw : List String := []) : Option (List Shape) :=
  (f.params.map (·.2)).mapM (shape p · raw)

/-- Shapes of the results. -/
def outputs (p : Sierra) (f : SFunc) (raw : List String := []) : Option (List Shape) := f.rets.mapM (shape p · raw)

/-- Short text for a refusal. `raw` cells have no known range. -/
private def brief : Shape → String
  | .ty t => if (Shape.ty t).free then s!"raw {t.cells.length}" else s!"typed {t.cells.length}"
  | .gas a => s!"gas+{a}"
  | .cells n => s!"raw {n}"
  | .unit => "unit"
  | .pair a .unit => brief a
  | .pair a b => s!"({brief a}, {brief b})"
  | .none => "never"
  | .alt _ _ x .none => brief x
  | .alt _ _ x rest => s!"[{brief x} | {brief rest}]"

private def operands (ss : List Shape) : String := "; ".intercalate (ss.map brief)

/-! ## Rule selection from the actual shapes -/

private def target (p : Sierra) (raw : List String) (d : Decl) : Option Shape := do
  shape p (← typeArg (← d.args.head?)) raw

/-- A match through a value that cannot exist. -/
private def never (sem : ExecSem) : SRule sem where
  inputs := [.none]
  outputs := []
  valid _ _ _ _ h := by obtain ⟨_, _, h⟩ := Safe.one h; exact h.elim

private def matching {sem : LibfuncSem} {size : Nat} {sizes : List Nat}
    (sel : Selects sem size sizes) : List Shape → List (SRule (fun _ => sem))
  | [.none] => [never _]
  | [e] =>
    match h : e.variants with
    | some xs => if ok : agrees size sizes xs then [choose sel e xs h ok] else []
    | none => []
  | _ => []

private def unrow : Shape → Option (List Shape)
  | .unit => some []
  | .pair a b => (unrow b).map (a :: ·)
  | _ => none

private def constantZero (z o : Shape) : Option (PLift (z.Only 0 ∧ o.Only 1)) :=
  if h : z.is 0 ∧ o.is 1 then some ⟨Shape.is_only h.1, Shape.is_only h.2⟩ else none

/-- Rules that read the actual shapes, tried in order. The first one whose
operands fit is used. -/
def rules (p : Sierra) (d : Decl) (raw : List String) : (op : Impl) → List Shape → List (SRule op.sem)
  | .storeTemp, [s] | .rename, [s] => [move s]
  | .dup, [s] =>
    if d.generic == "get_available_gas" then
      match s with | .gas a => [available a] | _ => []
    else [copy s]
  | .drop, [s] => [erase s]
  | .jump, _ | .branchAlign _, _ | .finalizeLocals _, _ => [Safe.skip]
  | .allocLocal _ n, _ => [reserve n]
  | .storeLocal, [_, s] => if u : s.uniform then [store s u] else []
  | .structConstruct, ss =>
    match target p raw d with | some (.ty _) => [] | _ => [Safe.pack ss]
  | .structDeconstruct sizes, [s] =>
    let from' := fun (o : Option (List Shape)) => match o with
      | some ss => if h : ss.map Shape.size = sizes ∧ ss.all Shape.uniform then
          [(h.1 ▸ Safe.unpack ss h.2 : SRule (fun _ => Sierra.structDeconstruct sizes))] else []
      | none => []
    from' (unrow s) ++ from' ((target p raw d).bind unrow)
  | .constCells ks, [] =>
    match (d.args.head?.bind typeArg).bind (p.types.lookup ·) |>.bind (target p raw) with
    | some s => if h : s.holds (ks.map Felt.ofInt) then [Safe.literal ks s h] else []
    | none => []
  | .enumInit k pad, [x] =>
    match target p raw d with
    | some e => if h : e.accepts (Felt.ofInt k) pad x then [inject k pad x e h] else []
    | none => []
  | .enumMatch _ a b, ss => matching (two_selects a b) ss
  | .enumMatchOne a, ss => matching (one_selects a) ss
  | .enumMatchN n sizes _, ss =>
    if h : 2 < sizes.length then matching (many_selects n sizes h) ss else []
  | .enumMatchZero, _ => [never _]
  | .enumV2 false [] _, [e] => [absurdEnum e]
  | .enumV2 false [a] _, ss => matching (one_selects a) ss
  | .enumV2 false [a, b] _, ss => matching (two_selects a b) ss
  | .enumV2 false (a :: b :: c :: rest) _, ss =>
    matching (many_selects ((a :: b :: c :: rest).foldl max 0) (a :: b :: c :: rest) (by simp)) ss
  | .indexEnum n, [.ty t] =>
    match target p raw d with
    | some e =>
      if h : indexes n t ∧ (List.range n).all (fun k => e.holds [tag n k]) then
        [index n t e (indexes_small h.1) h.2] else []
    | none => []
  | .unsafePanic, _ => [Safe.panic]
  | .withdrawGas k, [_, .gas a] => [withdraw k a]
  | .redepositGas k, [.gas a] => if h : k ≤ a then [redeposit k a h] else []
  | .unspentGas k, [.gas a] => if h : k ≤ a then [Safe.unspent k a h] else []
  | .pricedWithdrawal _ k counts, [_, .gas a] =>
    if h : Price.terms counts = [] ∧ k < 2 ^ 128 then [pricedWithdraw k a counts h.1 h.2] else []
  | .withdrawGasAll k counts, [_, .gas a, _] =>
    if h : Price.terms counts = [] ∧ k < 2 ^ 128 then [withdrawAll k a counts h.1 h.2] else []
  | .pricedRefund query _ k counts, [.gas a] =>
    if h : Price.terms counts = [] ∧ k ≤ a then match query with
      | true => [pricedQuery k a counts h.1 h.2]
      | false => [pricedRedeposit k a counts h.1 h.2]
    else []
  | .getBuiltinCosts _, _ => [costs]
  | .arrayNew, _ => [newArray]
  | .arrayAppend, [_, s] => [append s.size]
  | .arrayPopFront n consume, _ => [popFront n consume]
  | .arrayPopBack n, _ => [popBack n]
  | .arrayLen n, _ => [Safe.length n]
  | .arrayGet n, _ => [Safe.get n]
  | .arraySlice n, _ => [slice n]
  | .spanFromTuple n, _ => [spanOf n]
  | .tupleFromSpan n, _ => [tupleOf n]
  | .unbox n, _ => [unboxed n]
  | .intoBox n, _ | .localBox _ n, _ => [boxed n]
  | .staticBox _ _ ks, _ => [constant ks]
  | .boxedStruct ks, _ => [fields ks]
  | .builtin op, _ => [record op]
  | .feltIsZero, _ => if d.generic == "match_nullable" then [nullable] else []
  | .const k, _ =>
    if d.generic == "null" || d.generic == "storage_base_address_const" then [null k] else []
  | .feltBinOp .add, _ =>
    if d.generic == "storage_address_from_base_and_offset" then [addressOffset] else []
  | .cheatcode k, _ => [cheat k]
  | .dictNew, _ => [newDict]
  | .dictGet, _ => [entry]
  | .dictFinalize, _ => [finalizeEntry]
  | .dictSquash, _ => [squash]
  | .diagnostic .print, _ => [print]
  | .diagnostic (.trace flag), _ => [trace flag]
  | .blake last, _ => [blake last]
  | .circuitModulus, _ => [modulus]
  | .circuitInit l, _ => [openCircuit l]
  | .circuitInput, _ => [input]
  | .circuitDesc _ l, _ => [descriptor l]
  | .circuitOutput offset, _ => [output offset]
  | .circuitEval l, [_, _, _, _, _, z, o] =>
    match constantZero z o with | some ⟨h⟩ => [evalCircuit l z o h.1 h.2] | none => []
  | .circuitFailure, [_, _, _, z, o] =>
    match constantZero z o with | some ⟨h⟩ => [failCircuit z o h.1 h.2] | none => []
  | .syscallFrame op, _ => [Safe.call op]
  | .storageBase, _ => [storageBase]
  | .gasReserveCreate, _ => [reserveGas]
  | .wordWitness, _ => [splitWitness]
  | .verifyU32, _ => [verifyLimb]
  | .ecTryNew, _ => [tryPoint]
  | .ecFromX, _ => [pointFromX]
  | .ecInit, _ => [newState]
  | .ecAddMul, _ => [addMul]
  | .ecNeg, _ => [negatePoint]
  | .u96Verify, _ => [verify96]
  | .u96Single, _ => [single96]
  | .u96Peel n, _ => [peel96 n]
  | .u96All n, _ => [compare96 n]
  | .intRangeTryNew, _ =>
    match (d.args.head?.bind typeArg).bind fun t =>
        (Automatic.uniqueType p "IntRange" typeArg [t] 2).bind fun id =>
          (Automatic.orderedRange p id).map (id, ·) with
    | some (id, k) => [ofRelational (k.create id).relational]
    | none => []
  | .intRangePop, [.ty (.orderedRange id k)] => [ofRelational (k.pop id).relational]
  | _, _ => []

/-- Moves that must not replace a more precise rule of the deterministic fragment. -/
private def moves : (op : Impl) → List Shape → List (SRule op.sem)
  | .passthrough, ss | .revokeAp, ss => [same ss]
  | _, _ => []

variable {p : Sierra} {md : Meta} {i : Nat} {T : Refine.Env Shape}

/-- A local rule can rely on this condition at its actual operands. -/
def policy : Bool → Condition
  | false => fun _ _ _ => True
  | true => StorageReply

/-- The standard check makes no host assumption. The storage policy
requires every reachable storage reply to return at most the request gas. -/
def condition : Bool → (Nat → Option PStmt) → RunContext → Nat → Refine.Env Sierra.Value → Prop
  | false => fun _ _ _ _ => True
  | true => StorageGas

private theorem onPrefixes {storage : Bool} {P : Nat → Option PStmt} {H : RunContext}
    {i : Nat} {V : Refine.Env Sierra.Value} (law : condition storage P H i V) :
    OnPrefixes (policy storage) P H i V := by
  cases storage with
  | false => exact .unconditional
  | true => exact StorageGas.onPrefixes law

private def hostRules : (storage : Bool) → (op : Impl) → List Shape →
    List (RuleUnder (policy storage) op.sem)
  | true, .syscallFrame op, .gas a :: _ =>
    if h : op ∈ storageOps then [storageCall op h a] else []
  | _, _, _ => []

/-- One invocation with an applicable rule. -/
structure Use (storage : Bool) (P : Nat → Option PStmt) (i : Nat) (T : Refine.Env Shape) where
  /-- Its relation. -/
  sem : ExecSem
  /-- Its operands. -/
  args : List Nat
  /-- Its branches. -/
  brs : List (Nat × List Nat)
  /-- The types of the operands. -/
  operands : List Shape
  /-- The rule. -/
  rule : RuleUnder (policy storage) sem
  /-- It is the statement. -/
  code : P i = some (.invoke sem args brs)
  /-- The operands have these types. -/
  get : T.get args = some operands
  /-- They fit. -/
  fits : subs operands rule.inputs

/-- The first rule whose operands fit. -/
def first (storage : Bool) {sem : ExecSem} (ss : List Shape) : List (RuleUnder (policy storage) sem) →
    Option {r : RuleUnder (policy storage) sem // subs ss r.inputs}
  | [] => none
  | r :: rs => if h : subs ss r.inputs then some ⟨r, h⟩ else first storage ss rs

/-- Find a rule for one invocation. -/
def useAt (storage : Bool) (p : Sierra) (md : Meta) (i : Nat) (T : Refine.Env Shape) (d : Decl) {op : Impl}
    {actual : List Nat} {targets : List SBranch}
    (src : sourceAt p md i = some (op, actual, targets)) :
    Except String (Use storage (strictMeaning p md) i T) :=
  match hg : T.get actual with
  | none => reject i s!"undefined operand of {d.generic}"
  | some ss =>
    let own := fun (rs : List (RuleUnder (policy storage) op.sem)) =>
      if h : op ≠ .inverse ∧ deferredAt p md i = none then
        (first storage ss rs).map fun ⟨r, fits⟩ =>
          (⟨_, _, _, ss, r, Automatic.ordinary src h.2 h.1, hg, fits⟩ : Use storage (strictMeaning p md) i T)
      else none
    let liftRule := fun r : SRule op.sem => r.under (policy storage)
    match own (hostRules storage op ss ++ (rules p d [] op ss).map liftRule) with
    | some u => .ok u
    | none =>
      let typed : Except String (Use storage (strictMeaning p md) i T) := Automatic.applyStep d src fun step code =>
        if fits : subs ss (ofStep step).inputs then .ok ⟨_, _, _, ss, (ofStep step).under (policy storage), code, hg, fits⟩
        else reject i s!"incorrect inputs for {d.generic}"
      match typed, own ((moves op ss).map liftRule) with
      | .ok u, _ => .ok u
      | .error _, some u => .ok u
      | .error e, none => .error s!"{e} (operands: {operands ss})"

/-! ## The local check -/

/-- Lookup in a finite table. -/
def look (tab : Array (Option (Fun × Refine.Env Shape))) : Table := fun i => (tab[i]?).join

/-- The table has a row at the target that the given types meet. -/
def lands (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape) : Bool :=
  match tab i with
  | some (g, U) => g == f && below U T
  | none => false

theorem lands_next {tab : Table} {f : Fun} (h : lands tab i f T) : Next tab i f T := by
  unfold lands at h
  split at h
  · rename_i g U e
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨U, h.1 ▸ e, h.2⟩
  · cases h

/-- Every branch lands on a row of the table. -/
def branches (tab : Table) (f : Fun) (T : Refine.Env Shape) (brs : List (Nat × List Nat))
    (outs : List (List Shape)) : Bool :=
  (List.range outs.length).all fun b =>
    match outs[b]?, brs[b]? with
    | some ts, some (t, xs) => lands tab t f (T.setAll xs ts)
    | _, _ => true

theorem branches_next {tab : Table} {f : Fun} {brs : List (Nat × List Nat)}
    {outs : List (List Shape)} (h : branches tab f T brs outs) (b : Nat) (ts : List Shape)
    (ho : outs[b]? = some ts) (t : Nat) (xs : List Nat) (hb : brs[b]? = some (t, xs)) :
    Next tab t f (T.setAll xs ts) := by
  have lt := (List.getElem?_eq_some_iff.mp ho).1
  have at' := List.all_eq_true.mp h b (List.mem_range.mpr lt)
  rw [ho, hb] at at'
  exact lands_next at'

/-- Slack that a caller keeps when it passes a counter. -/
def spare : List Shape → List Shape → Nat
  | .gas a :: _, .gas c :: _ => a - c
  | _ :: ss, _ :: ts => spare ss ts
  | _, _ => 0

/-- Check one row of the table against its statement. -/
def localAt (storage : Bool) (p : Sierra) (md : Meta) (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape) :
    Except String (PLift (Local (strictMeaning p md) tab i f T (policy storage))) :=
  match hs : p.stmts[i]? with
  | none => reject i "missing statement"
  | some (.ret args) =>
    match hg : T.get args with
    | none => reject i "undefined return value"
    | some ss =>
      if h : subs ss f.outs then .ok ⟨.ret (strictRet hs) hg h⟩
      else reject i "incorrect return types"
  | some (.invoke lf _ _) =>
    match hsrc : sourceAt p md i with
    | some (_, _, _) => do
      let some d := p.libfuncs.lookup lf | reject i "missing declaration"
      let u ← useAt storage p md i T d hsrc
      if h : branches tab f (T.drop u.args) u.brs u.rule.outputs then
        return ⟨.invoke u.rule u.code u.get u.fits (branches_next h)⟩
      else reject i s!"inconsistent types after {d.generic}"
    | none =>
      match hc : directCallAt p md i with
      | none => reject i "unknown libfunc or unresolved call"
      | some (g, args, xs) =>
        match tab g.entry, hg : T.get args with
        | some (g', _), some ss =>
          let d := spare ss g'.ins
          if h : g'.entry = g.entry ∧ g'.params = g.params.map (·.1) ∧ passed d ss g'.ins ∧
              keeps d ss ∧ g'.outs.all liftable ∧
              lands tab g'.entry g' (Refine.Env.ofList g'.params g'.ins) ∧
              lands tab (i+1) f ((T.drop args).setAll xs (g'.outs.map (lift d))) then
            .ok ⟨.call d (by rw [h.1, h.2.1]; exact Automatic.direct hsrc hc) hg h.2.2.1 h.2.2.2.1
              h.2.2.2.2.1 (lands_next h.2.2.2.2.2.1) (lands_next h.2.2.2.2.2.2)⟩
          else reject i "incorrect call"
        | _, _ => reject i "undefined call operand or callee"

private def rowsBelow (storage : Bool) (p : Sierra) (md : Meta) (tab : Table) : (n : Nat) →
    Except String (PLift (∀ i < n, ∀ f T, tab i = some (f, T) → Local (strictMeaning p md) tab i f T (policy storage)))
  | 0 => .ok ⟨by intro i h; cases h⟩
  | n + 1 => do
    let ⟨before⟩ ← rowsBelow storage p md tab n
    match here : tab n with
    | none => return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e
        · exact before i (by omega) f T e⟩
    | some (g, U) =>
      let ⟨ok⟩ ← localAt storage p md tab n g U
      return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e; exact ok
        · exact before i (by omega) f T e⟩

/-- Check every row of a proposed table. -/
private def consistent (storage : Bool) (p : Sierra) (md : Meta) (tab : Array (Option (Fun × Refine.Env Shape))) :
    Except String (PLift (Consistent (strictMeaning p md) (look tab) (policy storage))) := do
  let ⟨all⟩ ← rowsBelow storage p md (look tab) tab.size
  return ⟨fun i f T e => all i (by
    unfold look at e
    by_cases h : i < tab.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at e; cases e) f T e⟩

/-! ## The untrusted search -/

private def short (op : Impl) : List Shape → Nat
  | [.gas a] => match op with
    | .redepositGas k | .unspentGas k | .pricedRefund _ _ k _ => k - a
    | _ => 0
  | _ => 0

private def lacks : List Shape → List Shape → Nat
  | .gas a :: _, .gas c :: _ => c - a
  | _ :: ss, _ :: ts => lacks ss ts
  | _, _ => 0

/-- What two rows for one statement have in common. -/
def merge (U T : Refine.Env Shape) : Refine.Env Shape := U.filterMap fun (x, s) =>
  (T.find? x).bind fun t =>
    if t.sub s then some (x, s) else if s.sub t then some (x, t) else none

/-- One optional row for each statement. -/
abbrev Rows := Array (Option (Fun × Refine.Env Shape))

/-- Results that a survey assumes for an operation. The check itself assumes none. -/
abbrev Assumed := Decl → List Shape → Option (List (List Shape))

/-- Successors of one row, or the credit that its function still needs. -/
private def successors (storage : Bool) (p : Sierra) (md : Meta) (assumed : Assumed) (funs : Nat → Option Fun) (out : List Shape) (i : Nat)
    (T : Refine.Env Shape) :
    Except (String ⊕ Nat) (List (Nat × Refine.Env Shape)) :=
  match p.stmts[i]? with
  | some (.ret args) =>
    match T.get args with
    | some ss => if subs ss out then .ok [] else
      .error (.inl s!"OBL-AUTO-SAFE: statement {i}: incorrect return types: {operands ss}")
    | none => .error (.inl s!"OBL-AUTO-SAFE: statement {i}: undefined return value")
  | some (.invoke lf _ _) =>
    match hsrc : sourceAt p md i with
    | some (op, args, targets) =>
      match p.libfuncs.lookup lf, T.get args with
      | some d, some ss =>
        if let some outs := assumed d ss then
          .ok ((outs.zip (branchTargets i targets)).map fun (ts, t, xs) => (t, (T.drop args).setAll xs ts))
        else
        if short op ss > 0 then .error (.inr (short op ss)) else
        match useAt storage p md i T d hsrc with
        | .error e => .error (.inl e)
        | .ok u => .ok ((u.rule.outputs.zip u.brs).map fun (ts, t, xs) =>
            (t, (T.drop u.args).setAll xs ts))
      | _, _ => .error (.inl s!"OBL-AUTO-SAFE: statement {i}: undefined operand")
    | none =>
      match directCallAt p md i with
      | some (g, args, xs) =>
        match funs g.entry, T.get args with
        | some g', some ss =>
          if lacks ss g'.ins > 0 then .error (.inr (lacks ss g'.ins)) else
          if !passed (spare ss g'.ins) ss g'.ins then
            .error (.inl s!"OBL-AUTO-SAFE: statement {i}: incorrect call arguments: {operands ss}") else
          .ok [(i+1, (T.drop args).setAll xs (g'.outs.map (lift (spare ss g'.ins))))]
        | _, _ => .error (.inl s!"OBL-AUTO-SAFE: statement {i}: undefined call operand")
      | none => .error (.inl s!"OBL-AUTO-SAFE: statement {i}: unknown libfunc or unresolved call")
  | none => .error (.inl s!"OBL-AUTO-SAFE: statement {i}: missing statement")

private def insertSorted (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js else if i = j then j :: js else j :: insertSorted i js

/-- Rows, and the refusals that a survey passed over. -/
private structure Found where
  rows : Rows
  refusals : List String := []

private def explore (storage : Bool) (p : Sierra) (md : Meta) (assumed : Assumed) (survey : Bool)
    (funs : Nat → Option Fun) (f : Fun) :
    Nat → List Nat → Found → Except (String ⊕ Nat) Found
  | _, [], found => .ok found
  | 0, i :: _, _ => .error (.inl s!"OBL-AUTO-SAFE: statement {i}: no fixed point of types")
  | fuel + 1, i :: todo, found => do
    let some (_, T) := (found.rows[i]?).join
      | .error (.inl s!"OBL-AUTO-SAFE: statement {i}: missing row")
    let (next, refusals) ← match successors storage p md assumed funs f.outs i T with
      | .ok next => .ok (next, found.refusals)
      | .error (.inl e) => if survey then .ok ([], e :: found.refusals) else .error (.inl e)
      | .error credit => .error credit
    let (todo, rows) ← next.foldlM (init := (todo, found.rows)) fun (todo, rows) (t, U) =>
      match (rows[t]?).join with
      | none => return (insertSorted t todo, rows.setIfInBounds t (some (f, U)))
      | some (g, W) =>
        if g.entry != f.entry then
          .error (.inl s!"OBL-AUTO-SAFE: statement {t}: shared by two functions")
        else
          let M := merge W U
          if M == W then return (todo, rows)
          else return (insertSorted t todo, rows.setIfInBounds t (some (f, M)))
    explore storage p md assumed survey funs f fuel todo { rows, refusals }

private def credit (c : Nat) : Shape → Shape
  | .gas _ => .gas c
  | s => s

private def declared (p : Sierra) (credits : List (Nat × Nat)) (f : SFunc) : Option Fun := do
  return ⟨f.entry, f.params.map (·.1), (← inputs p f).map (credit ((credits.lookup f.entry).getD 0)),
    ← outputs p f⟩

/-- Raise the prepaid gas of a function whenever a refund in it is not covered yet. -/
private def search (storage : Bool) (p : Sierra) (md : Meta) (assumed : Assumed) (survey : Bool) :
    Nat → List (Nat × Nat) → Except String Found
  | 0, _ => .error "OBL-AUTO-SAFE: no prepaid gas covers every refund"
  | fuel + 1, credits =>
    let table := p.funcs.filterMap fun f => (declared p credits f).map (f.entry, ·)
    let funs := fun e => table.lookup e
    let step := fun (acc : Found × List (Nat × Nat) × Bool) (f : SFunc) =>
      show Except String (Found × List (Nat × Nat) × Bool) from
      let (found, credits, changed) := acc
      let refuse := fun e => if survey then
        .ok ({ found with refusals := e :: found.refusals }, credits, changed) else .error e
      match funs f.entry with
      | none => refuse s!"OBL-AUTO-SAFE: statement {f.entry}: unsupported parameter or return type"
      | some g =>
        let rows := found.rows.setIfInBounds f.entry (some (g, Refine.Env.ofList g.params g.ins))
        match explore storage p md assumed survey funs g (64 * (p.stmts.size + 1)) [f.entry]
            { found with rows } with
        | .ok found => .ok (found, credits, changed)
        | .error (.inl e) => refuse e
        | .error (.inr k) =>
          if g.ins.any (fun | .gas _ => true | _ => false) then
            let old := (credits.lookup f.entry).getD 0
            .ok ({ found with rows }, (f.entry, old + k) :: credits.filter (·.1 != f.entry), true)
          else refuse s!"OBL-AUTO-SAFE: statement {f.entry}: refund without a gas parameter"
    match p.funcs.foldlM step ({ rows := Array.replicate p.stmts.size none }, credits, false) with
    | .error e => .error e
    | .ok (found, _, false) => .ok found
    | .ok (_, credits, true) => search storage p md assumed survey fuel credits

/-- The proposed table. It has no standing before `confirmUnder` accepts it. -/
def proposeUnder (storage : Bool) (p : Sierra) (md : Meta) : Except String Rows :=
  (search storage p md (fun _ _ => none) false 256 []).map (·.rows)

/-- Propose a table without external gas assumptions. -/
abbrev propose := proposeUnder false

/-- Diagnostic only: every refusal, when some operations have assumed results. The
paths behind a refusal are not visited. This proves nothing about the program. -/
def refusals (p : Sierra) (md : Meta) (assumed : Assumed) (storage := false) : List String :=
  match search storage p md assumed true 256 [] with
  | .ok found => found.refusals.eraseDups.reverse
  | .error e => [e]

/-! ## Every declared function -/

/-- Admissible counters are at most this. Prepaid gas comes on top of it, and the
sum stays in the range of `withdraw_gas`. -/
abbrev reserve : Nat := 2 ^ 127

/-- Logical input domain, from the function's signature. -/
def Admissible (p : Sierra) (f : SFunc) (args : List Sierra.Value) : Prop :=
  ∃ ins, inputs p f = some ins ∧ All reserve ins args

/-- Every result has its declared shape. -/
def Declared (p : Sierra) (f : SFunc) (vs : List Sierra.Value) : Prop :=
  ∃ outs, outputs p f = some outs ∧ All (limit - 1) outs vs

/-- Declared parameters, plus prepaid gas on each counter. -/
def prepaid : List Shape → List Shape → Bool
  | [], [] => true
  | .gas 0 :: ss, .gas c :: ts => decide (c < reserve) && prepaid ss ts
  | s :: ss, t :: ts => s == t && prepaid ss ts
  | _, _ => false

private theorem prepaid_valid : ∀ {ss ts : List Shape} {vs : List Sierra.Value}, prepaid ss ts →
    All reserve ss vs → All (limit - 1) ts vs := by
  intro ss ts vs h hv
  have le : reserve ≤ limit - 1 := by decide
  induction hv generalizing ts with
  | nil => cases ts <;> first | exact .nil | cases h
  | @cons s v ss vs hv _ ih =>
    unfold prepaid at h
    split at h
    · rename_i e; cases e
    · rename_i c ts e
      cases e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨g, rfl, hg⟩ := hv
      refine .cons ⟨g, rfl, ?_⟩ (ih h.2)
      have a : g.val + 0 ≤ 2 ^ 127 := hg
      have b : c < 2 ^ 127 := h.1
      change g.val + c ≤ 2 ^ 128 - 1
      omega
    · rename_i e
      cases e
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [← h.1]
      exact .cons (hv.mono le) (ih h.2)
    · cases h

/-- What the check establishes for one function. -/
structure Entry (p : Sierra) (md : Meta) (tab : Table) (f : SFunc) : Prop where
  /-- The table enters the function with its declared parameters and prepaid gas. -/
  shapes : ∃ ins g, inputs p f = some ins ∧ outputs p f = some g.outs ∧ ins.all Shape.lives ∧
    ins.all Shape.uniform ∧ p.sizesOf (f.params.map (·.2)) = .ok (ins.map Shape.size) ∧
    g.entry = f.entry ∧ g.params = f.params.map (·.1) ∧ prepaid ins g.ins ∧
    Next tab g.entry g (Refine.Env.ofList g.params g.ins)

private def entryAt (p : Sierra) (md : Meta) (tab : Table) (f : SFunc) :
    Except String (PLift (Entry p md tab f)) :=
  match hi : inputs p f, ho : outputs p f, tab f.entry, hs : p.sizesOf (f.params.map (·.2)) with
  | some ins, some outs, some (g, _), .ok sizes =>
    if h : g.outs = outs ∧ ins.all Shape.lives ∧ ins.all Shape.uniform ∧
        sizes = ins.map Shape.size ∧ g.entry = f.entry ∧ g.params = f.params.map (·.1) ∧
        prepaid ins g.ins ∧ lands tab g.entry g (Refine.Env.ofList g.params g.ins) then
      .ok ⟨⟨ins, g, hi, h.1 ▸ ho, h.2.1, h.2.2.1, h.2.2.2.1 ▸ hs, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, lands_next h.2.2.2.2.2.2.2⟩⟩
    else reject f.entry "entry does not match its signature"
  | _, _, _, _ => reject f.entry "unsupported parameter or return type"

private def entries (p : Sierra) (md : Meta) (tab : Table) : (fs : List SFunc) →
    Except String (PLift (∀ f ∈ fs, Entry p md tab f))
  | [] => .ok ⟨by simp⟩
  | f :: fs => do
    let ⟨head⟩ ← entryAt p md tab f
    let ⟨tail⟩ ← entries p md tab fs
    return ⟨by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · exact head
      · exact tail g h⟩

/-- Check a table from any source, and every declared entry against it. -/
def confirmUnder (storage : Bool) (p : Sierra) (md : Meta) (rows : Rows) : Except String (PLift
    (Consistent (strictMeaning p md) (look rows) (policy storage) ∧ ∀ f ∈ p.funcs, Entry p md (look rows) f)) := do
  let ⟨good⟩ ← consistent storage p md rows
  let ⟨all⟩ ← entries p md (look rows) p.funcs
  return ⟨good, all⟩

/-- Check a table without external gas assumptions. -/
abbrev confirm := confirmUnder false

/-- Evidence for the whole program. -/
private structure Evidence (storage : Bool) (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) : Prop where
  complete : checkComplete p c cert md = .ok r
  nonempty : p.funcs ≠ []
  typed : ∃ tab, Consistent (strictMeaning p md) tab (policy storage) ∧ ∀ f ∈ p.funcs, Entry p md tab f

private def validate (storage : Bool) (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) :
    Except String {r // Evidence storage p c cert md r} := do
  let ⟨r, complete⟩ ← Automatic.attach (checkComplete p c cert md)
  if h : p.funcs.isEmpty || !(decide (p.funcs.map (·.id)).Nodup) ||
      !(decide (p.types.map (·.1)).Nodup) || !(decide (p.libfuncs.map (·.1)).Nodup) then
    throw "OBL-AUTO-SAFE: missing function or duplicate declaration id"
  else
    if let some (n, d) := p.types.find? fun t =>
        (Automatic.properties p t.1).isSome && !Automatic.propertiesMatch p t.1 then
      throw s!"OBL-AUTO-SAFE: inconsistent properties for {d.generic} at {n}"
    let rows ← proposeUnder storage p md
    let ⟨typed⟩ ← confirmUnder storage p md rows
    return ⟨r, complete, fun he => h (by simp [he]), look rows, typed⟩

/-- Require a complete backend proof and safe typed returns of every function. -/
def checkUnder (storage : Bool) (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Except String Report :=
  (validate storage p c cert md).map (·.val)

variable {c : Casm} {cert : Cert} {r : Report} {f : SFunc} {args : List Sierra.Value}

/-- Ordinary safe typing has no external gas condition. -/
abbrev check := checkUnder false

variable {storage : Bool}

private theorem evidence (h : checkUnder storage p c cert md = .ok r) : Evidence storage p c cert md r := by
  unfold checkUnder at h
  cases e : validate storage p c cert md with
  | error => rw [e] at h; cases h
  | ok x => rw [e] at h; cases h; exact x.property

theorem complete (h : checkUnder storage p c cert md = .ok r) : checkComplete p c cert md = .ok r :=
  (evidence h).complete

/-- There is a function, and every function has an admissible input. -/
theorem nonvacuous (h : checkUnder storage p c cert md = .ok r) :
    p.funcs ≠ [] ∧ ∀ f ∈ p.funcs, ∃ args, Admissible p f args := by
  refine ⟨(evidence h).nonempty, fun f hf => ?_⟩
  obtain ⟨_, _, all⟩ := (evidence h).typed
  obtain ⟨ins, _, hi, _, live, _⟩ := (all f hf).shapes
  obtain ⟨vs, hv⟩ := all_inhabited reserve live
  exact ⟨vs, ins, hi, hv⟩

/-- The relational contract of every declared function on every admissible input.
It claims neither that a return exists nor that it is unique. -/
theorem soundUnder (h : checkUnder storage p c cert md = .ok r) (hf : f ∈ p.funcs) (ha : Admissible p f args) :
    p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) ∧
    ∀ H, condition storage (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map (·.1)) args) →
      ¬ IllTyped (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map (·.1)) args) ∧
      ∀ vs, Returns (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs →
        Declared p f vs := by
  obtain ⟨tab, ok, all⟩ := (evidence h).typed
  obtain ⟨ins, g, hi, ho, live, u, size, he, hp, pre, enter⟩ := (all f hf).shapes
  obtain ⟨ins', hi', typed⟩ := ha
  cases Option.some.inj (hi.symm.trans hi')
  have safe : ∀ H, condition storage (strictMeaning p md) H g.entry (Refine.Env.ofList g.params args) →
      ¬ IllTyped (strictMeaning p md) H g.entry (Refine.Env.ofList g.params args) ∧
      ∀ vs, Returns (strictMeaning p md) H g.entry (Refine.Env.ofList g.params args) vs →
        All (limit - 1) g.outs vs := by
    obtain ⟨U, there, w⟩ := enter
    have fits := (env (prepaid_valid pre typed) g.params).below w
    exact fun _ law => ⟨fun bad => ok.safe (onPrefixes law) bad (by decide) there fits,
      fun _ r => ok.returns (onPrefixes law) r (by decide) there fits⟩
  rw [he, hp] at safe
  refine ⟨?_, fun H law => ⟨(safe H law).1, fun vs ret => ⟨_, ho, (safe H law).2 vs ret⟩⟩⟩
  rw [size]
  congr 1
  clear hi hi' size pre live safe
  induction typed with
  | nil => rfl
  | cons hv _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at u
    rw [List.map_cons, List.map_cons, hv.length u.1, ih u.2]

variable {mem : Memory} {base : Nat} {s₀ t : Registers}

/-- Under the selected host condition, every machine run meeting the
ordinary assumptions ends with a typed Sierra return on the stack. -/
theorem machineUnder (h : checkUnder storage p c cert md = .ok r) (ha : Admissible p f args)
    (law : condition storage (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩
      f.entry (Refine.Env.ofList (f.params.map (·.1)) args))
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ∃ vs, Returns (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
      (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧ Declared p f vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  obtain ⟨e, hfe, pc⟩ := run.entry
  obtain ⟨enabled, N, hr, ap, rc⟩ := run.trace
  obtain ⟨size, safe⟩ := soundUnder h (List.of_mem_zip hfe).1 ha
  obtain ⟨vs, ret, stack⟩ := check_sound_typed p c cert md r (complete h) f e hfe args size mem base s₀ t N
    run.loaded run.bound run.total pc run.frame run.params enabled hr run.ret run.fp ap rc
    (safeTyping _ _) (safe _ law).1
  exact ⟨vs, ret, (safe _ law).2 vs ret, stack⟩

/-- The unrestricted result follows by supplying the trivial condition. -/
theorem sound (h : check p c cert md = .ok r) (hf : f ∈ p.funcs) (ha : Admissible p f args) :
    p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) ∧
    SafeTypedReturns (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) args)
      (Declared p f) := by
  obtain ⟨sz, fit⟩ := soundUnder h hf ha
  exact ⟨sz, fun H => fit H trivial⟩

/-- The same CASM result, with no condition on the host. -/
theorem machine (h : check p c cert md = .ok r) (ha : Admissible p f args)
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ∃ vs, Returns (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
      (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧ Declared p f vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := machineUnder h ha trivial run

/-- The same contract for the placed Lowered blocks. -/
theorem placed {lir s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (replay : LirSierra.check lir s w lh sh = .ok tr) (h : check tr.target c cert md = .ok r)
    (hf : f ∈ tr.target.funcs) (ha : Admissible tr.target f args) :
    let layout := tr.source.layout
    let g := layout.scope f.entry
    let V := Core.Lir.parameters (Core.Lir.names g (f.params.map Prod.fst)) args
    ∀ H, ¬ Core.Lir.IllTyped (tr.code md) H g (layout.point f.entry) V ∧
      ∀ vs, Core.Lir.Returns (tr.code md) H g (layout.point f.entry) V vs → Declared tr.target f vs := by
  intro layout g V H
  obtain ⟨bad, typed⟩ := (sound h hf ha).2 H
  constructor
  · intro ill
    apply bad
    simp only [LirSierra.Translation.code, LirSierra.exact_image replay] at ill
    exact Core.Lir.forward_ill ill (Core.Lir.parameters_related _ (f.params.map Prod.fst) args)
  · intro vs ret
    apply typed
    simp only [LirSierra.Translation.code, LirSierra.exact_image replay] at ret
    exact Core.Lir.forward ret (Core.Lir.parameters_related _ (f.params.map Prod.fst) args)

/-- The value of the receipt field `exactness`. It differs from both labels of
`Semantic.Exactness`, because neither existence nor uniqueness is claimed. -/
def label : String := "safe-typed-returns"

theorem label_distinct (e : Semantic.Exactness) : e.label ≠ label := by cases e <;> decide

end HairyCairoChecker.V1.AutomaticSafe
