import Std.Data.HashMap
import Std.Data.HashSet
import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoChecker.SierraCasm.Shape
import HairyCairoChecker.SierraCasm.Cert
import HairyCairoSpec.Refine.Glue
import HairyCairoSpec.Refine.Chain
import HairyCairoSpec.Refine.TupleChecks

/-! # Checking a `sierra-casm` certificate: the glue between proved statements

Each certified statement is proved in isolation (`Impl.build_sound`); what this file checks is
that the proofs compose: the inputs a proof assumes are where the program puts them, the code it
is about is the code in the program, and nothing outside the proofs changes the picture. The
obligation ids are `docs/spec/04-certificates.md` §4.3.

* **Layout (OBL-GLUE-INSTANCE).** Statement 0 starts at pc 0, each statement starts where the
  previous one ends, and the last ends at `code_size`; so every word of the code belongs to
  exactly one statement, and every pc follows from the sizes of the code before it.
* **Entries (OBL-GLUE-ENTRY).** A function's parameters fill `[fp - n - 2] .. [fp - 3]`, split by
  upstream's type sizes. A parameter whose type has no size is rejected, never skipped.
* **References (OBL-GLUE-REFS).** The variable environment is propagated from the entries through
  every statement; join points must agree.
* **Calls and returns (OBL-GLUE-STACK).** Arguments, results and returned values are contiguous at
  `[ap - n] .. [ap - 1]`; arguments and results are split by the callee's signature.
* **ap changes (OBL-GLUE-AP).** A certified statement's ap change is its proof's. A call's is
  `2 +` the callee's, which is derived from the callee's statements (`functionApChanges`); a
  certificate may claim it or claim "unknown", nothing else.
* **Branches (OBL-GLUE-BRANCH).** Jump targets come from the layout and leave the statement.
* **Hints (OBL-GLUE-HINT).** Inside a certified statement the program's hints are exactly the
  builder's (`Impl.hints`), and each cites the statement's lemma; glue carries no hints.

Statements whose libfunc is not in the registry are uncertified. In a `partial` certificate the
references and ap changes they produce come from the certificate, so every later certified
statement is certified *conditionally* on them; the report says how many there are.
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- A variable environment, sorted by variable id. -/
abbrev Env := List (Nat × RefExpr)

/-- Inserts keeping the order; duplicates are an error. -/
def Env.insert (e : Env) (v : Nat) (r : RefExpr) : Except String Env :=
  match e with
  | [] => pure [(v, r)]
  | (w, s) :: rest =>
    if v < w then pure ((v, r) :: (w, s) :: rest)
    else if v == w then throw s!"variable {v} defined twice"
    else return (w, s) :: (← Env.insert rest v r)

/-- The certificate's name for an implementation. -/
def _root_.HairyCairoChecker.Impl.certName : Impl → String
  | .feltBinOp _ => "felt252_binop"
  | .const _ => "const"
  | .rename => "rename"
  | .dup => "dup"
  | .drop => "drop"
  | .storeTemp => "store_temp"
  | .jump => "jump"
  | .branchAlign _ => "branch_align"
  | .feltIsZero => "felt252_is_zero"
  | .u128Add => "u128_overflowing_add"
  | .smallAdd _ => "small_overflowing_add"
  | .sub _ => "overflowing_sub"
  | .eq => "uint_eq"
  | .enumInit _ _ => "enum_init"
  | .enumMatch _ _ _ => "enum_match"
  | .enumMatchZero => "enum_match_empty"
  | .enumMatchOne _ => "enum_match_single"
  | .passthrough => "passthrough"
  | .revokeAp => "revoke_ap_tracking"
  | .structConstruct => "struct_construct"
  | .structDeconstruct _ => "struct_deconstruct"
  | .allocLocal _ _ => "alloc_local"
  | .storeLocal => "store_local"
  | .finalizeLocals _ => "finalize_locals"
  | .redepositGas _ => "redeposit_gas"
  | .withdrawGas _ => "withdraw_gas"
  | .arrayNew => "array_new"
  | .divmod _ => "uint_safe_divmod"
  | .arrayAppend => "array_append"
  | .feltDiv => "felt252_div"
  | .wideMul _ => "uint_wide_mul"
  | .downcast _ _ => "downcast"
  | .positiveCast _ _ _ => "downcast_positive"
  | .trim _ => "bounded_int_trim"
  | .enumMatchN _ _ _ => "enum_match_long"
  | .constCells _ => "const"
  | .unbox _ => "unbox"
  | .arrayPopFront _ _ => "array_pop_front"
  | .arrayLen _ => "array_len"
  | .dictSquash => "dict_squash"
  | .blake _ => "blake2s"
  | .qmUnpack => "qm31_unpack"
  | .qmPack => "qm31_pack"
  | .qmBinary _ _ => "packed_binary"
  | .inverse => "u256_guarantee_inv_mod_n"
  | .circuitFailure => "circuit_failure_guarantee_verify"
  | .circuitEval _ => "eval_circuit"
  | .circuitOutput _ => "get_circuit_output"
  | .circuitDesc _ _ => "get_circuit_descriptor"
  | .circuitInput => "add_circuit_input"
  | .circuitInit _ => "init_circuit_data"
  | .circuitModulus => "try_into_circuit_modulus"
  | .u96All _ => "u96_limbs_less_than_guarantee_verify_v2"
  | .u96Peel _ => "u96_limbs_less_than_guarantee_verify"
  | .u96Single => "u96_single_limb_less_than_guarantee_verify"
  | .u96Verify => "u96_guarantee_verify"
  | .ecFromX => "ec_point_from_x_nz"
  | .ecFinalize => "ec_state_try_finalize_nz"
  | .ecAdd => "ec_state_add"
  | .ecAddMul => "ec_state_add_mul"
  | .ecInit => "ec_state_init"
  | .ecTryNew => "ec_point_try_new_nz"
  | .diagnostic _ => "diagnostic"
  | .cheatcode _ => "cheatcode"
  | .fieldDowncast _ _ => "downcast_field"
  | .dictFinalize => "dict_finalize"
  | .dictGet => "dict_get"
  | .dictNew => "dict_new"
  | .quadDiv => "u512_safe_divmod_by_u256"
  | .doubleDiv => "u256_safe_divmod"
  | .wordWitness => "u128_to_u32_guarantees"
  | .doubleRoot => "u256_sqrt"
  | .byteReverse => "u128_byte_reverse"
  | .boxedEnum _ _ => "enum_boxed_match"
  | .enumV2 _ _ _ => "enum_match_v2"
  | .storageBase => "storage_base_address_from_felt252"
  | .doubleIsZero => "u256_is_zero"
  | .staticBox _ _ _ => "const_as_box"
  | .localBox _ _ => "local_into_box"
  | .pricedRefund _ _ _ _ => "priced_refund"
  | .pricedWithdrawal _ _ _ => "withdraw_gas_priced"
  | .getBuiltinCosts _ => "get_builtin_costs"
  | .withdrawGasAll _ _ => "withdraw_gas_all"
  | .downcastBoth _ _ => "downcast_both"
  | .signedOverflow _ _ _ => "signed_overflow"
  | .multiPop _ _ => "array_multi_pop"
  | .boxedStruct _ => "struct_boxed_deconstruct"
  | .downcastNonnegative _ => "downcast_nonnegative"
  | .constrainInt _ => "bounded_int_constrain"
  | .indexEnum _ => "enum_from_bounded_int"
  | .mulWitness => "u128_guarantee_mul"
  | .verifyMul | .compactMul => "u128_mul_guarantee_verify"
  | .syscallFrame _ => "syscall_frame"
  | .narrowInterval _ _ => "narrow_interval"
  | .wideInterval _ => "wide_interval"
  | .uint128sFromFelt => "u128s_from_felt252"
  | .uint128Divmod => "u128_safe_divmod"
  | .boundedDiv _ _ | .constantDiv _ _ => "bounded_div_rem"
  | .wideDiv _ _ _ _ => "bounded_div_rem_four"
  | .verifyU32 => "verify_u32"
  | .uintSqrt => "uint_sqrt"
  | .builtin _ => "builtin_record"
  | .intoBox _ => "into_box"
  | .intWideMul => "int_wide_mul"
  | .intDiff _ => "int_diff"
  | .boolBinary _ => "bool_binary"
  | .unsafePanic => "unsafe_panic"
  | .boolNot => "bool_not_impl"
  | .ecIsZero => "ec_point_is_zero"
  | .ecNeg => "ec_neg"
  | .gasReserveCreate => "gas_reserve_create"
  | .intRangePop => "int_range_pop_front"
  | .intRangeTryNew => "int_range_try_new"
  | .arrayPopBack _ => "array_snapshot_pop_back"
  | .tupleFromSpan _ => "tuple_from_span"
  | .spanFromTuple _ => "span_from_tuple"
  | .arraySlice _ => "array_slice"
  | .arrayGet _ => "array_get"
  | .unspentGas _ => "get_unspent_gas"
  | .feltOpConst _ _ => "felt252_op_const"

/-- Are the references' cells exactly `[ap - n] .. [ap - 1]` in order? -/
def onStackTop (rs : List RefExpr) : Bool :=
  let cells := rs.flatten
  let n := cells.length
  cells == (List.range n).map fun i => .deref ⟨.ap, (i : Int) - (n : Int)⟩

/-- Are the references' cells exactly `[fp - n - 2] .. [fp - 3]` in order? -/
def paramsOk (rs : List RefExpr) : Bool :=
  let cells := rs.flatten
  let n := cells.length
  cells == (List.range n).map fun i => .deref ⟨.fp, (i : Int) - (n : Int) - 2⟩

/-- The sizes of a list of types, or the first type without one. -/
def Sierra.sizesOf (p : Sierra) (tys : List Nat) : Except Nat (List Nat) :=
  tys.mapM fun t => match p.typeSize t with
    | some s => pure s
    | none => throw t

/-! ## ap changes of whole functions -/

/-- How `ap` moves along one edge of the statement graph. -/
inductive ApStep where
  /-- By a known amount. -/
  | known (n : Nat)
  /-- By an unknown amount. -/
  | unknown
  /-- `call` into this function and back: `2 +` its ap change. -/
  | call (fid : Nat)

/-- What `ap` does after a statement. -/
inductive Flow where
  /-- AP endpoint, including a function consisting of an empty match. -/
  | ret
  /-- Edges: target statement and the ap step to it. -/
  | edges (es : List (Nat × ApStep))
  deriving Inhabited

/-- An ap offset from a function's entry. -/
inductive ApVal where
  /-- Known. -/
  | known (n : Nat)
  /-- Unknown. -/
  | unknown
  deriving DecidableEq, Repr

/-- Two paths meet: they agree or the offset is unknown. -/
def ApVal.join : ApVal → ApVal → ApVal
  | .known a, .known b => if a == b then .known a else .unknown
  | _, _ => .unknown

/-- `ApVal` as the certificate writes ap changes. -/
def ApVal.toClaim : ApVal → Option Nat
  | .known n => some n
  | .unknown => none

/-- Resolve one function, reporting the first callee blocking the traversal.
Only a call reached with known offset needs a summary. An unknown offset
remains unknown even if the callee is part of a recursive component. -/
private def resolveApChange (flows : Array Flow) (callee : Nat → Option ApVal) (entry : Nat) :
    Except Nat ApVal := do
  let n := flows.size
  if entry ≥ n then return .unknown
  let mut vals : Std.HashMap Nat ApVal := {}
  vals := vals.insert entry (.known 0)
  let mut pending := [entry]
  let mut result : Option ApVal := none
  -- Each offset changes at most twice (unset, known, unknown). A work
  -- item is added only for a change, even across backward jumps.
  for _ in [0:2 * n + 1] do
    let i :: rest := pending | break
    pending := rest
    let some v := vals[i]? | continue
    match flows[i]! with
    | .ret => result := some ((result.map (·.join v)).getD v)
    | .edges es =>
      for (t, step) in es do
        if t ≥ n then continue
        let w ← match v, step with
          | .unknown, _ | _, .unknown => pure ApVal.unknown
          | .known a, .known b => pure (.known (a + b))
          | .known a, .call f =>
            match callee f with
            | some (.known b) => pure (.known (a + 2 + b))
            | some .unknown => pure .unknown
            | none => throw f
        let old := vals[t]?
        let new := (old.map (·.join w)).getD w
        if old != some new then
          vals := vals.insert t new
          pending := t :: pending
  pure (result.getD .unknown)

/-- The ap change from entry to returns. Missing summaries prevent a
result, while inconsistent or absent returns produce an unknown value. -/
def functionApChange (flows : Array Flow) (callee : Nat → Option ApVal) (entry : Nat) :
    Option ApVal := (resolveApChange flows callee entry).toOption

/-- Retain declaration-order sweeps for malformed duplicate function IDs. -/
private def orderedApChanges (p : Sierra) (flows : Array Flow) : List (Nat × ApVal) := Id.run do
  let mut known : Std.HashMap Nat ApVal := {}
  for _ in [0:p.funcs.length + 1] do
    let mut changed := false
    for f in p.funcs do
      if !(known.contains f.id) then
        if let some v := functionApChange flows (fun id => known[id]?) f.entry then
          known := known.insert f.id v
          changed := true
    if !changed then break
  pure (p.funcs.map fun f => (f.id, known[f.id]?.getD .unknown))

/-- An index with the same first-match convention as List.lookup. -/
private def firstIndex {α : Type} (rows : List (Nat × α)) : Std.HashMap Nat α :=
  rows.foldr (fun kv m => m.insert kv.1 kv.2) {}

theorem firstIndex_lookup {α : Type} (rows : List (Nat × α)) (k : Nat) :
    (firstIndex rows)[k]? = rows.lookup k := by
  induction rows with
  | nil => simp [firstIndex]
  | cons kv rest ih =>
    obtain ⟨key, val⟩ := kv
    change ((firstIndex rest).insert key val)[k]? = _
    rw [Std.HashMap.getElem?_insert, ih, List.lookup_cons, Bool.beq_comm (a := k) (b := key)]
    cases key == k <;> rfl

/-- Worklist for ap summaries. A blocked function waits only for its
first unresolved call. Every retry follows permanent resolution of a new
callee. Every non-final round resolves at least one function, so the
original bound suffices even for chains in reverse dependency order.
Unresolved cycles supply no facts. The output retains declaration order. -/
def functionApChanges (p : Sierra) (flows : Array Flow) : List (Nat × ApVal) := Id.run do
  let funcs := firstIndex (p.funcs.map fun f => (f.id, f))
  if funcs.size != p.funcs.length then return orderedApChanges p flows
  let mut known : Std.HashMap Nat ApVal := {}
  let mut waiting : Std.HashMap Nat (List SFunc) := {}
  let mut pending := p.funcs
  for _ in [0:p.funcs.length + 1] do
    if pending.isEmpty then break
    let mut ready := []
    for f in pending do
      match resolveApChange flows (fun id => known[id]?) f.entry with
      | .error id =>
        waiting := waiting.insert id (f :: waiting[id]?.getD [])
      | .ok v =>
        known := known.insert f.id v
        if let some blocked := waiting[f.id]? then
          ready := blocked ++ ready
          waiting := waiting.erase f.id
    pending := ready
  pure (p.funcs.map fun f => (f.id, known[f.id]?.getD .unknown))

/-! ## The check -/

/-- What the checker found. -/
structure Report where
  /-- Statements certified by a proved implementation. -/
  certified : Nat
  /-- `function_call` and `return` statements checked as glue. -/
  glue : Nat
  /-- Uncertified statements: index and libfunc. -/
  uncertified : List (Nat × String)
  /-- Hints covered by a cited lemma. -/
  hints : Nat
  /-- Uncertified statements the registry could have certified (a `partial` certificate may
  leave them unclaimed). -/
  unclaimed : Nat := 0
  /-- The references at the start of each statement (the annotation the kernel re-checks). -/
  envs : Array (Option Env) := #[]
  /-- Whether the soundness kernel (`Kernel.lean`) re-checked the certificate. -/
  kernel : Bool := false
  /-- Counts of proof scopes derived from the actual checked implementations. -/
  scopes : List (String × Nat) := []

/-- An additional assumption or a restriction on what the refinement establishes.
Names match the optional proof_scope in the per-ID metadata. -/
def proofScope : Impl → Option String
  | .mulWitness | .wordWitness | .doubleDiv | .quadDiv | .inverse => some "deferred"
  | .enumMatchZero => some "external_empty_enum"
  | .syscallFrame _ => some "external_system"
  | .diagnostic _ => some "external_debug"
  | .cheatcode _ => some "external_cheatcode"
  | .dictNew => some "external_arena"
  | .dictSquash => some "external_squash"
  | .dictGet | .dictFinalize => some "external_dictionary"
  | .builtin _ | .byteReverse | .ecAddMul => some "external_air"
  | .ecInit => some "external_random"
  | .u96Verify | .u96All _ => some "external_rc96"
  | .u96Single | .u96Peel _ => some "comparison_token"
  | .circuitEval _ | .circuitFailure => some "external_circuit"
  | .arrayNew | .intoBox _ | .blake _ => some "allocation"
  | .withdrawGas _ | .withdrawGasAll _ _ | .redepositGas _ | .unspentGas _ => some "gas_metadata"
  | .getBuiltinCosts _ => some "runtime_table"
  | .pricedWithdrawal _ _ _ | .pricedRefund _ _ _ _ => some "gas_metadata"
  | _ => none

/-- Increment the named count, keeping the order of first use. -/
def countScope (name : String) : List (String × Nat) → List (String × Nat)
  | [] => [(name, 1)]
  | (key, n) :: xs =>
    if name = key then (key, n + 1) :: xs else (key, n) :: countScope name xs

/-- A `function_call` to check once every function's ap change is known. -/
structure PendingCall where
  /-- Statement. -/
  stmt : Nat
  /-- Callee. -/
  callee : Nat
  /-- The certificate's claim. -/
  claim : Option Nat

/-- The exit offset of a branch from the start of its statement. -/
def exitOffset (size : Nat) : Exit → Int
  | .fallthrough => size
  | .jump j k => j + k

/-- Verifier-supplied or solved gas amounts. Each pair names a statement and its constant
amount. Withdrawals (including builtin-priced ones), redeposits and unspent gas queries
are covered. Only the verifier can supply the metadata or the local costs for the solver.
The semantics under these amounts remains the subject of the soundness theorem. -/
structure Meta where
  /-- `(statement, amount)`. -/
  gas : List (Nat × Nat) := []
  /-- Nonzero builtin usage vectors, in upstream precost order. Only
  verifier input can select which tokens contribute to the price. -/
  usages : List (Nat × List Nat) := []
  deriving Inhabited

/-- The context the *meaning* of statement `i` depends on. Only verifier amounts and counts enter it. -/
def metaCtx (md : Meta) (i : Nat) : ImplCtx :=
  ⟨0, [], fun _ => [], md.gas.lookup i, (md.usages.lookup i).getD [], 0, 0⟩

/-- The Sierra invocation derived without any layout input from a certificate. -/
def sourceAt (p : Sierra) (md : Meta) (i : Nat) : Option (Impl × List Nat × List SBranch) := do
  let .invoke lf args brs ← p.stmts[i]? | none
  let decl ← p.libfuncs.lookup lf
  let impl ← p.implFor decl (metaCtx md i)
  pure (impl, args, brs)

/-- Producers whose arithmetic depends on a subsequent sequence of checks. -/
def deferredAt (p : Sierra) (md : Meta) (i : Nat) :
    Option (Deferred × List Nat × List SBranch) :=
  match sourceAt p md i with
  | some (.mulWitness, args, brs) => some (productDeferred, args, brs)
  | some (.wordWitness, args, brs) => some (wordDeferred, args, brs)
  | some (.doubleDiv, args, brs) => some (doubleDivDeferred, args, brs)
  | some (.quadDiv, args, brs) => some (quadDivDeferred, args, brs)
  | _ => none

/-- Exactly the verifier for this kind of token. -/
def consumerFor (short : Bool) : TokenKind → Impl
  | .product => if short then .compactMul else .verifyMul
  | .word => .verifyU32

/-- Resolve only a real direct function call with a single fallthrough.
A declaration with local libfunc semantics cannot be treated as a call. -/
def directCallAt (p : Sierra) (md : Meta) (i : Nat) :
    Option (SFunc × List Nat × List Nat) :=
  match p.stmts[i]? with
  | some (.invoke lf args [⟨none, xs⟩]) =>
    match p.libfuncs.lookup lf with
    | some d =>
      if d.generic == "function_call" && (p.implFor d (metaCtx md i)).isNone then
        (calleeOf p d).map fun f => (f, args, xs)
      else none
    | _ => none
  | _ => none

/-- Match a single concrete type with no generic arguments. -/
def plainType (p : Sierra) (ty : Nat) (name : String) : Bool :=
  (p.types.lookup ty).any fun d => d.generic == name && d.args.isEmpty

/-- Require the declared result type for the helper's final stack write. -/
def storesType (p : Sierra) (i ty : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) =>
    (p.libfuncs.lookup lf).any fun d =>
      d.generic == "store_temp" && d.args.mapM typeArg == some [ty]
  | _ => false

/-- The complete verifier function. Checking just its first statement would
allow the callee to become ill-typed before discharging other tokens. -/
def productBody (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (f : SFunc) : Bool :=
  match f.params, f.rets, sourceAt p md f.entry, sourceAt p md (f.entry+1),
      p.stmts[f.entry+2]? with
  | [(r, rc), (t, tok)], [out], some (verifier, [u,v], [⟨none, [x]⟩]),
    some (.storeTemp, [a], [⟨none, [b]⟩]), some (.ret [z]) =>
      (r != t && u == r && v == t && x == a && b == z && verifier == consumerFor p.compactProducts .product) &&
      (plainType p rc "RangeCheck" && out == rc && plainType p tok "U128MulGuarantee" &&
        storesType p (f.entry+1) rc && mark f.entry verifier && mark (f.entry+1) .storeTemp)
  | _, _, _, _, _ => false

/-- The symbolic interpreter has no branch, hint or general arithmetic operation. -/
def tupleOp : Impl → Option TupleChecks.Op
  | .storeTemp => some .save
  | .structConstruct => some .construct
  | .structDeconstruct sizes => some (.deconstruct sizes)
  | .verifyMul => some (.verify false)
  | .compactMul => some (.verify true)
  | .drop => some .drop
  | _ => none

/-- Resolve a straight-line helper instruction using certified statements and
the actual program. Calls and returns are checked by the ordinary glue obligations. -/
def tupleSource (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (i : Nat) :
    Option TupleChecks.Command :=
  match sourceAt p md i with
  | some (impl, args, [⟨none, xs⟩]) =>
    if mark i impl then (tupleOp impl).map (.step · args xs) else none
  | _ =>
    match directCallAt p md i with
    | some (f, args, xs) => some (.call f.entry (f.params.map (·.1)) args xs)
    | _ =>
      match p.stmts[i]? with
      | some (.ret args) => some (.ret args)
      | _ => none

/-- The caller packs exactly two product guarantees of the helper's input type. -/
def productPair (p : Sierra) (i ty : Nat) : Bool :=
  match p.stmts[i]?, p.types.lookup ty with
  | some (.invoke lf _ _), some d =>
    d.generic == "Struct" && (p.libfuncs.lookup lf).any (fun f =>
      f.generic == "struct_construct" && f.args.mapM typeArg == some [ty]) &&
    match (d.args.drop 1).mapM typeArg with
    | some [a,b] => a == b && plainType p a "U128MulGuarantee"
    | _ => false
  | _, _ => false

/-- A pair of inversion products can be passed to the recursive tuple verifier.
Require the actual tuple and range-check stack stores and helper signature before
replaying every instruction of the helper, including all of its own callees. -/
def tupleAt (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (xs : List Nat) (i : Nat) : Bool :=
  match sourceAt p md i, sourceAt p md (i+1), sourceAt p md (i+2), directCallAt p md (i+3) with
  | some (.structConstruct, [a,b], [⟨none,[g]⟩]), some (.storeTemp, [r], [⟨none,[u]⟩]),
    some (.storeTemp, [h], [⟨none,[v]⟩]), some (f, [s,t], [_]) =>
    (xs == [a,b] && r == u && g == h && g == v && r == s && g == t) &&
      (r != g && mark i .structConstruct && mark (i+1) .storeTemp && mark (i+2) .storeTemp &&
        match f.params, f.rets with
        | [(z,rc),(w,pair)], [out] =>
          z != w && out == rc && plainType p rc "RangeCheck" && productPair p i pair &&
          storesType p (i+1) rc && storesType p (i+2) pair
        | _, _ => false) &&
      TupleChecks.verified (tupleSource p md mark) f.entry (f.params.map (·.1))
  | _, _, _, _ => false

/-- Return the range-check input, token, and range-check output for either
the direct verifier or its fully checked out-of-line implementation. -/
def consumerAt (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (k : TokenKind)
    (i : Nat) : Option (Nat × Nat × Nat) :=
  match sourceAt p md i with
  | some (impl, [r,t], [⟨none, [w]⟩]) =>
    if impl == consumerFor p.compactProducts k && mark i impl then some (r,t,w) else none
  | _ =>
    match k, directCallAt p md i with
    | .product, some (f, [r,t], [w]) => if productBody p md mark f then some (r,t,w) else none
    | _, _ => none

/-- A stack store can rebind even a live token only if it preserves the
exact value under the same variable. -/
def skipStore (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (k : TokenKind)
    (i : Nat) : Nat :=
  match sourceAt p md i with
  | some (.storeTemp, [x], [⟨none, [y]⟩]) =>
    if k == .product && mark i .storeTemp && x == y then i+1 else i
  | _ => i

/-- Check the exact token IDs, allowing up to two certified stores for
the range-check and guarantee arguments of an out-of-line verifier.
No argument consumption or result binding may shadow a pending token. -/
def chainAt (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (k : TokenKind) :
    Nat → List Nat → Bool
  | _, [] => true
  | i, t :: rest =>
    let j := skipStore p md mark k (skipStore p md mark k i)
    match consumerAt p md mark k j with
    | some (r, arg, w) =>
      arg == t && [w, r, t].all (fun x => !rest.contains x) &&
        chainAt p md mark k (j+1) rest
    | _ => false

/-- A product or division may discard either or both ordinary results
before verification. Remove each discarded binding from the candidates.
The range-check pointer and every pending guarantee must survive. -/
def checkResults (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (k : TokenKind)
    (ts : List Nat) : Nat → Nat → List Nat → Bool
  | 0, i, _ => chainAt p md mark k i ts
  | n+1, i, ordinary =>
    match sourceAt p md i with
    | some (.drop, [x], [⟨none, []⟩]) =>
      !ts.contains x && ordinary.contains x && mark i .drop &&
        checkResults p md mark k ts n (i+1) (ordinary.filter (· != x))
    | _ => chainAt p md mark k i ts

/-- Follow ordinary drops, stores and gas refunds. Source size bounds the traversal
even on malformed programs. -/
def afterDrops (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (xs : List Nat) :
    Nat → Nat → Bool
  | 0, i => chainAt p md mark .product i xs
  | n+1, i =>
    match sourceAt p md i with
    | some (.structConstruct, _, _) => tupleAt p md mark xs i
    | some (.drop, [x], [⟨none, []⟩]) =>
      !xs.contains x && mark i .drop && afterDrops p md mark xs n (i+1)
    | some (.storeTemp, [x], [⟨none, [y]⟩]) =>
      if xs.contains x then chainAt p md mark .product i xs
      else !xs.contains x && !xs.contains y && mark i .storeTemp && afterDrops p md mark xs n (i+1)
    | some (.redepositGas k, [x], [⟨none, [y]⟩]) =>
      !xs.contains x && !xs.contains y && mark i (.redepositGas k) && afterDrops p md mark xs n (i+1)
    | some (.pricedRefund false d k counts, [x], [⟨none, [y]⟩]) =>
      !xs.contains x && !xs.contains y && mark i (.pricedRefund false d k counts) &&
        afterDrops p md mark xs n (i+1)
    | _ => chainAt p md mark .product i xs

/-- Inversion has a different producer arity on each branch. The
alignment and every verifier must be claimed even in partial mode. -/
def alignedAt (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool)
    (i : Nat) (xs : List Nat) (n count : Nat) : Bool :=
  match sourceAt p md i with
  | some (.branchAlign k, [], [⟨none, []⟩]) =>
    xs.length == n + count && decide (xs.drop n).Nodup && mark i (.branchAlign k) &&
      (afterDrops p md mark (xs.drop n).reverse p.stmts.size (i+1) ||
        afterDrops p md mark (xs.drop n) p.stmts.size (i+1))
  | _ => false

/-- The two product paths are both mandatory. -/
def inversionMarked (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.inverse, _, [⟨none, xs⟩, ⟨some j, ys⟩]) =>
    alignedAt p md mark (i+1) xs 2 8 && alignedAt p md mark j ys 1 2
  | some (.inverse, _, _) => false
  | _ => true

/-- Each node on an empty-payload path has at most one incoming edge. -/
private def uniqueIncoming (p : Sierra) (target : Nat) :
    Option (Option (Nat × Nat × SBranch)) := do
  let mut result := none
  for i in [:p.stmts.size] do
    if let some (.invoke _ _ bs) := p.stmts[i]? then
      for (b, k) in bs.zipIdx do
        if b.target.getD (i+1) == target then
          guard result.isNone
          result := some (i, k, b)
  return result

/-- An uninhabited payload must be an explicit typed parameter or come from
a certified carrier match. Intervening operations must be certified, have
a single fallthrough, and preserve the payload. This checks provenance,
not runtime typing of arbitrary caller data. -/
private def emptyArm (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (i : Nat) :
    Option Unit := do
  let .invoke child [x] [] ← p.stmts[i]? | none
  let [ty] ← (← p.libfuncs.lookup child).args.mapM typeArg | none
  let mut target := i
  let mut aligned := false
  for _ in [:i+1] do
    let edge ← uniqueIncoming p target
    match p.funcs.filter (·.entry == target) with
    | [f] =>
      guard (target == i && edge.isNone && f.params.filter (·.1 == x) == [(x, ty)])
      return ()
    | [] => pure ()
    | _ => none
    let some (parent, k, arm) := edge | none
    let .invoke lf args bs ← p.stmts[parent]? | none
    let d ← p.libfuncs.lookup lf
    let (op, _, _) ← sourceAt p md parent
    guard (mark parent op)
    if aligned then
      guard (arm.results == [x] && args.length == 1)
      guard (d.generic == "enum_match" || d.generic == "enum_snapshot_match")
      let [carrier] ← d.args.mapM typeArg | none
      let user :: fields := (← p.types.lookup carrier).args | none
      guard ((user.getObjVal? "UserType").isOk && fields.length == bs.length)
      guard ((fields[k]? >>= typeArg) == some ty)
      return ()
    let [⟨none, outs⟩] := bs | none
    guard (!args.contains x && !outs.contains x)
    if d.generic == "branch_align" then
      guard (d.args.isEmpty && args.isEmpty && outs.isEmpty)
      aligned := true
    else
      guard (["disable_ap_tracking", "store_temp", "redeposit_gas", "const_as_immediate",
        "array_append"].contains d.generic)
    target := parent
  none

/-- Source-level shape and variable checks. A partial certificate must
also mark each required statement as certified. -/
def pairedMarked (p : Sierra) (md : Meta) (mark : Nat → Impl → Bool) (i : Nat) : Bool :=
  match deferredAt p md i with
  | none => inversionMarked p md mark i
  | some (d, _, [⟨none, xs⟩]) =>
    let ids := xs.drop d.offset
    -- Only the pair of ordinary results before the tokens may be dropped.
    -- For division this excludes the preceding range-check pointer.
    let ordinary := (xs.take d.offset).drop (d.offset - 2)
    let check := fun ts => checkResults p md mark d.kind ts
      (if d.discard then 2 else 0) (i+1) ordinary
    xs.length == d.offset + d.count && decide ids.Nodup &&
      (check ids || d.back && check ids.reverse)
  | _ => false

/-- The kernel uses only the source and verifier metadata. -/
def pairedAt (p : Sierra) (md : Meta) : Nat → Bool :=
  pairedMarked p md (fun _ _ => true)

/-- The context `Sierra.implFor` reads for statement `i`: layout from the artifact, gas from the
metadata. -/
def implCtx (md : Meta) (c : Casm) (cert : Cert) (i : Nat) : ImplCtx :=
  match cert.stmts[i]? with
  | some cs =>
    -- A binary match has at most six words per variant, including the selector load.
    let limit := if cs.impl == "enum_match_v2" then 6 * cs.branches.length else 256
    ⟨cs.align, cs.branches.map (·.refsOut), fun _ => c.slice cs.pc limit,
      md.gas.lookup i, (md.usages.lookup i).getD [], c.bytecode.size - cs.pc, cert.codeSize - cs.pc⟩
  | none => metaCtx md i

theorem implCtx_gas (md : Meta) (c : Casm) (cert : Cert) (i : Nat) :
    (implCtx md c cert i).gas = (metaCtx md i).gas ∧
    (implCtx md c cert i).tokens = (metaCtx md i).tokens := by
  unfold implCtx metaCtx; split <;> exact ⟨rfl, rfl⟩

/-- A traversal can enqueue the entry once and each branch target at most
once per source edge. Share this bound across all functions and sweeps. -/
def Sierra.bodyFuel (p : Sierra) : Nat :=
  p.stmts.foldl (fun a st => a + match st with
    | .invoke _ _ brs => brs.length
    | .ret _ => 0) 2

/-- The statements a function's body reaches from its entry (a `function_call` falls through). -/
def Sierra.body (p : Sierra) (entry : Nat) (fuel : Nat := p.bodyFuel) : List Nat := Id.run do
  let succs (i : Nat) : List Nat := match p.stmts[i]? with
    | some (.invoke _ _ brs) => brs.map fun b => b.target.getD (i + 1)
    | _ => []
  let mut seen : Std.HashSet Nat := {}
  let mut stack : List Nat := [entry]
  let mut out : List Nat := []
  for _ in [0:fuel] do
    match stack with
    | [] => break
    | i :: rest =>
      stack := rest
      if i < p.stmts.size && !seen.contains i then
        seen := seen.insert i
        out := i :: out
        stack := succs i ++ stack
  pure out

-- Index frame rows once by statement. Keep every occurrence with its
-- original rank so changing the body traversal cannot reorder diagnostics.
private abbrev FrameRows (α : Type) := Std.HashMap Nat (List ((Nat × α) × Nat))

private def frameRows {α : Type} (rows : List (Nat × α)) : FrameRows α := Id.run do
  let mut index : FrameRows α := {}
  for (row, rank) in rows.zipIdx do
    index := index.insert row.1 ((row, rank) :: index[row.1]?.getD [])
  return index

private def inBody {α : Type} (rows : FrameRows α) (body : List Nat) : List (Nat × α) :=
  let found := body.flatMap fun i => rows[i]?.getD []
  (found.mergeSort (fun x y => x.2 ≤ y.2)).map Prod.fst

/-- Certified allocations are normally encountered in increasing slot
order, hence checked in reverse order. Each interval's end must fit below
the preceding start. A different order triggers the original pair check. -/
def slotsDescending : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | top, (_, s, n) :: rest => decide (s + n ≤ top) && slotsDescending s rest

private theorem slot_end_le {rows : List (Nat × Nat × Nat)} {top i s n : Nat}
    (ok : slotsDescending top rows = true) (mem : (i, s, n) ∈ rows) : s + n ≤ top := by
  induction rows generalizing top with
  | nil => simp at mem
  | cons head tail ih =>
    obtain ⟨j, base, len⟩ := head
    simp only [slotsDescending, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with same | later
    · simp only [Prod.mk.injEq] at same
      omega
    · have h := ih ok.2 later
      omega

/-- Every accepted linear scan discharges exactly the overlap test used
below for distinct statements. This also covers zero-width locals. -/
theorem slotsDescending_disjoint {rows : List (Nat × Nat × Nat)} {top i s n j t m : Nat}
    (ok : slotsDescending top rows = true) (hi : (i, s, n) ∈ rows) (hj : (j, t, m) ∈ rows)
    (lt : i < j) : ¬(s < t + m ∧ t < s + n) := by
  induction rows generalizing top with
  | nil => simp at hi
  | cons head tail ih =>
    obtain ⟨k, base, len⟩ := head
    simp only [slotsDescending, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases List.mem_cons.mp hi with here | later
    · simp only [Prod.mk.injEq] at here
      rcases List.mem_cons.mp hj with same | next
      · simp only [Prod.mk.injEq] at same
        omega
      · have h := slot_end_le ok.2 next
        omega
    · rcases List.mem_cons.mp hj with first | rest
      · simp only [Prod.mk.injEq] at first
        have h := slot_end_le ok.2 later
        omega
      · exact ih ok.2 later rest

/-- **OBL-GLUE-FRAME.** Every certified `alloc_local` lies inside the frame its function's
`finalize_locals` reserves (`[fp + 0] .. [fp + k - 1]`), no two overlap, and every
`alloc_local` and `finalize_locals` of such a function is certified (else the frame size or a
slot would be the artifact's unchecked word). Without this a local can alias a stack cell
(review2 `f-frame/generics_traits.local-slot-1`, a vm-error upstream). -/
def checkFrames (p : Sierra) (allocs : List (Nat × Nat × Nat)) (finals : List (Nat × Nat)) :
    Except String Unit := do
  if allocs.isEmpty then return
  let fuel := p.bodyFuel
  let allocAt := frameRows allocs
  let finalAt := frameRows finals
  let declarations := firstIndex p.libfuncs
  for f in p.funcs do
    let body := p.body f.entry fuel
    let as := inBody allocAt body
    if as.isEmpty then continue
    let fs := inBody finalAt body
    for i in body do
      if let some (.invoke lf _ _) := p.stmts[i]? then
        if let some d := declarations[lf]? then
          if d.generic == "alloc_local" && !allocAt.contains i ||
              d.generic == "finalize_locals" && !finalAt.contains i then
            throw s!"OBL-GLUE-FRAME: function {f.id}: statement {i} (`{d.generic}`) is \
              uncertified while the function certifies a local"
    let some (_, k) := fs.head?
      | throw s!"OBL-GLUE-FRAME: function {f.id}: a certified local without finalize_locals"
    unless fs.all (·.2 == k) do
      throw s!"OBL-GLUE-FRAME: function {f.id}: finalize_locals reserves different sizes"
    for (i, slot, n) in as do
      unless slot + n ≤ k do
        throw s!"OBL-GLUE-FRAME: statement {i}: the local [fp + {slot}] .. [fp + {slot + n - 1}] \
          is outside the {k} cells finalize_locals reserves"
    if slotsDescending k as then continue
    for (i, s, n) in as do
      for (j, s', n') in as do
        if i < j && s < s' + n' && s' < s + n then
          throw s!"OBL-GLUE-FRAME: statements {i} and {j}: locals overlap"

/-- A zero-variant match alone consumes no cells, in both versions of the
enum ABI. This is an AP accounting endpoint, never a Sierra return. -/
def emptyMatch : Impl → Bool
  | .enumMatchZero | .enumV2 _ [] _ => true
  | _ => false

/-- Runs every glue check; the first failure is reported with its obligation id. -/
def checkGlue (p : Sierra) (c : Casm) (cert : Cert) (md : Meta := {}) : Except String Report := do
  if let some target := c.upstream then
    unless target == cert.upstream do
      throw "OBL-GLUE-INSTANCE: CASM producer and certificate upstream versions disagree"
  if p.libfuncs.any (fun (_, d) => d.generic == "enum_match_v2") then
    unless cert.upstream == .cairo222 do
      throw "OBL-GLUE-INSTANCE: enum_match_v2 requires Cairo 2.22.0"
  let n := p.stmts.size
  unless cert.stmts.size == n do
    throw s!"OBL-GLUE-INSTANCE: certificate has {cert.stmts.size} statements, program {n}"
  unless cert.codeSize ≤ c.bytecode.size do
    throw "OBL-GLUE-INSTANCE: code_size exceeds the bytecode"
  let descriptors := cert.complete || cert.stmts.any (·.impl == "get_circuit_descriptor")
  if descriptors || cert.stmts.any (·.impl == "const_as_box") then
    let some segments := p.constSegments
      | throw "OBL-GLUE-INSTANCE: malformed constant segments"
    let mut words := segments.toList.flatMap ConstSegment.words
    if descriptors then
      let some tables := p.circuitSegments
        | throw "OBL-GLUE-INSTANCE: malformed circuit descriptors"
      words := words ++ tables.flatMap (fun t => t.2.words)
    unless c.slice cert.codeSize words.length == words do
      throw "OBL-GLUE-INSTANCE: constant segments differ from the Sierra declarations"
    if cert.complete && cert.codeSize + words.length != c.bytecode.size then
      throw "OBL-GLUE-INSTANCE: words after the code are not covered by a complete certificate"
  -- Statement 0 starts the code; every later start is checked against the end of the previous
  -- statement below, and the end of the last against `code_size` (`pcOf n`).
  let start := (cert.stmts[0]?.map (·.pc)).getD cert.codeSize
  unless start == 0 do
    throw s!"OBL-GLUE-INSTANCE: the code starts at pc 0, the first statement at pc {start}"
  let pcOf (i : Nat) : Nat := (cert.stmts[i]?.map (·.pc)).getD cert.codeSize
  -- Function entries: parameters at [fp - k], split by upstream's sizes.
  let mut envs : Array (Option Env) := Array.replicate n none
  unless cert.params.length == p.funcs.length do
    throw "OBL-GLUE-ENTRY: one parameter list per function expected"
  for (f, refs) in p.funcs.zip cert.params do
    unless refs.length == f.params.length do
      throw s!"OBL-GLUE-ENTRY: function {f.id}: {refs.length} parameter references for \
        {f.params.length} parameters"
    let sizes ← match p.sizesOf (f.params.map (·.2)) with
      | .ok s => pure s
      | .error t => throw s!"OBL-GLUE-ENTRY: function {f.id}: parameter type {t} has no size"
    unless refs.map List.length == sizes do
      throw s!"OBL-GLUE-ENTRY: function {f.id}: parameter references are not split by the \
        parameter sizes {sizes}"
    unless paramsOk refs do
      throw s!"OBL-GLUE-ENTRY: function {f.id}: parameters are not [fp - n - 2] .. [fp - 3]"
    let mut e : Env := []
    for ((v, _), r) in f.params.zip refs do e ← e.insert v r
    unless f.entry < n do throw s!"OBL-GLUE-ENTRY: function {f.id}: entry out of range"
    match envs[f.entry]! with
    | none => envs := envs.set! f.entry (some e)
    | some e' => unless e == e' do throw s!"OBL-GLUE-REFS: entry {f.entry} reached twice"
  -- Index by word, preserving the order and multiplicity of all hints at a site.
  -- No allocation depends on an unvalidated pc.
  let mut atPc : Array (List String) := Array.replicate cert.codeSize []
  for (pc, hints) in c.hints do
    unless pc < cert.codeSize && !hints.isEmpty && atPc[pc]!.isEmpty do
      throw s!"OBL-GLUE-HINT: invalid or repeated hint site at pc {pc}"
    atPc := atPc.set! pc hints
  let programWords := c.bytecode.toList
  let mut report : Report := { certified := 0, glue := 0, uncertified := [], hints := 0 }
  let mut claimed : List (Nat × Nat × Option Lean.Name) := []  -- [start, end) and lemma
  let mut flows : Array Flow := Array.replicate n .ret
  let mut calls : List PendingCall := []
  let mut allocs : List (Nat × Nat × Nat) := []  -- certified alloc_local: statement, slot, size
  let mut finals : List (Nat × Nat) := []  -- certified finalize_locals: statement, size
  let declarations := firstIndex p.libfuncs
  let functions := firstIndex (p.funcs.map fun f => (f.id, f))
  for i in [0:n] do
    let cs := cert.stmts[i]!
    let some env := envs[i]!
      | throw s!"OBL-GLUE-REFS: statement {i} has no environment (unreachable?)"
    let next := pcOf (i + 1)
    -- Citations belong to this statement, even when two statements cite the same lemma.
    unless cs.hints.all (fun h => cs.pc ≤ h.1 && h.1 < next) &&
        cs.hints.eraseDups.length == cs.hints.length do
      throw s!"OBL-GLUE-HINT: statement {i} has duplicate or misplaced hint citations"
    match p.stmts[i]! with
    | .ret args =>
      let ins ← args.mapM fun v => match env.lookup v with
        | some r => pure r
        | none => throw s!"OBL-GLUE-REFS: statement {i}: variable {v} is not live"
      unless args.length == env.length do
        throw s!"OBL-GLUE-REFS: statement {i}: live variables left at return"
      unless onStackTop ins do
        throw s!"OBL-GLUE-STACK: statement {i}: return values not at [ap - n] .. [ap - 1]"
      unless cs.impl == "return" do throw s!"statement {i}: impl must be `return`"
      unless c.slice cs.pc 1 == wordsOf [retInstr] do
        throw s!"OBL-GLUE-INSTANCE: statement {i} at pc {cs.pc}: not `ret`"
      unless next == cs.pc + 1 do throw s!"OBL-GLUE-INSTANCE: statement {i}: `ret` is one word"
      claimed := (cs.pc, cs.pc + 1, none) :: claimed
      report := { report with glue := report.glue + 1 }
    | .invoke lfId args sbranches =>
      let some decl := declarations[lfId]? | throw s!"statement {i}: unknown libfunc {lfId}"
      let ins ← args.mapM fun v => match env.lookup v with
        | some r => pure r
        | none => throw s!"OBL-GLUE-REFS: statement {i}: variable {v} is not live"
      let rest := env.filter fun (v, _) => !args.contains v
      unless rest.length + args.length == env.length do
        throw s!"OBL-GLUE-REFS: statement {i}: a variable is consumed twice"
      unless sbranches.length == cs.branches.length do
        throw s!"statement {i}: branch count"
      -- What each branch produces: ap change, output references.
      let mut outs : List (Option Nat × List RefExpr) := []
      let mut size := 0
      if decl.generic == "function_call" ||
          (decl.calls && (cert.complete || cs.impl != "uncertified")) then
        let some f := calleeFrom p (fun id => functions[id]?) decl
          | throw s!"statement {i}: invalid call target or signature"
        let fid := f.id
        unless cs.impl == decl.generic do throw s!"statement {i}: impl must be {decl.generic}"
        let [⟨none, _⟩] := sbranches | throw s!"statement {i}: a call must fall through"
        let argSizes ← match p.sizesOf (f.params.map (·.2)) with
          | .ok s => pure s
          | .error t => throw s!"OBL-GLUE-STACK: statement {i}: parameter type {t} of function \
              {fid} has no size"
        let argSizes := if decl.generic == "coupon_call" then argSizes ++ [0] else argSizes
        unless ins.map List.length == argSizes do
          throw s!"OBL-GLUE-STACK: statement {i}: arguments are not split by the parameter sizes"
        unless onStackTop ins do
          throw s!"OBL-GLUE-STACK: statement {i}: arguments not at [ap - n] .. [ap - 1]"
        let k : Int := (pcOf f.entry : Int) - cs.pc
        unless c.slice cs.pc 2 == wordsOf [callInstr k] do
          throw s!"OBL-GLUE-INSTANCE: statement {i} at pc {cs.pc}: not `call rel {k}`"
        let [b] := cs.branches | throw s!"statement {i}: a call has one branch"
        if decl.generic == "dummy_function_call" then
          let expected := if (decl.args[1]? >>= valueArg) == some 0 then some 2 else none
          unless b.apChange == expected do
            throw s!"OBL-GLUE-AP: statement {i}: wrong ap change for estimation call"
        let retSizes ← match p.sizesOf f.rets with
          | .ok s => pure s
          | .error t => throw s!"OBL-GLUE-STACK: statement {i}: return type {t} of function \
              {fid} has no size"
        unless b.refsOut.map List.length == retSizes do
          throw s!"OBL-GLUE-STACK: statement {i}: results are not split by the return sizes \
            {retSizes}"
        unless onStackTop b.refsOut do
          throw s!"OBL-GLUE-STACK: statement {i}: results not at [ap - n] .. [ap - 1]"
        -- The claimed ap change is checked against the callee once all are derived.
        outs := [(b.apChange, b.refsOut)]
        calls := ⟨i, fid, b.apChange⟩ :: calls
        flows := flows.set! i (.edges [(i + 1, .call fid)])
        size := 2
        claimed := (cs.pc, cs.pc + 2, none) :: claimed
        report := { report with glue := report.glue + 1 }
      else
        -- A partial certificate may leave a statement the registry could certify uncertified:
        -- that claims less, never more (it is counted in the report). Producers adopt a new
        -- registry entry when they choose to; until then their certificates stay valid.
        let available := p.implFor decl (implCtx md c cert i)
        let impl? := match available with
          | some impl => if cs.impl == "uncertified" && !cert.complete then none else some impl
          | none => none
        if impl?.isNone && available.isSome && pairedAt p md i &&
            (available != some .enumMatchZero || (emptyArm p md (fun _ _ => true) i).isSome) then
          report := { report with unclaimed := report.unclaimed + 1 }
        match impl? with
        | none =>
          unless cs.impl == "uncertified" do
            if ["withdraw_gas", "withdraw_gas_all", "redeposit_gas", "get_unspent_gas"].contains decl.generic &&
                (md.gas.lookup i).isNone then
              throw s!"OBL-LF-COST: statement {i}: `{decl.generic}` is claimed, but the checker \
                has no upstream gas amount for it (pass upstream's metadata: hc-check --meta)"
            throw s!"statement {i}: `{decl.generic}` is not in the registry"
          let targets := (cs.branches.zip sbranches).map fun (b, sb) =>
            (pcOf (sb.target.getD (i + 1)), b.apChange)
          c.checkShape decl.generic ins cs.pc next targets (md.gas.lookup i)
          outs := cs.branches.map fun b => (b.apChange, b.refsOut)
          flows := flows.set! i (.edges ((cs.branches.zip sbranches).map fun (b, sb) =>
            (sb.target.getD (i + 1), match b.apChange with
              | some d => .known d
              | none => .unknown)))
          size := next - cs.pc
          report := { report with uncertified := report.uncertified ++ [(i, decl.generic)] }
        | some impl =>
          let marked := fun j (op : Impl) => cert.stmts[j]?.any (·.impl == op.certName)
          if impl == .enumMatchZero && (emptyArm p md marked i).isNone then
            throw s!"OBL-GLUE-EMPTY: statement {i} requires a unique certified carrier arm"
          unless pairedMarked p md marked i do
            -- An escaping word check is permitted only under the complete
            -- kernel, which verifies transport and every receiving call.
            unless cert.complete && impl == .wordWitness && !pairedAt p md i do
              throw s!"OBL-GLUE-HINT: statement {i} requires its exact sequence of guarantee checks"
            report := { report with scopes := countScope "external_boxed_guarantee" report.scopes }
          unless cs.impl == impl.certName do
            throw s!"statement {i}: impl `{cs.impl}`, expected `{impl.certName}`"
          let jumpTo := sbranches.findSome? (·.target)
          let T : Int := match jumpTo with
            | some t => (pcOf t : Int) - cs.pc
            | none => 0
          let some comp := impl.build T ins
            | throw s!"OBL-GLUE-INSTANCE: statement {i}: `{decl.generic}` does not apply to its references"
          unless comp.branches.length == sbranches.length do
            throw s!"statement {i}: branch count differs from the implementation"
          for (br, sb) in comp.branches.zip sbranches do
            match br.exit, sb.target with
            | .fallthrough, none => pure ()
            | .jump _ _, some _ => pure ()
            | _, _ => throw s!"OBL-GLUE-BRANCH: statement {i}: branch kinds differ"
          let words := wordsOf comp.code
          unless c.slice cs.pc words.length == words do
            throw s!"OBL-GLUE-INSTANCE: statement {i} at pc {cs.pc}: code is not the proved {decl.generic}"
          size := words.length
          -- `exitsOutside` of `Compiled.Setting`: no branch re-enters its own code.
          -- Check the target as well as the exit kind. Some implementations
          -- read secondary jump offsets from the artifact. A partial certificate
          -- cannot rely on the whole-program kernel's separate ExitTo check.
          for (br, sb) in comp.branches.zip sbranches do
            let o := exitOffset size br.exit
            unless (cs.pc : Int) + o == (pcOf (sb.target.getD (i + 1)) : Int) do
              throw s!"OBL-GLUE-BRANCH: statement {i}: exit at offset {o} misses its Sierra target"
            if 0 ≤ o && o < size then
              throw s!"OBL-GLUE-BRANCH: statement {i}: a branch exits to offset {o} inside its own \
                {size} words"
          let expected := (impl.hints ins).map fun (o, h) => (cs.pc + o, h)
          let mut actual := []
          for pc in [cs.pc:cs.pc + size] do
            for hint in atPc[pc]?.getD [] do actual := (pc, hint) :: actual
          unless actual.reverse == expected do
            throw s!"OBL-GLUE-HINT: statement {i} at pc {cs.pc}: hints are not the builder's for \
              {decl.generic}"
          -- `revoke_ap_tracking` changes `ap` by 0, but upstream treats the change as unknown:
          -- references based on `ap` are forgotten after it, as after any unknown change.
          let revokes := impl == .revokeAp || impl.account.isSome
          outs := comp.branches.map fun br => (if revokes then none else some br.apChange, br.outs)
          for (o, b) in outs.zip cs.branches do
            unless o.1 == b.apChange && o.2 == b.refsOut do
              throw s!"statement {i}: certificate branch disagrees with the implementation"
          -- A standalone empty match has no exits. V2 emits an impossible equality.
          -- Upstream assigns its function an AP change of zero. This
          -- concerns accounting only. Its Sierra meaning still has no return.
          let terminal := emptyMatch impl && p.funcs.any (·.entry == i)
          let edges := (comp.branches.zip sbranches).map fun (br, sb) =>
            (sb.target.getD (i + 1), if revokes then ApStep.unknown else .known br.apChange)
          flows := flows.set! i (if terminal then .ret else .edges edges)
          claimed := (cs.pc, cs.pc + size, some impl.lemmaName) :: claimed
          match impl with
          | .allocLocal slot k => allocs := (i, slot, k) :: allocs
          | .finalizeLocals k => finals := (i, k) :: finals
          | _ => pure ()
          report := { report with certified := report.certified + 1 }
          if let some site := impl.helper then
            unless site.placed cert.codeSize cs.pc programWords do
              throw s!"OBL-GLUE-INSTANCE: statement {i} calls an invalid return site"
            if site.kind == .runtime then
              report := { report with scopes := countScope "runtime_return" report.scopes }
          if let some scope := proofScope impl then
            report := { report with scopes := countScope scope report.scopes }
          if comp.rcUses > 0 then
            report := { report with scopes := countScope "range_check" report.scopes }
      -- Layout: fallthrough is adjacent; certified code fills the statement.
      unless next == cs.pc + size do
        throw s!"OBL-GLUE-BRANCH: statement {i}: next statement does not start at {cs.pc + size}"
      -- Environment propagation.
      for ((ap, rs), sb) in outs.zip sbranches do
        let shifted : Env := match ap with
          | some d => rest.map fun (v, r) => (v, RefExpr.shift d r)
          | none => rest.filter fun (_, r) => !(RefExpr.usesAp r)
        unless rs.length == sb.results.length do
          throw s!"OBL-GLUE-REFS: statement {i}: result count"
        let mut e := shifted
        for (v, r) in sb.results.zip rs do e ← e.insert v r
        let t := sb.target.getD (i + 1)
        unless t < n do throw s!"OBL-GLUE-BRANCH: statement {i}: target {t} out of range"
        match envs[t]! with
        | none => envs := envs.set! t (some e)
        | some e' =>
          unless e == e' do
            throw s!"OBL-GLUE-REFS: statement {t}: references differ at a join point"
  if cert.complete && !report.uncertified.isEmpty then
    throw s!"scope is complete but statement {report.uncertified.head!.1} \
      (`{report.uncertified.head!.2}`) is uncertified"
  checkFrames p allocs finals
  -- ap changes across calls: the claim is the callee's, derived, or "unknown".
  unless calls.isEmpty do
    let apOf := firstIndex (functionApChanges p flows)
    for call in calls.reverse do
      let derived := (apOf[call.callee]?.getD .unknown).toClaim.map (· + 2)
      unless call.claim.isNone || call.claim == derived do
        throw s!"OBL-GLUE-AP: statement {call.stmt}: the call claims ap change {call.claim}, \
          function {call.callee} gives {derived}"
  -- Hints: every hint is in a certified body and cites its lemma; no spurious entries.
  let cited : List (Nat × String) := cert.stmts.toList.flatMap (·.hints)
  -- Every certified interval is disjoint by the checked layout. Index them
  -- once instead of walking the entire statement table at each hint.
  let mut owner : Array (Option (Option Lean.Name)) := Array.replicate cert.codeSize none
  for (a, b, lemma) in claimed do
    unless a ≤ b && b ≤ cert.codeSize do
      throw "OBL-GLUE-INSTANCE: claimed interval outside code"
    for pc in [a:b] do owner := owner.set! pc (some lemma)
  let mut citation : Array (Option String) := Array.replicate cert.codeSize none
  for (h, lemma) in cited do
    unless h < cert.codeSize && citation[h]!.isNone do
      throw s!"OBL-GLUE-HINT: invalid or repeated citation at pc {h}"
    citation := citation.set! h (some lemma)
  for h in c.hintPcs do
    match owner[h]! with
    | some (some lemma) =>
      unless citation[h]! == some lemma.toString do
        throw s!"OBL-GLUE-HINT: hint at pc {h} does not cite {lemma}"
    | some none => throw s!"OBL-GLUE-HINT: hint at pc {h} inside glue code"
    | none =>
      if cert.complete || h ≥ cert.codeSize then
        throw s!"OBL-GLUE-HINT: hint at pc {h} is not inside a certified statement"
  for (h, lemma) in cited do
    if atPc[h]!.isEmpty then throw s!"OBL-GLUE-HINT: no hint at pc {h}"
    match owner[h]! with
    | some (some l) =>
      unless l.toString == lemma do
        throw s!"OBL-GLUE-HINT: hint at pc {h} cites `{lemma}`, not the statement's `{l}`"
    | _ => throw s!"OBL-GLUE-HINT: hint at pc {h} cites `{lemma}` outside a certified statement"
  pure { report with hints := cited.length, envs }

/-- One-line summary. In a `partial` certificate every certified statement is certified on the
assumption that the uncertified statements produce what the certificate says they do. -/
def Report.summary (r : Report) (complete : Bool) : String :=
  let u := r.uncertified.length
  let scope := if complete then "complete" else "partial"
  let certified := if u == 0 then s!"{r.certified} certified"
    else s!"{r.certified} certified (conditional on {u} uncertified statements)"
  let unclaimed := if r.unclaimed == 0 then ""
    else s!" ({r.unclaimed} of them certifiable, left unclaimed by the producer)"
  let restrictions := if r.scopes.isEmpty then "" else
    let entries := r.scopes.map fun (name, n) => s!"{name}={n}"
    s!", proof scopes [{String.intercalate ", " entries}]"
  let gas := r.uncertified.filter fun (_, g) =>
    ["withdraw_gas", "withdraw_gas_all", "redeposit_gas", "get_unspent_gas"].contains g
  let unpaid := if gas.isEmpty then "" else
    s!", unchecked gas at statements {gas.map Prod.fst}"
  let kernel := if r.kernel then "; soundness kernel: check_sound applies" else ""
  s!"accepted: sierra-casm v1 ({scope}), {certified}, {r.glue} glue, {u} uncertified{unclaimed}, \
    {r.hints} hint sites checked{restrictions}{unpaid}{kernel}"

end HairyCairoChecker.V1
