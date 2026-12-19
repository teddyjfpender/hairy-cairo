import HairyCairoChecker.Registry

/-! # Indexed proof obligations

The backend classifies each selected implementation. A checked program
also contributes obligations determined by its actual range checks,
runtime return sites and deferred token paths. Keep the exact statements
so that a matching total at a different use cannot discharge an obligation.
-/

namespace HairyCairoChecker.V1

/-- Restrictions or extra hypotheses carried by an implementation or a site. -/
inductive ProofScope where
  /-- A later verifier must validate a witness produced here. -/
  | deferred
  /-- An empty enum needs a checked carrier. -/
  | external_empty_enum
  /-- The syscall requires a host transition. -/
  | external_system
  /-- Diagnostic events require the runtime. -/
  | external_debug
  /-- Cheatcodes depend on the supplied test host. -/
  | external_cheatcode
  /-- The segment arena must handle the dictionary. -/
  | external_arena
  /-- Squashing needs its external memory contract. -/
  | external_squash
  /-- The dictionary access history must be consistent. -/
  | external_dictionary
  /-- The builtin segment must implement its arithmetic. -/
  | external_air
  /-- Elliptic curve initialization uses a supplied point. -/
  | external_random
  /-- The 96-bit range builtin must constrain the record. -/
  | external_rc96
  /-- An integer comparison depends on a separate token. -/
  | comparison_token
  /-- The circuit record has an external interpretation. -/
  | external_circuit
  /-- A fresh, disjoint allocation is required for ownership. -/
  | allocation
  /-- The charges must agree with the declared gas model. -/
  | gas_metadata
  /-- The runtime supplies the price table. -/
  | runtime_table
  /-- An instruction reads cells subject to the range-check bound. -/
  | range_check
  /-- A helper returns through a runtime-supplied instruction. -/
  | runtime_return
  /-- Word guarantees are passed to a consumer outside this sequence. -/
  | external_boxed_guarantee
  deriving DecidableEq, Repr

/-- Public spelling in the certificate diagnostics. -/
def ProofScope.label : ProofScope → String
  | .deferred => "deferred"
  | .external_empty_enum => "external_empty_enum"
  | .external_system => "external_system"
  | .external_debug => "external_debug"
  | .external_cheatcode => "external_cheatcode"
  | .external_arena => "external_arena"
  | .external_squash => "external_squash"
  | .external_dictionary => "external_dictionary"
  | .external_air => "external_air"
  | .external_random => "external_random"
  | .external_rc96 => "external_rc96"
  | .comparison_token => "comparison_token"
  | .external_circuit => "external_circuit"
  | .allocation => "allocation"
  | .gas_metadata => "gas_metadata"
  | .runtime_table => "runtime_table"
  | .range_check => "range_check"
  | .runtime_return => "runtime_return"
  | .external_boxed_guarantee => "external_boxed_guarantee"

/-- No two distinct obligations share a public label. -/
theorem ProofScope.label_injective {a b : ProofScope} (same : a.label = b.label) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Static classification is exhaustive so that a new registry constructor
requires an explicit decision. A local rule can still need the dynamic
range, runtime or transport checks. -/
def ProofScope.classify : Impl → Option ProofScope
  | .mulWitness | .wordWitness | .doubleDiv | .quadDiv | .inverse => some .deferred
  | .enumMatchZero => some .external_empty_enum
  | .syscallFrame _ => some .external_system
  | .diagnostic _ => some .external_debug
  | .cheatcode _ => some .external_cheatcode
  | .dictNew => some .external_arena
  | .dictSquash => some .external_squash
  | .dictGet | .dictFinalize => some .external_dictionary
  | .builtin _ | .byteReverse | .ecAddMul => some .external_air
  | .ecInit => some .external_random
  | .u96Verify | .u96All _ => some .external_rc96
  | .u96Single | .u96Peel _ => some .comparison_token
  | .circuitEval _ | .circuitFailure => some .external_circuit
  | .arrayNew | .intoBox _ | .blake _ => some .allocation
  | .withdrawGas _ | .withdrawGasAll _ _ | .redepositGas _ | .unspentGas _ => some .gas_metadata
  | .getBuiltinCosts _ => some .runtime_table
  | .pricedWithdrawal _ _ _ | .pricedRefund _ _ _ _ => some .gas_metadata
  | .feltBinOp .. | .const .. | .rename | .dup | .drop | .storeTemp | .jump | .branchAlign ..
  | .feltIsZero | .u128Add | .smallAdd .. | .sub .. | .eq | .enumInit .. | .enumMatch ..
  | .enumMatchOne .. | .passthrough | .revokeAp | .structConstruct | .structDeconstruct ..
  | .allocLocal .. | .storeLocal | .finalizeLocals .. | .divmod .. | .arrayAppend | .feltDiv
  | .wideMul .. | .downcast .. | .positiveCast .. | .trim .. | .enumMatchN .. | .constCells ..
  | .unbox .. | .arrayPopFront .. | .arrayLen .. | .feltOpConst .. | .arrayGet .. | .arraySlice ..
  | .spanFromTuple .. | .tupleFromSpan .. | .arrayPopBack .. | .intRangeTryNew | .intRangePop
  | .gasReserveCreate | .ecNeg | .ecIsZero | .boolNot | .unsafePanic | .boolBinary .. | .intDiff ..
  | .intWideMul | .uintSqrt | .verifyU32 | .boundedDiv .. | .constantDiv .. | .wideDiv ..
  | .uint128Divmod | .uint128sFromFelt | .wideInterval .. | .narrowInterval .. | .verifyMul
  | .compactMul | .indexEnum .. | .constrainInt .. | .downcastNonnegative .. | .boxedStruct ..
  | .multiPop .. | .signedOverflow .. | .downcastBoth .. | .localBox .. | .staticBox ..
  | .doubleIsZero | .storageBase | .boxedEnum .. | .enumV2 .. | .doubleRoot | .fieldDowncast ..
  | .ecTryNew | .ecAdd | .ecFinalize | .ecFromX | .circuitModulus | .circuitInit .. | .circuitInput
  | .circuitDesc .. | .circuitOutput .. | .qmBinary .. | .qmPack | .qmUnpack => none

/-- Backwards-compatible metadata query for the Sierra catalog. -/
def proofScope (i : Impl) : Option String := (ProofScope.classify i).map ProofScope.label

/-- Ordered sequence of obligations indexed by the originating statement. -/
abbrev ScopeUses := List (Nat × ProofScope)

/-- Increment the named count, keeping the order of first use. -/
def countScope (name : String) : List (String × Nat) → List (String × Nat)
  | [] => [(name, 1)]
  | (key, n) :: xs =>
    if name = key then (key, n + 1) :: xs else (key, n) :: countScope name xs

/-- The aggregate receipt is computed only from the indexed uses. -/
def ScopeUses.summary (xs : ScopeUses) : List (String × Nat) :=
  xs.foldl (fun acc row => countScope row.2.label acc) []

private theorem countScope_at (name key : String) (xs : List (String × Nat)) :
    ((countScope name xs).lookup key).getD 0 =
      (xs.lookup key).getD 0 + if key = name then 1 else 0 := by
  induction xs with
  | nil =>
    by_cases h : key = name
    · simp [countScope,h]
    · have neq := beq_eq_false_iff_ne.mpr h
      simp [countScope,List.lookup,h,neq]
  | cons row xs ih =>
    obtain ⟨k,n⟩ := row
    by_cases a : key = k
    · subst k
      by_cases b : name = key <;> simp_all [countScope,List.lookup,eq_comm]
    · have neq := beq_eq_false_iff_ne.mpr a
      by_cases b : name = k
      · subst name
        simp [countScope,List.lookup,a,neq]
      · simp only [countScope,ite_eq_right b,List.lookup,neq]
        exact ih

/-- Count labels at all statements, preserving distinct occurrences. -/
theorem ScopeUses.exact (xs : ScopeUses) (p : ProofScope) :
    (xs.summary.lookup p.label).getD 0 = (xs.map Prod.snd).count p := by
  let f := fun acc (row : Nat × ProofScope) => countScope row.2.label acc
  suffices ∀ acc, ((xs.foldl f acc).lookup p.label).getD 0 =
      (acc.lookup p.label).getD 0 + (xs.map Prod.snd).count p by
    simpa [ScopeUses.summary,f] using this []
  intro acc
  induction xs generalizing acc with
  | nil => simp
  | cons row xs ih =>
    rw [List.foldl_cons,ih]
    dsimp only [f]
    rw [countScope_at,List.map_cons,List.count_cons]
    have iff : p.label = row.2.label ↔ row.2 = p :=
      ⟨fun h => (ProofScope.label_injective h).symm, by rintro hp; rw [hp]⟩
    simp only [iff,beq_iff_eq]
    split <;> omega

/-- Serialize all sites in statement order, retaining a list of distinct
requirements at a single invocation, including zero-width ones. -/
def ScopeUses.collect (n : Nat) (atSite : Nat → List ProofScope) : ScopeUses :=
  (List.range n).flatMap fun i => (atSite i).map (i, ·)

/-- Recover one statement's requirements in their original order. -/
def ScopeUses.forStatement (xs : ScopeUses) (i : Nat) : List ProofScope :=
  (xs.filter (fun pair => pair.1 == i)).map Prod.snd

theorem ScopeUses.collect_at (n : Nat) (atSite : Nat → List ProofScope) (i : Nat) :
    (collect n atSite).forStatement i = if i < n then atSite i else [] := by
  induction n with
  | zero => simp [collect, forStatement]
  | succ n ih =>
    have step : collect (n+1) atSite = collect n atSite ++ (atSite n).map (n, ·) := by
      simp [collect, List.range_succ]
    rw [step]
    have append (a b : ScopeUses) :
        (a ++ b).forStatement i = a.forStatement i ++ b.forStatement i := by
      simp [forStatement]
    rw [append, ih]
    by_cases hit : n = i
    · subst n
      simp [forStatement, List.filter_map, Function.comp_def]
    · have neq := beq_eq_false_iff_ne.mpr hit
      have lt : i < n + 1 ↔ i < n := by omega
      simp [forStatement, List.filter_map, Function.comp_def, neq, lt]

theorem ScopeUses.mem_collect {n i : Nat} {atSite : Nat → List ProofScope} {s : ProofScope} :
    (i, s) ∈ collect n atSite ↔ i < n ∧ s ∈ atSite i := by
  simp [collect, List.mem_flatMap]

/-- Dynamic requirements are never synthesized by a static branch. -/
theorem ProofScope.static_only (op : Impl) :
    classify op ≠ some .range_check ∧ classify op ≠ some .runtime_return ∧
      classify op ≠ some .external_boxed_guarantee := by
  cases op <;> simp [classify]

end HairyCairoChecker.V1
