import HairyCairoChecker.SourceSierra.WideRule

/-!
# The table of rules

`ruleFor` has the rule for each library function of the registry that the step from the source can follow.
`checkedSem` lists the ones whose tokens are verified later, with the relation that holds then, and
`checkedRule` has their rules. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.SourceSierra

/-! ## The table -/

/-- **The rule for an implementation of the registry**, with the proof that it is sound for its
relation. `none` refuses the program. -/
def ruleFor : (op : Impl) → Option { r : Rule // ∀ H, r.Sound (op.sem H) }
  | .feltBinOp op => some ⟨_, fun _ => feltRule_sound op⟩
  | .const c => some ⟨_, fun _ => constRule_sound [c]⟩
  | .constCells cs => some ⟨_, fun _ => constRule_sound cs⟩
  | .rename => some ⟨_, fun _ => moveRule_sound⟩
  | .storeTemp => some ⟨_, fun _ => moveRule_sound⟩
  | .dup => some ⟨_, fun _ => dupRule_sound⟩
  | .drop => some ⟨_, fun _ => dropRule_sound⟩
  | .jump => some ⟨_, fun _ => nothingRule_sound⟩
  | .branchAlign _ => some ⟨_, fun _ => nothingRule_sound⟩
  | .finalizeLocals _ => some ⟨_, fun _ => nothingRule_sound⟩
  | .passthrough => some ⟨_, fun _ => passRule_sound⟩
  | .revokeAp => some ⟨_, fun _ => passRule_sound⟩
  | .storeLocal => some ⟨_, fun _ => localRule_sound⟩
  | .allocLocal _ k => some ⟨_, fun _ => allocRule_sound k⟩
  | .feltDiv => some ⟨_, fun _ => fieldDivRule_sound⟩
  | .feltIsZero => some ⟨_, fun _ => isZeroRule_sound⟩
  | .trim t => some ⟨_, fun _ => trimRule_sound t⟩
  | .u128Add => some ⟨_, fun _ => addRule_sound (2 ^ 128)⟩
  | .smallAdd L => some ⟨_, fun _ => addRule_sound L⟩
  | .sub L => some ⟨_, fun _ => subRule_sound L⟩
  | .intDiff L => some ⟨_, fun _ => diffRule_sound L⟩
  | .signedOverflow sub h _ => some ⟨_, fun _ => signedRule_sound sub h⟩
  | .constrainInt k => some ⟨_, fun _ => constrainRule_sound k⟩
  | .downcastNonnegative k => some ⟨_, fun _ => signRule_sound k⟩
  | .intWideMul => some ⟨_, fun _ => signedMulRule_sound⟩
  | .downcastBoth lo hi => some ⟨_, fun _ => intervalRule_sound lo hi⟩
  | .eq => some ⟨_, fun _ => eqRule_sound⟩
  | .wideMul L => some ⟨_, fun _ => mulRule_sound L⟩
  | .divmod L => some ⟨_, fun _ => divRule_sound L L⟩
  | .boundedDiv N D => some ⟨_, fun _ => divRule_sound N D⟩
  | .constantDiv N D => some ⟨_, fun _ => divRule_constant N D⟩
  | .uint128Divmod => some ⟨_, fun _ => divRule_wide (2 ^ 128) (2 ^ 128)⟩
  | .wideDiv N D _ _ => some ⟨_, fun _ => divRule_wide N D⟩
  | .downcast F T => some ⟨_, fun _ => castRule_sound F T⟩
  | .positiveCast lo F T => some ⟨_, fun _ => castRule_positive lo F T⟩
  | .verifyMul => some ⟨_, fun _ => verifyRule_sound⟩
  | .compactMul => some ⟨_, fun _ => verifyRule_compact⟩
  | .fieldDowncast lo hi => some ⟨_, fun _ => residueRule_downcast lo hi⟩
  | .narrowInterval _ len =>
    if size : len ≤ PRIME then some ⟨_, fun _ => residueRule_interval size _ _⟩ else none
  | .wideInterval len =>
    if size : len ≤ PRIME then some ⟨residueRule (-(0 : Nat)) (len - (0 : Nat)) 3 3,
      fun _ => residueRule_interval size 3 3⟩ else none
  | .uint128sFromFelt => some ⟨_, fun _ => limbsRule_sound⟩
  | .doubleIsZero => some ⟨_, fun _ => wideZeroRule_sound⟩
  | .uintSqrt => some ⟨_, fun _ => rootRule_sound⟩
  | .doubleRoot => some ⟨_, fun _ => wideRootRule_sound⟩
  | .boolBinary op => some ⟨_, fun _ => boolRule_sound op⟩
  | .boolNot => some ⟨_, fun _ => notRule_sound⟩
  | .enumInit sel pad => some ⟨_, fun _ => initRule_sound sel pad⟩
  | .enumMatch k s₀ s₁ => some ⟨_, fun _ => matchTwoRule_sound k s₀ s₁⟩
  | .enumMatchOne k => some ⟨_, fun _ => matchOneRule_sound k⟩
  | .enumV2 false [k] _ => some ⟨_, fun _ => matchOneRule_sound k⟩
  | .enumMatchN k sizes _ => some ⟨_, fun _ => matchRule_sound k sizes⟩
  | .enumV2 false [a, b] _ => some ⟨_, fun _ => matchTwoRule_sound (max a b) a b⟩
  | .enumV2 false (a :: b :: c :: r) _ => some ⟨_, fun _ => matchRule_sound _ (a :: b :: c :: r)⟩
  | .structConstruct => some ⟨_, fun _ => joinRule_sound⟩
  | .structDeconstruct sizes => some ⟨_, fun _ => splitRule_sound sizes⟩
  | .arrayNew => some ⟨_, fun _ => arrayRule_sound⟩
  | .unsafePanic => some ⟨stopRule, fun _ => stopRule_sound⟩
  | .withdrawGas k => some ⟨withdrawRule, fun _ => withdrawRule_sound k⟩
  | .redepositGas k => some ⟨redepositRule, fun _ => redepositRule_sound k⟩
  | _ => none

/-- The relation that the verifiers of the tokens enforce, for a library function that returns tokens. -/
def checkedSem : Impl → Option LibfuncSem
  | .mulWitness => some guaranteedMul
  | .doubleDiv => some guaranteedDoubleDiv
  | .quadDiv => some guaranteedQuadDiv
  | .inverse => some guaranteedInverse
  | _ => none

/-- The rule for that relation. -/
def checkedRule (hints : List Division) : (op : Impl) →
    { r : Rule // ∀ sem, checkedSem op = some sem → r.Sound sem }
  | .mulWitness => ⟨productRule hints, fun _ e => by cases e; exact productRule_sound hints⟩
  | .doubleDiv => ⟨wideDivRule, fun _ e => by cases e; exact wideDivRule_sound⟩
  | .quadDiv => ⟨longDivRule, fun _ e => by cases e; exact longDivRule_sound⟩
  | .inverse => ⟨inverseRule, fun _ e => by cases e; exact inverseRule_sound⟩
  | _ => ⟨fun _ _ _ => none, fun _ _ => nofun⟩

/-! ## Controls -/

private def pair : List Cells := [[.var 0], [.var 1], [.var 2]]
private def small : List Fact := [.nonneg (.var 1), .nonneg (.sub (.num (2 ^ 32 - 1)) (.var 1)),
  .nonneg (.var 2), .nonneg (.sub (.num (2 ^ 32 - 1)) (.var 2))]

/-- Both branches of an addition are listed, and a cell without a range is refused. -/
example : ((addRule (2 ^ 32) small 3 pair).map (·.map (·.branch))) = some [0, 1] ∧
    (addRule (2 ^ 32) [] 3 pair).isNone = true := by decide +kernel

private def ones : List Cells := [[.num 0], [.num 1], [.num 1]]

/-- A felt without a range gets a new variable. A signed integer is compared itself, and both ways
to be negative or too large are listed. -/
example : ((residueRule 0 (2 ^ 64) 2 3 [] 2 [[.var 0], [.var 1]]).map (·.map (·.fresh))) =
      some [1, 1] ∧
    ((residueRule 0 (2 ^ 64) 2 3 [.nonneg (.add (.var 1) (.num (2 ^ 63))),
      .nonneg (.sub (.num (2 ^ 63 - 1)) (.var 1))] 2 [[.var 0], [.var 1]]).map (·.map (·.fresh))) =
      some [0, 0, 0] ∧
    (productRule [] [] 3 (pair.drop 1)).isNone = true := by decide +kernel

/-- **A rule that forgets the overflow branch is not sound**: `1 + 1` overflows below 2. -/
theorem forgotten_refused : ¬ Rule.Sound (fun fs n args => (addRule 2 fs n args).map (·.take 1))
    (uintOverflowingAdd 2) := by
  intro h
  have given : ((addRule 2 [] 0 ones).map (·.take 1)).isSome = true := by decide +kernel
  obtain ⟨es, e⟩ := Option.isSome_iff_exists.mp given
  have only : ∀ e ∈ es, e.branch = 0 := by
    have : (((addRule 2 [] 0 ones).map (·.take 1)).all fun es =>
        es.all (·.branch == 0)) = true := by
      decide +kernel
    rw [e] at this
    simpa using this
  obtain ⟨x, m, br, _⟩ := h False (fun _ => none) [] 0 ones es (fun _ => 0) 1
    [[Felt.ofInt 0 + 1], [0]] e nofun rfl
    ⟨_, _, _, rfl, by decide +kernel, by decide +kernel⟩
    ⟨_, _, _, 0, rfl, rfl, .inr ⟨rfl, by decide +kernel, by decide +kernel⟩⟩
  exact absurd ((only x m).symm.trans br) (by decide)

end HairyCairoChecker.V1.SourceSierra
