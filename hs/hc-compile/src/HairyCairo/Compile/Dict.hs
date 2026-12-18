-- | The @Felt252Dict@ libfuncs: @felt252_dict_new@, @felt252_dict_entry_get@,
-- @felt252_dict_entry_finalize@ and @felt252_dict_squash@.
--
-- Follows @cairo-lang-sierra-to-casm-2.19.6/src/invocations/felt252_dict.rs@ (cited, not copied)
-- statement for statement: the squash is upstream's three nested functions (@DestructDict@,
-- @SquashDict@, @SquashDictInner@ with its inner loop and @validate_felt252_le@), built with
-- @call@, @ret@ and @rescope@ inside one libfunc body. Its hints are the dict manager's, which
-- write memory outside the builder's model; no registry entry certifies these statements.
module HairyCairo.Compile.Dict
  ( dictNew
  , dictSquash
  , dictEntryGet
  , dictEntryFinalize
  ) where

import Control.Monad (void)
import HairyCairo.Casm.Builder
import HairyCairo.Casm.Expression (CellExpr (..), CellOperator (..))
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand (CellRef (..))
import HairyCairo.Compile.Invocation

type Result = Either InvocationError Compiled

-- | Upstream @DICT_ACCESS_SIZE@.
dictAccessSize :: Integer
dictAccessSize = 3

-- | Upstream @DICT_SQUASH_UNIQUE_KEY_COST.cost() - DICT_SQUASH_REPEATED_ACCESS_COST.cost()@:
-- @(46 * 100 + 6 * 70) - (9 * 100 + 1 * 70)@.
gasRefundPerAccess :: Integer
gasRefundPerAccess = (46 * 100 + 6 * 70) - (9 * 100 + 70)

-- | @tempvar x = value;@
tempvarOf :: Var -> Casm Var
tempvarOf value = do
  v <- tempvar
  assertEq v value
  pure v

-- | @tempvar x = a op b;@
tempOp :: Var -> CellOperator -> Var -> Casm Var
tempOp a op b = do
  e <- binOp op a b
  tempvarOf e

-- | @localvar x = value;@
localvarOf :: Var -> Casm Var
localvarOf value = do
  v <- localvar
  assertEq v value
  pure v

-- | @assert x = a op b;@
assertOp :: Var -> Var -> CellOperator -> Var -> Casm ()
assertOp x a op b = binOp op a b >>= assertEq x

-- | @assert x = p[k];@
assertAt :: Var -> Var -> Int -> Casm ()
assertAt x p k = doubleDeref p (fromIntegral k) >>= assertEq x

-- | @let (a, b, ...) = call L;@: the callee's results are the top @n@ cells.
callWith :: String -> Int -> Casm [Var]
callWith lbl n = do
  call lbl
  traverse (\i -> addVar (EDeref (CellRef Ap (fromIntegral (i - n))))) [0 .. n - 1]

-- | Upstream @build_felt252_dict_new@.
dictNew :: Ctx -> Result
dictNew ctx = do
  cells <- singleCells 1 ctx
  buildFromCasm ctx $ do
    ptr <- inputBuffer 2 (head cells)
    addHint "AllocFelt252Dict" [("segment_arena_ptr", ptr)] []
    infosStart <- doubleDeref ptr (-3) >>= tempvarOf
    nSegments <- doubleDeref ptr (-2) >>= tempvarOf
    nFinalized <- doubleDeref ptr (-1) >>= tempvarOf
    bufferWriteAndInc ptr infosStart
    imm1 <- constVar 1
    newNSegments <- tempOp nSegments CAdd imm1
    bufferWriteAndInc ptr newNSegments
    bufferWriteAndInc ptr nFinalized
    imm3 <- constVar 3
    offset <- tempOp nSegments CMul imm3
    newDictEndPtr <- tempOp infosStart CAdd offset
    newDictEnd <- doubleDeref newDictEndPtr 0
    pure [("Fallthrough", [[ptr], [newDictEnd]], Nothing)]

-- | Upstream @build_felt252_dict_entry_get@.
dictEntryGet :: Ctx -> Result
dictEntryGet ctx = do
  cells <- singleCells 2 ctx
  case cells of
    [dictPtr0, key0] -> buildFromCasm ctx $ do
      dictPtr <- inputBuffer 2 dictPtr0
      key <- inputDeref key0
      addHint "Felt252DictEntryInit" [("dict_ptr", dictPtr), ("key", key)] []
      bufferWriteAndInc dictPtr key
      prevValue <- getRefAndInc dictPtr
      void (getRefAndInc dictPtr)
      pure [("Fallthrough", [[dictPtr], [prevValue]], Nothing)]
    _ -> Left (Internal "argument count")

-- | Upstream @build_felt252_dict_entry_finalize@.
dictEntryFinalize :: Ctx -> Result
dictEntryFinalize ctx = do
  cells <- singleCells 2 ctx
  case cells of
    [entry0, value0] -> buildFromCasm ctx $ do
      entry <- inputBuffer 0 entry0
      value <- inputDeref value0
      addHint "Felt252DictEntryUpdate" [("dict_ptr", entry), ("value", value)] []
      assertAt value entry (-1)
      pure [("Fallthrough", [[entry]], Nothing)]
    _ -> Left (Internal "argument count")

-- | Upstream @build_felt252_dict_squash@. Upstream builds the result with @builder.build@, not
-- @build_from_casm_builder@: the libfunc's ap change is unknown, so nothing is validated.
dictSquash :: Ctx -> Result
dictSquash ctx = do
  cells <- singleCells 4 ctx
  (rc0, gas0, arena0, end0) <- case cells of
    [a, b, c, d] -> Right (a, b, c, d)
    _ -> Left (Internal "argument count")
  (outs, result) <-
    either (\(BuildError e) -> Left (BuilderFailure e)) Right $
      buildCasm (body rc0 gas0 arena0 end0) (const ["Fallthrough"])
  case brBranches result of
    [br] -> do
      refs <- traverse (traverse (either (\(BuildError e) -> Left (BuilderFailure e)) Right . stateAdjusted (branchState br))) outs
      build ctx (brInstructions result) [] [refs]
    _ -> Left (Internal "squash has one branch")
  where
    body rc0 gas0 arena0 end0 = do
      arenaPtr <- inputBuffer 2 arena0
      rcPtr <- inputBuffer 0 rc0
      gasBuiltin <- inputDeref gas0
      dictEnd <- inputBuffer 0 end0
      accessSize <- constVar dictAccessSize
      infoSize <- constVar 3
      one <- constVar 1
      refund <- constVar gasRefundPerAccess
      -- Push DestructDict's arguments and call it.
      dRc <- tempvarOf rcPtr
      dGas <- tempvarOf gasBuiltin
      dArena <- tempvarOf arenaPtr
      dEnd <- tempvarOf dictEnd
      finals <- callWith "DestructDict" 5
      jump "DONE"
      -- DestructDict.
      label "DestructDict"
      dictIndex <- localvar
      accessesLen <- localvar
      addHint "GetSegmentArenaIndex" [("dict_end_ptr", dEnd)] [("dict_index", dictIndex)]
      infos <- doubleDeref dArena (-3) >>= localvarOf
      nDicts <- doubleDeref dArena (-2) >>= localvarOf
      nDestructed <- doubleDeref dArena (-1) >>= localvarOf
      bufferWriteAndInc dRc dictIndex
      nDictsMinus1 <- tempOp nDicts CSub one
      nDictsMinus1MinusIndex <- tempOp nDictsMinus1 CSub dictIndex
      bufferWriteAndInc dRc nDictsMinus1MinusIndex
      infoOffset <- tempOp dictIndex CMul infoSize
      infoPtr <- tempOp infos CAdd infoOffset
      assertAt nDestructed infoPtr 2
      assertAt dEnd infoPtr 1
      bufferWriteAndInc dArena infos
      bufferWriteAndInc dArena nDicts
      nDestructedPlus1 <- tempOp nDestructed CAdd one
      bufferWriteAndInc dArena nDestructedPlus1
      sRc <- tempvarOf dRc
      sStart <- doubleDeref infoPtr 0 >>= tempvarOf
      sEnd <- tempvarOf dEnd
      assertOp accessesLen dEnd CSub sStart
      squashed <- callWith "SquashDict" 3
      (rcAfter, sqEnd, sqStart) <- case squashed of
        [a, b, c] -> pure (a, b, c)
        _ -> internal "SquashDict returns three values"
      squashedLen <- tempOp sqEnd CSub sqStart
      lenDiff <- tempOp accessesLen CSub squashedLen
      nRefunded <- tempOp lenDiff CDiv accessSize
      gasToRefund <- tempOp nRefunded CMul refund
      void (tempvarOf rcAfter)
      void (tempOp dGas CAdd gasToRefund)
      void (tempvarOf dArena)
      void (tempvarOf sqStart)
      void (tempvarOf sqEnd)
      ret
      resetSteps
      innerArgs <- squashDict accessSize one sRc sStart sEnd
      squashDictInner innerArgs
      label "DONE"
      resetSteps
      case finals of
        [fRc, fGas, fArena, fStart, fEnd] -> pure [[fRc], [fGas], [fArena], [fStart, fEnd]]
        _ -> internal "DestructDict returns five values"

-- | The arguments @SquashDictInner@ takes.
-- | The arguments @SquashDictInner@ takes: range check, accesses start, accesses end minus one,
-- key, remaining accesses, squashed dict end, big keys.
data InnerArgs = InnerArgs !Var !Var !Var !Var !Var !Var !Var

-- | Upstream @build_squash_dict@.
squashDict :: Var -> Var -> Var -> Var -> Var -> Casm InnerArgs
squashDict accessSize one argRc argStart argEnd = do
  label "SquashDict"
  ptrDiff <- binOp CSub argEnd argStart >>= localvarOf
  firstKey <- localvar
  bigKeys <- localvar
  squashedStart <- localvar
  addAp 3
  addHint "AllocSegment" [] [("dst", squashedStart)]
  jumpNz ptrDiff "SquashDictNotEmpty"
  void (tempvarOf argRc)
  void (tempvarOf squashedStart)
  void (tempvarOf squashedStart)
  ret
  resetSteps
  label "SquashDictNotEmpty"
  nAccesses <- tempOp ptrDiff CDiv accessSize
  addHint
    "InitSquashData"
    [("dict_accesses", argStart), ("ptr_diff", ptrDiff), ("n_accesses", nAccesses)]
    [("big_keys", bigKeys), ("first_key", firstKey)]
  tempRc <- duplicateVar argRc
  innerRc <- tempvar
  jumpNz bigKeys "SquashDictIfBigKeys"
  bufferWriteAndInc tempRc firstKey
  assertEq innerRc tempRc
  let scope =
        [ (innerRc, innerRc), (argStart, argStart), (argEnd, argEnd), (squashedStart, squashedStart)
        , (one, one), (firstKey, firstKey), (nAccesses, nAccesses), (bigKeys, bigKeys)
        ]
  rescope scope
  jump "SquashDictEndIfBigKeys"
  label "SquashDictIfBigKeys"
  assertEq innerRc tempRc
  rescope scope
  label "SquashDictEndIfBigKeys"
  aStart <- tempvarOf argStart
  aEndMinus1 <- tempOp argEnd CSub one
  aKey <- tempvarOf firstKey
  aRemaining <- tempvarOf nAccesses
  aSquashedEnd <- tempvarOf squashedStart
  aBigKeys <- tempvarOf bigKeys
  void (callWith "SquashDictInner" 2)
  void (tempvarOf squashedStart)
  ret
  resetSteps
  pure (InnerArgs innerRc aStart aEndMinus1 aKey aRemaining aSquashedEnd aBigKeys)

-- | Upstream @build_squash_dict_inner@ with its loop.
squashDictInner :: InnerArgs -> Casm ()
squashDictInner (InnerArgs argRc argStart argEndMinus1 argKey argRemaining argSquashedEnd argBigKeys) = do
  label "SquashDictInner"
  accessSize <- constVar dictAccessSize
  zero <- constVar 0
  one <- constVar 1
  nextKey <- localvar
  newRemaining <- localvar
  dictDiff <- duplicateVar argSquashedEnd
  addHint "GetCurrentAccessIndex" [("range_check_ptr", argRc)] []
  currentAccessIndex <- doubleDeref argRc 0 >>= tempvarOf
  ptrDelta <- tempOp currentAccessIndex CMul accessSize
  firstValue <- tempvar
  shouldSkipLoop <- tempvar
  prevAccessPtr <- tempOp argStart CAdd ptrDelta
  firstAccess <- duplicateVar prevAccessPtr
  prevValue <- doubleDeref firstAccess 2 >>= tempvarOf
  prevRc <- tempOp argRc CAdd one
  assertAt argKey firstAccess 0
  assertAt argKey dictDiff 0
  assertAt firstValue firstAccess 1
  assertAt firstValue dictDiff 1
  assertEq firstValue zero
  addHint "ShouldSkipSquashLoop" [] [("should_skip_loop", shouldSkipLoop)]
  rescope
    [ (argStart, argStart), (prevAccessPtr, prevAccessPtr), (prevValue, prevValue), (prevRc, prevRc)
    , (shouldSkipLoop, shouldSkipLoop), (one, one), (accessSize, accessSize), (argKey, argKey)
    , (argEndMinus1, argEndMinus1), (argRc, argRc), (dictDiff, dictDiff), (argBigKeys, argBigKeys)
    , (argRemaining, argRemaining), (argSquashedEnd, argSquashedEnd), (nextKey, nextKey)
    , (newRemaining, newRemaining)
    ]
  resetSteps
  jumpNz shouldSkipLoop "SquashDictInnerSkipLoop"
  -- The loop over the accesses of one key.
  loopAccessSize <- constVar dictAccessSize
  loopOne <- constVar 1
  label "SquashDictInnerLoop"
  indexDeltaMinus1 <- tempvar
  indexDelta <- tempvar
  loopPtrDelta <- tempvar
  shouldContinue <- tempvar
  accessPtr <- tempvar
  value <- tempvar
  loopRc <- tempvar
  addHint "GetCurrentAccessDelta" [] [("index_delta_minus1", indexDeltaMinus1)]
  assertAt indexDeltaMinus1 prevRc 0
  assertOp indexDelta indexDeltaMinus1 CAdd loopOne
  assertOp loopPtrDelta indexDelta CMul loopAccessSize
  assertOp accessPtr prevAccessPtr CAdd loopPtrDelta
  assertAt prevValue accessPtr 1
  assertAt value accessPtr 2
  assertAt argKey accessPtr 0
  assertOp loopRc prevRc CAdd loopOne
  addHint "ShouldContinueSquashLoop" [] [("should_continue", shouldContinue)]
  rescope
    [ (argStart, argStart), (prevAccessPtr, accessPtr), (prevValue, value), (prevRc, loopRc)
    , (shouldContinue, shouldContinue), (argKey, argKey), (argEndMinus1, argEndMinus1)
    , (argRc, argRc), (dictDiff, dictDiff), (argSquashedEnd, argSquashedEnd)
    , (argBigKeys, argBigKeys), (argRemaining, argRemaining), (nextKey, nextKey)
    , (newRemaining, newRemaining)
    ]
  resetSteps
  jumpNz shouldContinue "SquashDictInnerLoop"
  -- After the loop.
  label "SquashDictInnerSkipLoop"
  dictSlack <- tempOp argEndMinus1 CSub prevAccessPtr
  assertAt dictSlack prevRc 0
  nUsedAccesses <- tempOp prevRc CSub argRc
  assertAt prevValue dictDiff 2
  one' <- constVar 1
  argRcNext <- binOp CAdd prevRc one'
  assertOp newRemaining argRemaining CSub nUsedAccesses
  resetSteps
  jumpNz newRemaining "SquashDictInnerContinueRecursion"
  void (tempvarOf argRcNext)
  accessSize' <- constVar dictAccessSize
  void (tempOp argSquashedEnd CAdd accessSize')
  ret
  resetSteps
  label "SquashDictInnerContinueRecursion"
  addHint "GetNextDictKey" [] [("next_key", nextKey)]
  jumpNz argBigKeys "SquashDictInnerIfBigKeys"
  keyPlus1 <- tempOp argKey CAdd one'
  keyDiff <- tempOp nextKey CSub keyPlus1
  bufferWriteAndInc argRcNext keyDiff
  aligned argRcNext nextKey newRemaining argStart argEndMinus1 argSquashedEnd argBigKeys
  jump "SquashDictInnerEndIfBigKeys"
  label "SquashDictInnerIfBigKeys"
  validateFelt252Lt argRcNext argKey nextKey
  aligned argRcNext nextKey newRemaining argStart argEndMinus1 argSquashedEnd argBigKeys
  label "SquashDictInnerEndIfBigKeys"
  accessSize'' <- constVar dictAccessSize
  void (tempOp argSquashedEnd CAdd accessSize'')
  void (tempvarOf argBigKeys)
  void (callWith "SquashDictInner" 0)
  ret
  resetSteps
  where
    -- The variables the branch invalidated, rewritten and rescoped under their own names.
    aligned rc key remaining start endMinus1 squashedEnd bigKeys = do
      alignedRc <- tempvarOf rc
      alignedStart <- tempvarOf start
      alignedEndMinus1 <- tempvarOf endMinus1
      alignedKey <- tempvarOf key
      alignedRemaining <- tempvarOf remaining
      rescope
        [ (alignedStart, alignedStart), (alignedEndMinus1, alignedEndMinus1), (alignedKey, alignedKey)
        , (alignedRemaining, alignedRemaining), (alignedRc, alignedRc)
        , (squashedEnd, squashedEnd), (bigKeys, bigKeys)
        ]

-- | Upstream @validate_felt252_lt@: @a < b@ as integers in @[0, P)@.
validateFelt252Lt :: Var -> Var -> Var -> Casm ()
validateFelt252Lt rc a b = do
  aMinusB <- tempOp a CSub b
  jumpNz aMinusB "AssertLtFelt252Continue"
  fail'
  label "AssertLtFelt252Continue"
  validateFelt252Le rc a b

-- | Upstream @validate_felt252_le@: two of the three arcs @0 -> a -> b -> P - 1@ are small.
validateFelt252Le :: Var -> Var -> Var -> Casm ()
validateFelt252Le rc a b = do
  one <- constVar 1
  minus1 <- constVar (-1)
  primeOver3High <- constVar 3544607988759775765608368578435044694
  primeOver2High <- constVar 5316911983139663648412552867652567041
  addHint "AssertLeFindSmallArcs" [("range_check_ptr", rc), ("a", a), ("b", b)] []
  arcShortLow <- getRefAndInc rc >>= tempvarOf
  arcShortHighTemp <- getRefAndInc rc >>= tempvarOf
  arcShortHigh <- tempOp arcShortHighTemp CMul primeOver3High
  arcShort <- tempOp arcShortLow CAdd arcShortHigh
  arcLongLow <- getRefAndInc rc >>= tempvarOf
  arcLongHighTemp <- getRefAndInc rc >>= tempvarOf
  arcLongHigh <- tempOp arcLongHighTemp CMul primeOver2High
  arcLong <- tempOp arcLongLow CAdd arcLongHigh
  arcSum <- tempOp arcShort CAdd arcLong
  arcProd <- tempOp arcShort CMul arcLong
  skipExcludeA <- tempvar
  addHint "AssertLeIsFirstArcExcluded" [] [("skip_exclude_a_flag", skipExcludeA)]
  jumpNz skipExcludeA "AssertLeFelt252SkipExcludeA"
  minusA <- tempOp a CMul minus1
  assertOp arcSum minusA CAdd minus1
  aMinusB <- tempOp a CSub b
  bPlus1 <- tempOp b CAdd one
  assertOp arcProd aMinusB CMul bPlus1
  jump "EndOfFelt252Le"
  label "AssertLeFelt252SkipExcludeA"
  skipExcludeBMinusA <- tempvar
  addHint "AssertLeIsSecondArcExcluded" [] [("skip_exclude_b_minus_a", skipExcludeBMinusA)]
  jumpNz skipExcludeBMinusA "AssertLeFelt252SkipExcludeBMinusA"
  minusB <- tempOp b CMul minus1
  minusBMinus1 <- tempOp minusB CAdd minus1
  assertOp arcSum a CAdd minusBMinus1
  assertOp arcProd a CMul minusBMinus1
  jump "EndOfFelt252Le"
  label "AssertLeFelt252SkipExcludeBMinusA"
  void tempvar
  assertEq arcSum b
  bMinusA <- tempOp b CSub a
  assertOp arcProd a CMul bMinusA
  label "EndOfFelt252Le"
