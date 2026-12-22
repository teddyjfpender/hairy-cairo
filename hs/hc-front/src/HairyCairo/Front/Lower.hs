-- | Lower closed Core to linear, flat Sierra operations. Loops become
-- recursive helpers before effect analysis, so calls, panic propagation and
-- builtin threading have exactly one implementation.
module HairyCairo.Front.Lower
  ( module HairyCairo.Front.Lower.IR
  , lower, lowerWithEstimator, lowerFor
  , Pass, passNames, Costs (..), Options (..), defaultOptions
  ) where

import Control.Monad (forM, unless, when, zipWithM_)
import Data.List (find, foldl')
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal (captures, descendants)
import HairyCairo.Front.Derive (derive)
import HairyCairo.Front.Diagnostic (FrontError, lowError)
import HairyCairo.Front.Lower.Builder
import HairyCairo.Front.Lower.Circuit (circuit)
import HairyCairo.Front.Lower.Effects (arrayFront, inferEffects, redeposit, withdrawalArms)
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Lower.Inline (inlineCalls, reachable)
import HairyCairo.Front.Lower.Lint (lintLowered)
import HairyCairo.Front.Lower.Numeric
import HairyCairo.Front.Lower.Passes
import HairyCairo.Front.Lower.Placement (joinTails, threadEnums, threadProducts)
import HairyCairo.Front.Lower.Specialize (foldBounded, foldByteFields, foldScalars, specializeCalls)
import HairyCairo.Front.Lower.Ownership (linearise)
import HairyCairo.Front.Mono (calls, liftLoops)
import HairyCairo.Front.Sierra (generateRecorded)
import HairyCairo.Front.Typecheck.Pattern (irrefutable)
import HairyCairo.Front.Types
import HairyCairo.Sierra.Program qualified as S
import HairyCairo.Sierra.Target (CairoTarget (..), defaultCairoTarget)

lower :: Bool -> Program -> Either FrontError LProgram
lower = lowerWithEstimator Nothing

-- The frontend depends only on hc-sierra. An outer driver may supply a
-- backend size measurement to enable profitable call specialization.
lowerWithEstimator :: Maybe (LProgram -> Maybe [Int]) -> Bool -> Program -> Either FrontError LProgram
lowerWithEstimator estimate = lowerFor defaultCairoTarget estimate defaultOptions

-- | Optional passes in the order they run, and the driver's prices for a
-- complete program. A pass never applies without prices.
data Options = Options
  { optPasses :: [Pass]
  , optPrices :: Maybe (S.Program -> Maybe Costs)
  }

defaultOptions :: Options
defaultOptions = Options [] Nothing

lowerFor :: CairoTarget -> Maybe (LProgram -> Maybe [Int]) -> Options -> Bool -> Program -> Either FrontError LProgram
lowerFor target estimate options metered core = do
  typedProgram <- derive core
  let lifted = liftLoops typedProgram
  p <- inferEffects metered lifted {progFns = map foldBounded (progFns lifted)}
  let compile fn = do
        (lowered,panics) <- lowerFnFor target metered p fn (tailExpression (fnBody fn))
        let shared = joinTails (threadEnums (threadProducts p lowered))
            panicOnly = fnReturn fn == never && not (fnNoPanic fn)
        pure (if metered && gas `elem` fnImplicits fn then redeposit panicOnly shared else shared, panics)
      types = LProgram (progTypes p)
      assemble pairs = types <$> (select pairs >>= linearise metered p)
      select pairs = do
        let (fns,requests) = unzip pairs
        helpers <- lowerPanicHelpers metered p (concat requests)
        validators <- squashHelpers metered p fns
        products <- multiplicationHelpers metered p fns
        traverse (selectEnums target) (fns <> helpers <> validators <> map (threadProducts p) products)
      price body = estimate >>= (\measure -> measure body)
  -- The original functions must be linear even when an expansion would
  -- remove their only use of an argument. Inlining an empty function must
  -- never turn a use-after-move into an accepted program.
  base <- traverse compile (progFns p)
  checked <- assemble base
  let measured trial = either (const Nothing) price (assemble trial)
      -- The reference prices a parent after expanding its children.
      -- One initial estimate can mistake a thin wrapper around several
      -- expensive readers for a small leaf. Re-evaluate the size decisions
      -- from the original declarations, never from a duplicated body.
      -- Only called, default-inline parents whose bodies changed can
      -- propagate a decision. Calls in a cycle cannot be expanded, so
      -- the declaration count also bounds the number of graph layers.
      declarations = progFns p
      called = Set.fromList [q | f <- declarations, q <- calls (fnBody f), q /= fnName f]
      reprice f next = fnInline f == InlineDefault && Set.member (fnName f) called && f /= next
      expand remaining sizes old bodies =
        let next = map foldByteFields (inlineCalls foldScalars (fromMaybe [] sizes) declarations)
            buildOne prior loweredBody f = if f == prior then pure loweredBody else compile f
        in if next == old then pure (old,bodies) else do
          updated <- sequence (zipWith3 buildOne old bodies next)
          if remaining > 1 && isJust sizes && or (zipWith reprice old next)
            then case measured updated of
              Just newer -> expand (remaining-1) (Just newer) next updated
              Nothing -> pure (next,updated)
            else pure (next,updated)
  (expanded,ordinary) <- expand (length declarations) (price checked) declarations base
  let specialized = case estimate of
        Nothing -> Nothing
        Just _ -> specializeCalls p measured compile expanded ordinary
      chosen = fromMaybe ordinary specialized
      quote fns = either (const Nothing) id $ do
        placed <- linearise metered p fns
        (program,layout) <- generateRecorded target (types placed)
        pure (priced placed layout <$> (optPrices options >>= ($ program)))
      apply fns pass = improve quote (transform pass) fns
      transform = \case
        Expressions -> shareExpressions p
        Blocks -> mergeBlocks
        Parameters -> trimParameters p
  (declared,final) <- if null (optPasses options)
    then (p,) <$> if isJust specialized || expanded /= progFns p then assemble chosen else pure checked
    else do
      LProgram _ before <- select chosen >>= reachable (progRoots p) . types
      let after = foldl' apply before (optPasses options)
      placed <- linearise metered p after
      pure (trimmedDeclarations before after p,types placed)
  live <- reachable (progRoots p) final
  lintLowered declared live
  pure live

-- Replace only implicit value and snapshot matches. An explicit extern
-- such as enum_boxed_match must retain the libfunc named in the source.
-- Sierra 1.10 also supports boxed dispatch via enum_match_v2. Its type
-- is the actual input (including the Box or Snapshot), whereas legacy
-- libfuncs take the inner enum. Select after enum forwarding and before
-- reference specialization so the registry and every size trial see the
-- same operation that will be emitted.
selectEnums :: CairoTarget -> LFunction -> Either FrontError LFunction
selectEnums Cairo219 fn = pure fn
selectEnums Cairo222 fn = do
  updated <- traverse rewrite (lfnBlocks fn)
  pure fn {lfnBlocks = updated}
  where
    rewrite (LBlock ss (EndMatch (Op op _) [value] arms))
      | op `elem` ["enum_match","enum_snapshot_match"] =
          case Map.lookup value (lfnVars fn) of
            Just info -> pure (LBlock ss (EndMatch (typed "enum_match_v2" (lvarTy info)) [value] arms))
            Nothing -> lowError unknownSpan "missing enum input type"
    rewrite block = pure block

-- Mutable references are read immediately before invocation, after evaluating
-- nested arguments. This matters for e.g. dict.insert(k, dict.get(k) + 1).
arguments :: [Expr] -> Build [LVar]
arguments args = do
  vals <- forM args $ \x -> case exprKind x of
    ERef v -> pure (Left v)
    _ -> Right <$> expression x
  traverse (either getVar pure) vals

-- A function's last branch has no downstream join. Terminate each arm
-- directly, even inside nested lets or early returns. This also exposes
-- tail calls whose entire return ABI can be forwarded by the caller.
tailExpression :: Expr -> Build LVar
tailExpression e = at (exprSpan e) $ case exprKind e of
  -- A private round-trip through Box carries no observable identity.
  -- Keep an effectful producer in tail position and evaluate it once.
  ELet (PBind v) rhs (Expr _ _ (EVar w)) | v == w -> tailExpression rhs
  ELet (PBind v) (Expr _ _ (EIntrinsic "Box" _ [inner]))
      (Expr _ _ (EIntrinsic "unbox" _ [Expr _ _ (EVar w)])) | v == w -> tailExpression inner
  EIntrinsic "unbox" _ [Expr _ _ (EIntrinsic "Box" _ [inner])] -> tailExpression inner
  ELet p rhs body -> expression rhs >>= bind p >> tailExpression body
  -- The trailing semicolon of a unit procedure leaves an empty tuple.
  -- Its call is still a tail call. Forwarding checks the full ABI, ref
  -- argument order and outstanding destructors in functionCall.
  ESeq a (Expr _ _ (ETuple [])) | exprTy a == unit -> tailExpression a
  ESeq a b -> expression a >> tailExpression b
  EIf cond yes no -> condition cond (emitResult yes) (emitResult no)
  EMatch value arms -> matchExpression True emitResult value arms
  -- A final boolean field selected by control flow has no consumer
  -- after the return. Evaluate the earlier fields once, then build
  -- the surrounding tuple in the two result continuations.
  ETuple fields
    | predicate@(Expr t _ (EIf _ _ _)) : rest <- reverse fields, t == bool -> do
        prefix <- traverse expression (reverse rest)
        let answer b = do
              tag <- boolValue b
              construct (exprTy e) (prefix <> [tag]) >>= finish
        condition predicate (answer True) (answer False)
  EIntrinsic op _ [value] | op `elem` ["is_some","is_none","is_ok","is_err"] -> do
    let positive = op `elem` ["is_some","is_ok"]
        answer b _ = boolValue b >>= finish
    v <- expression value
    enumCase v [answer positive,answer (not positive)]
  ECall target@(CallFn _ []) args -> arguments args >>= functionCall True target args
  ECall target@(CallCoupon _ []) args -> arguments args >>= functionCall True target args
  -- In a panicking predicate each equality branch can finish directly.
  -- Materializing a bool before wrapping it in PanicResult prevents
  -- equivalent true and false continuations from sharing their returns.
  EIntrinsic op _ [x,_] | zeroable (exprTy x), op `elem` ["eq","ne"] -> do
    f <- currentFn
    if fnNoPanic f then expression e
      else condition e (boolValue True >>= finish) (boolValue False >>= finish)
  _ -> do
    f <- currentFn
    expression (finalRead [paramVar p | p <- fnParams f, paramRef p] e)

-- A final dictionary read on the last evaluated path of a scalar
-- expression can consume the dictionary before any remaining arithmetic.
-- This shares the validation cost between success and checked failure.
-- In a tuple or record, exclude every binding still needed by a later
-- field. A ref parameter always remains the caller's property.
finalRead :: [VarId] -> Expr -> Expr
finalRead retained e = case exprKind e of
  ETuple fields -> e {exprKind = ETuple (lastReads fields)}
  EConstruct name fields -> e {exprKind = EConstruct name (lastReads fields)}
  EIntrinsic "dict_get" gs args@(Expr _ _ (ERef v) : _) | v `notElem` retained ->
    e {exprKind = EIntrinsic "dict_final_read" gs args}
  EIntrinsic op gs [x,y] | op `elem` ["add","sub","mul","div","mod"] ->
    let terms = case exprKind y of
          ELit _ -> [finalRead retained x,y]
          _ -> [x,finalRead retained y]
    in e {exprKind = EIntrinsic op gs terms}
  _ -> e
  where
    lastReads = snd . foldr field (retained,[])
    field x (later,rest) = (Map.keys (captures x) <> later,finalRead later x : rest)

emitResult :: Expr -> Build LVar
emitResult e = tailExpression e >>= finish

-- A source withdrawal returns Option<()>. When the very next operation
-- inspects the result, the two Sierra successors can be used directly.
-- Preserve argument evaluation, including a computed cost table. A
-- nonliteral panic message still follows the normal eager argument path.
withdrawal :: Expr -> Maybe (Build LVar -> Build LVar -> Build LVar)
withdrawal (Expr _ _ (EIntrinsic op _ args))
  | op `elem` ["try_withdraw_gas","withdraw_gas_all","disabled_withdraw_gas"] =
      Just $ \yes no -> do
        xs <- arguments args
        if op == "disabled_withdraw_gas" then yes
        else split [rc,gas] (plain (if null xs then "withdraw_gas" else "withdraw_gas_all")) xs
               [([], const yes), ([], const no)]
withdrawal _ = Nothing

expression :: Expr -> Build LVar
expression (Expr ty sp kind) = at sp $ case kind of
  EVar v -> getVar v
  ERef _ -> failAt "ref outside a call"
  ELit n -> literalValue ty n
  ELet p rhs body -> expression rhs >>= bind p >> expression body
  ESeq a b -> expression a >> expression b
  EAssign v rhs -> expression rhs >>= setVar v >> unitValue
  EConstruct _ fields -> traverse expression fields >>= construct ty
  ETuple fields -> traverse expression fields >>= construct ty
  EEnumVariant _ i value -> expression value >>= enum ty i
  EMember value i -> do
    xs <- expression value >>= deconstruct
    case drop i xs of
      v : _ -> pure v
      _ -> failAt "member index outside struct"
  ESnapshot x -> expression x >>= snapshot
  EDesnap x -> expression x >>= \v -> one (typed "rename" ty) [v] ty
  EIf cond yes no -> condition cond (expression yes) (expression no)
  EMatch value arms -> matchExpression False expression value arms
  EIntrinsic "$inline" [] [body] -> withInlineReturns (expression body)
  EReturn x -> explicitReturn (expression x) (emitResult x)
  EPanic x -> expression x >>= panicArray
  ECall target@(CallFn _ []) args -> arguments args >>= functionCall False target args
  ECall target@(CallCoupon _ []) args -> arguments args >>= functionCall False target args
  ECall (CallExtern q gs) args -> arguments args >>= external (lastName q) gs ty
  -- With a literal message the predicate is already in control position.
  -- Use the source comparison's actual branches and constant panic helper.
  -- A computed message must still run eagerly, even when the predicate holds.
  EIntrinsic "assert" _ [check,Expr _ _ (ELit n)] ->
    condition check unitValue (panicLiteral n)
  -- A constant short-string panic goes through the corelib's shared
  -- wrapper. Even its off-path call and return are part of the charged
  -- maximum for an unmetered helper inside a metered caller.
  EIntrinsic "panic_with_felt252" _ [Expr _ _ (ELit n)] -> panicLiteral n
  EIntrinsic "fixed_span" _ [Expr _ _ (ESnapshot arr)]
    | ty'@(TyFixedArray item k) <- exprTy arr, k > 0, Just c <- constantExpr arr -> do
        ds <- typesOf
        if sierraCopy ds ty'
          then one (Op "const_as_box" [Type c,Value 0]) [] (box (TySnapshot ty')) >>= tupleSpan item ty'
          else expression arr >>= snapshot >>= boxedSpan item ty'
  EIntrinsic op _ [x] | op `elem` ["Box","Nullable"], App wrapper item <- ty
    , wrapper == op, Just c <- constantExpr x -> do
        ptr <- one (Op "const_as_box" [Type c,Value 0]) [] (box item)
        if op == "Box" then pure ptr else one (typed "nullable_from_box" item) [ptr] ty
  -- A literal fallback has no observable side effects. Pass the two
  -- continuations straight to TryInto and avoid boxing an Option here.
  EIntrinsic "unwrap_or" gs [value,Expr dst pos (EIntrinsic "into" _ [x])]
    | dst == ty, Just (Just n) <- literalTry dst x ->
      expression (Expr ty sp (EIntrinsic "unwrap_or" gs [value,Expr dst pos (ELit n)]))
  EIntrinsic "unwrap_or" _ [Expr _ _ (EIntrinsic "try_into" _ [x]), Expr _ _ (ELit n)]
    | nameOf (exprTy x) /= "Span" -> case literalTry ty x of
        Just answer -> literalValue ty (maybe n id answer)
        Nothing -> do
          v <- expression x
          convert ty v pure (literalValue ty n)
  EIntrinsic "unwrap_or" _ [value,fallback@(Expr _ _ (ELit _))] -> do
    v <- expression value
    enumCase v [pure,const (expression fallback)]
  EIntrinsic "expect" _ [value, Expr _ _ (ELit n)] | Just test <- withdrawal value ->
    test unitValue (panicLiteral n)
  EIntrinsic "expect" _ [value, Expr _ _ (ELit n)] | shortOption value ->
    consumeOption False value pure (panicLiteral n)
  EIntrinsic "expect" _ [value, Expr _ _ (ELit n)] -> do
    tag <- expression value
    enumCase tag [pure, const (panicLiteral n)]
  EIntrinsic "unwrap" _ [Expr (App "Option" _) _ (EEnumVariant _ 1 (Expr _ _ (ETuple [])))] ->
    panic "Option::unwrap failed."
  EIntrinsic "unwrap" _ [Expr _ _ (EIntrinsic op _ args)] | pointTest op -> do
    values <- arguments args
    testPoint op ty values pure (panic "Option::unwrap failed.")
  EIntrinsic "unwrap" _ [value] | Just test <- withdrawal value ->
    test unitValue (panic "Option::unwrap failed.")
  EIntrinsic "unwrap" _ [value] | shortOption value ->
    consumeOption False value pure (panic "Option::unwrap failed.")
  EIntrinsic "unwrap" _ [Expr _ _ (EIntrinsic "try_into" _ [x])]
    | Just n <- literalNonZeroFelt ty x -> literalValue ty n
    | Just answer <- literalTry ty x -> maybe (panic "Option::unwrap failed.") (literalValue ty) answer
  EIntrinsic "try_into" _ [x] | App "Option" dst <- ty, Just answer <- literalTry dst x ->
    case answer of
      Just n -> literalValue dst n >>= enum ty 0
      Nothing -> unitValue >>= enum ty 1
  EIntrinsic op _ [arg] | isSetter op, Just n <- setterValue arg ->
    let tupleTy = TyTuple [felt]
        literal = Expr tupleTy sp (ETuple [Expr felt sp (ELit n)])
    in case constantExpr literal of
      Just c -> one (Op "const_as_box" [Type c,Value 0]) [] (box tupleTy)
                >>= tupleSpan felt tupleTy >>= setTestingValue op
      Nothing -> failAt "invalid single-element constant"
  EIntrinsic "unwrap" _ [Expr _ _ (EIntrinsic "try_into" _ [Expr t _ (ELit n)])]
    | nonzero t == ty, Just (False,_) <- integerWidth t, n > 0 -> literalValue ty n
  EIntrinsic "unwrap" _ [Expr _ _ (EIntrinsic "try_into" _ [x])]
    | nameOf (exprTy x) /= "Span" -> do
        -- The reference Sierra keeps the narrowing check in both modes.
        -- Bounds-based division rewrites belong to the optimizer.
        v <- expression x
        convert ty v pure (panic "Option::unwrap failed.")
  EIntrinsic "poseidon_finalize" _ [state] | Just words' <- poseidonInputs state ->
    poseidonDigest words'
  EIntrinsic n _ args | Just a <- arrayFront n args -> do
    (item,sa) <- expression a >>= arraySnapshot (exprTy a)
    let arr = TySnapshot (array item)
        snap = TySnapshot item
    split [] (typed "array_snapshot_pop_front" item) [sa]
      [ ([arr,box snap], \vs -> do
          [_,b] <- pure vs
          if n == "array_get" then enum ty 0 b else one (typed "unbox" snap) [b] snap)
      , ([arr], const (if n == "array_get" then unitValue >>= enum ty 1 else panic "Index out of bounds"))]
  EIntrinsic n _ args | Just (x,divide) <- literalDivisor n args -> expression x >>= divide
  EIntrinsic n _ args | Just (x,step) <- unitStep n args -> expression x >>= step
  EIntrinsic n gs args -> arguments args >>= intrinsic n gs ty args
  _ -> failAt "unresolved call or loop after monomorphisation"

-- A chain starting at the public empty state has a known absorption
-- position. State supplied by a caller still uses the dynamic flag.
poseidonInputs :: Expr -> Maybe [Expr]
poseidonInputs = collect []
  where
    collect acc (Expr _ _ (EIntrinsic "poseidon_new" _ [])) = Just acc
    collect acc (Expr _ _ (EIntrinsic "poseidon_update" _ [state,x])) = collect (x:acc) state
    collect _ _ = Nothing

-- Absorb two words at a time, evaluating each source expression at its
-- original position. The final partial pair contains the one-word padding.
poseidonDigest :: [Expr] -> Build LVar
poseidonDigest = absorb Nothing
  where
    permute a b c = do
      [x,y,z] <- effect [Named "Poseidon"] (plain "hades_permutation") [a,b,c] [felt,felt,felt]
      pure (x,y,z)
    add a b = one (plain "felt252_add") [a,b] felt
    absorb prev (x:y:rest) = do
      a <- expression x
      first <- maybe (pure a) (\(s,_,_) -> add s a) prev
      b <- expression y
      second <- maybe (pure b) (\(_,s,_) -> add s b) prev
      lastWord <- maybe (literalValue felt 0) (\(_,_,s) -> pure s) prev
      next <- permute first second lastWord
      absorb (Just next) rest
    absorb prev tail' = do
      (x,y) <- case tail' of
        [lastInput] -> do
          a <- expression lastInput
          first <- maybe (pure a) (\(s,_,_) -> add s a) prev
          padding <- literalValue felt 1
          second <- maybe (pure padding) (\(_,s,_) -> add s padding) prev
          pure (first,second)
        _ -> do
          padding <- literalValue felt 1
          first <- maybe (pure padding) (\(s,_,_) -> add s padding) prev
          second <- maybe (literalValue felt 0) (\(_,s,_) -> pure s) prev
          pure (first,second)
      z <- maybe (literalValue felt 0) (\(_,_,s) -> pure s) prev
      (out,_,_) <- permute x y z
      pure out

-- A comparison in control position can transfer directly to its true
-- and false successors. A boolean used as a value still has its enum ABI.
-- Evaluate the source operands in order even for reversed comparisons.
condition :: Expr -> Build LVar -> Build LVar -> Build LVar
condition e yes no = at (exprSpan e) $ case exprKind e of
  -- Inlining puts the already-ordered argument bindings around the
  -- comparison. Preserve that evaluation order and branch on its result
  -- directly, including the individual limbs of wide equalities.
  ELet p rhs rest -> expression rhs >>= bind p >> condition rest yes no
  ESeq first rest -> expression first >> condition rest yes no
  EIf check positive negative ->
    splitCondition (\choose -> condition check (outcome choose positive) (outcome choose negative)) yes no
  EMatch value arms | exprTy e == bool ->
    splitCondition (\choose -> matchExpression False (outcome choose) value arms) yes no
  EIntrinsic "is_empty" _ [a] ->
    expression a >>= \v -> emptyArray (exprTy a) v yes no
  EIntrinsic "not" _ [x] -> condition x no yes
  EIntrinsic "is_zero" _ [x] -> expression x >>= \v -> zeroCase v yes (const no)
  EIntrinsic cmp _ [a,b] | cmp `elem` ["eq","ne"]
    , zeroable (exprTy a) || (exprTy a == uint 256 && ELit 0 `elem` [exprKind a,exprKind b]) -> do
    let (same,different) = if cmp == "eq" then (yes,no) else (no,yes)
        -- Derived u256 equality short-circuits on the low limb in both
        -- modes. Keep its two distinct nonzero edges.
        test v | t == uint 256 = do
              [lo,hi] <- snapshot v >>= deconstruct
              let readLimb x = one (typed "rename" (uint 128)) [x] (uint 128)
                  limbs capture = do
                    a' <- readLimb lo
                    let upper = do
                          b' <- readLimb hi
                          zeroCase b' (capture True) (const (capture False))
                    zeroCase a' upper (const (capture False))
              splitCondition limbs same different
        test v = zeroCase v same (const different)
        t = exprTy a
    case (exprKind a,exprKind b) of
      (_,ELit 0) -> expression a >>= test
      (ELit 0,_) -> expression b >>= test
      _ -> do
        xs <- traverse expression [a,b]
        if t == felt then one (plain "felt252_sub") xs t >>= test
        else split [] (plain (nameOf t <> "_eq")) xs [([], const different),([], const same)]
  EIntrinsic cmp _ [a,b] | cmp `elem` ["eq","ne"], exprTy a == uint 256 -> do
    -- The builtin derives PartialEq through low == low && high == high.
    -- Evaluate both operands once, in order, before opening either limb.
    x <- expression a
    y <- expression b
    [lo1,hi1] <- deconstruct x
    [lo2,hi2] <- deconstruct y
    let (same,different) = if cmp == "eq" then (yes,no) else (no,yes)
        test capture =
          let compareLimb u v next =
                split [] (plain "u128_eq") [u,v] [([],const (capture False)),([],const next)]
          in compareLimb lo1 lo2 (compareLimb hi1 hi2 (capture True))
    splitCondition test same different
  EIntrinsic cmp _ [a,b] | cmp `elem` ["lt","gt","le","ge"]
    , exprTy a == uint 256 -> do
      x <- expression a
      y <- expression b
      let (first,second) = if cmp `elem` ["lt","ge"] then (x,y) else (y,x)
          (lt,ge) = if cmp `elem` ["lt","gt"] then (yes,no) else (no,yes)
      [lo1,hi1] <- deconstruct first
      [lo2,hi2] <- deconstruct second
      -- High-limb comparison has priority. Only equal high limbs need
      -- a second range check. Branch directly into the shared outcomes.
      let compareWord u v below otherwise' =
            split [rc] (plain "u128_overflowing_sub") [u,v]
              [([uint 128], const otherwise'), ([uint 128], const below)]
          wordsLess capture =
            let low = compareWord lo1 lo2 (capture True) (capture False)
                high = split [] (plain "u128_eq") [hi1,hi2] [([], const (capture False)), ([],const low)]
            in compareWord hi1 hi2 (capture True) high
      splitCondition wordsLess lt ge
  EIntrinsic cmp _ [a,b] | cmp `elem` ["lt","gt","le","ge"]
    , Just (signed,width) <- integerWidth (exprTy a), width <= 128 -> do
      x <- expression a
      y <- expression b
      let args = if cmp `elem` ["lt","ge"] then [x,y] else [y,x]
          (lt,ge) = if cmp `elem` ["lt","gt"] then (yes,no) else (no,yes)
          op = nameOf (exprTy a) <> if signed then "_diff" else "_overflowing_sub"
      split [rc] (plain op) args [([uint width],const ge),([uint width],const lt)]
  _ -> expression e >>= \v -> branchBool v yes no
  where
    outcome choose x = case exprKind x of
      EEnumVariant _ k (Expr _ _ (ETuple [])) | exprTy x == bool -> choose (k == 1)
      _ -> condition x (choose True) (choose False)

zeroable :: Ty -> Bool
zeroable t = t == felt || case integerWidth t of Just (_,w) -> w <= 128; _ -> False

bind :: Pattern -> LVar -> Build ()
bind p v = case p of
  PBind name -> setVar name v
  PWild -> pure ()
  PTuple fields -> unpack fields
  PStruct _ fields -> unpack fields
  _ -> refuse "nested refutable pattern"
  where
    unpack fields = do
      values <- deconstruct v
      unless (length fields == length values) (failAt "product binding arity")
      zipWithM_ bind fields values

-- Inlining a decoder leaves nested `match x { Some(v) => k(v),
-- None => None }` chains. A single arm can proceed to the next field.
-- Keep the original cursor on each failure edge without manufacturing a
-- sequence of intermediate Options. Only the empty failure or a constant
-- panic may be copied, except that a final constructor-only success can
-- also be pushed into a small tag dispatch. Evaluate the input once.
absentOption :: Expr -> Bool
absentOption (Expr (App "Option" _) _ (EEnumVariant _ 1 (Expr _ _ (ETuple [])))) = True
absentOption _ = False

shortOption :: Expr -> Bool
shortOption (Expr (App "Option" _) _ (EMatch _
    [MatchArmC (PVariant _ 0 _) _,MatchArmC PWild failed])) = absentOption failed
shortOption _ = False

-- A derived reader for an enum returns Some(variant) for each valid
-- tag. Its caller can construct a final aggregate directly on each edge,
-- avoiding an intermediate Option<Option<_>> or Option<Result<_,_>>.
-- Allow one such dispatch per linear chain and bound the code growth.
constructorOnly :: Expr -> Bool
constructorOnly action = all simple (descendants action)
  where
    simple (Expr _ _ x) = case x of
      ETuple _ -> True
      EConstruct _ _ -> True
      EEnumVariant _ _ _ -> True
      EVar _ -> True
      ELit _ -> True
      _ -> False

tagDispatch :: [MatchArmC] -> Bool
tagDispatch arms = case reverse arms of
  MatchArmC PWild failed : rest ->
    absentOption failed && not (null rest) && length rest <= 8 && all field rest
  _ -> False
  where
    field (MatchArmC (PLit _) action) = shortOption action
    field _ = False

consumeOption :: Bool -> Expr -> (LVar -> Build LVar) -> Build LVar -> Build LVar
consumeOption terminal value yes no = case exprKind value of
  EEnumVariant _ 0 payload -> expression payload >>= yes
  _ | absentOption value -> no
  EMatch (Expr (App "Option" _) _ (EEnumVariant _ 0 payload))
      [MatchArmC (PVariant _ 0 p@(PBind _)) action, MatchArmC PWild failed]
    | absentOption failed -> expression payload >>= bind p >> consumeOption terminal action yes no
  EMatch sourceValue arms | shortOption value ->
    matchExpression False (\body -> consumeOption terminal body yes no) sourceValue arms
  EMatch sourceValue arms | terminal, tagDispatch arms ->
    matchExpression False (\body -> consumeOption False body yes no) sourceValue arms
  ESeq before rest -> expression before >> consumeOption terminal rest yes no
  ELet p rhs rest -> expression rhs >>= bind p >> consumeOption terminal rest yes no
  _ -> expression value >>= \tag -> enumCase tag [yes, const no]

matchExpression :: Bool -> (Expr -> Build LVar) -> Expr -> [MatchArmC] -> Build LVar
matchExpression tailPosition lowerArm value arms = case (exprKind value, arms) of
  (_, [MatchArmC (PVariant _ 0 p) action, MatchArmC PWild failed])
    | absentOption failed, shortOption value ->
        consumeOption (tailPosition && constructorOnly action) value
          (\item -> bind p item >> lowerArm action) (lowerArm failed)
  _ | Just test <- withdrawal value, Just (yes,no) <- withdrawalArms value arms ->
    let arm (p,e) = unitValue >>= bind p >> lowerArm e
        -- Reuse the outlined constant failure of an implicit withdrawal
        -- for the equivalent explicit guard. A computed message must run.
        failed (PWild,Expr _ _ (EIntrinsic "panic_with_felt252" _ [Expr _ _ (ELit n)])) = panicLiteral n
        failed other = arm other
    in test (arm yes) (failed no)
  -- Both arms can resume with the same Span binding. Join the changed
  -- snapshot and Option first, then rewrap the Span once as in corelib.
  -- A loop-exit arm instead takes the direct path below, where the
  -- variant can be forwarded separately to each successor.
  (EIntrinsic op _ [Expr receiver@(App kind item) _ (ERef owner)], _)
    | op `elem` ["span_pop_front","span_pop_back"]
    -- For a state-only iterator match both arms resume with the cursor.
    -- Loops that return a value or exit on None retain their fused pop.
    , kind == "Span" || kind == "SpanIter" && all (\(MatchArmC _ body) -> exprTy body == unit) arms
    , all (\(MatchArmC _ body) -> not (absentOption body || any leaves (descendants body))) arms -> do
        valueIn <- getVar owner
        current <- if kind == "Span" then pure valueIn else do [cursor] <- deconstruct valueIn; pure cursor
        let spanTy = App "Span" item
        (_,sa) <- arraySnapshot spanTy current
        [rest,tag] <- popSpan op item sa (\v -> pure [v])
        wrapped <- construct spanTy [rest]
        if kind == "Span" then setVar owner wrapped else construct receiver [wrapped] >>= setVar owner
        matchValue lowerArm tag arms
  -- The integer iterator replaces its state only on the nonempty arm.
  -- The empty arm still owns the original range if the loop exits by ref.
  (EIntrinsic "int_range_pop_front" _ [Expr range@(App "IntRange" t) _ (ERef iter)],
   [MatchArmC (PVariant _ 0 p) body, MatchArmC (PVariant _ 1 PWild) stop]) -> do
    current <- getVar iter
    split [] (typed "int_range_pop_front" t) [current]
      [ ([],const (lowerArm stop))
      , ([range,t], \vs -> do
            [next,x] <- pure vs
            setVar iter next
            bind p x
            lowerArm body)
      ]
  _ -> expression value >>= \v -> matchValue lowerArm v arms
  where
    leaves (Expr _ _ (EReturn _)) = True
    leaves (Expr _ _ (EPanic _)) = True
    leaves _ = False

matchValue :: (Expr -> Build LVar) -> LVar -> [MatchArmC] -> Build LVar
matchValue lowerArm v arms = do
  t <- varType v
  ds <- typesOf
  case arms of
    MatchArmC p action : _ | irrefutable p -> bind p v >> lowerArm action
    _ | Just ts <- variants ds t -> do
          let hit i (MatchArmC (PVariant _ j _) _) = i == j
              hit _ (MatchArmC p _) = irrefutable p
              arm i payload = case find (hit i) arms of
                Just (MatchArmC (PVariant _ _ pat) body) -> bind pat payload >> lowerArm body
                Just (MatchArmC PWild body) -> lowerArm body
                Just (MatchArmC p body) -> do
                  when (t /= peel t) (refuse "binding a snapshot wildcard")
                  enum t i payload >>= bind p
                  lowerArm body
                Nothing -> invalid "non-exhaustive enum match"
          enumCase v [arm i | i <- [0 .. length ts - 1]]
      | Just (cases,rest) <- jumpTable t arms -> do
          let k = toInteger (length cases)
              index = bounded 0 (k - 1)
              table = IndexEnum k
              dispatch xs = do
                [i] <- pure xs
                tag <- one (typed "enum_from_bounded_int" table) [i] table
                enumCase tag [const (lowerArm body) | body <- cases]
          if t == index
            then one (Op "upcast" [Type t,Type index]) [v] index >>= \i -> dispatch [i]
            else split [rc] (Op "downcast" [Type t,Type index]) [v]
                   [([index],dispatch), ([],const (numericMatch t rest))]
      | otherwise -> numericMatch t arms
  where
    numericMatch t cases@(MatchArmC (PLit _) _ : _)
      | t == felt = literalCase v cases
      | nameOf t == "BoundedInt" =
          one (Op "upcast" [Type t,Type felt]) [v] felt >>= \x -> literalCase x cases
      | Just (_,w) <- integerWidth t, w <= 128 =
          one (Op "upcast" [Type t,Type felt]) [v] felt >>= \x -> literalCase x cases
    numericMatch _ [] = invalid "non-exhaustive value match"
    numericMatch t (MatchArmC p body : rest) = case p of
      PLit n -> do
        x <- literalValue t n
        cond <- equal v x
        branchBool cond (lowerArm body) (numericMatch t rest)
      _ | irrefutable p -> bind p v >> lowerArm body
        | otherwise -> refuse "match pattern"
    literalCase x (MatchArmC (PLit n) body : rest) = do
      diff <- if n == 0 then pure x else do
        y <- literalValue felt n
        one (plain "felt252_sub") [x,y] felt
      zeroCase diff (lowerArm body) (const (literalCase x rest))
    literalCase _ cases = numericMatch felt cases

opFor :: Text -> [GenericArgC] -> Build Op
opFor n gs = Op n <$> traverse genericArgument gs
  where
    genericArgument (GType t) = pure (Type t)
    genericArgument (GConst (ConstInt k)) = pure (Value k)
    genericArgument _ = refuse "unsupported extern generic"

external :: Text -> [GenericArgC] -> Ty -> [LVar] -> Build LVar
external n gs t args = do
  op <- opFor n gs
  case n of
    "unsafe_panic" -> halt (EndMatch op [] [])
    "trace" -> invoke op args [] >> unitValue
    "print" -> invoke op args [] >> unitValue
    "revoke_ap_tracking" -> invoke op args [] >> unitValue
    "enum_boxed_match" -> do
      ds <- typesOf
      ts <- maybe (invalid "expected boxed enum variants") pure (variants ds t)
      split [] op args [([ty], \vs -> do [v] <- pure vs; enum t i v) | (i,ty) <- zip [0 ..] ts]
    "local_into_box" -> one op args t
    "coupon_buy" -> one op args t
    "coupon_refund" -> invoke op args [] >> unitValue
    "bounded_int_guarantee_verify" -> effect [rc] op args [] >> unitValue
    "ec_neg_nz" -> one op args t
    "blake2s_compress_guarantees" -> one op args t
    "blake2s_finalize_guarantees" -> one op args t
    "bounded_int_wrap_non_zero" -> one op args t
    "u128_to_u32_guarantees" -> case t of
      TyTuple ts -> invoke op args ts >>= construct t
      _ -> failAt "expected tuple of guarantees"
    _ | "_const" `T.isSuffixOf` n -> one op args t
      | otherwise -> refuse ("extern function " <> n)

arraySnapshot :: Ty -> LVar -> Build (Ty,LVar)
arraySnapshot firstTy a = case firstTy of
  App "Span" item -> do [sa] <- deconstruct a; pure (item,sa)
  TySnapshot (App "Span" item) -> do [sa] <- deconstruct a; pure (item,sa)
  TySnapshot (App "Array" item) -> pure (item,a)
  _ -> refuse ("array receiver " <> tyName firstTy)

-- ArrayTrait and SpanTrait both check emptiness by popping a private
-- snapshot. No array length division, unbox or mutation of the source.
emptyArray :: Ty -> LVar -> Build LVar -> Build LVar -> Build LVar
emptyArray t value yes no = do
  (item,sa) <- arraySnapshot t value
  let rest = TySnapshot (array item)
  split [] (typed "array_snapshot_pop_front" item) [sa]
    [([rest,box (TySnapshot item)],const no),([rest],const yes)]

-- The input snapshot is returned on exhaustion. The receiver callback
-- either rewraps each outgoing value or requests a shared SSA parameter.
popSpan :: Text -> Ty -> LVar -> (LVar -> Build [LVar]) -> Build [LVar]
popSpan op item sa receive =
  let lib = if op == "span_pop_front" then "array_snapshot_pop_front" else "array_snapshot_pop_back"
      arr = TySnapshot (array item)
      snap = TySnapshot item
      tag = option snap
  in splitResults [] (typed lib item) [sa]
       [ ([arr,box snap], \vs -> do
            [sa',b] <- pure vs
            prefix <- receive sa'
            payload <- one (typed "unbox" snap) [b] snap >>= enum tag 0
            pure (prefix <> [payload]))
       , ([arr], \vs -> do
            [sa'] <- pure vs
            prefix <- receive sa'
            absent <- unitValue >>= enum tag 1
            pure (prefix <> [absent]))]

-- Fixed-size arrays use the tuple layout. A single boxed snapshot backs
-- the entire span, including elements with nontrivial snapshot layouts.
tupleSpan :: Ty -> Ty -> LVar -> Build LVar
tupleSpan item tupleTy ptr = do
  sa <- one (typed "span_from_tuple" tupleTy) [ptr] (TySnapshot (array item))
  construct (App "Span" item) [sa]

boxedSpan :: Ty -> Ty -> LVar -> Build LVar
boxedSpan item tupleTy value =
  one (typed "into_box" (TySnapshot tupleTy)) [value] (box (TySnapshot tupleTy)) >>= tupleSpan item tupleTy

isSetter :: Text -> Bool
isSetter op = op `elem` ["set_block_number","set_block_timestamp","set_contract_address","set_caller_address"]

setterValue :: Expr -> Maybe Integer
setterValue (Expr _ _ (ELit n)) = Just n
setterValue (Expr t _ (EIntrinsic "unwrap" _ [Expr _ _ (EIntrinsic "try_into" _ [x])])) =
  literalTry t x >>= id
setterValue _ = Nothing

setTestingValue :: Text -> LVar -> Build LVar
setTestingValue op input = do
  _ <- one (Op "cheatcode" [Value (shortString op)]) [input] (App "Span" felt)
  unitValue

intrinsic :: Text -> [GenericArgC] -> Ty -> [Expr] -> [LVar] -> Build LVar
intrinsic op gs t raw xs = do
  let firstTy = case raw of a : _ -> exprTy a; _ -> unit
      ref = case raw of a : _ -> takeRef a; _ -> failAt "missing receiver"
      none = unitValue >>= enum t 1
      some = enum t 0
      oneEffect bs name = do
        [v] <- effect bs (plain name) xs [t]
        pure v
      -- Iterator::next mutates its one-field wrapper separately on
      -- success and exhaustion. Rebuild inside the split so a following
      -- match can branch on the pop result without first boxing an Option.
      popReceiver wrapper value = do
        owner <- ref
        case firstTy of
          App tag _ | tag == wrapper -> do
            [field] <- deconstruct value
            inner <- varType field
            pure (inner,field,\next -> construct firstTy [next] >>= setVar owner)
          _ -> pure (firstTy,value,setVar owner)
      arrayInput = arraySnapshot firstTy
      unwrap a failArm = enumCase a [pure, failArm]
  case (op,t,xs) of
    ("int_range_try_new",App "IntRange" item,[lo,hi]) -> do
      -- On reversed input Cairo constructs an empty range in the error arm.
      let keep = ([t], \vs -> do [v] <- pure vs; pure v)
      split [rc] (typed "int_range_try_new" item) [lo,hi] [keep,keep]
    ("int_range_pop_front",App "Option" item,[current]) -> do
      v <- ref
      -- The empty successor leaves the iterator unchanged. If a later
      -- read needs it, the ownership pass retains the original range.
      split [] (typed "int_range_pop_front" item) [current]
        [ ([],const none)
        , ([firstTy,item],\vs -> do [next,x] <- pure vs; setVar v next; some x)]
    ("withdraw_gas",_,[]) -> split [rc,gas] (plain "withdraw_gas") []
      [([], const unitValue), ([], const outOfGas)]
    ("get_builtin_costs",_,[]) -> one (plain op) [] t
    ("disabled_builtin_costs",_,[]) -> construct t []
    ("disabled_withdraw_gas",_,_) -> unitValue >>= some
    (_,_,_) | op `elem` ["try_withdraw_gas","withdraw_gas_all"] ->
      split [rc,gas] (plain (if null xs then "withdraw_gas" else "withdraw_gas_all")) xs
        [([], const (unitValue >>= some)), ([], const none)]
    ("redeposit_gas",_,[]) -> effect [gas] (plain op) [] [] >> unitValue
    ("assert",_,[cond,msg]) -> branchBool cond unitValue (panicFelt msg)
    ("panic_with_felt252",_,[msg]) -> panicFelt msg
    ("unwrap",_,[a]) -> unwrap a (const (panic (nameOf firstTy <> "::unwrap failed.")))
    ("expect",_,[a,msg]) -> unwrap a (const (panicFelt msg))
    ("unwrap_or",_,[a,fallback]) -> unwrap a (const (pure fallback))
    ("unwrap_syscall",_,[a]) -> unwrap a panicArray
    ("unwrap_err",_,[a]) -> enumCase a [const (panic "Result::unwrap_err failed."), pure]
    (_,_,[a]) | op `elem` ["is_some","is_none","is_ok","is_err"] -> do
      let positive = op `elem` ["is_some","is_ok"]
      enumCase a [const (boolValue positive),const (boolValue (not positive))]
    ("array_init",App "Array" item,_) -> arrayOf item xs
    ("array_new",App "Array" item,[]) -> arrayOf item []
    ("default",App "Felt252Dict" item,[]) -> do
      unless (dictValue item)
        (refuse ("dictionary value " <> tyName item))
      [d] <- effect [Named "SegmentArena"] (typed "felt252_dict_new" item) [] [t]
      pure d
    (_,_,d : key : rest) | op `elem` ["dict_get","dict_final_read","dict_insert","dict_entry"], App "Felt252Dict" item <- firstTy -> do
      [entry,old] <- invoke (typed "felt252_dict_entry_get" item) [d,key] [App "Felt252DictEntry" item,item]
      case (op,rest) of
        ("dict_entry",[]) -> construct t [entry,old]
        ("dict_final_read",[]) -> do
          finished <- one (typed "felt252_dict_entry_finalize" item) [entry,old] firstTy
          _ <- squashDict item finished
          pure old
        _ -> do
          who <- ref
          val <- case rest of
            [x] -> pure x
            [] -> pure old
            _ -> failAt "dictionary operation arity"
          one (typed "felt252_dict_entry_finalize" item) [entry,val] firstTy >>= setVar who
          if op == "dict_get" then pure old else unitValue
    ("dict_finalize",App "Felt252Dict" item,_) -> one (typed "felt252_dict_entry_finalize" item) xs t
    ("dict_squash",App "SquashedFelt252Dict" item,[d]) -> squashDict item d
    ("dict_entries",_,_) | App "SquashedFelt252Dict" item <- firstTy ->
      one (typed "squashed_felt252_dict_entries" item) xs t
    ("default",App "Array" item,[]) -> arrayOf item []
    ("default",Named "ByteArray",[]) -> do
      dataWords <- arrayOf (Named "bytes31") []
      pending <- literalValue felt 0
      len <- literalValue (bounded 0 30) 0
      construct t [dataWords,pending,len]
    ("default",Named "Formatter",[]) -> do
      buf <- intrinsic "default" [] (Named "ByteArray") [] []
      construct t [buf]
    ("default",App "Nullable" item,[]) -> one (typed "null" item) [] t
    ("default",App "Option" _,[]) -> none
    ("default",Named "bool",[]) -> boolValue False
    ("default",_,[]) | isJust (integerRange t) -> literalValue t 0
    ("array_append",_,[a,x]) -> do
      v <- ref
      item <- varType x
      one (typed "array_append" item) [a,x] (array item) >>= setVar v
      unitValue
    ("span",_,[snap]) -> construct t [snap]
    ("fixed_span",App "Span" item,[arr])
      | TySnapshot tupleTy@(TyFixedArray _ k) <- firstTy ->
        if k == 0 then arrayOf item [] >>= snapshot >>= \sa -> construct t [sa]
        else boxedSpan item tupleTy arr
    ("boxed_span",App "Span" item,[ptr])
      | TySnapshot ptrTy@(App "Box" (TySnapshot tupleTy)) <- firstTy ->
        one (typed "rename" ptrTy) [ptr] ptrTy >>= tupleSpan item tupleTy
    ("is_empty",_,[a]) -> emptyArray firstTy a (boolValue True) (boolValue False)
    ("array_len",_,[a]) -> do
      (item,sa) <- arrayInput a
      one (typed "array_len" item) [sa] usize
    (_,_,[a,k]) | op `elem` ["array_at","array_get"] -> do
      (item,sa) <- arrayInput a
      let snap = TySnapshot item
      split [rc] (typed "array_get" item) [sa,k]
        [ ([box snap], \vs -> do [b] <- pure vs; if op == "array_get" then some b else one (typed "unbox" snap) [b] snap)
        , ([], const (if op == "array_get" then none else panic "Index out of bounds"))]
    ("array_try_slice",App "Option" out,[a,i,len]) -> do
      (item,sa) <- arrayInput a
      split [rc] (typed "array_slice" item) [sa,i,len]
        [ ([TySnapshot (array item)], \xs' -> construct out xs' >>= some), ([], const none)]
    ("array_slice",_,[a,i,len]) -> do
      (item,sa) <- arrayInput a
      split [rc] (typed "array_slice" item) [sa,i,len]
        [ ([TySnapshot (array item)], construct t), ([], const (panic "Index out of bounds"))]
    ("array_pop_front",App "Option" item,[a]) -> do
      (_,current,replace) <- popReceiver "ArrayIter" a
      split [] (typed "array_pop_front" item) [current]
        [ ([array item,box item], \vs -> do
             [a',b] <- pure vs
             replace a'
             one (typed "unbox" item) [b] item >>= some)
        , ([array item], \vs -> do [a'] <- pure vs; replace a'; none)]
    ("array_pop_front_consume",App "Option" pair,[a]) | App "Array" item <- firstTy ->
      split [] (typed op item) [a]
        [ ([array item,box item], \vs -> do
             [a',b] <- pure vs
             x <- one (typed "unbox" item) [b] item
             construct pair [a',x] >>= some)
        , ([], const none)]
    (_,App "Option" _,[a]) | op `elem` ["span_pop_front","span_pop_back"] -> do
      (spanTy,current,update) <- popReceiver "SpanIter" a
      (item,sa) <- arraySnapshot spanTy current
      [out] <- popSpan op item sa (\sa' -> construct spanTy [sa'] >>= update >> pure [])
      pure out
    (_,App "Option" out@(TySnapshot (App "Box" popped)),[a])
        | op `elem` ["multi_pop_back","multi_pop_front"] -> do
      (item,sa) <- arrayInput a
      v <- ref
      let replace sa' = construct firstTy [sa'] >>= setVar v
          arr = TySnapshot (array item)
      split [rc] (typed ("array_snapshot_" <> op) popped) [sa]
        [ ([arr,out], \vs -> do [sa',b] <- pure vs; replace sa'; some b)
        , ([arr], \vs -> do [sa'] <- pure vs; replace sa'; none)]
    ("try_into",App "Option" out@(TySnapshot (App "Box" popped)),[a]) | App "Span" _ <- firstTy -> do
      (_,sa) <- arrayInput a
      split [] (typed "tuple_from_span" popped) [sa]
        [ ([out], \vs -> do [b] <- pure vs; some b), ([], const none)]
    ("Box",App "Box" item,[a]) -> one (typed "into_box" item) [a] t
    ("unbox",_,[a]) -> one (typed "unbox" t) [a] t
    ("Nullable",App "Nullable" item,[a]) -> do
      b <- one (typed "into_box" item) [a] (box item)
      one (typed "nullable_from_box" item) [b] t
    ("forward_snapshot",_,[a]) | TySnapshot (App tag item) <- firstTy ->
      one (typed (if tag == "Box" then "box_forward_snapshot" else "nullable_forward_snapshot") item) [a] t
    ("match_nullable",App "FromNullableResult" item,[a]) -> split [] (typed "match_nullable" item) [a]
      [([], const (unitValue >>= enum t 0)), ([box item], \vs -> do [b] <- pure vs; enum t 1 b)]
    ("nullable_deref",_,[a]) -> split [] (typed "match_nullable" t) [a]
      [([], const (panic "Attempted to deref null value")), ([box t], \vs -> one (typed "unbox" t) vs t)]
    (_,_,_) | Just name <- T.stripPrefix "circuit_" op -> circuit name t xs
    ("u128_byte_reverse",_,_) -> oneEffect [Named "Bitwise"] op
    (_,_,_) | op `elem` ["sha256_state_handle_init","sha256_state_handle_digest","sha512_state_handle_init","sha512_state_handle_digest"] ->
      one (plain op) xs t
    (_,_,_) | op `elem` ["blake2s_compress", "blake2s_finalize"] -> one (plain op) xs t
    ("qm31_unpack",_,_) -> effect [rc] (plain op) xs (replicate 4 m31) >>= construct t
    ("qm31_pack",_,_) -> one (plain op) xs t
    (_,_,_) | "m31_" `T.isPrefixOf` op -> one (plain op) xs t
    (_,Named "qm31",_) | op `elem` ["add","sub","mul"] -> one (plain ("qm31_" <> op)) xs t
    ("div",Named "qm31",[a,b]) -> do
      nz <- zeroCase b (panic "qm31_div by 0") pure
      one (plain "qm31_div") [a,nz] t
    ("ec_state_init",_,[]) -> one (plain op) [] t
    (_,App "Option" point,_) | pointTest op -> testPoint op point xs some none
    (_,_,_) | op `elem` ["ec_state_add_mul","ec_state_add"] -> do
      who <- ref
      [st] <- effect [Named "EcOp" | op == "ec_state_add_mul"] (plain op) xs [firstTy]
      setVar who st
      unitValue
    ("ec_finalize",_,[st]) -> ecFinalize st
    ("neg",Named "EcPoint",_) -> one (plain "ec_neg") xs t
    ("ec_point_mul",Named "EcPoint",[p,k]) -> zeroCase p (pure p) $ \nz -> do
      state <- one (plain "ec_state_init") [] (Named "EcState")
      [next] <- effect [Named "EcOp"] (plain "ec_state_add_mul") [state,k,nz] [Named "EcState"]
      ecFinalize next
    ("ec_state_sub",_,[state,p]) -> do
      who <- ref
      neg <- one (plain "ec_neg_nz") [p] (nonzero (Named "EcPoint"))
      one (plain "ec_state_add") [state,neg] firstTy >>= setVar who
      unitValue
    ("add",Named "EcPoint",[a,b]) -> addPoints a b
    ("sub",Named "EcPoint",[a,b]) ->
      zeroCase b (pure a) (\_ -> one (plain "ec_neg") [b] t >>= addPoints a)
    (_,_,_) | op `elem` ["ec_point_unwrap", "ec_x", "ec_y"] -> do
      [x,y] <- invoke (plain "ec_point_unwrap") xs [felt,felt]
      case op of
        "ec_x" -> pure x
        "ec_y" -> pure y
        _ -> construct t [x,y]
    ("pedersen_new",_,_) -> construct t xs
    ("pedersen_update",_,[state,x]) -> do
      [old] <- deconstruct state
      effect [Named "Pedersen"] (plain "pedersen") [old,x] [felt] >>= construct t
    ("pedersen_finalize",_,[state]) -> do [digest] <- deconstruct state; pure digest
    ("poseidon_new",_,[]) -> do
      z <- literalValue felt 0
      flag <- boolValue False
      construct t [z,z,z,flag]
    ("poseidon_update",_,[state,x]) -> do
      [a,b,c,oddWord] <- deconstruct state
      branchBool oddWord
        (do b' <- one (plain "felt252_add") [b,x] felt
            words' <- effect [Named "Poseidon"] (plain "hades_permutation") [a,b',c] [felt,felt,felt]
            flag <- boolValue False
            construct t (words' <> [flag]))
        (do a' <- one (plain "felt252_add") [a,x] felt
            flag <- boolValue True
            construct t [a',b,c,flag])
    ("poseidon_finalize",_,[state]) -> do
      [a,b,c,oddWord] <- deconstruct state
      oneF <- literalValue felt 1
      let digest x y = do
            [r,_,_] <- effect [Named "Poseidon"] (plain "hades_permutation") [x,y,c] [felt,felt,felt]
            pure r
      branchBool oddWord (one (plain "felt252_add") [b,oneF] felt >>= digest a)
        (one (plain "felt252_add") [a,oneF] felt >>= (\x -> digest x b))
    ("storage_base_address_from_felt252",_,_) -> oneEffect [rc] op
    ("storage_address_from_base",_,_) -> one (plain op) xs t
    ("storage_address_from_base_and_offset",_,_) -> one (plain op) xs t
    ("execution_info",_,[]) -> split [gas,Named "System"] (plain "get_execution_info_v3_syscall") []
      [([t], \vs -> do [v] <- pure vs; pure v), ([array felt], \vs -> do [reason] <- pure vs; panicArray reason)]
    ("secp_generator",_,[]) -> generatorPoint t
    (_,_,[v]) | isSetter op -> do
      arg <- cast "into" felt v
      let tupleTy = TyTuple [felt]
      construct tupleTy [arg] >>= snapshot >>= boxedSpan felt tupleTy >>= setTestingValue op
    (_,App2 "Result" ok err,_) | "_syscall" `T.isSuffixOf` op -> do
      lib <- case (T.stripPrefix "secp256_ec_" op,ok) of
        (Just suffix, App "Option" pt) -> do
          curve <- maybe (invalid "unresolved secp point type") pure (curveName pt)
          pure (curve <> "_" <> suffix)
        _ -> pure op
      let outs = case ok of TyTuple parts -> parts; _ -> [ok]
          success vs = do
            payload <- case ok of
              TyTuple _ -> construct ok vs
              _ -> do [x] <- pure vs; pure x
            enum t 0 payload
      split [gas, Named "System"] (plain lib) xs
        [(outs, success),([err], \vs -> do [reason] <- pure vs; enum t 1 reason)]
    ("require_system",_,[]) -> unitValue
    ("pedersen",_,_) -> oneEffect [Named "Pedersen"] "pedersen"
    ("hades",TyTuple ts,_) -> effect [Named "Poseidon"] (plain "hades_permutation") xs ts >>= construct t
    ("MAX",_,[]) | Just (_,hi) <- integerRange t -> literalValue t hi
    ("MIN",_,[]) | Just (lo,_) <- integerRange t -> literalValue t lo
    (_,_,[]) | op `elem` ["get_available_gas","get_unspent_gas"] -> oneEffect [gas] op
    ("gas_reserve_create",_,_) -> split [rc,gas] (plain op) xs
      [([Named "GasReserve"], \vs -> do [r] <- pure vs; some r), ([], const none)]
    ("gas_reserve_utilize",_,_) -> effect [gas] (plain op) xs [] >> unitValue
    (_,_,_) | "_const" `T.isSuffixOf` op || op `elem` ["print","trace","unsafe_panic","revoke_ap_tracking"] ->
      external op gs t xs
    _ -> numeric op t xs

pointTest :: Text -> Bool
pointTest op = op `elem` ["ec_state_try_finalize_nz","ec_point_try_new_nz","ec_point_from_x_nz"]

testPoint :: Text -> Ty -> [LVar] -> (LVar -> Build LVar) -> Build LVar -> Build LVar
testPoint op point xs ok no =
  split [rc | op == "ec_point_from_x_nz"] (plain op) xs
    [([point], \vs -> do [x] <- pure vs; ok x), ([], const no)]

-- Affine addition has two identity paths. Only two nonzero points
-- need a fresh EcState and a finalization.
addPoints :: LVar -> LVar -> Build LVar
addPoints a b = zeroCase a (pure b) $ \x ->
  zeroCase b (pure a) $ \y -> do
    let state = Named "EcState"
    start <- one (plain "ec_state_init") [] state
    first <- one (plain "ec_state_add") [start,x] state
    one (plain "ec_state_add") [first,y] state >>= ecFinalize

ecFinalize :: LVar -> Build LVar
ecFinalize state = do
  let point = Named "EcPoint"
  split [] (plain "ec_state_try_finalize_nz") [state]
    [ ([nonzero point], \vs -> one (typed "unwrap_non_zero" point) vs point)
    , ([], const (one (plain "ec_point_zero") [] point))]

-- Standard generator coordinates are used as inputs to the actual Starknet
-- point-construction syscall. Runtime errors use its original panic data.
generatorPoint :: Ty -> Build LVar
generatorPoint pt = do
  curve <- maybe (invalid "unknown Secp256 point") pure (curveName pt)
  let (x,y) = case curve of
        "secp256k1" -> (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
                        0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
        _ -> (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
              0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)
  args <- traverse (literalValue (uint 256)) [x,y]
  split [gas, Named "System"] (plain (curve <> "_new_syscall")) args
    [ ([option pt], \vs -> do [p] <- pure vs; enumCase p [pure, const (panic "Option::unwrap failed.")])
    , ([array felt], \vs -> do [reason] <- pure vs; panicArray reason)]
