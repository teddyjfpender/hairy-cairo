-- | Whole-program, interprocedural value analysis for the representation pass
-- (docs/spec/07-optimiser.repr-addendum.md §R.3).
--
-- An abstract interpretation over upstream's Sierra in the domain of
-- "HairyCairo.Opt.Repr.Domain" (interval × congruence per integer value):
--
-- * __Intraprocedural.__ Upstream's function bodies branch forward only (a loop is a recursive
--   function), so one pass in statement order reaches the fixpoint of a body: the state at a
--   statement is the join of the states on its incoming edges, and a branch the state refutes
--   (a check that cannot fail, a cast that cannot succeed) contributes nothing (edge-wise facts).
-- * __Interprocedural.__ A function's parameter facts are the join of its call sites' argument
--   facts (an entry point, which nothing calls, gets its parameters' type ranges: the program's
--   inputs are opaque, ADR 0009 decision 3). Recursive functions (Sierra's loops) iterate to a
--   fixpoint; after 'wideningDelay' rounds a parameter bound that still moves is widened to its
--   type's bound, and two narrowing rounds then recompute the joins from the widened
--   post-fixpoint. Congruences need no widening (a strictly descending divisor chain).
--
-- The analysis is untrusted. Its result is a certificate (per-statement facts) that
-- 'checkFacts' here and @hc-check sierra-repr@ re-verify locally: every listed fact must follow
-- from the facts at the statement's predecessors by one transfer step.
module HairyCairo.Opt.Repr.Analysis
  ( Env
  , Analysis (..)
  , Outcome (..)
  , analyse
  , transfer
  , typeRange
  , constValue
  , checkFacts
  , functionRanges
  , entryFunctions
  , wideningDelay
  ) where

import Control.Monad (forM_, unless, when)
import Data.Foldable (toList)
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (isNothing)
import qualified Data.Set as Set
import HairyCairo.Opt.Repr.Domain
import HairyCairo.Opt.Sierra (libfuncLong, typeLong)
import HairyCairo.Sierra.Program

-- | Facts at one program point: variables without an entry are unconstrained (⊤).
type Env = Map.Map VarId Fact

-- | What one branch of an invocation produces: 'Nothing' if the incoming facts refute it,
-- otherwise one optional fact per result variable.
newtype Outcome = Outcome (Maybe [Maybe Fact])
  deriving stock (Eq, Show)

-- | The analysis result.
data Analysis = Analysis
  { anParams :: !(Map.Map FunctionId [Maybe Fact])
  -- ^ parameter facts of every reachable function
  , anEnv :: !(Map.Map Int Env)
  -- ^ facts at the entry of every reachable statement (global index)
  , anEntries :: !(Set.Set FunctionId)
  , anRounds :: !Int
  }
  deriving stock (Eq, Show)

-- | Rounds of plain joins before parameter bounds are widened.
wideningDelay :: Int
wideningDelay = 3

uintBits :: String -> Maybe Integer
uintBits = \case
  "u8" -> Just 8
  "u16" -> Just 16
  "u32" -> Just 32
  "u64" -> Just 64
  "u128" -> Just 128
  _ -> Nothing

sintBits :: String -> Maybe Integer
sintBits = \case
  "i8" -> Just 8
  "i16" -> Just 16
  "i32" -> Just 32
  "i64" -> Just 64
  "i128" -> Just 128
  _ -> Nothing

-- | The value range of an integer type (unsigned, signed, @BoundedInt@, @NonZero@ of one).
typeRange :: Program -> TypeId -> Maybe Rng
typeRange p t = case typeLong p t of
  Just (LongId g [])
    | Just b <- uintBits g -> Just (0, 2 ^ b - 1)
    | Just b <- sintBits g -> Just (-(2 ^ (b - 1)), 2 ^ (b - 1) - 1)
  Just (LongId "BoundedInt" [ArgValue a, ArgValue b]) -> Just (a, b)
  Just (LongId "NonZero" [ArgType i]) -> typeRange p i
  _ -> Nothing

-- | The value of a @Const<T, v>@ or @Const<NonZero<T>, Const<T, v>>@ type.
constValue :: Program -> TypeId -> Maybe Integer
constValue p c = case typeLong p c of
  Just (LongId "Const" [ArgType _, ArgValue v]) -> Just v
  Just (LongId "Const" [ArgType nz, ArgType inner])
    | Just (LongId "NonZero" [ArgType _]) <- typeLong p nz -> constValue p inner
  _ -> Nothing

-- | @u32_overflowing_add@ -> @Just 32@ for the suffix @_overflowing_add@.
uintOp :: String -> String -> Maybe Integer
uintOp suffix g =
  let k = length g - length suffix
   in if k > 1 && drop k g == suffix then uintBits (take k g) else Nothing

uintRange :: Integer -> Rng
uintRange b = (0, 2 ^ b - 1)

-- | One transfer step: the outcome of every branch of @inv@ under @env@.
transfer :: Program -> Env -> Invocation -> [Outcome]
transfer p env (Invocation l as bs) =
  let nb = length bs
      top = [Outcome (Just (map (const Nothing) (biResults b))) | b <- bs]
      fact v dflt = case Map.lookup v env of
        Just f -> Just f
        Nothing -> dflt >>= range
      argAt k dflt = case drop k as of
        v : _ -> fact v dflt
        [] -> Nothing
      single rs = [Outcome (Just rs)]
      tyR t = typeRange p t
   in case libfuncLong p l of
        Nothing -> top
        Just (LongId g largs) -> case (g, largs) of
          ("const_as_immediate", [ArgType c]) | Just v <- constValue p c -> single [Just (exactly v)]
          (_, [ArgType t])
            | g `elem` ["store_temp", "rename", "unwrap_non_zero"] -> single [argAt 0 (tyR t)]
            | g == "dup" -> let f = argAt 0 (tyR t) in single [f, f]
            | g == "store_local" -> single [argAt 1 (tyR t)]
          ("upcast", [ArgType from, ArgType _]) -> single [argAt 0 (tyR from)]
          ("downcast", [ArgType from, ArgType to])
            | nb == 2
            , Just v <- argAt 1 (tyR from)
            , Just tr <- tyR to
            , Just tf <- range tr ->
                [ Outcome ((\f -> [Nothing, Just f]) <$> meet v tf)
                , Outcome (if leq v tf then Nothing else Just [Nothing])
                ]
          ("bounded_int_add", [ArgType a, ArgType b]) -> bin addF a b 0
          ("bounded_int_sub", [ArgType a, ArgType b]) -> bin subF a b 0
          ("bounded_int_mul", [ArgType a, ArgType b]) -> bin mulF a b 0
          ("bounded_int_div_rem", [ArgType a, ArgType b])
            | Just x <- argAt 1 (tyR a)
            , Just d <- argAt 2 (tyR b) ->
                single (Nothing : divRem x d)
          ("u128_guarantee_mul", [])
            | Just x <- argAt 0 (Just (uintRange 128))
            , Just y <- argAt 1 (Just (uintRange 128)) ->
                let pr = mulF x y
                    lim = 2 ^ (128 :: Integer)
                 in if fLo pr >= 0 && fHi pr < lim
                      then single [Just (exactly 0), Just pr, Nothing]
                      else single [range (fLo pr `div` lim, fHi pr `div` lim), range (uintRange 128), Nothing]
          ("felt252_is_zero", []) -> isZero
          ("int_range_pop_front", [ArgType t]) | nb == 2 -> [Outcome (Just []), Outcome (Just [Nothing, tyR t >>= range])]
          _
            | Just b <- uintOp "_overflowing_add" g -> checked addF b
            | Just b <- uintOp "_overflowing_sub" g -> checked subF b
            | Just b <- uintOp "_wide_mul" g
            , Just x <- argAt 0 (Just (uintRange b))
            , Just y <- argAt 1 (Just (uintRange b)) ->
                single [Just (mulF x y)]
            | Just b <- uintOp "_safe_divmod" g
            , Just x <- argAt 1 (Just (uintRange b))
            , Just d <- argAt 2 (Just (1, 2 ^ b - 1)) ->
                single (Nothing : divRem x d)
            | Just _ <- uintOp "_to_felt252" g
            , [v] <- as ->
                single [Map.lookup v env]
            | Just _ <- uintOp "_is_zero" g -> isZero
            | Just b <- uintOp "_try_from_felt252" g
            , nb == 2
            , [_, v] <- as ->
                case Map.lookup v env of
                  Just f
                    | Just tf <- range (uintRange b) ->
                        [Outcome ((\x -> [Nothing, Just x]) <$> meet f tf), Outcome (if leq f tf then Nothing else Just [Nothing])]
                  _ -> [Outcome (Just [Nothing, range (uintRange b)]), Outcome (Just [Nothing])]
            | otherwise -> top
  where
    bin op a b off =
      let tyR t = typeRange p t
          fact v dflt = maybe (dflt >>= range) Just (Map.lookup v env)
       in case drop off as of
            [x, y]
              | Just fx <- fact x (tyR a)
              , Just fy <- fact y (tyR b) ->
                  [Outcome (Just [Just (op fx fy)])]
            _ -> [Outcome (Just [Nothing])]
    checked op b = case (as, invBranches') of
      ([_, x, y], 2)
        | Just fx <- maybe (range (uintRange b)) Just (Map.lookup x env)
        , Just fy <- maybe (range (uintRange b)) Just (Map.lookup y env)
        , Just tf <- range (uintRange b) ->
            let s = op fx fy
             in [ Outcome ((\f -> [Nothing, Just f]) <$> meet s tf)
                , Outcome (if leq s tf then Nothing else Just [Nothing, range (uintRange b)])
                ]
      _ -> [Outcome (Just (map (const Nothing) (biResults br))) | br <- bs]
    invBranches' = length bs
    divRem x d = case isConst d of
      Just c
        | c > 0 && fLo x >= 0 ->
            [ divF x c
            , remF x c >>= \r -> meet r (Fact 0 (c - 1) 1 0)
            ]
      _
        | fLo x >= 0 && fLo d >= 1 -> [range (0, fHi x), range (0, fHi d - 1)]
        | otherwise -> [Nothing, Nothing]
    isZero = case as of
      [v] -> case Map.lookup v env of
        Just f ->
          [ Outcome (if member 0 f then Just [] else Nothing)
          , Outcome
              ( if isConst f == Just 0
                  then Nothing
                  else Just [if fLo f == 0 then meet f (Fact 1 (fHi f) 1 0) else Just f]
              )
          ]
        Nothing -> [Outcome (Just []), Outcome (Just [Nothing])]
      _ -> [Outcome (Just []), Outcome (Just [Nothing])]

-- | Function statement ranges @[entry, end)@ in global indices.
functionRanges :: Program -> Map.Map FunctionId (Int, Int)
functionRanges p =
  let fs = sortOn fnEntry (progFunctions p)
      ends = map fnEntry (drop 1 fs) <> [length (progStatements p)]
   in Map.fromList [(fnId f, (fnEntry f, e)) | (f, e) <- zip fs ends]

-- | Functions no statement calls: the program's entry points.
entryFunctions :: Program -> Set.Set FunctionId
entryFunctions p =
  let called =
        Set.fromList
          [ g
          | Invoke (Invocation l _ _) <- toList (progStatements p)
          , Just (LongId "function_call" [ArgUserFunc g]) <- [libfuncLong p l]
          ]
   in Set.fromList (map fnId (progFunctions p)) `Set.difference` called

joinEnv :: Env -> Env -> Env
joinEnv = Map.intersectionWith join

joinParam :: Maybe Fact -> Maybe Fact -> Maybe Fact
joinParam a b = join <$> a <*> b

-- | Successor statement of a branch (global).
target :: Int -> BranchInfo -> Int
target i b = nextStatement i (biTarget b)

-- | Applies an outcome to the environment: arguments are consumed, results bound.
apply :: Env -> [VarId] -> BranchInfo -> [Maybe Fact] -> Env
apply env as b rs =
  let consumed = foldr Map.delete env as
   in foldr
        (\(v, f) e -> maybe (Map.delete v e) (\x -> Map.insert v x e) f)
        consumed
        (zip (biResults b) rs)

type CallSite = (FunctionId, [Maybe Fact])

-- | Analyses one function body under parameter facts: facts at every reachable statement and the
-- argument facts of every reachable call.
body :: Program -> (Int, Int) -> Function -> [Maybe Fact] -> Either String (Map.Map Int Env, [CallSite])
body p (start, end) f params = go start (Map.singleton start env0) []
  where
    env0 = Map.fromList [(v, x) | ((v, _), Just x) <- zip (fnParams f) params]
    paramTypes g = case [fnParamTypes h | h <- progFunctions p, fnId h == g] of
      ts : _ -> ts
      [] -> []
    go i envs calls
      | i >= end = Right (envs, calls)
      | otherwise = case Map.lookup i envs of
          Nothing -> go (i + 1) envs calls
          Just env -> case statementAt p i of
            Nothing -> Left ("statement " <> show i <> " missing")
            Just (Return _) -> go (i + 1) envs calls
            Just (Invoke inv@(Invocation l as bs)) -> do
              let outs = transfer p env inv
                  call = case libfuncLong p l of
                    Just (LongId "function_call" [ArgUserFunc g]) ->
                      [(g, [maybe (typeRange p t >>= range) Just (Map.lookup v env) | (v, t) <- zip as (paramTypes g)])]
                    _ -> []
              when (length outs /= length bs) (Left ("statement " <> show i <> ": branch count"))
              let edges = [(target i b, apply env as b rs) | (b, Outcome (Just rs)) <- zip bs outs]
              forM_ edges $ \(t, _) ->
                unless (t > i && t < end) (Left ("statement " <> show i <> ": branch to " <> show t <> " is not forward inside its function"))
              let envs' = foldl (\m (t, e) -> Map.insertWith joinEnv t e m) envs edges
              go (i + 1) envs' (call <> calls)

-- | The whole-program analysis.
analyse :: Program -> Either String Analysis
analyse p = do
  let ranges = functionRanges p
      entries = entryFunctions p
      fns = Map.fromList [(fnId f, f) | f <- progFunctions p]
      typeFacts f = [typeRange p t >>= range | (_, t) <- fnParams f]
      initial = Map.fromList [(fnId f, typeFacts f) | f <- progFunctions p, fnId f `Set.member` entries]
      runAll params = do
        rs <- traverse one (Map.toList params)
        pure (Map.unions (map fst rs), concatMap snd rs)
      one (g, ps) = case (Map.lookup g ranges, Map.lookup g fns) of
        (Just r, Just f) -> body p r f ps
        _ -> Left ("unknown function " <> show g)
      fromCalls calls =
        Map.union initial (Map.fromListWith (zipWith joinParam) calls)
      widenParams old new =
        Map.mapWithKey
          ( \g ps -> case (Map.lookup g old, Map.lookup g fns) of
              (Just os, Just f) ->
                [ case (o, n, typeRange p t) of
                    (Just a, Just b, Just tr) -> Just (widenTo tr a b)
                    (Just a, Just b, Nothing) -> Just (join a b)
                    _ -> Nothing
                | (o, n, (_, t)) <- zip3 os ps (fnParams f)
                ]
              _ -> ps
          )
          new
      ascend params k
        | k > 64 = Left "the parameter fixpoint did not converge in 64 rounds"
        | otherwise = do
            (_, calls) <- runAll params
            let joined = Map.unionWith (zipWith joinParam) params (fromCalls calls)
                next = if k >= wideningDelay then widenParams params joined else joined
            if next == params then pure (params, k) else ascend next (k + 1)
      narrow params k
        | k <= (0 :: Int) = pure params
        | otherwise = do
            (_, calls) <- runAll params
            let next = fromCalls calls
            -- only functions still reached keep facts; keep the widened ones if narrowing lost one
            if Map.keysSet next /= Map.keysSet params then pure params else narrow next (k - 1)
  (fixed, rounds) <- ascend initial 0
  narrowed <- narrow fixed 2
  let candidate params = do
        (envs, _) <- runAll params
        pure (Analysis params envs entries rounds)
  a <- candidate narrowed
  case checkFacts p a of
    Right () -> pure a
    Left _ -> candidate fixed

-- | Re-verifies an analysis the way @hc-check sierra-repr@ does: entry points' parameters are
-- their type ranges, every call passes arguments inside the callee's parameter facts, and every
-- fact at a statement follows from every predecessor that reaches it.
checkFacts :: Program -> Analysis -> Either String ()
checkFacts p a = do
  let fns = progFunctions p
  forM_ (Set.toList (anEntries a)) $ \g ->
    unless (Map.member g (anParams a)) (Left ("entry " <> functionName p g <> " has no facts"))
  unless (anEntries a == entryFunctions p) (Left "the entry points are not the program's")
  forM_ fns $ \f -> case Map.lookup (fnId f) (anParams a) of
    Nothing -> pure ()
    Just ps -> do
      when (fnId f `Set.member` anEntries a) $
        forM_ (zip ps (fnParams f)) $ \(x, (_, t)) -> case x of
          Just fx | Just tr <- typeRange p t, Just tf <- range tr, not (leq tf fx) ->
            Left ("entry " <> functionName p (fnId f) <> " assumes a parameter fact")
          Just _ | isNothing (typeRange p t) -> Left "entry parameter fact on a non-integer"
          _ -> pure ()
      let env0 = Map.fromList [(v, x) | ((v, _), Just x) <- zip (fnParams f) ps]
      implied (functionName p (fnId f) <> " entry") env0 (Map.lookup (fnEntry f) (anEnv a))
  forM_ (Map.toList (anEnv a)) $ \(i, env) -> case statementAt p i of
    Just (Invoke inv@(Invocation l as bs)) -> do
      let outs = transfer p env inv
      forM_ (zip bs outs) $ \(b, Outcome o) -> case o of
        Nothing -> pure ()
        Just rs -> implied ("edge " <> show i) (apply env as b rs) (Map.lookup (target i b) (anEnv a))
      case libfuncLong p l of
        Just (LongId "function_call" [ArgUserFunc g]) -> do
          let callee = [f | f <- fns, fnId f == g]
          ps <- maybe (Left ("call to unreached " <> show g)) Right (Map.lookup g (anParams a))
          forM_ callee $ \cf ->
            forM_ (zip3 as ps (fnParamTypes cf)) $ \(v, x, t) -> case x of
              Nothing -> pure ()
              Just fx -> case maybe (typeRange p t >>= range) Just (Map.lookup v env) of
                Just fv | leq fv fx -> pure ()
                _ -> Left ("statement " <> show i <> ": argument outside the callee's parameter fact")
        _ -> pure ()
    _ -> pure ()
  where
    -- every fact listed at the target must hold for the incoming state
    implied what incoming = \case
      Nothing -> Left (what <> " reaches a statement the facts call unreachable")
      Just listed ->
        forM_ (Map.toList listed) $ \(v, fx) -> case Map.lookup v incoming of
          Just fi | leq fi fx -> pure ()
          _ -> Left (what <> ": fact on " <> show v <> " does not follow")
