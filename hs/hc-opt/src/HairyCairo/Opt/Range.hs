{-# LANGUAGE OverloadedStrings #-}

-- | Rule family O1-RANGE: range-fact propagation that removes range checks on values with proven
-- bounds (07 addendum A.2, A.4 "check-to-bounded", path S used off-chain).
--
-- Facts are carried in Sierra's own types. A value whose range is known is retyped to
-- @BoundedInt<lo, hi>@ by rewriting its producer into a libfunc that yields that type
-- (@const_as_immediate@ of a @BoundedInt@ constant, @bounded_int_mul@ for products,
-- @bounded_int_div_rem@ for division by a constant, or dropping a widening @upcast@). A checked
-- operation whose success the operand types prove is then replaced by its unchecked form, and
-- its failure branch is removed as dead code:
--
-- * @downcast<F, T>@ with an operand range inside @T@: a @rename@ (no range check);
-- * @uN_overflowing_add@ / @_sub@ that cannot wrap: @bounded_int_add@ / @_sub@ (no range check);
-- * @u128_guarantee_mul@ + @u128_mul_guarantee_verify@ + the high-limb zero test, when the
--   product of the operand ranges is below 2^128: @bounded_int_mul@ (no range checks, no limbs).
--
-- Function parameters are narrowed interprocedurally when every call site, including the
-- function's own recursive calls, passes a value of a narrower type: an inductive invariant
-- found by optimistic iteration and then validated. The entry point's parameters (the program's
-- opaque inputs, ADR 0009 decision 3) are never narrowed. A narrowing is kept only if it lets its
-- function discharge more checks.
--
-- A narrowed value reaches every consumer that is not rewritten through a free
-- @upcast<BoundedInt<..>, T>@, and is widened back before every merge. Upstream's Sierra type
-- checker re-checks every type, so a wrong fact gives a program the oracle rejects; what a
-- checker must still establish is that each rewrite preserves Sierra semantics
-- (@OBL-O1-RANGE@, UNCHECKED: no checker entry yet).
module HairyCairo.Opt.Range
  ( RangeOutcome (..)
  , Rng
  , rangePass
  ) where

import Control.Monad (foldM, unless, when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT, runExceptT, throwE)
import Control.Monad.Trans.State.Strict (State, get, modify', put, runState)
import Data.Aeson (object, (.=))
import Data.Maybe (fromMaybe, isJust)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HairyCairo.Opt.Certificate (Obligation (..))
import HairyCairo.Opt.Sierra
import HairyCairo.Sierra.Program

-- | A closed integer interval.
type Rng = (Integer, Integer)

-- | What the range pass did in one function.
data RangeOutcome = RangeOutcome
  { roFunction :: !String
  , roObligations :: ![Obligation]
  , roNotes :: ![String]
  }
  deriving stock (Eq, Show)

-- | Narrowed parameters: function -> parameter position -> range.
type Plan = Map.Map FunctionId (Map.Map Int Rng)

-- | Narrowed live variables: original type and current (narrower) type.
type Env = Map.Map VarId (TypeId, TypeId)

type M = ExceptT String (State Program)

-- | One call site argument for an integer parameter: its proved range.
type CallArg = ((FunctionId, Int), Rng)

-- | One function's rewrite.
data Rewritten = Rewritten
  { rwBody :: !Body
  , rwDischarged :: !Int
  , rwObligations :: ![Obligation]
  , rwCallArgs :: ![CallArg]
  , rwChanged :: !Bool
  , rwFailed :: !Bool
  }

-- | The rewrite of one statement.
data Res = Res
  { rStmts :: ![Statement]
  , rTargets :: ![(Int, Env)]
  -- ^ successor statements (old local indices) with the environment on that edge
  , rSkip :: ![Int]
  , rObligations :: ![Obligation]
  , rCalls :: ![CallArg]
  }

uintBits :: String -> Maybe Integer
uintBits = \case
  "u8" -> Just 8
  "u16" -> Just 16
  "u32" -> Just 32
  "u64" -> Just 64
  "u128" -> Just 128
  _ -> Nothing

-- | The value range of an unsigned or BoundedInt type.
rangeOf :: Program -> TypeId -> Maybe Rng
rangeOf p t = case typeLong p t of
  Just (LongId g []) | Just b <- uintBits g -> Just (0, 2 ^ b - 1)
  Just (LongId "BoundedInt" [ArgValue a, ArgValue b]) -> Just (a, b)
  _ -> Nothing

-- | The divisor of a @NonZero<BoundedInt<c, c>>@ declared by this pass.
nonZeroConst :: Program -> TypeId -> Maybe Integer
nonZeroConst p t = case typeLong p t of
  Just (LongId "NonZero" [ArgType i])
    | Just (LongId "BoundedInt" [ArgValue a, ArgValue b]) <- typeLong p i
    , a == b ->
        Just a
  _ -> Nothing

uintType :: Program -> Integer -> Maybe TypeId
uintType p bits = findType p (LongId ("u" <> show bits) [])

valueInfo, constInfo :: TypeInfo
valueInfo = TypeInfo True True True False
constInfo = TypeInfo False False False False

declare :: LongId -> TypeInfo -> M TypeId
declare long ti = lift $ do
  p <- get
  let (p', t) = ensureType long ti p
  put p'
  pure t

bounded :: Rng -> M TypeId
bounded (lo, hi) = declare (LongId "BoundedInt" [ArgValue lo, ArgValue hi]) valueInfo

libfunc :: String -> [GenericArg] -> M LibfuncId
libfunc g as = lift $ do
  p <- get
  let (p', l) = ensureLibfunc (LongId g as) p
  put p'
  pure l

simple :: LibfuncId -> [VarId] -> [VarId] -> Statement
simple l as rs = Invoke (Invocation l as [BranchInfo Fallthrough rs])

succs :: Int -> Statement -> [Int]
succs i = \case
  Return _ -> []
  Invoke (Invocation _ _ bs) -> [nextStatement i (biTarget b) | b <- bs]

-- | @u32_overflowing_add@ -> @Just 32@ for the suffix @_overflowing_add@.
uintOp :: String -> String -> Maybe Integer
uintOp suffix g =
  let k = length g - length suffix
   in if k > 1 && drop k g == suffix then uintBits (take k g) else Nothing

-- | Applies O1-RANGE to the whole program.
rangePass :: Program -> Either String (Program, [RangeOutcome])
rangePass p0 = do
  bodies <- splitBodies p0
  let fnIds = [fnId (bodyFunction b) | b <- bodies]
      calledFns =
        Set.fromList
          [ g
          | b <- bodies
          , Invoke (Invocation l _ _) <- bodyStatements b
          , Just (LongId "function_call" [ArgUserFunc g]) <- [libfuncLong p0 l]
          ]
      entryFns = Set.fromList fnIds `Set.difference` calledFns
      analyse plan = fst (runAll p0 bodies plan)
      joined plan =
        Map.fromListWith (\(a, b) (c, d) -> (min a c, max b d)) [kr | r <- analyse plan, kr <- rwCallArgs r]
      paramRange f j = case [b | b <- bodies, fnId (bodyFunction b) == f] of
        b : _ -> case drop j (fnParams (bodyFunction b)) of
          (_, t) : _ -> rangeOf p0 t
          [] -> Nothing
        [] -> Nothing
      narrower f j (lo, hi) = case paramRange f j of
        Just (l0, h0) -> (lo, hi) /= (l0, h0) && lo >= l0 && hi <= h0
        Nothing -> False
      settle plan n
        | n <= (0 :: Int) = plan
        | otherwise =
            let plan' =
                  Map.fromListWith
                    Map.union
                    [ (f, Map.singleton j r)
                    | ((f, j), r) <- Map.toList (joined plan)
                    , not (f `Set.member` entryFns)
                    , narrower f j r
                    ]
             in if plan' == plan then plan else settle plan' (n - 1)
      without f j = Map.filter (not . Map.null) . Map.adjust (Map.delete j) f
      discharges plan f = sum [rwDischarged r | (b, r) <- zip bodies (analyse plan), fnId (bodyFunction b) == f]
      profitable plan =
        foldr
          (\(f, j) acc -> if discharges acc f > discharges (without f j acc) f then acc else without f j acc)
          plan
          [(f, j) | (f, ps) <- Map.toList plan, j <- Map.keys ps]
      validate plan n
        | n <= (0 :: Int) = Map.empty
        | otherwise =
            let js = joined plan
                failed = Set.fromList [fnId (bodyFunction b) | (b, r) <- zip bodies (analyse plan), rwFailed r]
                bad =
                  [ (f, j) | (f, ps) <- Map.toList plan, f `Set.member` failed, j <- Map.keys ps ]
                    <> [ (f, j)
                  | (f, ps) <- Map.toList plan
                  , (j, (lo, hi)) <- Map.toList ps
                  , case Map.lookup (f, j) js of
                      Just (l, h) -> l < lo || h > hi
                      Nothing -> True
                  ]
             in if null bad then plan else validate (foldr (uncurry without) plan bad) (n - 1)
      plan2 = validate (profitable (settle Map.empty 8)) 8
      (rewritten, p1) = runAll p0 bodies plan2
      paramObligations f =
        [ Obligation
            "OBL-O1-RANGE"
            "O1-RANGE/parameter-invariant"
            (functionName p0 f)
            (object ["param" .= j, "range" .= [lo, hi], "call_sites_join" .= fmap (\(a, b) -> [a, b]) (Map.lookup (f, j) (joined plan2))])
        | Just ps <- [Map.lookup f plan2]
        , (j, (lo, hi)) <- Map.toList ps
        ]
      outcomes =
        [ RangeOutcome
            (functionName p0 f)
            (paramObligations f <> map (\o -> o {oblFunction = functionName p0 f}) (rwObligations r))
            ["discharged " <> show (rwDischarged r) <> " checks"]
        | (b, r) <- zip bodies rewritten
        , rwChanged r
        , let f = fnId (bodyFunction b)
        ]
      final = [if rwChanged r then rwBody r else b | (b, r) <- zip bodies rewritten]
  pure (if any rwChanged rewritten then assemble p1 final else p0, outcomes)

runAll :: Program -> [Body] -> Plan -> ([Rewritten], Program)
runAll p0 bodies plan =
  let (_, p1) = runState (runExceptT (mapM_ (retypeSignature plan) bodies)) p0
      go (acc, p) b = case runState (runExceptT (rewriteBody p0 plan b)) p of
        (Left _, _) -> (acc <> [Rewritten b 0 [] (plainCalls b) False True], p)
        (Right r, p') -> (acc <> [r], p')
      plainCalls b =
        [ ((g, j), r)
        | Invoke (Invocation l as _) <- bodyStatements b
        , Just (LongId "function_call" [ArgUserFunc g]) <- [libfuncLong p0 l]
        , fn <- progFunctions p0
        , fnId fn == g
        , (j, _, (_, t)) <- zip3 [0 ..] as (fnParams fn)
        , Just r <- [rangeOf p0 t]
        ]
   in foldl go ([], p1) bodies

retypeSignature :: Plan -> Body -> M ()
retypeSignature plan b = case Map.lookup (fnId (bodyFunction b)) plan of
  Nothing -> pure ()
  Just ps -> do
    newTypes <- mapM (\(j, r) -> (,) j <$> bounded r) (Map.toList ps)
    let f = bodyFunction b
        change j t = fromMaybe t (lookup j newTypes)
        f' =
          f
            { fnParamTypes = zipWith change [0 ..] (fnParamTypes f)
            , fnParams = [(v, change j t) | (j, (v, t)) <- zip [0 ..] (fnParams f)]
            }
    lift (modify' (\p -> p {progFunctions = [if fnId g == fnId f then f' else g | g <- progFunctions p]}))

data St = St
  { stOut :: !(Map.Map Int [Statement])
  , stEnvIn :: !(Map.Map Int Env)
  , stSkip :: !(Set.Set Int)
  , stObligations :: ![Obligation]
  , stCalls :: ![CallArg]
  }

rewriteBody :: Program -> Plan -> Body -> M Rewritten
rewriteBody p0 plan (Body f0 ss) = do
  p <- lift get
  let f = case [g | g <- progFunctions p, fnId g == fnId f0] of
        g : _ -> g
        [] -> f0
      env0 = Map.fromList [(v, (t0, t1)) | ((v, t0), (_, t1)) <- zip (fnParams f0) (fnParams f), t0 /= t1]
      n = length ss
      preds = Map.fromListWith (+) [(t, 1 :: Int) | (i, s) <- zip [0 ..] ss, t <- succs i s]
      isMerge t = Map.findWithDefault 0 t preds >= 2
  st <- foldM (step p0 plan ss isMerge) (St Map.empty (Map.singleton 0 env0) Set.empty [] []) [0 .. n - 1]
  let segs = Map.toList (stOut st)
      starts = Map.fromList (zip (map fst segs) (scanl (+) 0 (map (length . snd) segs)))
      total = sum (map (length . snd) segs)
      resolve t = maybe total snd (Map.lookupGE t starts)
      retarget = \case
        Invoke (Invocation l as bs) ->
          Invoke (Invocation l as [b {biTarget = case biTarget b of Fallthrough -> Fallthrough; ToStatement t -> ToStatement (resolve t)} | b <- bs])
        r -> r
      discharged = length (stObligations st)
      callsNarrowed = or [Map.member g plan | Invoke (Invocation l _ _) <- ss, Just (LongId "function_call" [ArgUserFunc g]) <- [libfuncLong p0 l]]
  pure
    Rewritten
      { rwBody = Body f (concatMap (map retarget . snd) segs)
      , rwDischarged = discharged
      , rwObligations = reverse (stObligations st)
      , rwCallArgs = stCalls st
      , rwChanged = discharged > 0 || f /= f0 || callsNarrowed
      , rwFailed = False
      }

-- | Processes statement @i@; all its predecessors come first (upstream's bodies branch forward).
step :: Program -> Plan -> [Statement] -> (Int -> Bool) -> St -> Int -> M St
step p0 plan ss isMerge st i
  | i `Set.member` stSkip st = pure st
  | otherwise = case Map.lookup i (stEnvIn st) of
      Nothing -> pure st -- unreachable once a check is discharged
      Just env -> do
        r <- statement p0 plan ss i env
        -- Widen narrowed values before a merge, so every incoming edge agrees on types. Only
        -- single-successor statements reach a merge (multi-branch targets are unique aligns).
        let s = ss !! i
            toMerge = [e | (t, e) <- rTargets r, isMerge t, not (Map.null e)]
        demote <- case toMerge of
          e : _ -> mapM widen (Map.toList e)
          [] -> pure []
        let stmts = case s of
              Invoke (Invocation _ _ [BranchInfo (ToStatement _) _]) -> demote <> rStmts r
              _ -> rStmts r <> demote
            edges = [(t, if isMerge t then Map.empty else e) | (t, e) <- rTargets r]
        pure
          st
            { stOut = Map.insert i stmts (stOut st)
            , stEnvIn = foldl (\m (t, e) -> Map.insertWith (\_ old -> old) t e m) (stEnvIn st) edges
            , stSkip = stSkip st <> Set.fromList (rSkip r)
            , stObligations = reverse (rObligations r) <> stObligations st
            , stCalls = rCalls r <> stCalls st
            }
  where
    widen (v, (orig, cur)) = do
      l <- libfunc "upcast" [ArgType cur, ArgType orig]
      pure (simple l [v] [v])

statement :: Program -> Plan -> [Statement] -> Int -> Env -> M Res
statement p0 plan ss i env = case ss !! i of
  Return vs -> do
    up <- coerce env [(v, o) | v <- vs, Just (o, _) <- [Map.lookup v env]]
    pure (Res (up <> [Return vs]) [] [] [] [])
  Invoke inv -> do
    d <- discharge p0 ss i env inv
    case d of
      Just r -> pure r
      Nothing -> do
        q <- retype p0 i env inv
        maybe (keep p0 plan i env inv) pure q

-- | Coerces narrowed arguments to the types a consumer expects (a free @upcast@ each).
coerce :: Env -> [(VarId, TypeId)] -> M [Statement]
coerce env wanted = concat <$> mapM one wanted
  where
    one (v, want) = case Map.lookup v env of
      Just (_, cur) | cur /= want -> do
        l <- libfunc "upcast" [ArgType cur, ArgType want]
        pure [simple l [v] [v]]
      _ -> pure []

-- | A statement that is not rewritten: its narrowed arguments are widened back.
keep :: Program -> Plan -> Int -> Env -> Invocation -> M Res
keep p0 plan i env inv@(Invocation l as bs) = do
  p <- lift get
  let consumed = foldr Map.delete env as
      targets = [(nextStatement i (biTarget b), consumed) | b <- bs]
  case libfuncLong p0 l of
    Just (LongId "function_call" [ArgUserFunc g]) -> do
      let params = head' [fnParams fn | fn <- progFunctions p, fnId fn == g]
          origParams = head' [fnParams fn | fn <- progFunctions p0, fnId fn == g]
          narrowed = Map.findWithDefault Map.empty g plan
          calls =
            [ ((g, j), r)
            | (j, v, (_, t0)) <- zip3 [0 ..] as origParams
            , Just r <- [maybe (rangeOf p0 t0) (rangeOf p . snd) (Map.lookup v env)]
            ]
      unless (and [Map.member v env | (j, v) <- zip [0 ..] as, Map.member j narrowed]) $
        throwE "a narrowed parameter receives an argument without a proved range"
      up <- coerce env [(v, t) | (v, (_, t)) <- zip as params, Map.member v env]
      pure (Res (up <> [Invoke inv]) targets [] [] calls)
    _ -> do
      when (any (\v -> maybe False (isJust . nonZeroConst p . snd) (Map.lookup v env)) as) $
        throwE "a narrowed NonZero constant reaches a consumer that cannot take it"
      up <- coerce env [(v, o) | v <- as, Just (o, _) <- [Map.lookup v env]]
      pure (Res (up <> [Invoke inv]) targets [] [] [])
  where
    head' = \case
      x : _ -> x
      [] -> []

-- | Producers retyped to carry their range in the type (no cost change).
retype :: Program -> Int -> Env -> Invocation -> M (Maybe Res)
retype p0 i env (Invocation l as bs) = do
  p <- lift get
  let consumed = foldr Map.delete env as
      cur v = snd <$> Map.lookup v env
      rng v t = maybe (rangeOf p0 t) (rangeOf p) (cur v)
      ty v t = fromMaybe t (cur v)
      next = nextStatement i Fallthrough
      one stmt r o c = pure (Just (Res [stmt] [(next, Map.insert r (o, c) consumed)] [] [] []))
      isUint t = case typeLong p0 t of
        Just (LongId g []) -> isJust (uintBits g)
        _ -> False
  case (libfuncLong p0 l, as, bs) of
    -- Integer constants carry their value in the type.
    (Just (LongId "const_as_immediate" [ArgType c]), [], [BranchInfo Fallthrough [r]])
      | Just (LongId "Const" [ArgType t, ArgValue v]) <- typeLong p0 c
      , isUint t -> do
          bt <- bounded (v, v)
          ct <- declare (LongId "Const" [ArgType bt, ArgValue v]) constInfo
          l' <- libfunc "const_as_immediate" [ArgType ct]
          one (simple l' [] [r]) r t bt
      | Just (LongId "Const" [ArgType nz, ArgType inner]) <- typeLong p0 c
      , Just (LongId "NonZero" [ArgType t]) <- typeLong p0 nz
      , isUint t
      , Just (LongId "Const" [ArgType t', ArgValue v]) <- typeLong p0 inner
      , t' == t
      , v > 0 -> do
          bt <- bounded (v, v)
          bnz <- declare (LongId "NonZero" [ArgType bt]) valueInfo
          bc <- declare (LongId "Const" [ArgType bt, ArgValue v]) constInfo
          ct <- declare (LongId "Const" [ArgType bnz, ArgType bc]) constInfo
          l' <- libfunc "const_as_immediate" [ArgType ct]
          one (simple l' [] [r]) r nz bnz
    -- Plumbing follows the narrowed type.
    (Just (LongId g [ArgType _]), [v], _)
      | g `elem` ["store_temp", "rename", "dup", "drop"]
      , Just (o, c) <- Map.lookup v env -> do
          l' <- libfunc g [ArgType c]
          let targets = [(nextStatement i (biTarget b), foldr (\r e -> Map.insert r (o, c) e) consumed (biResults b)) | b <- bs]
          pure (Just (Res [Invoke (Invocation l' as bs)] targets [] [] []))
    -- A widening cast keeps the narrower type instead.
    (Just (LongId "upcast" [ArgType from, ArgType to]), [v], [BranchInfo Fallthrough [r]])
      | isJust (rangeOf p0 to)
      , isJust (rangeOf p0 from) -> do
          l' <- libfunc "rename" [ArgType (ty v from)]
          one (simple l' [v] [r]) r to (ty v from)
    -- Products of narrowed operands.
    (Just (LongId g []), [a, b], [BranchInfo Fallthrough [r]])
      | Just bits <- uintOp "_wide_mul" g
      , Map.member a env || Map.member b env
      , Just t <- uintType p0 bits
      , Just wide <- uintType p0 (2 * bits)
      , Just (la, ha) <- rng a t
      , Just (lb, hb) <- rng b t -> do
          bt <- bounded (la * lb, ha * hb)
          l' <- libfunc "bounded_int_mul" [ArgType (ty a t), ArgType (ty b t)]
          one (simple l' [a, b] [r]) r wide bt
    -- Division by a constant: the remainder is below the divisor.
    (Just (LongId g []), [rc, a, d], [BranchInfo Fallthrough [rc', q, r]])
      | Just bits <- uintOp "_safe_divmod" g
      , bits <= 64
      , Just t <- uintType p0 bits
      , Just dv <- cur d >>= nonZeroConst p
      , Just (la, ha) <- rng a t -> do
          dt <- bounded (dv, dv)
          qt <- bounded (la `div` dv, ha `div` dv)
          rt <- bounded (0, dv - 1)
          l' <- libfunc "bounded_int_div_rem" [ArgType (ty a t), ArgType dt]
          let e = Map.insert q (t, qt) (Map.insert r (t, rt) consumed)
          pure (Just (Res [Invoke (Invocation l' [rc, a, d] [BranchInfo Fallthrough [rc', q, r]])] [(next, e)] [] [] []))
    _ -> pure Nothing

-- | Checked operations whose success the operand types prove.
discharge :: Program -> [Statement] -> Int -> Env -> Invocation -> M (Maybe Res)
discharge p0 ss i env (Invocation l as bs) = do
  p <- lift get
  let consumed = foldr Map.delete env as
      cur v = snd <$> Map.lookup v env
      rng v t = maybe (rangeOf p0 t) (rangeOf p) (cur v)
      ty v t = fromMaybe t (cur v)
      rcType = findType p0 (LongId "RangeCheck" [])
      inv k = case drop k ss of
        Invoke x : _ -> Just x
        _ -> Nothing
      generic' x = libfuncGeneric p0 (invLibfunc x)
      alignAt k = case inv k of
        Just x@(Invocation _ [] [BranchInfo Fallthrough []]) -> generic' x == "branch_align"
        _ -> False
      -- The success branch now falls through; its branch_align goes.
      afterAlign k = if alignAt k then (k + 1, [k]) else (k, [])
      obligation rule operands extra =
        Obligation
          "OBL-O1-RANGE"
          rule
          ""
          ( object
              [ "statement" .= i
              , "operands" .= [object ["var" .= n, "range" .= [lo, hi]] | (VarId n, (lo, hi)) <- operands]
              , "fact" .= extra
              , "carrier" .= ("Sierra BoundedInt types, re-checked by the upstream type checker" :: String)
              ]
          )
  case (libfuncLong p0 l, as, bs) of
    (Just (LongId "downcast" [ArgType from, ArgType to]), [rc, v], [BranchInfo Fallthrough [rc', r], _])
      | Map.member v env
      , Just (lv, hv) <- rng v from
      , Just (lt, ht) <- rangeOf p0 to
      , lv >= lt && hv <= ht
      , Just rct <- rcType -> do
          lr <- libfunc "rename" [ArgType rct]
          lv' <- libfunc "rename" [ArgType (ty v from)]
          let (next, skip) = afterAlign (i + 1)
              e = Map.insert r (to, ty v from) consumed
          pure . Just $
            Res
              [simple lr [rc] [rc'], simple lv' [v] [r]]
              [(next, e)]
              skip
              [obligation "O1-RANGE/downcast-in-range" [(v, (lv, hv))] (object ["target_range" .= [lt, ht]])]
              []
    (Just (LongId g []), [rc, a, b], [BranchInfo Fallthrough [rc', s], _])
      | Just (bits, op) <- addSub g
      , Map.member a env || Map.member b env
      , Just t <- uintType p0 bits
      , Just (la, ha) <- rng a t
      , Just (lb, hb) <- rng b t
      , let (lo, hi) = if op == "add" then (la + lb, ha + hb) else (la - hb, ha - lb)
      , lo >= 0 && hi <= 2 ^ bits - 1
      , Just rct <- rcType -> do
          bt <- bounded (lo, hi)
          lr <- libfunc "rename" [ArgType rct]
          lop <- libfunc ("bounded_int_" <> op) [ArgType (ty a t), ArgType (ty b t)]
          ls <- libfunc "store_temp" [ArgType bt]
          let (next, skip) = afterAlign (i + 1)
              e = Map.insert s (t, bt) consumed
          pure . Just $
            Res
              -- The checked op left a cell; the bounded op is deferred, so store it.
              [simple lr [rc] [rc'], simple lop [a, b] [s], simple ls [s] [s]]
              [(next, e)]
              skip
              [obligation ("O1-RANGE/" <> g <> "-cannot-wrap") [(a, (la, ha)), (b, (lb, hb))] (object ["result_range" .= [lo, hi], "type_range" .= [0, 2 ^ bits - 1 :: Integer]])]
              []
    -- u128_guarantee_mul a b -> (hi, lo, g); u128_mul_guarantee_verify rc g -> rc';
    -- u128_to_felt252 hi -> h; felt252_is_zero h { fallthrough(); overflow }
    (Just (LongId "u128_guarantee_mul" []), [a, b], [BranchInfo Fallthrough [hiV, loV, g]])
      | Map.member a env || Map.member b env
      , Just t <- uintType p0 128
      , Just (la, ha) <- rng a t
      , Just (lb, hb) <- rng b t
      , ha * hb <= 2 ^ (128 :: Integer) - 1
      , Just x1@(Invocation _ [rc, g'] [BranchInfo Fallthrough [rc']]) <- inv (i + 1)
      , generic' x1 == "u128_mul_guarantee_verify"
      , g' == g
      , Just x2@(Invocation _ [hiV'] [BranchInfo Fallthrough [h]]) <- inv (i + 2)
      , generic' x2 == "u128_to_felt252"
      , hiV' == hiV
      , Just x3@(Invocation _ [h'] [BranchInfo Fallthrough [], _]) <- inv (i + 3)
      , generic' x3 == "felt252_is_zero"
      , h' == h
      , not (Map.member rc env)
      , Just rct <- rcType -> do
          bt <- bounded (la * lb, ha * hb)
          lr <- libfunc "rename" [ArgType rct]
          lm <- libfunc "bounded_int_mul" [ArgType (ty a t), ArgType (ty b t)]
          ls <- libfunc "store_temp" [ArgType bt]
          let (next, skip) = afterAlign (i + 4)
              e = Map.insert loV (t, bt) consumed
          pure . Just $
            Res
              [simple lr [rc] [rc'], simple lm [a, b] [loV], simple ls [loV] [loV]]
              [(next, e)]
              ([i + 1, i + 2, i + 3] <> skip)
              [obligation "O1-RANGE/u128-mul-high-limb-zero" [(a, (la, ha)), (b, (lb, hb))] (object ["product_range" .= [la * lb, ha * hb], "limit" .= (2 ^ (128 :: Integer) - 1 :: Integer)])]
              []
    _ -> pure Nothing
  where
    addSub g = case uintOp "_overflowing_add" g of
      Just b -> Just (b, "add" :: String)
      Nothing -> (\b -> (b, "sub")) <$> uintOp "_overflowing_sub" g
