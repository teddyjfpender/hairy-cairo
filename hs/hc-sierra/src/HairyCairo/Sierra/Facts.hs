{-# LANGUAGE OverloadedStrings #-}

-- | Value ranges, collection lengths and recursion limits of a Sierra
-- program, as a side document (docs/spec/19-facts.md). The document is
-- untrusted. 'checkFacts' replays every claim in one pass over the program
-- without searching, and a consumer has to do the same or better before it
-- relies on a claim. 'inferFacts' is only a way to find claims.
module HairyCairo.Sierra.Facts
  ( Value (..), Origin (..), Loop (..), FunctionFacts (..), Facts (..)
  , inferFacts, checkFacts, factsDocument, readFacts, factsFormat
  ) where

import Control.Monad (foldM, unless, when)
import Data.Aeson (object, withObject, (.:), (.:?), (.=))
import qualified Data.Aeson as Aeson
import Data.Aeson.Types (Parser, parseEither)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.List (find, foldl', sortOn)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes, fromMaybe, isNothing)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry

-- | An abstract value. The bounds of an integer are inclusive, with field
-- elements in @[0,p)@. For an array they bound its length and for an integer
-- range the number of values left. A box or snapshot has the facts of its
-- content. A missing variant cannot occur.
data Value
  = Unknown
  | Bounds Integer (Maybe Integer) (Maybe Origin)
  | Fields [Value]
  | Variants [Maybe Value]
  deriving stock (Eq, Show)

-- | The value minus the entry value of a parameter's leaf lies in a range.
data Origin = Origin
  { originParam :: Int
  , originPath :: [Int]
  , originLow :: Integer
  , originHigh :: Integer
  }
  deriving stock (Eq, Show)

-- | Every direct self call moves this leaf of a parameter by an amount in
-- the given range, which excludes zero. With a falling leaf, @v@ above its
-- lower bound, at most @v / -high@ further self calls can nest. A rising one
-- is the mirror image. The limit bounds this for all values, if it is finite.
data Loop = Loop
  { loopParam :: Int
  , loopPath :: [Int]
  , loopStep :: (Integer,Integer)
  , loopLimit :: Maybe Integer
  }
  deriving stock (Eq, Show)

data FunctionFacts = FunctionFacts
  { factParams :: [Value]
  -- ^ Hold on every call. Entry functions can claim no more than the types.
  , factReturns :: Maybe [Value]
  -- ^ 'Nothing' if the function never returns.
  , factJoins :: Map Int (Map VarId Value)
  -- ^ Hold before statements with several predecessors.
  , factLoop :: Maybe Loop
  }
  deriving stock (Eq, Show)

-- | Entry functions take any argument of their type. Every function that can
-- be called from outside the program must be listed. A function without facts
-- is never called.
data Facts = Facts
  { factEntries :: Set FunctionId
  , factFunctions :: Map FunctionId FunctionFacts
  }
  deriving stock (Eq, Show)

-- * Lattice

implies :: Value -> Value -> Bool
implies _ Unknown = True
implies (Bounds a b o) (Bounds a' b' o') = a >= a' && atMost b b' && maybe True within o'
  where
    atMost _ Nothing = True
    atMost x (Just y) = maybe False (<= y) x
    within (Origin i p lo hi) = case o of
      Just (Origin j q lo' hi') -> i == j && p == q && lo <= lo' && hi' <= hi
      Nothing -> False
implies (Fields xs) (Fields ys) = length xs == length ys && and (zipWith implies xs ys)
implies (Variants xs) (Variants ys) = length xs == length ys && and (zipWith arm xs ys)
  where
    arm Nothing _ = True
    arm (Just x) y = maybe False (implies x) y
implies _ _ = False

join :: Value -> Value -> Value
join (Bounds a b o) (Bounds c d q) = Bounds (min a c) (max <$> b <*> d) (o >>= \x -> q >>= hull x)
  where hull (Origin i p l h) (Origin j r l' h') | i == j && p == r = Just (Origin i p (min l l') (max h h'))
        hull _ _ = Nothing
join (Fields xs) (Fields ys) | length xs == length ys = Fields (zipWith join xs ys)
join (Variants xs) (Variants ys) | length xs == length ys = Variants (zipWith arm xs ys)
  where arm (Just x) (Just y) = Just (join x y)
        arm Nothing y = y
        arm x Nothing = x
join _ _ = Unknown

-- | Combine two facts that hold together. An empty result is 'Nothing'.
meet :: Value -> Value -> Maybe Value
meet Unknown y = Just y
meet x Unknown = Just x
meet (Bounds a b o) (Bounds c d q)
  | maybe False (< lo) hi = Nothing
  | otherwise = Just (Bounds lo hi (maybe q Just o))
  where lo = max a c
        hi = case (b,d) of (Just x,Just y) -> Just (min x y); (Nothing,y) -> y; (x,Nothing) -> x
meet (Fields xs) (Fields ys) | length xs == length ys = Fields <$> sequence (zipWith meet xs ys)
meet x _ = Just x

-- | Jump to the next constant of the program, so that ranges stabilize.
widen :: [Integer] -> Value -> Value -> Value
widen limits (Bounds a b _) (Bounds c d o) = Bounds lo hi o
  where lo = if c < a then maximum ((-(2 ^ (300 :: Int))) : filter (<= c) limits) else a
        hi = case (b,d) of
          (Just x,Just y) | y <= x -> Just x
                          | otherwise -> find (>= y) limits
          _ -> Nothing
widen limits (Fields xs) (Fields ys) | length xs == length ys = Fields (zipWith (widen limits) xs ys)
widen limits (Variants xs) (Variants ys) | length xs == length ys = Variants (zipWith arm xs ys)
  where arm (Just x) (Just y) = Just (widen limits x y)
        arm x y = maybe x Just y
widen _ _ y = y

-- | Name the leaves of a parameter. Payloads of variants have no name.
originate :: Int -> Value -> Value
originate i = go []
  where go path = \case
          Bounds a b _ -> Bounds a b (Just (Origin i (reverse path) 0 0))
          Fields xs -> Fields [go (k:path) x | (k,x) <- zip [0..] xs]
          other -> forget other

forget :: Value -> Value
forget = \case
  Bounds a b _ -> Bounds a b Nothing
  Fields xs -> Fields (map forget xs)
  Variants xs -> Variants (map (fmap forget) xs)
  Unknown -> Unknown

-- | Nested data is described to a fixed depth, so that analysis ends.
cap :: Value -> Value
cap = go (6 :: Int)
  where go 0 = const Unknown
        go n = \case
          Fields xs -> Fields (map (go (n-1)) xs)
          Variants xs -> Variants (map (fmap (go (n-1))) xs)
          other -> other

leafAt :: [Int] -> Value -> Maybe Value
leafAt [] v@Bounds{} = Just v
leafAt (i:path) (Fields xs) | x : _ <- drop i xs = leafAt path x
leafAt _ _ = Nothing

exactly :: Integer -> Value
exactly n = Bounds n (Just n) Nothing

-- | All a type says about its values.
typeFacts :: Registry -> TypeId -> Value
typeFacts reg = go (6 :: Int)
  where
    go depth _ | depth == 0 = Unknown
    go depth t = case teCore <$> lookupType reg t of
      Just TyFelt252 -> between 0 (primeP - 1)
      Just (TySnapshot u) -> go depth u
      Just (TyBox u) -> go (depth - 1) u
      Just (TyNonZero u) -> case go depth u of
        Bounds 0 hi o -> Bounds 1 hi o
        other -> other
      Just (TyArray _) -> Bounds 0 Nothing Nothing
      Just (TyIntRange u) | Just (Range lo hi) <- typeRange reg u -> between 0 (hi - 1 - lo)
      Just (TyStruct us) | length us <= 16 -> Fields (map (go (depth - 1)) us)
      _ | Just (Range lo hi) <- typeRange reg t -> between lo (hi - 1)
      _ -> Unknown
    between lo hi = Bounds lo (Just hi) Nothing

-- * Operations

-- | An output aliases an input or holds a new value.
data Out = Same Int | New Value

-- | One result per branch: what the branch reveals about the inputs, and its
-- outputs. A branch that cannot run is 'Nothing'. An omitted list of outputs
-- says no more than their types.
type Outcome = Maybe ([(Int,Value)], Maybe [Out])

type Returns = FunctionId -> Maybe [Value]

transfer :: Registry -> Returns -> Libfunc -> [Value] -> Maybe [Outcome]
transfer reg returned lf args = case (lfKind lf,args) of
  (KFunctionCall f,_) -> Just [call f]
  (KCouponCall f,_) -> Just [call f]
  (KStoreTemp _,_) -> alias
  (KRename,_) -> alias
  (KUpcast,_) -> alias
  (KUnwrapNonZero,_) -> alias
  (KIntoBox _,_) -> alias
  (KLocalIntoBox,_) -> alias
  (KUnbox,_) -> alias
  (KDup,_) -> outs [Same 0,Same 0]
  (KSnapshotTake,_) -> outs [Same 0,Same 0]
  (KStoreLocal _,_) -> outs [Same 1]
  (KConstAsImmediate t,_) -> outs [New (constant t)]
  (KConstAsBox _ t,_) -> outs [New (constant t)]
  (KUintConst n,_) -> outs [New (exactly n)]
  (KFeltConst n,_) -> outs [New (exactly (n `mod` primeP))]
  (KStructConstruct,_) | length args <= 16 -> outs [New (Fields args)]
  (KStructDeconstruct _,[Fields xs]) -> outs (map New xs)
  (KStructBoxed _,[Fields xs]) -> outs (map New xs)
  (KEnumInit i n,[x]) | n <= 16 -> outs [New (Variants [if k == i then Just x else Nothing | k <- [0 .. n-1]])]
  (KEnumMatch _,[Variants xs]) -> Just (map arm xs)
  (KEnumMatchV2 _ _,[Variants xs]) -> Just (map arm xs)
  (KEnumBoxed _,[Variants xs]) -> Just (map arm xs)
  (KBoolNot,[Variants [a,b]]) -> outs [New (Variants [b,a])]
  (KUintOverflowingAdd w,[_,a,b]) -> Just [counted [] (a `add` b),counted [] (shift (-(uintLimit w)) (a `add` b))]
  (KUintOverflowingSub w,[_,a,b]) -> Just
    [ counted (ordered 2 1 b a 0) (a `sub` b) >>= nonNegative
    , counted (ordered 1 2 a b 1) (shift (uintLimit w) (a `sub` b)) ]
  (KSintOverflowing op _ _,[_,a,b]) ->
    Just [counted [] (if op == FAdd then a `add` b else a `sub` b),plain,plain]
  (KUintEq,[a,b]) -> Just [reveal [] [],meet (forget a) (forget b) >>= \v -> reveal [(0,v),(1,v)] []]
  (KUintIsZero,[_]) -> Just zero
  (KFeltIsZero,[_]) -> Just zero
  (KUintWideMul,[a,b]) -> outs [New (a `mul` b)]
  (KBoundedIntOp FAdd,[a,b]) -> outs [New (a `add` b)]
  (KBoundedIntOp FSub,[a,b]) -> outs [New (a `sub` b)]
  (KBoundedIntOp FMul,[a,b]) -> outs [New (a `mul` b)]
  (KFeltBinOp op,[a,b]) -> outs [New (field op a b)]
  (KFeltBinOpConst op n,[a]) -> outs [New (field op a (exactly n))]
  (KUintDivmod _,[_,a,b]) -> outs (Same 0 : quotient a b)
  (KBoundedIntDivRem _ _,[_,a,b]) -> outs (Same 0 : quotient a b)
  (KUintSqrt,[_,Bounds lo (Just hi) _]) | lo >= 0 -> outs [Same 0,New (Bounds (root lo) (Just (root hi)) Nothing)]
  (KBoundedIntConstrain n,[_,_]) -> Just
    [reveal [(1,Bounds low (Just (n-1)) Nothing)] [Same 0,Same 1],reveal [(1,Bounds n Nothing Nothing)] [Same 0,Same 1]]
  (KBoundedIntTrim n,[_]) -> Just [reveal [(0,exactly n)] [],reveal [] [Same 0]]
  (KDowncast from (Range lo hi) _ _,[_,_]) | lo >= 0 || not (isFullFelt252Range from) -> Just [reveal [(1,Bounds lo (Just (hi-1)) Nothing)] [Same 0,Same 1],plain]
  (KUintToFelt,[Bounds lo _ _]) | lo >= 0 -> alias
  (KUintTryFromFelt n,[_,_]) -> Just [reveal [(1,Bounds 0 (Just (n-1)) Nothing)] [Same 0,Same 1],plain]
  (KArrayNew,_) -> outs [New (exactly 0)]
  (KArrayAppend _,[a,_]) -> outs [New (shift 1 a)]
  (KArrayLen _,[a]) -> outs [New a]
  (KArrayPopFront _,[a]) -> popped 1 a [New Unknown]
  (KArrayPopBack _,[a]) -> popped 1 a [New Unknown]
  (KArrayMultiPop n _,[_,a]) -> Just
    [ atLeast (toInteger n) a >>= \v -> reveal [] [Same 0,New (shift (-(toInteger n)) v),New Unknown]
    , reveal [] [Same 0,Same 1] ]
  (KArraySlice _,[_,_,_,n]) -> Just [reveal [] [Same 0,New n],plain]
  (KRangeNew,[_,Bounds a b _,Bounds c d _]) -> Just
    [ reveal [] [Same 0,New (Bounds (maybe 0 (\hi -> max 0 (c-hi)) b) (max 0 . subtract a <$> d) Nothing)]
    , plain ]
  (KRangePop,[r]) -> Just
    [ meet r (exactly 0) >> reveal [] []
    , atLeast 1 r >>= \v -> reveal [] [New (shift (-1) v),New Unknown] ]
  _ -> Nothing
  where
    low = -(2 ^ (300 :: Int))
    reveal known xs = Just (known,Just xs)
    plain = Just ([],Nothing)
    outs xs = Just [reveal [] xs]
    alias = outs [Same 0]
    call f = case returned (fnId f) of
      Nothing -> Nothing
      Just vs -> reveal [] (map New vs)
    arm = maybe Nothing (\x -> reveal [] [New x])
    counted known v = reveal known [Same 0,New v]
    zero = [reveal [(0,exactly 0)] [],reveal [(0,Bounds 1 Nothing Nothing) | signless args] [Same 0]]
    signless = \case Bounds lo _ _ : _ -> lo >= 0; _ -> False
    upper = \case Bounds _ hi _ -> hi; _ -> Nothing
    -- The first operand is at least the second plus a gap: record both ways.
    ordered small large x y gap =
      [(large,Bounds (lo + gap) Nothing Nothing) | Bounds lo _ _ <- [x]]
      <> [(small,Bounds low (Just (hi - gap)) Nothing) | Just hi <- [upper y]]
    nonNegative (known,Just [r,New v]) = (\v' -> (known,Just [r,New v'])) <$> atLeast 0 v
    nonNegative other = Just other
    atLeast n v = meet v (Bounds n Nothing Nothing)
    popped n a extra = Just
      [ atLeast n a >>= \v -> reveal [] (New (shift (-n) v) : extra)
      , meet a (Bounds low (Just (n-1)) Nothing) >>= \v -> reveal [] [New v] ]
    constant t = case lookupType reg t of
      Just entry | TyConst inner parts <- teCore entry -> case (typeFacts reg inner,parts) of
        (Bounds lo _ _,_) | Right [n] <- constValues reg t -> exactly (if lo >= 0 then n `mod` primeP else n)
        (Fields fs,_) | length fs == length parts -> Fields [constant u | ArgType u <- parts]
        (other,_) -> other
      _ -> Unknown
    -- A field result keeps its range only if it cannot wrap around.
    field op a b = case op of
      FAdd -> exact (a `add` b)
      FSub -> exact (a `sub` b)
      FMul -> exact (a `mul` b)
      FDiv -> Unknown
    exact v@(Bounds lo (Just hi) _) | lo >= 0 && hi < primeP = v
    exact _ = Unknown
    quotient (Bounds a b _) (Bounds c d _) | a >= 0 && c >= 1 =
      [ New (Bounds (maybe 0 (a `div`) d) ((`div` c) <$> b) Nothing)
      , New (Bounds 0 (case (b,subtract 1 <$> d) of (Just x,Just y) -> Just (min x y); (x,y) -> maybe y Just x) Nothing) ]
    quotient _ _ = [New Unknown,New Unknown]
    root n = go n where go x = let y = (x + n `div` max 1 x) `div` 2 in if x * x <= n then x else go y

add, sub, mul :: Value -> Value -> Value
add x@(Bounds a b o) y@(Bounds c d q) = Bounds (a+c) ((+) <$> b <*> d) (maybe (moved q x) Just (moved o y))
add _ _ = Unknown
sub (Bounds a b o) (Bounds c (Just d) _) = Bounds (a-d) (subtract c <$> b) (moved o (Bounds (-d) (Just (-c)) Nothing))
sub _ _ = Unknown
mul (Bounds a (Just b) _) (Bounds c (Just d) _) =
  let corners = [a*c,a*d,b*c,b*d] in Bounds (minimum corners) (Just (maximum corners)) Nothing
mul _ _ = Unknown

moved :: Maybe Origin -> Value -> Maybe Origin
moved (Just (Origin i p l h)) (Bounds lo (Just hi) _) = Just (Origin i p (l+lo) (h+hi))
moved _ _ = Nothing

shift :: Integer -> Value -> Value
shift n v = v `add` exactly n

-- * Walking a function

-- | Variables point to shared cells, so a comparison of one copy also
-- informs the others.
data Env = Env (Map VarId (Int,TypeId)) (IntMap Value)

data Walk = Walk
  { walkCalls :: [(FunctionId,[Value])]
  , walkReturns :: Maybe [Value]
  , walkJoins :: Map Int (Map VarId Value)
  }

-- | With claims for joins, check that each predecessor establishes them and
-- continue from the claims alone. Without, continue from the join of the
-- predecessors. Either way each statement is visited once.
walk :: Program -> Registry -> Returns -> Maybe (Map Int (Map VarId Value)) -> [Value] -> Function -> Either String Walk
walk prog reg returned claims params fn = go (Map.singleton (fnEntry fn) [entry]) (Walk [] Nothing Map.empty)
  where
    entry = foldl' bind (Env Map.empty IntMap.empty)
      [(v,t,originate i (typed reg t claim)) | (i,(v,t),claim) <- zip3 [0..] (fnParams fn) (params <> repeat Unknown)]
    bind (Env vars store) (v,t,x) =
      let c = maybe 0 ((+ 1) . fst) (IntMap.lookupMax store)
      in Env (Map.insert v (c,t) vars) (IntMap.insert c x store)
    view (Env vars store) = Map.map (\(c,t) -> (t,IntMap.findWithDefault Unknown c store)) vars
    preds = Map.fromListWith (+) (map (,1 :: Int) (concatMap (successors prog) (reachable prog (fnEntry fn))))
    failed pc msg = Left ("statement " <> show pc <> ": " <> msg)
    go pending out = case Map.minViewWithKey pending of
      Nothing -> Right out
      Just ((pc,arrivals),rest) -> do
        (env,out') <- enter pc arrivals out
        case statementAt prog pc of
          Nothing -> failed pc "missing statement"
          Just (Return vs) ->
            let known = view env
                values = [maybe Unknown (forget . snd) (Map.lookup v known) | v <- vs]
            in go rest out' {walkReturns = Just (maybe values (zipWith join values) (walkReturns out'))}
          Just (Invoke inv) -> do
            lf <- maybe (failed pc "undeclared libfunc") pure (lookupLibfunc reg (invLibfunc inv))
            let Env vars store = env
                sig = lfSig lf
                args = [ typed reg t (fromMaybe Unknown (Map.lookup v vars >>= (`IntMap.lookup` store) . fst))
                       | (v,t) <- zip (invArgs inv) (sigParams sig)]
                results = fromMaybe [Just ([],Nothing) | _ <- invBranches inv] (transfer reg returned lf args)
                next = catMaybes (zipWith3 (branch pc env inv args) (invBranches inv) results (sigBranches sig))
                calls = [(fnId f,args) | f <- callee (lfKind lf)]
            when (length results /= length (invBranches inv)) (failed pc "wrong number of branches")
            when (any ((<= pc) . fst) next) (failed pc "backward jump")
            go (foldl' (\m (to,e) -> Map.insertWith (<>) to [e] m) rest next) out' {walkCalls = calls <> walkCalls out'}
    enter pc arrivals out
      | [env] <- arrivals, Map.findWithDefault 0 pc preds <= 1 = pure (env,out)
      | otherwise = do
          let views = map view arrivals
              merged = foldr1 (Map.intersectionWith (\(t,x) (_,y) -> (t,join x y))) views
              -- A claim that repeats the type is not worth stating.
              telling = Map.mapMaybe (\(t,x) -> if typeFacts reg t `implies` x then Nothing else Just x) merged
              rebuild claim = foldl' bind (Env Map.empty IntMap.empty)
                [(v,t,typed reg t (Map.findWithDefault Unknown v claim)) | (v,(t,_)) <- Map.toList merged]
          case claims of
            Nothing -> pure (rebuild telling,out {walkJoins = Map.insert pc telling (walkJoins out)})
            Just table -> do
              let claim = Map.findWithDefault Map.empty pc table
                  holds seen = and [maybe False ((`implies` x) . snd) (Map.lookup v seen) | (v,x) <- Map.toList claim]
              unless (all holds views) (failed pc "a predecessor does not establish the claimed values")
              pure (rebuild claim,out)
    callee = \case KFunctionCall f -> [f]; KCouponCall f -> [f]; KDummyCall f _ -> [f]; _ -> []
    branch pc (Env vars store) inv args target outcome sig = do
      (revealed,results) <- outcome
      -- A branch whose condition contradicts what is known cannot run.
      _ <- sequence [meet x v | (i,v) <- revealed, x : _ <- [drop i args]]
      let cell i = case drop i (invArgs inv) of v : _ -> fst <$> Map.lookup v vars; _ -> Nothing
          refine s (i,v) = case cell i of
            Just c | Just old <- IntMap.lookup c s -> (\new -> IntMap.insert c new s) <$> meet old v
            _ -> Just s
      store' <- foldM refine store revealed
      let live = foldl' (flip Map.delete) vars (invArgs inv)
          kinds = map ovType (brVars sig)
          outs = case results of
            Just xs | length xs == length (biResults target) -> xs
            _ -> New Unknown <$ biResults target
          put env (v,t,New x) = bind env (v,t,typed reg t (cap x))
          put env@(Env known cells) (v,t,Same i) = case cell i of
            Just c | not (negative (IntMap.findWithDefault Unknown c cells) t) ->
              Env (Map.insert v (c,t) known) (IntMap.adjust (typed reg t) c cells)
            _ -> bind env (v,t,typeFacts reg t)
      pure (nextStatement pc (biTarget target),foldl' put (Env live store') (zip3 (biResults target) kinds outs))
    -- A negative integer changes its representative as a field element.
    negative x t = (teCore <$> lookupType reg t) == Just TyFelt252
      && case x of Bounds lo _ _ -> lo < 0; _ -> False

typed :: Registry -> TypeId -> Value -> Value
typed reg t x = let base = typeFacts reg t in fromMaybe base (meet x base)

successors :: Program -> Int -> [Int]
successors prog pc = case statementAt prog pc of
  Just (Invoke inv) -> [nextStatement pc (biTarget b) | b <- invBranches inv]
  _ -> []

reachable :: Program -> Int -> [Int]
reachable prog start = Set.toList (go Set.empty [start])
  where
    go seen [] = seen
    go seen (pc:rest)
      | Set.member pc seen = go seen rest
      | otherwise = go (Set.insert pc seen) (successors prog pc <> rest)

-- * Finding and checking facts

-- | Replay every claim. Acceptance means, by induction over the steps of a
-- run that starts in an entry function, that all of them hold.
checkFacts :: Program -> Facts -> Either String ()
checkFacts prog (Facts entries facts) = do
  reg <- either (Left . show) Right (buildRegistry prog)
  let declared = Map.fromList [(fnId f,f) | f <- progFunctions prog]
      returned f = Map.lookup f facts >>= factReturns
  unless (all (`Map.member` facts) entries) (Left "an entry function has no facts")
  _ <- flip Map.traverseWithKey facts $ \f claim -> do
    fn <- maybe (Left (show f <> " is not declared")) Right (Map.lookup f declared)
    let within msg = either (Left . ((functionName prog f <> ": " <> msg) <>)) Right
        demand msg ok = within "" (if ok then Right () else Left msg)
        params = factParams claim
    demand "wrong number of parameters" (length params == length (fnParams fn))
    when (Set.member f entries) $
      demand "an entry parameter claims more than its type"
        (and [typeFacts reg t `implies` x | ((_,t),x) <- zip (fnParams fn) params])
    found <- within "" (walk prog reg returned (Just (factJoins claim)) params fn)
    demand "a result is outside its claim" $ case (walkReturns found,factReturns claim) of
      (Nothing,_) -> True
      (Just xs,Just ys) -> length xs == length ys && and (zipWith implies xs ys)
      _ -> False
    demand "a call is outside the claims of its target" $ and
      [ maybe False (\c -> and (zipWith implies (map forget args) (factParams c))) (Map.lookup g facts)
      | (g,args) <- walkCalls found]
    demand "the recursion claim does not hold" (maybe True (loopHolds reg fn params [args | (g,args) <- walkCalls found, g == f]) (factLoop claim))
  pure ()

loopHolds :: Registry -> Function -> [Value] -> [[Value]] -> Loop -> Bool
loopHolds reg fn params calls (Loop i path (low,high) limit) =
  (low > 0 || high < 0) && low <= high && all moves calls && case limit of
    Nothing -> True
    Just n -> maybe False (<= n) (loopBound reg fn params i path (low,high))
  where
    moves args = case drop i args of
      x : _ | Just (Bounds _ _ (Just (Origin j p l h))) <- leafAt path x -> i == j && p == path && low <= l && h <= high
      _ -> False

loopBound :: Registry -> Function -> [Value] -> Int -> [Int] -> (Integer,Integer) -> Maybe Integer
loopBound reg fn params i path (low,high) = case [typed reg t x | ((_,t),x) <- drop i (zip (fnParams fn) params)] of
  x : _ | Just (Bounds lo (Just hi) _) <- leafAt path x -> Just ((hi - lo) `div` (if low > 0 then low else negate high))
  _ -> Nothing

-- | Search for facts and return them only if 'checkFacts' accepts them.
inferFacts :: Set FunctionId -> Program -> Either String Facts
inferFacts entries prog = do
  reg <- either (Left . show) Right (buildRegistry prog)
  let functions = Map.fromList [(fnId f,f) | f <- progFunctions prog]
      types f = map (typeFacts reg . snd) (fnParams f)
      start = Map.map types (Map.restrictKeys functions entries)
      constants = Set.toAscList (Set.fromList (concat
        [ [n-1,n,n+1] | LongId _ args <- map tdLong (progTypes prog) <> map ldLong (progLibfuncs prog), ArgValue n <- args]
        <> concat [[-(2^k),2^k-1,2^k] | k <- [0 :: Int,7,8,15,16,31,32,63,64,127,128]] <> [primeP-1]))
      settle :: Int -> Map FunctionId [Value] -> Map FunctionId (Maybe [Value]) -> Set FunctionId
             -> Either String (Map FunctionId [Value],Map FunctionId (Maybe [Value]))
      settle fuel params returns dirty = case Set.minView dirty of
        Nothing -> Right (params,returns)
        _ | fuel == 0 -> Left "analysis did not settle"
        Just (f,rest) -> case Map.lookup f functions of
          Nothing -> Left "call to an undeclared function"
          Just fn -> do
            found <- walk prog reg (\g -> join' (Map.lookup g returns)) Nothing (Map.findWithDefault [] f params) fn
            let old = join' (Map.lookup f returns)
                now = grow old <$> walkReturns found
                back = if now == old || isNothing now then Set.empty else Map.findWithDefault Set.empty f callers
                raise (table,woken) (g,args)
                  | Just olds <- Map.lookup g table =
                      let new = zipWith (settled constants) olds (map forget args)
                      in if new == olds then (table,woken) else (Map.insert g new table,Set.insert g woken)
                  | otherwise = (Map.insert g (map forget args) table,Set.insert g woken)
                (params',woken') = foldl' raise (params,Set.empty) (walkCalls found)
            settle (fuel - 1) params' (Map.insert f (maybe old Just now) returns)
              (rest <> woken' <> Set.filter (`Map.member` params') back)
      grow old new = maybe new (\o -> zipWith (settled constants) o new) old
      callers = Map.fromListWith (<>)
        [ (g,Set.singleton (fnId f)) | f <- progFunctions prog, pc <- reachable prog (fnEntry f)
        , Just (Invoke inv) <- [statementAt prog pc], Just lf <- [lookupLibfunc reg (invLibfunc inv)]
        , g <- case lfKind lf of KFunctionCall h -> [fnId h]; KCouponCall h -> [fnId h]; _ -> []]
      join' = maybe Nothing id
  (params,returns) <- settle (400 * (1 + Map.size functions)) start Map.empty (Map.keysSet start)
  claims <- flip Map.traverseWithKey params $ \f xs -> do
    let fn = functions Map.! f
    found <- walk prog reg (\g -> join' (Map.lookup g returns)) Nothing xs fn
    let calls = [args | (g,args) <- walkCalls found, g == f]
        loops = [loop | not (null calls), (i,x) <- zip [0..] xs, path <- paths x
                      , Just steps <- [traverse (step i path) calls]
                      , let range = (minimum (map fst steps),maximum (map snd steps))
                      , let loop = Loop i path range (loopBound reg fn xs i path range)
                      , loopHolds reg fn xs calls loop]
    pure (FunctionFacts xs (join' (Map.lookup f returns)) (Map.filter (not . Map.null) (walkJoins found))
           (find (\l -> loopLimit l /= Nothing) (sortOn loopLimit loops) `orElse` find (const True) loops))
  let facts = Facts entries claims
  facts <$ checkFacts prog facts
  where
    orElse = maybe id (const . Just)
    paths = \case
      Bounds{} -> [[]]
      Fields xs -> [i : p | (i,x) <- zip [0..] xs, p <- paths x]
      _ -> []
    step i path args = case drop i args of
      x : _ | Just (Bounds _ _ (Just (Origin j p l h))) <- leafAt path x, i == j, p == path -> Just (l,h)
      _ -> Nothing

-- | Join, and widen what the join enlarged.
settled :: [Integer] -> Value -> Value -> Value
settled limits old new
  | new `implies` old = old
  | otherwise = widen limits old (join old new)

-- * Document

factsFormat :: Text
factsFormat = "hc-facts/v1"

-- | The document names the program by the digest of its exact bytes.
factsDocument :: Text -> Facts -> Aeson.Value
factsDocument digest (Facts entries facts) = object
  [ "format" .= factsFormat, "sierra_sha256" .= digest
  , "entries" .= [n | FunctionId n <- Set.toList entries]
  , "functions" .= [function n x | (FunctionId n,x) <- Map.toList facts] ]
  where
    function n (FunctionFacts params returns joins loop) = object
      [ "id" .= n, "params" .= map value params, "returns" .= fmap (map value) returns
      , "joins" .= [object ["at" .= pc,"values" .= [(v,value x) | (VarId v,x) <- Map.toList xs]] | (pc,xs) <- Map.toList joins]
      , "loop" .= fmap (\(Loop i path (l,h) limit) -> object
          ["param" .= i,"path" .= path,"step" .= [l,h],"limit" .= limit]) loop ]
    value = \case
      Unknown -> Aeson.Null
      Bounds lo hi origin -> object (["min" .= lo,"max" .= hi] <>
        ["from" .= object ["param" .= i,"path" .= p,"offset" .= [l,h]] | Just (Origin i p l h) <- [origin]])
      Fields xs -> object ["fields" .= map value xs]
      Variants xs -> object ["variants" .= map (maybe (Aeson.String "never") value) xs]

readFacts :: Aeson.Value -> Either String (Text,Facts)
readFacts = parseEither $ withObject "facts" $ \o -> do
  format <- o .: "format"
  unless (format == factsFormat) (fail "unknown facts format")
  digest <- o .: "sierra_sha256"
  entries <- o .: "entries"
  functions <- o .: "functions" >>= traverse function
  let table = Map.fromList functions
  unless (Map.size table == length functions) (fail "a function has facts twice")
  pure (digest,Facts (Set.fromList (map FunctionId entries)) table)
  where
    function = withObject "function" $ \o -> do
      n <- o .: "id"
      params <- o .: "params" >>= traverse value
      returns <- o .:? "returns" >>= traverse (traverse value)
      joins <- o .: "joins" >>= traverse (withObject "join" (\j -> do
        xs <- j .: "values" >>= traverse (\(v,x) -> (VarId v,) <$> value x)
        (,Map.fromList xs) <$> j .: "at"))
      loop <- o .:? "loop" >>= traverse (withObject "loop" (\l ->
        Loop <$> (l .: "param" >>= natural) <*> l .: "path" <*> l .: "step" <*> l .:? "limit"))
      pure (FunctionId n,FunctionFacts params returns (Map.fromList joins) loop)
    value :: Aeson.Value -> Parser Value
    value Aeson.Null = pure Unknown
    value v = withObject "value" (\o -> do
      fields <- o .:? "fields"
      variants <- o .:? "variants"
      case (fields,variants) of
        (Just xs,Nothing) -> Fields <$> traverse value xs
        (Nothing,Just xs) -> Variants <$> traverse (\x -> if x == Aeson.String "never" then pure Nothing else Just <$> value x) xs
        (Nothing,Nothing) -> Bounds <$> o .: "min" <*> o .:? "max" <*> (o .:? "from" >>= traverse origin)
        _ -> fail "ambiguous value") v
    origin = withObject "origin" $ \o -> do
      (l,h) <- o .: "offset"
      Origin <$> (o .: "param" >>= natural) <*> o .: "path" <*> pure l <*> pure h
    natural n = if n >= (0 :: Int) then pure n else fail "negative parameter"
