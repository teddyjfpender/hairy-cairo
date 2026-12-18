-- | Control flow of one loop function: successors, the loop's cut point (the back edge's target),
-- the iteration-relative @ap@ offset @t@ of every instruction in the loop segment (@t = 0@ at the
-- cut; a reference @[ap + k]@ at @t@ names cell @t + k@; negative names are the header frame),
-- the per-iteration @ap@ advance @K@, reachability and dominators.
--
-- Everything here is analysis; nothing is trusted: a rewrite planned from a wrong analysis is
-- rejected by @hc-check casm-superopt@ (certified-or-refuse).
module HairyCairo.Superopt.Flow
  ( Flow (..)
  , analyse
  , apChange
  , names
  , readNames
  , reachFrom
  , reachAvoiding
  , calleeArity
  , isHot
  ) where

import Control.Monad (foldM)
import qualified Data.Map.Lazy as Lazy
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm
import HairyCairo.Superopt.Code

type P a = Either String a

data Flow = Flow
  { flItems :: !(Map.Map Int Item)
  -- ^ index -> item
  , flIndex :: !(Map.Map Int Int)
  -- ^ label -> index
  , flSucc :: !(Map.Map Int [Int])
  -- ^ successors inside the function
  , flCut :: !Int
  , flBackEdges :: ![Int]
  , flT :: !(Map.Map Int Int)
  -- ^ loop segment: index -> t
  , flK :: !Int
  -- ^ ap advance per iteration
  , flEntry :: !(Set.Set Int)
  -- ^ reachable from the function entry without passing the cut
  , flDom :: !(Map.Map Int (Set.Set Int))
  -- ^ dominators inside the loop segment (rooted at the cut)
  , flReturns :: !Int
  , flCalls :: !(Map.Map Int (Int, Int))
  -- ^ index of a call -> (callee parameter cells, callee ap change)
  }

-- | The function a label enters.
fnAtLabel :: Program -> Int -> Maybe FnCode
fnAtLabel p l = case [f | f <- pgFns p, Item (l' : _) _ _ : _ <- [fcItems f], l' == l] of
  f : _ -> Just f
  [] -> Nothing

-- | Parameter cells of the function a call label enters.
calleeArity :: Program -> Int -> Maybe Int
calleeArity p l = fParams . fcFunc <$> fnAtLabel p l

-- | A function's @ap@ change (the same at every @ret@), callees analysed recursively.
apChange :: Program -> Int -> Int -> P Int
apChange p depth = query (levels depth)
  where
    -- Each depth shares one lazy result per entry. Acyclic code may call
    -- the same function exponentially many times at runtime. Analyse its
    -- body at most once per depth, including any refusal. Keep the depth
    -- in the key so that a deep call cannot reuse a shallow success.
    entries = Map.fromList [(l, f) | f <- pgFns p, Item (l : _) _ _ : _ <- [fcItems f]]
    levels n
      | n <= 0 = Lazy.map (const (Left "call depth exceeded")) entries
      | otherwise = Lazy.map (solve (query (levels (n - 1)))) entries
    query memo l = maybe (Left ("call to non-entry label " <> show l)) id (Map.lookup l memo)

solve :: (Int -> P Int) -> FnCode -> P Int
solve change f = do
  let its = Map.fromList (zip [0 ..] (fcItems f))
      idx = Map.fromList [(lb, i) | (i, it) <- Map.toList its, lb <- itLabels it]
  let go [] seen rets = pure (seen, rets)
      go ((i, t) : rest) seen rets = case Map.lookup i seen of
        Just t' | t' == t -> go rest seen rets
                | otherwise -> Left (fName (fcFunc f) <> ": an instruction is reached with two ap offsets")
        Nothing -> do
          it <- maybe (Left "falls off the function") Right (Map.lookup i its)
          es <- edges change idx i it t
          case es of
            Nothing -> go rest (Map.insert i t seen) (t : rets)
            Just nexts -> go (nexts <> rest) (Map.insert i t seen) rets
  (_, rets) <- go [(0, 0)] Map.empty []
  case Set.toList (Set.fromList rets) of
    [d] -> pure d
    ds -> Left (fName (fcFunc f) <> " has ap changes " <> show ds)

-- | Successors with their @t@; 'Nothing' at a @ret@.
edges :: (Int -> P Int) -> Map.Map Int Int -> Int -> Item -> Int -> P (Maybe [(Int, Int)])
edges change idx i it t = do
  let ins = itInstr it
      inc = if iIncAp ins then 1 else 0
      advance n = do
        next <- checkedOffset n
        pure (Just [(i + 1, next)])
      checkedOffset n =
        let next = toInteger t + n
         in if next < 0 || next > toInteger (maxBound :: Int)
              then Left "unrepresentable ap change"
              else pure (fromInteger next)
      tgt = case itTarget it of
        Just l -> maybe (Left ("target label " <> show l <> " outside the function")) Right (Map.lookup l idx)
        Nothing -> Left "absolute or indirect control flow"
  case iBody ins of
    BAssert {} -> advance inc
    BAddAp (RImm k) | k >= 0 -> advance (inc + k)
    BAddAp _ -> Left "ap += requires a non-negative constant"
    BJump _ _ -> do
      j <- tgt
      next <- checkedOffset inc
      pure (Just [(j, next)])
    BJnz _ _ -> do
      j <- tgt
      next <- checkedOffset inc
      pure (Just [(i + 1, next), (j, next)])
    BCall _ _ -> do
      l <- maybe (Left "indirect call") Right (itTarget it)
      d <- change l
      advance (2 + toInteger d)
    BRet -> pure Nothing

-- | Analyses one function as a loop: 'Left' when it has no single back-edge target or the loop
-- segment is not @ap@-consistent.
analyse :: Program -> FnCode -> P Flow
analyse p (FnCode f its0) = do
  let its = Map.fromList (zip [0 ..] its0)
      idx = Map.fromList [(lb, i) | (i, it) <- Map.toList its, lb <- itLabels it]
      backs = [(i, j) | (i, it) <- Map.toList its, Just l <- [itTarget it], isJump (itInstr it), Just j <- [Map.lookup l idx], j <= i]
  cut <- case Set.toList (Set.fromList (map snd backs)) of
    [c] -> pure c
    [] -> Left (fName f <> ": no loop")
    cs -> Left (fName f <> ": " <> show (length cs) <> " back-edge targets")
  -- loop segment
  let change = apChange p 31
      walk [] seen ks calls = pure (seen, ks, calls)
      walk ((i, t) : rest) seen ks calls
        | i == cut && Map.member cut seen = walk rest seen (t : ks) calls
        | otherwise = case Map.lookup i seen of
            Just t' | t' == t -> walk rest seen ks calls
                    | otherwise -> Left (fName f <> ": index " <> show i <> " reached with t " <> show t' <> " and " <> show t)
            Nothing -> do
              it <- maybe (Left (fName f <> ": falls off the function")) Right (Map.lookup i its)
              es <- edges change idx i it t
              calls' <- case iBody (itInstr it) of
                BCall _ _ -> do
                  l <- maybe (Left "indirect call") Right (itTarget it)
                  d <- change l
                  ar <- maybe (Left "callee") Right (calleeArity p l)
                  pure (Map.insert i (ar, d) calls)
                _ -> pure calls
              walk (maybe [] id es <> rest) (Map.insert i t seen) ks calls'
  (ts, ks, calls) <- walk [(cut, 0)] Map.empty [] Map.empty
  k <- case Set.toList (Set.fromList ks) of
    [x] -> pure x
    xs -> Left (fName f <> ": per-iteration ap advances " <> show xs)
  succs <- foldM (\m (i, it) -> do
                    es <- structural idx i it
                    pure (Map.insert i es m)) Map.empty (Map.toList its)
  let entry = reachAvoiding succs 0 cut
      body = Map.keysSet ts
      bodySucc = Map.fromList [(i, [j | j <- Map.findWithDefault [] i succs, j /= cut, Set.member j body]) | i <- Set.toList body]
      preds = Map.fromListWith (<>) [(j, [i]) | (i, js) <- Map.toList bodySucc, j <- js]
      order = Set.toList body
      initial = Map.fromList [(i, if i == cut then Set.singleton cut else body) | i <- order]
      stepDom d = Map.fromList
        [ (i, if i == cut then Set.singleton cut else Set.insert i (inter [Map.findWithDefault body q d | q <- Map.findWithDefault [] i preds]))
        | i <- order ]
      inter [] = Set.empty
      inter (x : xs) = foldr Set.intersection x xs
      fixDom d = let d' = stepDom d in if d' == d then d else fixDom d'
  pure Flow
    { flItems = its
    , flIndex = idx
    , flSucc = succs
    , flCut = cut
    , flBackEdges = map fst backs
    , flT = ts
    , flK = k
    , flEntry = entry
    , flDom = fixDom initial
    , flReturns = fReturns f
    , flCalls = calls
    }
  where
    isJump i = case iBody i of
      BJump _ _ -> True
      BJnz _ _ -> True
      _ -> False

-- | Successors without @ap@ offsets.
structural :: Map.Map Int Int -> Int -> Item -> P [Int]
structural idx i it =
  let tgt = case itTarget it of
        Just l -> maybe (Left ("target label " <> show l <> " outside the function")) Right (Map.lookup l idx)
        Nothing -> Left "absolute or indirect control flow"
   in case iBody (itInstr it) of
        BJump _ _ -> (: []) <$> tgt
        BJnz _ _ -> (\j -> [i + 1, j]) <$> tgt
        BRet -> pure []
        _ -> pure [i + 1]

-- | Indices reachable from a start (inclusive).
reachFrom :: Map.Map Int [Int] -> Int -> Set.Set Int
reachFrom succs s = go [s] Set.empty
  where
    go [] seen = seen
    go (x : xs) seen
      | Set.member x seen = go xs seen
      | otherwise = go (Map.findWithDefault [] x succs <> xs) (Set.insert x seen)

-- | Indices reachable from a start without entering @avoid@.
reachAvoiding :: Map.Map Int [Int] -> Int -> Int -> Set.Set Int
reachAvoiding succs s avoid = go [s] Set.empty
  where
    go [] seen = seen
    go (x : xs) seen
      | x == avoid || Set.member x seen = go xs seen
      | otherwise = go (Map.findWithDefault [] x succs <> xs) (Set.insert x seen)

-- | The cell names an instruction at @t@ mentions (instruction operands and hint cells), as
-- @ap@ names; fp cells are left out.
names :: Int -> Instr -> P [Int]
names t i = do
  cs <- instrCells i
  pure [t + k | Cell AP k <- cs]

-- | Names read positionally or by reference at an index of the loop segment: operands, hints,
-- the cells a @ret@ returns and the arguments a @call@ passes.
readNames :: Flow -> Int -> P [Int]
readNames fl i = case (Map.lookup i (flItems fl), Map.lookup i (flT fl)) of
  (Just it, Just t) -> do
    ns <- names t (itInstr it)
    let positional = case iBody (itInstr it) of
          BRet -> [t - flReturns fl .. t - 1]
          BCall _ _ -> case Map.lookup i (flCalls fl) of
            Just (ar, _) -> [t - ar .. t - 1]
            Nothing -> []
          _ -> []
    pure (ns <> positional)
  _ -> pure []

-- | An index from which the cut can be reached (it runs once per iteration on some path).
isHot :: Flow -> Int -> Bool
isHot fl i = Set.member (flCut fl) (reachThrough i)
  where
    reachThrough s = go [s] Set.empty
    go [] seen = seen
    go (x : xs) seen
      | Set.member x seen = go xs seen
      | x == flCut fl && x /= i = Set.insert x seen
      | otherwise = go (Map.findWithDefault [] x (flSucc fl) <> xs) (Set.insert x seen)
