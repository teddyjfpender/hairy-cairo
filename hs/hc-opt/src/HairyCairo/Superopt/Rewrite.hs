{-# LANGUAGE OverloadedStrings #-}

-- | Candidate rewrites of a loop function's body segment. Each candidate removes at least one
-- executed instruction on every path through it and adds none (measured cost: steps; ADR 0004),
-- so the driver needs no weights: it applies a candidate only if @hc-check casm-superopt@ accepts the
-- result (certified-or-refuse) and repeats until nothing applies.
--
-- * SO-THREAD: a @jmp@ to a @jmp@, or to a @jnz@ whose condition a dominating instruction set to
--   a constant, goes straight to where that one leads.
-- * SO-FOLD: a @jnz@ on a cell a dominating instruction set to a constant becomes a @jmp@, or
--   disappears when the constant is 0.
-- * SO-TAIL: a hot @jmp@ is replaced by a copy of the code it leads to, up to a @ret@ or @jmp@.
-- * SO-REMAT: a push of a constant or a copy is deleted; its readers take the immediate (where
--   the instruction or hint has an operand slot for one) or the source cell.
-- * SO-DEAD: a push or @ap += k@ no instruction, hint, @ret@, @call@ or later iteration reads is
--   deleted.
--
-- Deleting a push relocates every later reference (see 'deletePlan'); a plan that cannot be
-- relocated consistently is not proposed.
module HairyCairo.Superopt.Rewrite
  ( Opts (..)
  , defaultOpts
  , Candidate (..)
  , candidates
  , prune
  ) where

import Control.Monad (forM, forM_, unless, when)
import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes, listToMaybe)
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm
import HairyCairo.Superopt.Code
import HairyCairo.Superopt.Flow

type P a = Either String a

data Opts = Opts
  { oThread :: !Bool
  , oFold :: !Bool
  , oTail :: !Bool
  , oRemat :: !Bool
  , oDead :: !Bool
  , oTailMax :: !Int
  -- ^ longest copy SO-TAIL makes (instructions)
  }
  deriving stock (Eq, Show)

defaultOpts :: Opts
defaultOpts = Opts True True True True True 40

-- | A proposed rewrite: its rule, function, description and the whole new program.
data Candidate = Candidate {cRule :: !String, cFunction :: !String, cWhat :: !String, cProgram :: !Program}

-- | Every candidate rewrite of the program, in rule order.
candidates :: Opts -> Program -> [Candidate]
candidates o p = concat
  [ perFn
  | (fi, fc) <- zip [0 ..] (pgFns p)
  , Right fl <- [analyse p fc]
  , let perFn = concat
          [ [c | oThread o, c <- threads p fi fc fl]
          , [c | oFold o, c <- folds p fi fc fl]
          , [c | oTail o, c <- tails o p fi fc fl]
          , [c | oRemat o, c <- remats p fi fc fl]
          , [c | oDead o, c <- deads p fi fc fl]
          ]
  ]

-- * Helpers

name :: FnCode -> String
name = fName . fcFunc

bodyIdx :: Flow -> [Int]
bodyIdx fl = [i | i <- Map.keys (flT fl), not (Set.member i (flEntry fl))]

itemAt :: Flow -> Int -> Maybe Item
itemAt fl i = Map.lookup i (flItems fl)

replaceFn :: Program -> Int -> [Item] -> Program
replaceFn p fi its = p {pgFns = [if j == fi then fc {fcItems = its} else fc | (j, fc) <- zip [0 ..] (pgFns p)]}

plainJump :: Item -> Bool
plainJump it = case iBody (itInstr it) of
  BJump (DImm _) True -> not (iIncAp (itInstr it)) && null (iHints (itInstr it))
  _ -> False

firstLabel :: Item -> Maybe Int
firstLabel = listToMaybe . itLabels

-- | A constant some instruction dominating index @i@ wrote into (or asserted for) name @n@.
constAt :: Flow -> Int -> Int -> Maybe Integer
constAt fl i n = listToMaybe
  [ x `mod` primeP
  | w <- Set.toList (Map.findWithDefault Set.empty i (flDom fl))
  , w /= i
  , Just it <- [itemAt fl w]
  , null (iHints (itInstr it))
  , BAssert (Cell AP k) (RImm x) <- [iBody (itInstr it)]
  , Just t <- [Map.lookup w (flT fl)]
  , t + k == n
  ]

-- * SO-THREAD

threads :: Program -> Int -> FnCode -> Flow -> [Candidate]
threads p fi fc fl =
  [ Candidate "SO-THREAD" (name fc) what (replaceFn p fi [if n == i then retarget l it else x | (n, x) <- zip [0 ..] (fcItems fc)])
  | i <- bodyIdx fl
  , Just it <- [itemAt fl i]
  , plainJump it
  , Just tl <- [itTarget it]
  , Just j <- [Map.lookup tl (flIndex fl)]
  , Just jt <- [itemAt fl j]
  , null (iHints (itInstr jt)) && not (iIncAp (itInstr jt))
  , Just (l, what) <- [through i j jt]
  , l /= tl
  ]
  where
    through i j jt = case iBody (itInstr jt) of
      BJump (DImm _) True -> (\l -> (l, "jmp to jmp")) <$> itTarget jt
      BJnz (DImm _) (Cell AP k) -> do
        t <- Map.lookup i (flT fl)
        x <- constAt fl i (t + k)
        if x == 0
          then (\l -> (l, "jmp to jnz on 0")) <$> (itemAt fl (j + 1) >>= firstLabel)
          else (\l -> (l, "jmp to jnz on a nonzero constant")) <$> itTarget jt
      _ -> Nothing

-- * SO-FOLD

folds :: Program -> Int -> FnCode -> Flow -> [Candidate]
folds p fi fc fl =
  [ Candidate "SO-FOLD" (name fc) what (replaceFn p fi its')
  | i <- bodyIdx fl
  , Just it <- [itemAt fl i]
  , null (iHints (itInstr it)) && not (iIncAp (itInstr it))
  , BJnz (DImm _) (Cell AP k) <- [iBody (itInstr it)]
  , Just t <- [Map.lookup i (flT fl)]
  , Just x <- [constAt fl i (t + k)]
  , Just (its', what) <- [fold i it x]
  ]
  where
    items = fcItems fc
    fold i it x
      | x == 0 = do
          -- the jnz never jumps: delete it, its labels fall to the next instruction
          _ <- itemAt fl (i + 1)
          pure (deleteAt i items, "jnz on 0 deleted")
      | otherwise =
          let j = it {itInstr = (itInstr it) {iBody = BJump (DImm 0) True}}
           in pure ([if q == i then j else y | (q, y) <- zip [0 ..] items], "jnz on a nonzero constant becomes jmp")

-- | Deletes item @i@; its labels move to the next item.
deleteAt :: Int -> [Item] -> [Item]
deleteAt i its = case splitAt i its of
  (before, x : y : after) -> before <> (y {itLabels = itLabels x <> itLabels y} : after)
  (before, [_]) -> before
  (before, []) -> before

-- * SO-TAIL

tails :: Opts -> Program -> Int -> FnCode -> Flow -> [Candidate]
tails o p fi fc fl =
  [ Candidate "SO-TAIL" (name fc) ("jmp replaced by " <> show (length copy) <> " copied instructions") (replaceFn p' fi its')
  | i <- bodyIdx fl
  , isHot fl i
  , Just it <- [itemAt fl i]
  , plainJump it
  , Just tl <- [itTarget it]
  , Just j <- [Map.lookup tl (flIndex fl)]
  , Just copy <- [collect j []]
  , let (fresh, p') = freshLabels (length copy) p
        copies = [x {itLabels = [l]} | (l, x) <- zip fresh copy]
        copies' = case copies of
          c : cs -> c {itLabels = itLabels it <> itLabels c} : cs
          [] -> []
        its' = concat [if q == i then copies' else [y] | (q, y) <- zip [0 ..] (fcItems fc)]
  ]
  where
    collect x acc
      | length acc >= oTailMax o = Nothing
      | x == flCut fl = Nothing
      | otherwise = do
          it <- itemAt fl x
          let acc' = acc <> [it]
          case iBody (itInstr it) of
            BRet -> Just acc'
            BJump _ _ -> Just acc'
            _ -> collect (x + 1) acc'
    freshLabels 0 q = ([], q)
    freshLabels n q =
      let (l, q') = freshLabel q
          (ls, q'') = freshLabels (n - 1 :: Int) q'
       in (l : ls, q'')

-- * Deleting a push

-- | What reads of the deleted cell become.
data Repl = ToImm !Integer | ToCell !Cell

data Ref = RC !Cell | RI !Integer

-- | Plans the deletion of the instruction at @p@, which pushes the @w@ cells @[c, c + w)@
-- (@c = t_p@), each read of which becomes @repl@ ('Nothing': nothing may read them). Every
-- instruction reachable from @p@ inside the loop segment must be dominated by it; it runs with
-- @ap@ lower by @w@, so its references to cells pushed before @p@ grow by @w@. Instructions not
-- after @p@ may not mention cells at or above @c@. If the back edge is after @p@, every header
-- cell the loop reads must have been pushed after @[c, c + w)@ (the frame keeps its offsets).
-- A @ret@ or @call@ after @p@ may only consume cells pushed after it.
deletePlan :: Program -> Int -> FnCode -> Flow -> Int -> Int -> Maybe Repl -> P Program
deletePlan p fi _fc fl pIdx w repl = do
  c <- maybe (Left "not in the loop segment") Right (Map.lookup pIdx (flT fl))
  when (Set.member pIdx (flEntry fl)) (Left "shared with the entry segment")
  let body = Map.keysSet (flT fl)
      bodySucc = Map.fromList [(i, [j | j <- Map.findWithDefault [] i (flSucc fl), j /= flCut fl, Set.member j body]) | i <- Set.toList body]
      after = Set.delete pIdx (reachFrom bodySucc pIdx)
      around = reachAvoiding bodySucc (flCut fl) pIdx
      backAfter = any (\b -> Set.member b after || b == pIdx) (flBackEdges fl)
  unless (Set.null (Set.intersection after around)) (Left "an instruction after it is also reached without it")
  unless (Set.null (Set.intersection after (flEntry fl))) (Left "code after it is shared with the entry segment")
  -- header cells the loop reads
  frameReads <- fmap concat . forM (Set.toList body) $ \q -> filter (< 0) <$> readNames fl q
  let frame = Set.fromList frameReads
      k = flK fl
  forM_ (Set.toList frame) $ \n -> do
    let pos = k + n
    when (pos >= c && pos < c + w) (Left "a header cell of the next iteration")
    when (backAfter && pos < c) (Left "a header cell was pushed before it")
  when (backAfter && k <= 0) (Left "no per-iteration ap advance")
  -- every other instruction of the segment
  rewritten <- forM (Map.toList (flItems fl)) $ \(q, it) ->
    if q == pIdx || not (Set.member q body) then pure (q, it)
    else do
      t <- maybe (Left "t") Right (Map.lookup q (flT fl))
      ns <- names t (itInstr it)
      rs <- readNames fl q
      let positional = filter (`notElem` ns) rs
          isAfter = Set.member q after
      if not isAfter
        then do
          when (any (>= c) rs) (Left ("index " <> show q <> " (not after it) mentions a cell at or above it"))
          pure (q, it)
        else do
          when (any (< c) positional) (Left ("index " <> show q <> " consumes a cell pushed before it by position"))
          when (any (\n -> n >= c && n < c + w) positional) (Left "the cell is consumed by position")
          let t' = t - w
              f (Cell FP o) = Right (RC (Cell FP o))
              f (Cell AP o) =
                let n = t + o
                 in if n >= c && n < c + w
                      then case repl of
                        Nothing -> Left "the cell is read"
                        Just (ToImm x) -> Right (RI x)
                        Just (ToCell (Cell FP o')) -> Right (RC (Cell FP o'))
                        Just (ToCell (Cell AP o')) -> Right (RC (Cell AP (c + o' - t')))
                      else Right (RC (Cell AP ((if n >= c + w then n - w else n) - t')))
          ins' <- mapInstr f (itInstr it)
          pure (q, it {itInstr = ins'})
  let its' = deleteAt pIdx (map snd rewritten)
  pure (replaceFn p fi its')

-- | Rewrites every cell reference of an instruction; an immediate is accepted where the
-- instruction (or hint) has an operand slot for one.
mapInstr :: (Cell -> P Ref) -> Instr -> P Instr
mapInstr f i = do
  body <- case iBody i of
    BAssert a r -> do
      a' <- f a
      case a' of
        RC ac -> BAssert ac <$> res r
        RI x -> case r of
          RCell b -> do
            b' <- cellOnly b
            pure (BAssert b' (RImm x))
          _ -> Left "an asserted cell would become an immediate"
    BJnz t c -> BJnz t <$> cellOnly c
    BAddAp r -> BAddAp <$> res r
    b -> pure b
  hs <- mapM (mapHintCells (\c -> f c >>= \case RC c' -> pure (HCell c'); RI x -> pure (HImm x))) (iHints i)
  pure i {iBody = body, iHints = hs}
  where
    cellOnly c = f c >>= \case
      RC c' -> pure c'
      RI _ -> Left "a cell that must stay a cell would become an immediate"
    doi = \case
      DCell c -> f c >>= \case RC c' -> pure (Left c'); RI x -> pure (Right x)
      DImm x -> pure (Right x)
    res = \case
      RCell c -> f c >>= \case RC c' -> pure (RCell c'); RI x -> pure (RImm x)
      RDD c o -> (`RDD` o) <$> cellOnly c
      RImm x -> pure (RImm x)
      RBin op a b -> do
        a' <- f a
        b' <- doi b
        pure $ case (a', b') of
          (RC ac, Left bc) -> RBin op ac (DCell bc)
          (RC ac, Right y) -> RBin op ac (DImm y)
          (RI x, Left bc) -> RBin op bc (DImm x)
          (RI x, Right y) -> RImm (apply op x y)
    apply OAdd x y = (x + y) `mod` primeP
    apply OMul x y = (x * y) `mod` primeP

-- | A pure push: @[ap + 0] = res, ap++@ with no hint and no memory read, reading only cells
-- below it.
purePush :: Flow -> Int -> Maybe (Int, Res)
purePush fl i = do
  it <- itemAt fl i
  t <- Map.lookup i (flT fl)
  let ins = itInstr it
  unless (iIncAp ins && null (iHints ins)) Nothing
  case iBody ins of
    BAssert (Cell AP 0) r
      | below t r -> Just (t, r)
    _ -> Nothing
  where
    below t = \case
      RCell c -> ok t c
      RImm _ -> True
      RBin _ a b -> ok t a && (case b of DCell c -> ok t c; DImm _ -> True)
      RDD _ _ -> False
    ok _ (Cell AP o) = o < 0
    ok _ (Cell FP _) = True

-- * SO-REMAT

remats :: Program -> Int -> FnCode -> Flow -> [Candidate]
remats p fi fc fl = catMaybes
  [ case deletePlan p fi fc fl i 1 (Just repl) of
      Right p' -> Just (Candidate "SO-REMAT" (name fc) (what <> " at index " <> show i) p')
      Left _ -> Nothing
  | i <- bodyIdx fl
  , Just (_, r) <- [purePush fl i]
  , Just (repl, what) <- [replOf r]
  ]
  where
    replOf = \case
      RImm x -> Just (ToImm x, "constant " <> show x)
      RCell c -> Just (ToCell c, "copy")
      _ -> Nothing

-- * SO-DEAD

deads :: Program -> Int -> FnCode -> Flow -> [Candidate]
deads p fi fc fl = catMaybes
  [ case deletePlan p fi fc fl i w Nothing of
      Right p' -> Just (Candidate "SO-DEAD" (name fc) (what <> " at index " <> show i) p')
      Left _ -> Nothing
  | i <- bodyIdx fl
  , Just (w, what) <- [deletable i]
  ]
  where
    deletable i = case purePush fl i of
      Just _ -> Just (1, "push")
      Nothing -> do
        it <- itemAt fl i
        let ins = itInstr it
        unless (null (iHints ins) && not (iIncAp ins)) Nothing
        case iBody ins of
          BAddAp (RImm k) | k > 0 -> Just (fromInteger k, "ap += " <> show k)
          _ -> Nothing

-- * Unreachable code

-- | Deletes the items of the named function that its entry cannot reach.
prune :: String -> Program -> Program
prune fname p = p {pgFns = map (\fc -> if name fc == fname then one fc else fc) (pgFns p)}
  where
    one fc =
      let its = Map.fromList (zip [0 :: Int ..] (fcItems fc))
          idx = Map.fromList [(l, i) | (i, it) <- Map.toList its, l <- itLabels it]
          succs i = case Map.lookup i its of
            Nothing -> []
            Just it ->
              let tgt = maybe [] (\l -> maybe [] (: []) (Map.lookup l idx)) (itTarget it)
               in case iBody (itInstr it) of
                    BJump _ _ -> tgt
                    BJnz _ _ -> (i + 1) : tgt
                    BRet -> []
                    BCall _ _ -> [i + 1]
                    _ -> [i + 1]
          go [] seen = seen
          go (x : xs) seen
            | Set.member x seen || not (Map.member x its) = go xs seen
            | otherwise = go (succs x <> xs) (Set.insert x seen)
          live = go [0] Set.empty
          kept = [it | (i, it) <- Map.toList its, Set.member i live]
       in if Set.size live == Map.size its then fc else fc {fcItems = kept}
