{-# LANGUAGE OverloadedStrings #-}

-- | O2 (path C, ADR 0010): a CASM back end for the hot loop of each function that O1-LOOP turned
-- into a backward @jmp@ (docs/spec/07-optimiser.o2-addendum.md).
--
-- The input is upstream's CASM for O1's Sierra. For every function @F@ with one backward
-- @jmp rel@ to a header @H@ inside @F@, the pass:
--
-- * lifts the loop to /iteration-relative/ cells: at @H@, @t = 0@; a reference @[ap + k]@ in an
--   instruction executed at @t@ names cell @t + k@; @t < 0@ is the header frame (loop-carried
--   state), @t >= 0@ a cell this iteration writes, @[fp + c]@ (c < 0) an argument;
-- * deletes the copies in the straight-line tail before the back edge (upstream's re-push of
--   loop-carried values, O1's @store_temp@s): a copy of an unchanged state variable makes it
--   /invariant/ (read from its fp home for the whole loop), a copy of another state variable is
--   a /pass-through/ and is satisfied by laying the frame out periodically, a copy of a value
--   computed this iteration is satisfied by reading that value in place;
-- * chooses the new header frame (one offset per state variable) so the back edge needs no copy;
-- * optionally eliminates an induction variable @s@ whose only role is the exit test
--   @d = e - s@ (or @s - e@) with @e@ invariant: the loop carries @d@ instead;
-- * rotates the loop: the header test is duplicated before the back edge, which becomes a
--   conditional backward @jnz@, so each iteration saves the @jmp@;
-- * rebuilds the function prologue so it pushes the new frame directly from the arguments.
--
-- All other code is kept word for word except relative jump and call offsets, which are
-- recomputed. Every rewrite is recorded as an obligation; no checker reads them yet (UNCHECKED).
module HairyCairo.Opt.O2.Loop
  ( O2Options (..)
  , defaultO2Options
  , LoopReport (..)
  , o2Program
  , o2ProgramMap
  , loopReportJson
  ) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Data.Aeson (Value, object, (.=))
import Data.List (sort)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm

data O2Options = O2Options
  { o2Rotate :: !Bool
  , o2Copies :: !Bool
  , o2InductionVar :: !Bool
  , o2ConstFold :: !Bool
  }
  deriving stock (Eq, Show)

defaultO2Options :: O2Options
defaultO2Options = O2Options True True True True

type P a = Either String a

-- * Program view

data Prog = Prog
  { pMap :: !(Map.Map Int Instr)
  , pFuncs :: ![Func]
  , pSize :: !Int
  }

mkProg :: CasmDoc -> Prog
mkProg (CasmDoc fs is) =
  let pcs = scanl (+) 0 (map instrSize is)
   in Prog (Map.fromList (zip pcs is)) fs (last pcs)

instrAt :: Prog -> Int -> P Instr
instrAt p pc = maybe (Left ("no instruction at pc " <> show pc)) Right (Map.lookup pc (pMap p))

fallOf :: Prog -> Int -> P Int
fallOf p pc = (pc +) . instrSize <$> instrAt p pc

-- | [entry, end) of the function containing the entry.
funcRange :: Prog -> Int -> (Int, Int)
funcRange p e =
  let later = sort [x | Func _ x _ _ _ <- pFuncs p, x > e]
   in (e, case later of x : _ -> x; [] -> pSize p)

data Edge = Next !Int !Int | Exit !Int
  deriving stock (Eq, Show)

-- | Successors of an instruction executed with @ap@ at the given offset.
step :: Prog -> (Int -> P Int) -> Int -> Int -> P [Edge]
step p delta pc ap = do
  i <- instrAt p pc
  fall <- fallOf p pc
  let ap' = ap + (if iIncAp i then 1 else 0)
  case iBody i of
    BAssert {} -> pure [Next fall ap']
    BAddAp (RImm k) -> pure [Next fall (ap' + fromInteger k)]
    BJump (DImm k) True -> pure [Next (pc + fromInteger k) ap']
    BJnz (DImm k) _ -> pure [Next fall ap', Next (pc + fromInteger k) ap']
    BCall (DImm k) True -> do
      d <- delta (pc + fromInteger k)
      pure [Next fall (ap + 2 + d)]
    BRet -> pure [Exit ap]
    _ -> Left ("unsupported instruction at pc " <> show pc <> ": " <> instrText i)

-- | Explores from @(pc, ap)@; every pc must be reached with one @ap@. @stop@ marks terminals.
explore :: (Int -> Int -> P [Edge]) -> (Int -> Bool) -> Int -> Int -> P (Map.Map Int Int, [Int])
explore succs stop start ap0 = go [(start, ap0)] Map.empty []
  where
    go [] seen exits = pure (seen, exits)
    go ((pc, ap) : rest) seen exits = case Map.lookup pc seen of
      Just ap'
        | ap' == ap -> go rest seen exits
        | otherwise -> Left ("pc " <> show pc <> " reached with two ap offsets (" <> show ap' <> ", " <> show ap <> ")")
      Nothing
        | stop pc -> go rest (Map.insert pc ap seen) exits
        | otherwise -> do
            es <- succs pc ap
            go ([(q, a) | Next q a <- es] <> rest) (Map.insert pc ap seen) ([a | Exit a <- es] <> exits)

-- | A function's ap change (equal on every @ret@), callees analysed recursively.
apDelta :: Prog -> [Int] -> Int -> P Int
apDelta p stack e
  | e `elem` stack = Left ("recursive call to the function at " <> show e)
  | otherwise = do
      (_, exits) <- explore (step p (apDelta p (e : stack))) (const False) e 0
      case Set.toList (Set.fromList exits) of
        [d] -> pure d
        ds -> Left ("function at " <> show e <> " has ap changes " <> show ds)

-- * Locations

data OldLoc = OldAp !Int | OldFp !Int
  deriving stock (Eq, Ord, Show)

data NewLoc = NAp !Int | NFp !Int | NImm !Integer
  deriving stock (Eq, Show)

-- | Initial value of a prologue cell.
data Src = SFp !Int | SImm !Integer
  deriving stock (Eq, Show)

-- | The pure-push prologue: the source of every cell it pushes.
prologue :: Prog -> Int -> Int -> P [Src]
prologue p entry h = go entry []
  where
    go pc acc
      | pc == h = pure (reverse acc)
      | pc > h = Left "prologue overruns the header"
      | otherwise = do
          i <- instrAt p pc
          let n = length acc
              at k = if k >= 0 && k < n then Right (reverse acc !! k) else Left "prologue reads outside itself"
          s <- case (iBody i, iIncAp i, iHints i) of
            (BAssert (Cell AP 0) r, True, []) -> case r of
              RCell (Cell FP c) | c <= -3 -> pure (SFp c)
              RCell (Cell FP c) | c >= 0 -> at c
              RCell (Cell AP k) -> at (n + k)
              RImm v -> pure (SImm v)
              _ -> Left ("prologue instruction is not a push of an argument or constant: " <> instrText i)
            _ -> Left ("prologue instruction is not a push: " <> instrText i)
          fall <- fallOf p pc
          go fall (s : acc)

-- | Initial value of header cell @o@ (first entry), from the prologue or an argument.
srcOfHeader :: [Src] -> Int -> P Src
srcOfHeader srcs o =
  let n = length srcs
      k = n + o
   in if k >= 0
        then pure (srcs !! k)
        else if k <= -3 then pure (SFp k) else Left ("header cell " <> show o <> " is the return frame")

-- * Analysis of one loop

data Loop = Loop
  { lFunc :: !String
  , lEntry :: !Int
  , lEnd :: !Int
  , lHeader :: !Int
  , lBack :: !Int
  -- ^ pc of the backward @jmp@
  , lT :: !(Map.Map Int Int)
  -- ^ region pc -> iteration-relative ap offset
  , lSuccs :: !(Map.Map Int [Int])
  , lFloat :: !(Map.Map Int [Int])
  -- ^ exit code after a merge of different ap offsets: pc -> every ap offset it is reached with
  , lKOld :: !Int
  , lSrcs :: ![Src]
  , lHT :: ![Int]
  -- ^ header test pcs, the last one a @jnz@
  , lBody :: !Int
  , lExit :: !Int
  , lTail :: ![Int]
  -- ^ the straight-line pushes right before the back edge
  }

findLoops :: Prog -> [(String, Int, Int, Int, Int)]
findLoops p =
  [ (name, e, end, pc + fromInteger k, pc)
  | Func name e _ _ _ <- pFuncs p
  , let (_, end) = funcRange p e
  , (pc, i) <- Map.toList (pMap p)
  , pc >= e
  , pc < end
  , BJump (DImm k) True <- [iBody i]
  , k < 0
  , pc + fromInteger k >= e
  ]

analyse :: Prog -> (String, Int, Int, Int, Int) -> P Loop
analyse p (name, entry, end, h, j) = do
  srcs <- prologue p entry h
  let delta = apDelta p []
      succs pc ap
        | pc < h || pc >= end = Left ("the loop region leaves its function at pc " <> show pc)
        | otherwise = step p delta pc ap
  -- phase 1: every (pc, ap) pair reachable from the header, the back edge cut
  pairs <- reachPairs succs (== j) h
  let apsAt = Map.fromListWith Set.union [(pc, Set.singleton a) | (pc, a) <- pairs]
      multi = Map.keys (Map.filter ((> 1) . Set.size) apsAt)
  -- phase 2: code after a merge of different ap offsets floats (upstream lost ap tracking there)
  let closure seen [] = pure seen
      closure seen (pc : rest)
        | Set.member pc seen = closure seen rest
        | pc == j = Left "the back edge is reachable after a merge of ap offsets"
        | otherwise = do
            es <- succs pc (Set.findMin (apsAt Map.! pc))
            closure (Set.insert pc seen) ([q | Next q _ <- es] <> rest)
  floating <- closure Set.empty multi
  let floatAps = Map.fromList [(pc, Set.toList (apsAt Map.! pc)) | pc <- Set.toList floating]
      ts = Map.fromList [(pc, Set.findMin as) | (pc, as) <- Map.toList apsAt, not (Set.member pc floating)]
  kOld <- maybe (Left "the back edge is unreachable from the header") Right (Map.lookup j ts)
  edges <- forM (Map.toList apsAt) $ \(pc, as) ->
    if pc == j then pure (pc, []) else do
      es <- succs pc (Set.findMin as)
      pure (pc, [q | Next q _ <- es])
  let succMap = Map.fromList edges
  -- header test: straight-line asserts from h, then a jnz whose target is the body
  let htFrom pc acc = do
        i <- instrAt p pc
        case iBody i of
          BAssert {} | null (iHints i) -> fallOf p pc >>= \f -> htFrom f (pc : acc)
          BJnz (DImm k) _ -> do
            f <- fallOf p pc
            pure (reverse (pc : acc), pc + fromInteger k, f)
          _ -> Left "the header has no test"
  (ht, body, exit) <- htFrom h []
  -- nothing but the back edge may jump to h or into the header test
  let preds q = [pc | (pc, qs) <- Map.toList succMap, q `elem` qs]
  unless (null (preds h)) (Left "a forward jump targets the header")
  forM_ (drop 1 ht) $ \pc -> unless (preds pc == [prev pc ht]) (Left "a jump enters the header test")
  -- tail: maximal run of hint-free pushes ending right before j, entered only by fallthrough
  let pushes = [pc | (pc, i) <- Map.toList (pMap p), pc >= h, pc < j, isPush i]
      isPush i = case iBody i of
        BAssert (Cell AP 0) _ -> iIncAp i && null (iHints i)
        _ -> False
      tailFrom pc acc
        | Just prv <- prevPc pc
        , prv `elem` pushes
        , Map.member prv ts
        , preds pc == [prv]
        , prv `notElem` ht =
            tailFrom prv (prv : acc)
        | otherwise = acc
      prevPc pc = case Map.lookupLT pc (pMap p) of Just (q, _) -> Just q; Nothing -> Nothing
  pure
    Loop
      { lFunc = name
      , lEntry = entry
      , lEnd = end
      , lHeader = h
      , lBack = j
      , lT = ts
      , lSuccs = succMap
      , lFloat = floatAps
      , lKOld = kOld
      , lSrcs = srcs
      , lHT = ht
      , lBody = body
      , lExit = exit
      , lTail = tailFrom j []
      }
  where
    prev pc xs = last (takeWhile (/= pc) xs)

-- | Every (pc, ap) pair reachable from @start@ at ap 0, not following @stop@.
reachPairs :: (Int -> Int -> P [Edge]) -> (Int -> Bool) -> Int -> P [(Int, Int)]
reachPairs succs stop start = go [(start, 0)] Set.empty
  where
    go [] seen = pure (Set.toList seen)
    go (x@(pc, ap) : rest) seen
      | Set.member x seen = go rest seen
      | Set.size seen > 20000 = Left "region too large"
      | stop pc = go rest (Set.insert x seen)
      | otherwise = do
          es <- succs pc ap
          go ([(q, a) | Next q a <- es] <> rest) (Set.insert x seen)

-- | Old iteration-relative location of a cell referenced at region pc.
oldLoc :: Loop -> Int -> Cell -> OldLoc
oldLoc l pc (Cell AP off) = OldAp (lT l Map.! pc + off)
oldLoc _ _ (Cell FP c) = OldFp c

-- | Header cells the region reads.
liveHeader :: Prog -> Loop -> P [Int]
liveHeader p l = do
  cs <- forM (Map.keys (lT l)) $ \pc ->
    if pc == lBack l then pure [] else do
      i <- instrAt p pc
      cells <- instrCells i
      pure [t | c <- cells, OldAp t <- [oldLoc l pc c], t < 0]
  pure (Set.toList (Set.fromList (concat cs)))

-- | A push may be deleted only if no @call@ or @ret@ reachable from it (before the back edge)
-- consumes its cell by position: a call's arguments are the callee's parameter cells right below
-- @ap@, a @ret@'s values the function's return cells right below @ap@.
positionalFree :: Prog -> Loop -> Int -> P Bool
positionalFree p l pc0 = do
  let t0 = lT l Map.! pc0
      returns = maybe 0 fReturns (lookupFunc p (lEntry l))
      reach seen [] = seen
      reach seen (q : rest)
        | Set.member q seen || q == lBack l = reach seen rest
        | otherwise = reach (Set.insert q seen) (fromMaybe [] (Map.lookup q (lSuccs l)) <> rest)
      closure = reach Set.empty (fromMaybe [] (Map.lookup pc0 (lSuccs l)))
      apsOf q = maybe (fromMaybe [] (Map.lookup q (lFloat l))) (: []) (Map.lookup q (lT l))
  hits <- forM (Set.toList closure) $ \q -> do
    i <- instrAt p q
    let window n = or [t0 >= a - n && t0 <= a - 1 | a <- apsOf q]
    pure $ case iBody i of
      BCall (DImm k) True -> window (maybe 1000000 fParams (lookupFunc p (q + fromInteger k)))
      BCall _ _ -> True
      BRet -> window returns
      _ -> False
  pure (not (or hits))

lookupFunc :: Prog -> Int -> Maybe Func
lookupFunc p e = case [f | f <- pFuncs p, fEntry f == e] of
  f : _ -> Just f
  [] -> Nothing

-- * Plan

-- | How a header cell is carried in the new loop.
data Carry = Frame !Int | Invariant !NewLoc
  deriving stock (Eq, Show)

-- | The induction-variable rewrite: the loop carries @d@ in @s@'s slot.
data IV = IV
  { ivSlot :: !Int
  -- ^ header offset of @s@ (now @d@)
  , ivTestPc :: !Int
  , ivStepPc :: !Int
  , ivSign :: !Integer
  -- ^ @d = sign * (s - e)@
  , ivE :: !OldLoc
  , ivExitCopies :: ![Int]
  , ivAffine :: !(Maybe Affine)
  }

-- | The affine accumulator rewrite that lets 'IV' remove an @s@ the body also reads: an
-- accumulator @acc' = a * acc + s@ (felt252, @a /= 1@) is carried as @w = acc + c@ with
-- @c = e / (a - 1)@, so @w' = a * w + sign * d@ and @s@ is no longer read in the body.
data Affine = Affine
  { afSlot :: !Int
  -- ^ header offset of @acc@ (now @w@)
  , afMulPc :: !Int
  , afAddPc :: !Int
  , afA :: !Integer
  , afExitCopies :: ![Int]
  }

-- | What a deleted push is replaced by: another location (a copy), an immediate (a constant
-- folded into its readers) or an fp home (a constant hoisted out of the loop).
data Repl = RLoc !OldLoc | RConst !Integer | RHome !Int
  deriving stock (Eq, Show)

data Plan = Plan
  { plDeleted :: !(Map.Map Int Repl)
  -- ^ deleted pc -> what its cell is replaced by
  , plCarry :: !(Map.Map Int Carry)
  , plKNew :: !Int
  , plIV :: !(Maybe IV)
  , plLists :: !(Map.Map Int [Int])
  -- ^ region pc -> deleted positions before it on its path
  , plHomes :: ![Res]
  -- ^ constants with an fp home: hoisted constants, then invariants whose initial value is one
  }

-- | Deleted positions on the path to every region pc (equal on every path, else refused).
deletionLists :: Loop -> Set.Set Int -> P (Map.Map Int [Int])
deletionLists l del = foldM visit (Map.singleton (lHeader l) []) (topo l)
  where
    visit acc pc = case Map.lookup pc acc of
      Nothing -> Left ("pc " <> show pc <> " not reached in order")
      Just xs -> do
        let xs' = if Set.member pc del then xs <> [lT l Map.! pc] else xs
        foldM
          ( \a q -> case Map.lookup q a of
              Nothing -> pure (Map.insert q xs' a)
              Just ys
                | ys == xs' -> pure a
                | otherwise -> Left ("deletions differ at the merge at pc " <> show q)
          )
          acc
          (filter (`Map.member` lT l) (fromMaybe [] (Map.lookup pc (lSuccs l))))

-- | Region pcs in a topological order (the region is acyclic once the back edge is cut).
topo :: Loop -> [Int]
topo l = snd (foldl visit (Set.empty, []) [lHeader l])
  where
    visit (seen, out) pc
      | Set.member pc seen = (seen, out)
      | otherwise =
          let (seen', out') = foldl visit (Set.insert pc seen, out) (filter (`Map.member` lT l) (fromMaybe [] (Map.lookup pc (lSuccs l))))
           in (seen', pc : out')

-- | Follows deletions from an old location, in the context of a path's deletion list.
resolve :: Loop -> Plan -> [Int] -> OldLoc -> P NewLoc
resolve l pl list = go (0 :: Int)
  where
    posPc = Map.fromList [(lT l Map.! pc, r) | (pc, r) <- Map.toList (plDeleted pl)]
    go n loc
      | n > 64 = Left "deletion chain too long"
      | otherwise = case loc of
          OldAp t
            | t >= 0, t `elem` list -> case Map.lookup t posPc of
                Just (RLoc x) -> go (n + 1) x
                Just (RConst v) -> pure (NImm v)
                Just (RHome h) -> pure (NFp h)
                Nothing -> Left "deleted cell has no replacement"
            | t >= 0 -> pure (NAp (t - length (filter (< t) list)))
            | otherwise -> case Map.lookup t (plCarry pl) of
                Just (Frame q) -> pure (NAp q)
                Just (Invariant home) -> pure home
                Nothing -> Left ("header cell " <> show t <> " is not carried")
          OldFp c
            | c < 0 -> pure (NFp c)
            | otherwise -> srcLoc <$> srcOfHeader (lSrcs l) (c - length (lSrcs l))
    srcLoc = \case SFp c -> NFp c; SImm v -> NImm v


-- | Builds the plan: which copies to delete, the new frame, the induction variable.
plan :: Prog -> O2Options -> Loop -> Map.Map Int Repl -> [Integer] -> P Plan
plan p opts l consts hoisted = do
  live <- liveHeader p l
  copies <-
    if not (o2Copies opts)
      then pure Map.empty
      else
        Map.fromList . concat <$> forM (lTail l) (\pc -> do
          i <- instrAt p pc
          free <- positionalFree p l pc
          pure [(pc, oldLoc l pc c) | free, BAssert _ (RCell c) <- [iBody i]])
  iv0 <- if o2InductionVar opts then inductionVar p l live copies else pure Nothing
  iv <- case iv0 of
    Just v -> (\ok -> if ok then Just v else Nothing) <$> positionalFree p l (ivTestPc v)
    Nothing -> pure Nothing
  let ivDel = Map.union consts (maybe Map.empty (\v -> Map.singleton (ivTestPc v) (RLoc (OldAp (ivSlot v)))) iv)
  settle live iv ivDel copies (0 :: Int)
  where
    settle live iv ivDel copies n = do
      when (n > 64) (Left "copy deletion did not settle")
      let del = Map.union ivDel (Map.map RLoc copies)
      lists <- deletionLists l (Map.keysSet del)
      let backList = lists Map.! lBack l
          kNew = lKOld l - length backList
          base = Plan del Map.empty kNew iv lists []
          posPc = Map.fromList [(lT l Map.! pc, pc) | pc <- Map.keys del]
          -- where the back edge's value for header cell o comes from
          backSrc o = chase (0 :: Int) (OldAp (lKOld l + o))
          chase k loc
            | k > 64 = Nothing
            | OldAp t <- loc, t >= 0, t `elem` backList = Map.lookup t posPc >>= \pc -> case del Map.! pc of
                RLoc x -> chase (k + 1) x
                _ -> Nothing
            | otherwise = Just loc
          classify o = case backSrc o of
            Just (OldAp t)
              | t >= 0 -> Right (Left (t - length (filter (< t) backList) - kNew))
              | t == o -> Right (Right Nothing)
              | otherwise -> Right (Right (Just t))
            _ -> Left o
      let cls = Map.fromList [(o, classify o) | o <- live]
          bad0 = [o | (o, Left _) <- Map.toList cls]
          -- pass-through chains: psi(o) = psi(o2) - kNew
          chain seen o = case Map.lookup o cls of
            Just (Right (Left q)) -> Right q
            Just (Right (Right (Just o2)))
              | o2 `elem` seen -> Left o
              | otherwise -> (\q -> q - kNew) <$> chain (o : seen) o2
            _ -> Left o
          frames = [(o, chain [] o) | (o, Right v) <- Map.toList cls, v /= Right Nothing]
          bad1 = [o | (o, Left _) <- frames]
          placed = [(o, q) | (o, Right q) <- frames]
          dup = [o | (o, q) <- placed, length [() | (_, q') <- placed, q' == q] > 1]
          bad = bad0 <> bad1 <> take 1 dup
      case bad of
        o : _ -> do
          -- keep the copy that feeds o (its value then gets a cell of its own)
          let t = lKOld l + o
          case Map.lookup t posPc of
            Just pc | Map.member pc copies -> settle live iv ivDel (Map.delete pc copies) (n + 1)
            _ -> Left ("cannot place header cell " <> show o)
        [] -> do
          let invs = [o | (o, Right (Right Nothing)) <- Map.toList cls]
          homes <- forM invs $ \o -> (,) o <$> srcOfHeader (lSrcs l) o
          let immHomes = [v | (_, SImm v) <- homes]
              homeLoc o = \case
                SFp c -> (o, Invariant (NFp c))
                SImm v -> (o, Invariant (NFp (length hoisted + length (takeWhile (/= v) immHomes))))
              carry = Map.fromList ([(o, Frame q) | (o, q) <- placed] <> [homeLoc o s | (o, s) <- homes])
          affineHome <- case iv >>= \v -> (,) v <$> ivAffine v of
            Nothing -> pure []
            Just (v, af) -> do
              e0 <- initialOf l (ivE v)
              let inv = modInv ((afA af - 1) `mod` primeP)
              pure [case e0 of
                SFp c -> RBin OMul (Cell FP c) (DImm inv)
                SImm x -> RImm ((x * inv) `mod` primeP)]
          pure base {plCarry = carry, plHomes = map RImm (hoisted <> immHomes) <> affineHome}

-- | Detects the exit-test induction variable (see 'IV').
inductionVar :: Prog -> Loop -> [Int] -> Map.Map Int OldLoc -> P (Maybe IV)
inductionVar p l live copies = case lHT l of
  [testPc, jnzPc] -> do
    ti <- instrAt p testPc
    ji <- instrAt p jnzPc
    let loc = oldLoc l
        test = case (iBody ti, iIncAp ti) of
          (BAssert a (RBin OAdd b (DCell c)), True)
            | loc testPc b == OldAp 0 -> Just (loc testPc a, loc testPc c)
            | loc testPc c == OldAp 0 -> Just (loc testPc a, loc testPc b)
          _ -> Nothing
        jnzOnD = case iBody ji of BJnz _ c -> loc jnzPc c == OldAp 0; _ -> False
    case test of
      Just (x, y) | jnzOnD -> do
        -- d = x - y
        let invariantLoc = \case
              OldFp c -> c < 0
              OldAp o -> o < 0 && Map.lookup (lKOld l + o) copyAt == Just (OldAp o)
            copyAt = Map.fromList [(lT l Map.! pc, src) | (pc, src) <- Map.toList copies]
            cand = case (x, y) of
              (OldAp s, e) | s < 0, invariantLoc e, not (invariantLoc x) -> Just (s, 1, e)
              (e, OldAp s) | s < 0, invariantLoc e, not (invariantLoc y) -> Just (s, -1, e)
              _ -> Nothing
        case cand of
          Nothing -> pure Nothing
          Just (s, sign, e) | s `elem` live -> checkUses s sign e
          _ -> pure Nothing
      _ -> pure Nothing
  _ -> pure Nothing
  where
    checkUses s sign e = do
      let stepT = lKOld l + s
          pcs = Map.keys (lT l)
      uses <- fmap concat . forM pcs $ \pc ->
        if pc == lBack l then pure [] else do
          i <- instrAt p pc
          cells <- instrCells i
          pure [(pc, i) | any (\c -> oldLoc l pc c == OldAp s) cells]
      usesD <- fmap concat . forM pcs $ \pc ->
        if pc == lBack l || pc `elem` lHT l then pure [] else do
          i <- instrAt p pc
          cells <- instrCells i
          pure [pc | any (\c -> oldLoc l pc c == OldAp 0) cells]
      let isStep (pc, i) = lT l Map.! pc == stepT && case iBody i of
            BAssert (Cell AP 0) (RBin OAdd c (DImm _)) -> iIncAp i && null (iHints i) && oldLoc l pc c == OldAp s
            _ -> False
          isExitCopy (pc, i) = pc `notElem` lTail l && case iBody i of
            BAssert (Cell AP 0) (RCell c) -> iIncAp i && null (iHints i) && oldLoc l pc c == OldAp s
            _ -> False
          testPc = head (lHT l)
          steps = [pc | u@(pc, _) <- uses, isStep u]
          exitCopies = [pc | u@(pc, _) <- uses, isExitCopy u]
          others = [pc | (pc, i) <- uses, pc /= testPc, not (isStep (pc, i)), not (isExitCopy (pc, i))]
      affine <- case others of
        [addPc] -> affineAt s addPc
        _ -> pure Nothing
      pure $ case (steps, others, usesD, affine) of
        ([stepPc], [], [], _) -> Just (IV s testPc stepPc sign e exitCopies Nothing)
        ([stepPc], [_], [], Just af) -> Just (IV s testPc stepPc sign e exitCopies (Just af))
        _ -> Nothing
    reachFrom pc0 =
      let go seen [] = seen
          go seen (q : rest)
            | Set.member q seen || q == lBack l = go seen rest
            | otherwise = go (Set.insert q seen) (fromMaybe [] (Map.lookup q (lSuccs l)) <> rest)
       in go Set.empty (fromMaybe [] (Map.lookup pc0 (lSuccs l)))
    -- acc' = t + s at the back value of acc, t = acc * a pushed this iteration and read only there
    affineAt s addPc = do
      ai <- instrAt p addPc
      let tAdd = lT l Map.! addPc
          oAcc = tAdd - lKOld l
          loc = oldLoc l addPc
          other = case iBody ai of
            BAssert (Cell AP 0) (RBin OAdd x (DCell y))
              | iIncAp ai, null (iHints ai), loc y == OldAp s -> Just (loc x)
              | iIncAp ai, null (iHints ai), loc x == OldAp s -> Just (loc y)
            _ -> Nothing
          pcs = Map.keys (lT l)
      case other of
        Just (OldAp tm) | tm >= 0, oAcc < 0 -> do
          let mulPcs = [pc | pc <- pcs, lT l Map.! pc == tm, pc /= lBack l]
          mulOk <- forM mulPcs $ \pc -> do
            mi <- instrAt p pc
            pure $ case iBody mi of
              BAssert (Cell AP 0) (RBin OMul z (DImm a))
                | iIncAp mi, null (iHints mi), oldLoc l pc z == OldAp oAcc, (a - 1) `mod` primeP /= 0 -> Just (pc, a `mod` primeP)
              _ -> Nothing
          case [x | Just x <- mulOk] of
            [(mulPc, a)] | Set.member addPc (reachFrom mulPc) -> do
              usesT <- fmap concat . forM (Set.toList (reachFrom mulPc)) $ \pc -> if pc == lBack l then pure [] else do
                i <- instrAt p pc
                cells <- instrCells i
                pure [pc | any (\c -> oldLoc l pc c == OldAp tm) cells, lT l Map.! pc > tm]
              usesAcc <- fmap concat . forM pcs $ \pc -> if pc == lBack l then pure [] else do
                i <- instrAt p pc
                cells <- instrCells i
                pure [(pc, i) | any (\c -> oldLoc l pc c == OldAp oAcc) cells]
              let accCopy (pc, i) = pc `notElem` lTail l && case iBody i of
                    BAssert (Cell AP 0) (RCell c) -> iIncAp i && null (iHints i) && oldLoc l pc c == OldAp oAcc
                    _ -> False
                  accOther = [pc | u@(pc, _) <- usesAcc, pc /= mulPc, not (accCopy u)]
              -- The add's own cell holds w' = acc' + c after the rewrite, not acc'. Any reader of
              -- it later in this iteration (code reachable from the add before the back edge, which
              -- carries it to the header) would see acc' + c (review 3: y = y + x after
              -- x = x * 3 + i), so there must be none. Code on other paths (an exit path) that
              -- touches the same ap offset is a different cell.
              usesNew <- fmap concat . forM (Set.toList (reachFrom addPc)) $ \pc -> if pc == lBack l then pure [] else do
                i <- instrAt p pc
                cells <- instrCells i
                pure [pc | any (\c -> oldLoc l pc c == OldAp tAdd) cells]
              pure $
                if usesT == [addPc] && null accOther && null usesNew
                  then Just (Affine oAcc mulPc addPc a [pc | u@(pc, _) <- usesAcc, accCopy u])
                  else Nothing
            _ -> pure Nothing
        _ -> pure Nothing

-- | Code after a merge of different ap offsets is kept word for word. That is sound only if
-- every cell it reads below the merge lies, on every incoming path, above every deleted cell
-- (so the deletions shift all of them alike) and inside this iteration (not the header frame).
checkFloating :: Prog -> Loop -> Plan -> P ()
checkFloating p l pl = do
  let preds = [pc | (pc, qs) <- Map.toList (lSuccs l), any (`Map.member` lFloat l) qs, Map.member pc (lT l)]
      listAfter pc = let xs = plLists pl Map.! pc in if Map.member pc (plDeleted pl) then xs <> [lT l Map.! pc] else xs
  list <- case map listAfter preds of
    [] -> pure []
    x : xs -> do
      unless (all (== x) xs) (Left "deletions differ into a merge of ap offsets")
      pure x
  forM_ (Map.toList (lFloat l)) $ \(pc, aps) -> do
    i <- instrAt p pc
    cells <- instrCells i
    forM_ cells $ \case
      Cell FP c -> when (c >= 0) (Left "floating code reads the function frame")
      Cell AP k -> forM_ aps $ \ap -> do
        let t = ap + k
        unless (t >= 0 && all (< t) list) (Left ("floating code at pc " <> show pc <> " reads a moved cell"))

-- * Rendering

data NInstr = NInstr {niInstr :: !Instr, niTarget :: !(Maybe Int)}

toCell :: Int -> NewLoc -> Maybe Cell
toCell tNew = \case
  NAp t -> Just (Cell AP (t - tNew))
  NFp c -> Just (Cell FP c)
  NImm _ -> Nothing

-- | Rewrites a region instruction for the new layout.
render :: Prog -> Loop -> Plan -> Int -> P NInstr
render p l pl pc
  | Map.member pc (lFloat l) = do
      i <- instrAt p pc
      pure (NInstr i (targetOf pc i))
  | otherwise = renderFixed p l pl pc

targetOf :: Int -> Instr -> Maybe Int
targetOf pc i = case iBody i of
  BJump (DImm k) True -> Just (pc + fromInteger k)
  BJnz (DImm k) _ -> Just (pc + fromInteger k)
  BCall (DImm k) True -> Just (pc + fromInteger k)
  _ -> Nothing

renderFixed :: Prog -> Loop -> Plan -> Int -> P NInstr
renderFixed p l pl pc = do
  i0 <- instrAt p pc
  let list = plLists pl Map.! pc
      t = lT l Map.! pc
      tNew = t - length list
      locOf c = resolve l pl list (oldLoc l pc c)
      cellOf c = locOf c >>= \x -> maybe (Left ("an immediate where a cell is required at pc " <> show pc)) Right (toCell tNew x)
      iv = plIV pl
      -- the induction-variable rewrites
      i = case iv of
        Just v
          | pc == ivStepPc v
          , BAssert a (RBin OAdd c (DImm k)) <- iBody i0 ->
              i0 {iBody = BAssert a (RBin OAdd c (DImm (ivSign v * k)))}
        _ -> i0
      ivExit = case iv of
        Just v | pc `elem` ivExitCopies v -> Just v
        _ -> Nothing
      affine = iv >>= ivAffine
      res = \case
        RCell c -> locOf c >>= \x -> pure (maybe (case x of NImm v -> RImm v; _ -> RCell (Cell FP 0)) RCell (toCell tNew x))
        RDD c k -> (`RDD` k) <$> cellOf c
        RImm v -> pure (RImm v)
        RBin op a b -> do
          a' <- locOf a
          b' <- case b of DCell c -> Left <$> locOf c; DImm v -> pure (Right v)
          case (toCell tNew a', b') of
            (Just ac, Left bl) -> pure (RBin op ac (maybe (immOf bl) DCell (toCell tNew bl)))
            (Just ac, Right v) -> pure (RBin op ac (DImm v))
            (Nothing, Left bl) | Just bc <- toCell tNew bl -> pure (RBin op bc (immOf a'))
            (Nothing, Left bl) -> pure (RImm (fold op (immV a') (immV bl)))
            (Nothing, Right v) -> pure (RImm (fold op (immV a') v))
      immOf = \case NImm v -> DImm v; _ -> DImm 0
      immV = \case NImm v -> v; _ -> 0
      fold op a b = (case op of OAdd -> a + b; OMul -> a * b) `mod` primeP
  body <- case (ivExit, affine) of
    (_, Just af)
      | pc `elem` afExitCopies af -> do
          -- acc = w - c
          w <- either Left (maybe (Left "affine slot is not a cell") Right . toCell tNew) (resolve l pl list (OldAp (afSlot af)))
          pure (BAssert w (RBin OAdd (Cell AP 0) (DCell (Cell FP (length (plHomes pl) - 1)))))
      | pc == afAddPc af, Just v <- iv, ivSign v == -1 -> do
          -- w' = t - d, as t = w' + d
          (tCell, dCell) <- case iBody i of
            BAssert _ (RBin OAdd x (DCell y)) -> do
              x' <- cellOf x
              y' <- cellOf y
              dLoc <- resolve l pl list (OldAp (ivSlot v))
              pure (if Just y' == toCell tNew dLoc then (x', y') else (y', x'))
            _ -> Left "affine add changed shape"
          pure (BAssert tCell (RBin OAdd (Cell AP 0) (DCell dCell)))
    (Just v, _) -> do
      -- s = e - d (sign -1) or s = d + e (sign 1)
      d <- either Left (maybe (Left "IV slot is not a cell") Right . toCell tNew) (resolve l pl list (OldAp (ivSlot v)))
      e <- resolve l pl list (ivE v)
      case (ivSign v, toCell tNew e, e) of
        (-1, Just ec, _) -> pure (BAssert ec (RBin OAdd (Cell AP 0) (DCell d)))
        (1, Just ec, _) -> pure (BAssert (Cell AP 0) (RBin OAdd d (DCell ec)))
        (1, Nothing, NImm ev) -> pure (BAssert (Cell AP 0) (RBin OAdd d (DImm ev)))
        _ -> Left "unsupported induction-variable exit"
    (Nothing, _) -> case iBody i of
      BAssert a r -> do
        a' <- locOf a
        r' <- res r
        -- a resolved immediate in a deref position is folded by 'res'; guard the RCell fallback
        case toCell tNew a' of
          Just ac -> pure (BAssert ac r')
          Nothing -> case r' of
            RCell c -> pure (BAssert c (RImm (immV a')))
            _ -> Left ("assertion between two immediates at pc " <> show pc)
      BJnz tg c -> BJnz tg <$> cellOf c
      BAddAp r -> BAddAp <$> res r
      b -> pure b
  hints <- forM (iHints i) $ mapHintCells $ \c -> locOf c >>= \x -> pure (maybe (case x of NImm v -> HImm v; _ -> HImm 0) HCell (toCell tNew x))
  target <- case iBody i of
    BJump (DImm k) True -> pure (Just (pc + fromInteger k))
    BJnz (DImm k) _ -> pure (Just (pc + fromInteger k))
    BCall (DImm k) True -> pure (Just (pc + fromInteger k))
    BJump _ _ -> Left "absolute or indirect jump"
    BCall _ _ -> Left "absolute or indirect call"
    BJnz _ _ -> Left "indirect jnz"
    _ -> pure Nothing
  pure (NInstr i {iBody = body, iHints = hints} target)

-- | The new prologue: immediate homes, then the header frame from the initial values.
glue :: Loop -> Plan -> P [Instr]
glue l pl = do
  let frame = [(q, o) | (o, Frame q) <- Map.toList (plCarry pl)]
      qmin = minimum (0 : map fst frame)
      homes = map push (plHomes pl)
  cells <- forM [qmin .. -1] $ \q -> case lookup q frame of
    Nothing -> pure (push (RImm 0))
    Just o
      | Just v <- plIV pl, ivSlot v == o -> ivInit v
      | Just v <- plIV pl, Just af <- ivAffine v, afSlot af == o -> do
          acc0 <- srcOfHeader (lSrcs l) o
          let c = Cell FP (length (plHomes pl) - 1)
          pure $ case acc0 of
            SFp a -> push (RBin OAdd (Cell FP a) (DCell c))
            SImm x -> push (RBin OAdd c (DImm x))
      | otherwise -> pushSrc <$> srcOfHeader (lSrcs l) o
  pure (homes <> cells)
  where
    push r = Instr (BAssert (Cell AP 0) r) True []
    pushSrc = \case SFp c -> push (RCell (Cell FP c)); SImm v -> push (RImm v)
    ivInit v = do
      s0 <- srcOfHeader (lSrcs l) (ivSlot v)
      e0 <- initialOf l (ivE v)
      -- d = sign * (s - e)
      let (x, y) = if ivSign v == 1 then (s0, e0) else (e0, s0)
      case (x, y) of
        (SFp xc, SFp yc) -> pure (Instr (BAssert (Cell FP xc) (RBin OAdd (Cell AP 0) (DCell (Cell FP yc)))) True [])
        (SFp xc, SImm yv) -> pure (push (RBin OAdd (Cell FP xc) (DImm (negate yv `mod` primeP))))
        (SImm xv, SImm yv) -> pure (push (RImm ((xv - yv) `mod` primeP)))
        _ -> Left "unsupported induction-variable initial value"

-- | The initial value of an invariant location.
initialOf :: Loop -> OldLoc -> P Src
initialOf l = \case
  OldFp c | c < 0 -> pure (SFp c)
  OldAp o -> srcOfHeader (lSrcs l) o
  OldFp c -> srcOfHeader (lSrcs l) (c - length (lSrcs l))

-- | Inverse modulo the field prime.
modInv :: Integer -> Integer
modInv a = powMod a (primeP - 2)
  where
    powMod _ 0 = 1
    powMod b k
      | even k = let h = powMod b (k `div` 2) in (h * h) `mod` primeP
      | otherwise = (b * powMod b (k - 1)) `mod` primeP

-- * Whole program

data LoopReport = LoopReport
  { lrFunction :: !String
  , lrApplied :: !(Either String Value)
  }

loopReportJson :: LoopReport -> Value
loopReportJson (LoopReport f r) = case r of
  Left why -> object ["function" .= f, "applied" .= False, "reason" .= why]
  Right w -> object ["function" .= f, "applied" .= True, "witness" .= w]

-- | Rewrites every loop function; functions whose loop is refused stay as upstream lowered them.
o2Program :: O2Options -> CasmDoc -> P (CasmDoc, [LoopReport])
o2Program opts doc = (\(d, r, _) -> (d, r)) <$> o2ProgramMap opts doc

-- | As 'o2Program', also returning the pc map: every old instruction that survives -> its new pc.
o2ProgramMap :: O2Options -> CasmDoc -> P (CasmDoc, [LoopReport], [(Int, Int)])
o2ProgramMap opts doc = do
  let p = mkProg doc
      loops = findLoops p
  results <- forM loops $ \lp@(name, _, _, _, _) ->
    pure $ case transformLoop p opts lp of
      Left why -> (name, Left why)
      Right x -> (name, Right x)
  let applied = [(name, x) | (name, Right x) <- results]
      replaced = Map.fromList [(lEntry l, (l, code)) | (_, (l, code, _)) <- applied]
  (doc', pcMap) <- relocate p replaced
  pure (doc', [LoopReport n (fmap (\(_, _, w) -> w) r) | (n, r) <- results], pcMap)

-- | The new code of one loop function, with symbolic labels (old pcs) for jump targets.
transformLoop :: Prog -> O2Options -> (String, Int, Int, Int, Int) -> P (Loop, [(Maybe Int, NInstr)], Value)
transformLoop p opts lp = do
  l <- analyse p lp
  base <- build p opts l Map.empty
  -- constants pushed in the loop: fold into every reader, else hoist to an fp home; a choice
  -- that makes the loop unbuildable (a merge, a reader that needs a cell) is not taken
  cands <-
    if not (o2ConstFold opts) then pure [] else
      fmap concat . forM (Map.keys (lT l)) $ \pc -> do
        i <- instrAt p pc
        free <- positionalFree p l pc
        pure [(pc, v) | free, pc `notElem` lHT l, pc /= lBack l, BAssert (Cell AP 0) (RImm v) <- [iBody i], iIncAp i, null (iHints i)]
  let try (cs, best) (pc, v) =
        let homes = length [() | RHome _ <- Map.elems cs]
            options = [Map.insert pc (RConst v) cs, Map.insert pc (RHome homes) cs]
         in case [(c, r) | c <- options, Right r <- [build p opts l c]] of
              (c, r) : _ -> (c, r)
              [] -> (cs, best)
  pure (snd (foldl try (Map.empty, base) cands))

build :: Prog -> O2Options -> Loop -> Map.Map Int Repl -> P (Loop, [(Maybe Int, NInstr)], Value)
build p opts l consts = do
  let hoisted = [v | (pc, RHome _) <- Map.toList consts, BAssert _ (RImm v) <- [maybe BRet iBody (Map.lookup pc (pMap p))]]
  pl <- plan p opts l consts hoisted
  checkFloating p l pl
  g <- glue l pl
  let regionPcs = sort (Map.keys (lT l) <> Map.keys (lFloat l))
      deleted = Map.keysSet (plDeleted pl)
  -- dead code in the function (not prologue, not region) is dropped
  rendered <- forM regionPcs $ \pc ->
    if Set.member pc deleted then pure [] else
      if pc == lBack l then do
        top <- forM [x | x <- lHT l, not (Set.member x deleted)] (render p l pl)
        let rotated = o2Rotate opts
        if rotated
          then pure (zip (Just pc : repeat Nothing) (init top <> [(last top) {niTarget = Just (lBody l)}, jumpTo (lExit l)]))
          else pure [(Just pc, jumpTo (lHeader l))]
      else (\n -> [(Just pc, n)]) <$> render p l pl pc
  -- labels for deleted pcs fall to the next emitted instruction
  let code0 = concat rendered
      glueCode = [(Just (lEntry l), NInstr i Nothing) | i <- take 1 g] <> [(Nothing, NInstr i Nothing) | i <- drop 1 g]
      code = glueCode <> code0
      witness =
        object
          [ "header_pc" .= lHeader l
          , "back_edge_pc" .= lBack l
          , "k_old" .= lKOld l
          , "k_new" .= plKNew pl
          , "deleted_pushes" .= [object ["pc" .= pc, "replaced_by" .= showRepl r] | (pc, r) <- Map.toList (plDeleted pl)]
          , "fp_homes" .= map (\r -> instrText (Instr (BAssert (Cell AP 0) r) True [])) (plHomes pl)
          , "frame" .= [object ["old" .= o, "new" .= showCarry c] | (o, c) <- Map.toList (plCarry pl)]
          , "induction_variable" .= fmap (\v -> object ["slot" .= ivSlot v, "sign" .= ivSign v, "invariant" .= showLoc (ivE v), "test_pc" .= ivTestPc v, "step_pc" .= ivStepPc v, "exit_copies" .= ivExitCopies v, "affine" .= fmap (\af -> object ["slot" .= afSlot af, "a" .= show (afA af), "mul_pc" .= afMulPc af, "add_pc" .= afAddPc af, "exit_copies" .= afExitCopies af, "c_home" .= ("fp:" <> show (length (plHomes pl) - 1))]) (ivAffine v)]) (plIV pl)
          , "rotated" .= o2Rotate opts
          , "prologue" .= map showSrc (lSrcs l)
          , "glue_cells" .= length g
          , "header_test" .= lHT l
          , "tail" .= lTail l
          ]
  when (null g && Map.size (plCarry pl) > 0 && minimum (0 : [q | Frame q <- Map.elems (plCarry pl)]) < 0) (Left "empty glue")
  pure (l, code, witness)
  where
    jumpTo t = NInstr (Instr (BJump (DImm 0) True) False []) (Just t)
    showLoc = \case OldAp t -> "ap:" <> show t; OldFp c -> "fp:" <> show c
    showRepl = \case RLoc x -> showLoc x; RConst v -> "imm:" <> show v; RHome h -> "home:fp:" <> show h
    showCarry = \case
      Frame q -> "frame:" <> show q
      Invariant (NFp c) -> "invariant:fp:" <> show c
      Invariant (NAp c) -> "invariant:ap:" <> show c
      Invariant (NImm v) -> "invariant:imm:" <> show v
    showSrc = \case SFp c -> "fp:" <> show c; SImm v -> "imm:" <> show v

-- | Emits the whole program: replaced functions use their new code, everything else is copied;
-- relative jump and call offsets are recomputed from labels.
relocate :: Prog -> Map.Map Int (Loop, [(Maybe Int, NInstr)]) -> P (CasmDoc, [(Int, Int)])
relocate p replaced = do
  let walk pc acc
        | pc >= pSize p = pure (reverse acc)
        | Just (l, code) <- Map.lookup pc replaced = walk (lEnd l) (reverse code <> acc)
        | otherwise = do
            i <- instrAt p pc
            let target = case iBody i of
                  BJump (DImm k) True -> Just (pc + fromInteger k)
                  BJnz (DImm k) _ -> Just (pc + fromInteger k)
                  BCall (DImm k) True -> Just (pc + fromInteger k)
                  _ -> Nothing
            f <- fallOf p pc
            walk f ((Just pc, NInstr i target) : acc)
  items <- walk 0 []
  let sizes = map (instrSize . niInstr . snd) items
      newPcs = scanl (+) 0 sizes
      labels = Map.fromList [(old, new) | ((Just old, _), new) <- zip items newPcs]
      -- old pcs that vanished (deleted copies, the old prologue) map to the next label
      labelOf old = case Map.lookup old labels of
        Just x -> Right x
        Nothing -> case Map.lookupGE old labels of
          Just (_, x) -> Right x
          Nothing -> Left ("no label for old pc " <> show old)
  out <- forM (zip items newPcs) $ \((_, NInstr i target), pc) -> case target of
    Nothing -> pure i
    Just t -> do
      new <- labelOf t
      let off = toInteger (new - pc)
      pure i {iBody = case iBody i of
        BJump _ rel -> BJump (DImm off) rel
        BJnz _ c -> BJnz (DImm off) c
        BCall _ rel -> BCall (DImm off) rel
        b -> b}
  fs <- forM (pFuncs p) $ \f -> (\e -> f {fEntry = e}) <$> labelOf (fEntry f)
  pure (CasmDoc fs out, Map.toList labels)
