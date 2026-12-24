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
  , InlineReport (..)
  , inlineReportJson
  ) where

import Control.Monad (foldM, forM, forM_, guard, unless, when)
import Data.Aeson (Value (..), object, (.=))
import qualified Data.Aeson.Key as Key
import qualified Data.Aeson.KeyMap as KeyMap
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
  , o2ExitDup :: !Bool
  -- ^ O2-EXITDUP: the rotated back edge falls into a copy of the exit block instead of a @jmp@
  , o2Bound :: !Bool
  -- ^ O2-BOUND: an add-immediate fused into the constant-sum assert that reads it
  , o2Inline :: !Bool
  -- ^ O2-INLINE: calls inside a loop to a loop-free callee are replaced by the callee's body
  , o2Loops :: !Bool
  -- ^ the loop rewrite itself (off: O2-INLINE only, for ablation)
  , o2MidCopies :: !Bool
  -- ^ O2-COPY: pure copies anywhere in the body, not only the tail
  , o2Ptr :: !Bool
  -- ^ O2-PTR: pointer increments folded into dereference offsets
  , o2Range :: !Bool
  -- ^ O2-RANGE: an entry's @int_range_try_new(0, end)@ test dropped by @end@'s unsigned type
  -- (off by default: an assumption about the entry's caller, see 'defaultO2Options')
  , o2DeadRet :: !Bool
  -- ^ O2-DEADRET: return cells the only caller never reads are not pushed
  , o2ParamTypes :: !(Map.Map String [String])
  -- ^ Sierra parameter types (generic ids) per function name, from @--sierra@; O2-RANGE needs them
  , o2Skip :: !(Set.Set String)
  -- ^ functions to leave unchanged, selected by @--skip F@ or by the checker gate
  , o2Override :: !(Map.Map String O2Options)
  -- ^ per-function options (certified-or-refuse: the weaker option set under which the checker
  -- accepted a function whose full rewrite it rejected); their own skip and override are ignored
  }
  deriving stock (Eq, Show)

-- | Every rewrite on except O2-RANGE, which assumes the entry's caller passes a value of the
-- declared type (nothing in the CASM enforces it: on a raw felt above the type's range upstream
-- returns an empty range where the rewritten code runs on; review 4, finding 4). It is opt-in
-- (the variant @range@) and its savings are reported apart from the default.
defaultO2Options :: O2Options
defaultO2Options = O2Options True True True True True True True True True True False True Map.empty Set.empty Map.empty

-- | The options for one function: its override, else the program's.
optsFor :: O2Options -> String -> O2Options
optsFor opts name = Map.findWithDefault opts name (o2Override opts)

-- | Whether a function may be touched by a pass that the given option enables.
allowed :: O2Options -> (O2Options -> Bool) -> String -> Bool
allowed opts flag name = not (Set.member name (o2Skip opts)) && flag (optsFor opts name)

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

-- | @NOff b k@: no cell holds the value; it is the value of the cell @b@ plus @k@ (O2-PTR).
data NewLoc = NAp !Int | NFp !Int | NImm !Integer | NOff !NewLoc !Integer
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

-- | O2-PREHEADER: the code reachable from the entry without passing the header @h@, kept word for
-- word. It must reach @h@ with one ap offset @a@ (the header frame is then @[fp + 0 .. a - 1]@,
-- read by the glue as 'SFp' cells), lie before @h@, stay in the function, and share no code with
-- the loop region (checked in 'build'). Returns the sources, the preheader pcs and @a@.
preheader :: Prog -> Int -> Int -> Int -> String -> P ([Src], [Int], Int)
preheader p entry end h why0 = do
  let succs pc ap
        | pc < entry || pc >= end = Left ("the preheader leaves its function at pc " <> show pc)
        | otherwise = step p (apDelta p []) pc ap
  -- the preheader is kept word for word, so its own merges may join different ap offsets; only
  -- the header must be reached with one
  pairs <- either (\e -> Left (why0 <> "; preheader: " <> e)) pure (reachPairs' succs (== h) entry 0)
  a <- case [x | (pc, x) <- pairs, pc == h] of
    [] -> Left (why0 <> "; preheader: the entry never reaches the header")
    [x] -> pure x
    xs -> Left (why0 <> "; preheader: the header is reached with ap offsets " <> show xs)
  let pre = filter (/= h) (Set.toList (Set.fromList (map fst pairs)))
  unless (all (< h) pre) (Left (why0 <> "; preheader: code after the header"))
  when (a <= 0) (Left (why0 <> "; preheader: no header frame"))
  pure (map SFp [0 .. a - 1], pre, a)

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
  , lPre :: ![Int]
  -- ^ O2-PREHEADER: the code from the entry to the header when it is not a pure-push prologue
  -- (a peeled first iteration, a test before the loop). Kept word for word; its jumps to the
  -- header land on the glue, which reads the header frame from the cells it wrote. Empty: the
  -- pure-push prologue, which the glue replaces.
  , lBase :: !Int
  -- ^ fp offset of the glue's first cell (0, or the preheader's ap offset at the header)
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
  (srcs, pre, base) <- case prologue p entry h of
    Right s -> pure (s, [], 0)
    Left why -> preheader p entry end h why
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
      , lPre = pre
      , lBase = base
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
data Repl = RLoc !OldLoc | RConst !Integer | RHome !Int | ROff !OldLoc !Integer
  deriving stock (Eq, Show)

data Plan = Plan
  { plDeleted :: !(Map.Map Int Repl)
  -- ^ deleted pc -> what its cell is replaced by
  , plCarry :: !(Map.Map Int Carry)
  , plKNew :: !Int
  , plIV :: !(Maybe IV)
  , plLists :: !(Map.Map Int [Int])
  -- ^ region pc -> deleted pcs before it on its path (positions are not unique across branches:
  -- two branches reuse the same ap offsets for different cells)
  , plHomes :: ![Res]
  -- ^ constants with an fp home: hoisted constants, fused constants (O2-BOUND), then invariants
  -- whose initial value is one
  , plFuse :: !(Map.Map Int (Int, OldLoc, OldLoc))
  -- ^ O2-BOUND: rewritten assert pc -> (fp home of @c - a@, @Y@, @R@), asserting @c - a = Y + R@
  }

-- | O2-BOUND (an add-immediate fused into a constant-sum assert): in a straight line,
--
-- > A:  [X] = [R] + a, ap++      (X fresh: read nowhere but here and at B)
-- > B:  [K] = [Y] + [X]          (K holds the constant c)
--
-- becomes @B': [fp + h] = [Y] + [R]@ with an fp home @h@ holding @c - a@; A is deleted, and the
-- cell A's @ap++@ allocated moves into X's slot. @Y@ gets the value it had (@c - a - R@).
-- Upstream emits this shape for the @r < c@ bound of a division by a constant (@r + 1@, then
-- @c = (c - 1 - r) + (r + 1)@, then a range check of @c - 1 - r@).
data Fuse = Fuse
  { fuA :: !Int
  , fuB :: !Int
  , fuX :: !Int
  , fuY :: !OldLoc
  , fuR :: !OldLoc
  , fuC :: !Integer
  -- ^ @c - a@ (mod p)
  }

-- | Deleted positions on the path to every region pc (equal on every path, else refused).
deletionLists :: Loop -> Set.Set Int -> P (Map.Map Int [Int])
deletionLists l del = foldM visit (Map.singleton (lHeader l) []) (topo l)
  where
    visit acc pc = case Map.lookup pc acc of
      Nothing -> Left ("pc " <> show pc <> " not reached in order")
      Just xs -> do
        let xs' = if Set.member pc del then xs <> [pc] else xs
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
    posPc = Map.fromList [(lT l Map.! pc, plDeleted pl Map.! pc) | pc <- list]
    positions = map (lT l Map.!) list
    go n loc
      | n > 64 = Left "deletion chain too long"
      | otherwise = case loc of
          OldAp t
            | t >= 0, t `elem` positions -> case Map.lookup t posPc of
                Just (RLoc x) -> go (n + 1) x
                Just (RConst v) -> pure (NImm v)
                Just (RHome h) -> pure (NFp (lBase l + h))
                Just (ROff x k) -> go (n + 1) x >>= \case
                  NImm v -> pure (NImm ((v + k) `mod` primeP))
                  NOff b k' -> pure (NOff b ((k + k') `mod` primeP))
                  b -> pure (NOff b k)
                Nothing -> Left "deleted cell has no replacement"
            | t >= 0 -> pure (NAp (t - length (filter (< t) positions)))
            | otherwise -> case Map.lookup t (plCarry pl) of
                Just (Frame q) -> pure (NAp q)
                Just (Invariant home) -> pure home
                Nothing -> Left ("header cell " <> show t <> " is not carried")
          OldFp c
            | c < 0 -> pure (NFp c)
            | otherwise -> srcLoc <$> srcOfHeader (lSrcs l) (c - length (lSrcs l))
    srcLoc = \case SFp c -> NFp c; SImm v -> NImm v


-- | Builds the plan: which copies to delete, the new frame, the induction variable.
plan :: Prog -> O2Options -> Loop -> Map.Map Int Repl -> [Integer] -> [Fuse] -> P Plan
plan p opts l consts hoisted fuses = do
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
  -- The IV rewrite redefines its slot (it holds d, not s) and, with an affine accumulator, the
  -- accumulator's slot (w, not acc); only the instructions the rewrite renders know that. A
  -- deleted copy or folded increment (O2-COPY, O2-PTR) that reads one of those slots, or that is
  -- one of those instructions, would hand its readers d or w instead of s or acc (review 4:
  -- @for i in 0..n { a = kernel(a, i) }@ with the kernel inlined read the counter as d).
  case iv of
    Just v -> do
      let af = ivAffine v
          ivPcs = ivStepPc v : ivExitCopies v <> maybe [] (\a -> afMulPc a : afAddPc a : afExitCopies a) af
          slots = OldAp (ivSlot v) : maybe [] (\a -> [OldAp (afSlot a)]) af
          readsSlot = \case RLoc x -> x `elem` slots; ROff x _ -> x `elem` slots; _ -> False
          bad = [pc | (pc, r) <- Map.toList consts, pc `elem` ivPcs || readsSlot r]
      unless (null bad) (Left ("a deleted push reads the induction variable's redefined slot at pc " <> show (head bad)))
    Nothing -> pure ()
  let ivDel = Map.union consts (maybe Map.empty (\v -> Map.singleton (ivTestPc v) (RLoc (OldAp (ivSlot v)))) iv)
  settle live iv ivDel copies (0 :: Int)
  where
    settle live iv ivDel copies n = do
      when (n > 64) (Left "copy deletion did not settle")
      let del = Map.union ivDel (Map.map RLoc copies)
      lists <- deletionLists l (Map.keysSet del)
      let backPcs = lists Map.! lBack l
          backList = map (lT l Map.!) backPcs
          kNew = lKOld l - length backList
          base = Plan del Map.empty kNew iv lists [] fuseMap
          fuseMap = Map.fromList [(fuB f, (length hoisted + k, fuY f, fuR f)) | (k, f) <- zip [0 ..] fuses]
          fuseVals = map fuC fuses
          posPc = Map.fromList [(lT l Map.! pc, pc) | pc <- backPcs]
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
                SImm v -> (o, Invariant (NFp (lBase l + length hoisted + length fuseVals + length (takeWhile (/= v) immHomes))))
              carry = Map.fromList ([(o, Frame q) | (o, q) <- placed] <> [homeLoc o s | (o, s) <- homes])
          affineHome <- case iv >>= \v -> (,) v <$> ivAffine v of
            Nothing -> pure []
            Just (v, af) -> do
              e0 <- initialOf l (ivE v)
              let inv = modInv ((afA af - 1) `mod` primeP)
              pure [case e0 of
                SFp c -> RBin OMul (Cell FP c) (DImm inv)
                SImm x -> RImm ((x * inv) `mod` primeP)]
          pure base {plCarry = carry, plHomes = map RImm (hoisted <> fuseVals <> immHomes) <> affineHome}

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
      listAfter pc = let xs = map (lT l Map.!) (plLists pl Map.! pc) in if Map.member pc (plDeleted pl) then xs <> [lT l Map.! pc] else xs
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

-- | O2-PTR's syntactic precondition: every instruction after @pc@ (before the back edge) that
-- references @pc@'s cell uses it only as a dereference base, as the @op0@ of an add of an
-- immediate, or as the source of a copy, never in a hint; no tail copy reads it (a frame value
-- needs a cell), and the cell is not a header frame position.
ptrReadersOnly :: Prog -> Loop -> Int -> P Bool
ptrReadersOnly p l pc0 = do
  live <- liveHeader p l
  let t0 = lT l Map.! pc0
      go seen [] = seen
      go seen (q : rest)
        | Set.member q seen || q == lBack l = go seen rest
        | otherwise = go (Set.insert q seen) (fromMaybe [] (Map.lookup q (lSuccs l)) <> rest)
      reach = go Set.empty (fromMaybe [] (Map.lookup pc0 (lSuccs l)))
  oks <- forM (Set.toList reach) $ \q -> case Map.lookup q (lT l) of
    Nothing -> do
      -- floating code: it must not touch the cell on any of its ap offsets
      i <- instrAt p q
      cells <- instrCells i
      pure (and [a + j /= t0 | Cell AP j <- cells, a <- fromMaybe [] (Map.lookup q (lFloat l))])
    Just tq -> do
      i <- instrAt p q
      hintCells <- concat <$> forM (iHints i) (\h -> instrCells (Instr BRet False [h]))
      let isQ x = oldLoc l q x == OldAp t0
          _ = tq
          bodyOk = case iBody i of
            BAssert a r -> not (isQ a) && case r of
              RCell x -> not (isQ x) || q `notElem` lTail l
              RDD _ _ -> True
              RImm _ -> True
              RBin _ x (DImm _) -> not (isQ x) || isAddImm r
              RBin _ x (DCell y) -> not (isQ x) && not (isQ y)
            BJnz _ x -> not (isQ x)
            BAddAp _ -> True
            _ -> True
          isAddImm = \case RBin OAdd _ (DImm _) -> True; _ -> False
      pure (bodyOk && not (any isQ hintCells))
  pure (and oks && (t0 - lKOld l) `notElem` live)

-- | The deleted positions below @u@ on the paths after @pc@ (to the back edge or an exit); equal
-- on every path, else refused. A reference to a position deleted after the reference is refused.
futureBelow :: Loop -> Plan -> Int -> Int -> P Int
futureBelow l pl pc0 u = do
  counts <- go (fromMaybe [] (Map.lookup pc0 (lSuccs l)))
  case Set.toList counts of
    [] -> pure 0
    [k] -> pure k
    ks -> Left ("deletions below a cell written ahead differ by path at pc " <> show pc0 <> ": " <> show ks)
  where
    go qs = Set.unions <$> mapM from (filter (`Map.member` lT l) qs)
    from q
      | q == lBack l = pure (Set.singleton 0)
      | otherwise = do
          let here = if Map.member q (plDeleted pl) then lT l Map.! q else maxBound
          when (here == u) (Left ("a cell is referenced at pc " <> show pc0 <> " before its deletion"))
          rest <- go (fromMaybe [] (Map.lookup q (lSuccs l)))
          let rest' = if Set.null rest then Set.singleton 0 else rest
          pure (Set.map (+ (if here < u then 1 else 0)) rest')

-- * Rendering

data NInstr = NInstr {niInstr :: !Instr, niTarget :: !(Maybe Int)}

toCell :: Int -> NewLoc -> Maybe Cell
toCell tNew = \case
  NAp t -> Just (Cell AP (t - tNew))
  NFp c -> Just (Cell FP c)
  NImm _ -> Nothing
  NOff _ _ -> Nothing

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
      locOf c = do
        let old = oldLoc l pc c
        x <- resolve l pl list old
        -- a cell above ap (written ahead, by a hint or an @[ap + k]@ assert) moves down by the
        -- deletions below it that happen after this pc, as it does at its later readers
        case (old, x) of
          (OldAp u, NAp q) | u > t -> (\adj -> NAp (q - adj)) <$> futureBelow l pl pc u
          _ -> pure x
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
      offCell b = maybe (Left ("O2-PTR base is not a cell at pc " <> show pc)) Right (toCell tNew b)
      noOff x = case x of
        NOff _ _ -> Left ("a folded pointer increment is read as a value at pc " <> show pc)
        _ -> pure x
      res = \case
        RCell c -> locOf c >>= \case
          NOff b k -> (\bc -> RBin OAdd bc (DImm k)) <$> offCell b
          x -> case (toCell tNew x, x) of
            (Just xc, _) -> pure (RCell xc)
            (Nothing, NImm v) -> pure (RImm v)
            _ -> Left ("unresolvable copy at pc " <> show pc)
        RDD c k -> locOf c >>= \case
          NOff b o | o < 2 ^ (14 :: Int) -> (\bc -> RDD bc (k + fromInteger o)) <$> offCell b
          _ -> (`RDD` k) <$> cellOf c
        RImm v -> pure (RImm v)
        RBin op a b -> do
          a0 <- locOf a
          b' <- case b of DCell c -> Left <$> (locOf c >>= noOff); DImm v -> pure (Right v)
          a' <- case (a0, op, b') of
            (NOff base o, OAdd, Right _) -> pure (NOff base o)
            _ -> noOff a0
          case (toCell tNew a', b') of
            _ | NOff base o <- a', Right v <- b' -> (\bc -> RBin OAdd bc (DImm ((v + o) `mod` primeP))) <$> offCell base
            (Just ac, Left bl) -> pure (RBin op ac (maybe (immOf bl) DCell (toCell tNew bl)))
            (Just ac, Right v) -> pure (RBin op ac (DImm v))
            (Nothing, Left bl) | Just bc <- toCell tNew bl -> pure (RBin op bc (immOf a'))
            (Nothing, Left bl) -> pure (RImm (fold op (immV a') (immV bl)))
            (Nothing, Right v) -> pure (RImm (fold op (immV a') v))
      immOf = \case NImm v -> DImm v; _ -> DImm 0
      immV = \case NImm v -> v; _ -> 0
      fold op a b = (case op of OAdd -> a + b; OMul -> a * b) `mod` primeP
  body <- case (ivExit, affine) of
    _
      | Just (h, y, r) <- Map.lookup pc (plFuse pl) -> do
          let cellAt loc = resolve l pl list loc >>= \x -> maybe (Left "O2-BOUND operand is not a cell") Right (toCell tNew x)
          yc <- cellAt y
          rc <- cellAt r
          pure (BAssert (Cell FP h) (RBin OAdd yc (DCell rc)))
    (_, Just af)
      | pc `elem` afExitCopies af -> do
          -- acc = w - c
          w <- either Left (maybe (Left "affine slot is not a cell") Right . toCell tNew) (resolve l pl list (OldAp (afSlot af)))
          pure (BAssert w (RBin OAdd (Cell AP 0) (DCell (Cell FP (lBase l + length (plHomes pl) - 1)))))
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
        a' <- locOf a >>= noOff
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
  hints <- forM (iHints i) $ mapHintCells $ \c -> locOf c >>= \x -> case (toCell tNew x, x) of
    (Just xc, _) -> pure (HCell xc)
    (Nothing, NImm v) -> pure (HImm v)
    _ -> Left ("a hint reads a folded pointer increment at pc " <> show pc)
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
    Nothing -> pure gap
    Just o
      | Just v <- plIV pl, ivSlot v == o -> ivInit v
      | Just v <- plIV pl, Just af <- ivAffine v, afSlot af == o -> do
          acc0 <- srcOfHeader (lSrcs l) o
          let c = Cell FP (lBase l + length (plHomes pl) - 1)
          pure $ case acc0 of
            SFp a -> push (RBin OAdd (Cell FP a) (DCell c))
            SImm x -> push (RBin OAdd c (DImm x))
      | otherwise -> pushSrc <$> srcOfHeader (lSrcs l) o
  pure (homes <> gaps cells)
  where
    push r = Instr (BAssert (Cell AP 0) r) True []
    -- O2-GAP: a frame cell no state variable occupies is never read; a run of two or more is
    -- skipped with one @ap += g@ (one step, g holes) instead of g pushes of 0 (g steps)
    gap = push (RImm 0)
    gaps xs = case span (== gap) xs of
      ([], []) -> []
      ([], y : ys) -> y : gaps ys
      ([g], ys) -> g : gaps ys
      (gs, ys) -> Instr (BAddAp (RImm (fromIntegral (length gs)))) False [] : gaps ys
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
o2Program opts doc = (\(d, r, _, _) -> (d, r)) <$> o2ProgramMap opts doc

-- | As 'o2Program', also returning the pc map (every old instruction that survives -> its new
-- pc) and the O2-INLINE reports (each inlined call site).
o2ProgramMap :: O2Options -> CasmDoc -> P (CasmDoc, [LoopReport], [(Int, Int)], [InlineReport])
o2ProgramMap opts doc0 = do
  (docR, ranges, mapR) <- if o2Range opts then rangeProgram (allowed opts o2Range) (o2ParamTypes opts) doc0 else pure (doc0, [], identityMap doc0)
  (doc, inlines0, mapI) <- if o2Inline opts then inlineProgram (allowed opts o2Inline) docR else pure (docR, [], identityMap docR)
  let mI = Map.fromList mapI
      map0 = [(old, maybe mid snd (Map.lookupGE mid mI)) | (old, mid) <- mapR]
      inlines = ranges <> inlines0
  (docL, reports, map1) <- if o2Loops opts then loopPass opts doc else pure (doc, [], identityMap doc)
  -- O2-DEADRET touches only functions O2 already rewrote (so it never costs a function that
  -- would otherwise stay word for word upstream's, and keep its sierra-casm/v1 claims)
  let touched = Set.fromList ([lrFunction r | r@(LoopReport _ (Right _)) <- reports] <> map irCaller inlines) `Set.difference` o2Skip opts
      deadOk = Set.filter (o2DeadRet . optsFor opts) touched
  (doc', deadRets, map2) <- if o2DeadRet opts then deadRetProgram deadOk docL else pure (docL, [], identityMap docL)
  let m1 = Map.fromList map1
      m2 = Map.fromList map2
      thru m d x = case Map.lookupGE x m of
        Just (_, y) -> y
        Nothing -> sum (map instrSize (docInstrs d))
  pure (doc', reports, [(old, thru m2 doc' (thru m1 docL mid)) | (old, mid) <- map0], inlines <> deadRets)
  where
    identityMap d = let pcs = scanl (+) 0 (map instrSize (docInstrs d)) in zip pcs pcs

loopPass :: O2Options -> CasmDoc -> P (CasmDoc, [LoopReport], [(Int, Int)])
loopPass opts doc = do
  let p = mkProg doc
      loops = [lp | lp@(name, _, _, _, _) <- findLoops p, not (Set.member name (o2Skip opts))]
  results <- forM loops $ \lp@(name, _, _, _, _) ->
    pure $ case transformLoop p (optsFor opts name) lp of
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
  base <- build p opts l Map.empty []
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
         in case [(c, r) | c <- options, Right r <- [build p opts l c []]] of
              (c, r) : _ -> (c, r)
              [] -> (cs, best)
      (consts1, best1) = foldl try (Map.empty, base) cands
  -- O2-COPY: pure copies anywhere in the body (argument and result copies around an inlined
  -- call, not only the tail before the back edge): each is deleted and read through its source
  -- if the loop still builds (a reference before the copy, a merge, a positional reader refuse)
  copyCands <-
    if not (o2Copies opts && o2MidCopies opts) then pure [] else
      fmap concat . forM (Map.keys (lT l)) $ \pc -> do
        i <- instrAt p pc
        free <- positionalFree p l pc
        pure [(pc, oldLoc l pc x) | free, pc `notElem` lHT l, pc /= lBack l, pc `notElem` lTail l, BAssert (Cell AP 0) (RCell x) <- [iBody i], iIncAp i, null (iHints i)]
  let tryC (cs, best) (pc, src) = case build p opts l (Map.insert pc (RLoc src) cs) [] of
        Right r -> (Map.insert pc (RLoc src) cs, r)
        Left _ -> (cs, best)
      (consts2, best2) = foldl tryC (consts1, best1) copyCands
  -- O2-PTR: a pointer increment @q = p + k@ read only as a dereference base (@[[q] + j]@), by a
  -- further increment, or by a copy is folded into its readers (@[[p] + k + j]@, @p + (k + k')@)
  let oldBelow loc t0 = case loc of OldAp u -> u < t0; OldFp _ -> True
  ptrCands <-
    if not (o2Copies opts && o2Ptr opts) then pure [] else
      fmap concat . forM (Map.keys (lT l)) $ \pc -> do
        i <- instrAt p pc
        free <- positionalFree p l pc
        ok <- ptrReadersOnly p l pc
        pure [(pc, oldLoc l pc x, k) | free, ok, pc `notElem` lHT l, pc /= lBack l, BAssert (Cell AP 0) (RBin OAdd x (DImm k)) <- [iBody i], iIncAp i, null (iHints i), k < 2 ^ (14 :: Int), oldBelow (oldLoc l pc x) (lT l Map.! pc)]
  let tryP (cs, best) (pc, src, k) = case build p opts l (Map.insert pc (ROff src k) cs) [] of
        Right r -> (Map.insert pc (ROff src k) cs, r)
        Left _ -> (cs, best)
      (consts, best0) = foldl tryP (consts2, best2) ptrCands
  fuseCands <- if o2Bound opts then boundFusions p l else pure []
  let tryF (fs, best) f = case build p opts l consts (fs <> [f]) of
        Right r -> (fs <> [f], r)
        Left _ -> (fs, best)
  pure (snd (foldl tryF ([], best0) fuseCands))

-- | O2-BOUND candidates (see 'Fuse').
boundFusions :: Prog -> Loop -> P [Fuse]
boundFusions p l = do
  let fixed = [pc | pc <- Map.keys (lT l), pc /= lBack l, pc `notElem` lHT l]
      preds q = [pc | (pc, qs) <- Map.toList (lSuccs l), q `elem` qs, Map.member pc (lT l)]
      -- the straight line before q: unique predecessors, each with q as its only successor
      lineBefore q acc
        | length acc >= 8 = acc
        | [pr] <- preds q, Map.lookup pr (lSuccs l) == Just [q], pr /= lBack l = lineBefore pr (pr : acc)
        | otherwise = acc
  live <- liveHeader p l
  let frameTop = Set.fromList [lKOld l + o | o <- live]
  refs <- fmap Map.fromList . forM (Map.keys (lT l)) $ \pc -> do
    i <- instrAt p pc
    cells <- instrCells i
    pure (pc, [t | c <- cells, OldAp t <- [oldLoc l pc c]])
  let refsOf t = [pc | (pc, ts) <- Map.toList refs, t `elem` ts]
      constAt line loc = case loc of
        OldFp f | f >= 0 -> case srcOfHeader (lSrcs l) (f - length (lSrcs l)) of
          Right (SImm v) -> Just v
          _ -> Nothing
        OldAp tk | tk >= 0 ->
          case [v | q <- line, lT l Map.! q == tk, Right i <- [instrAt p q], BAssert (Cell AP 0) (RImm v) <- [iBody i], iIncAp i] of
            [v] -> Just v
            _ -> Nothing
        _ -> Nothing
  cands <- forM fixed $ \a -> do
    ia <- instrAt p a
    free <- positionalFree p l a
    case (iBody ia, iIncAp ia, iHints ia) of
      (BAssert xc (RBin OAdd rcell (DImm av)), True, []) | free, OldAp tx <- oldLoc l a xc, tx >= 0 -> do
        let rl = oldLoc l a rcell
            ta = lT l Map.! a
            after = take 4 (followLine a)
            -- positions are cells only along one path: code on a branch that cannot reach A
            -- and that A cannot reach uses the same offsets for other cells
            onPath = filter (\q -> q == a || Set.member q (reachAfter a) || Set.member a (reachAfter q))
            followLine q = case Map.lookup q (lSuccs l) of
              Just [nx] | Map.member nx (lT l), nx /= lBack l, preds nx == [q] -> nx : followLine nx
              _ -> []
        bs <- forM after $ \b -> do
          ib <- instrAt p b
          let line = lineBefore b []
          pure $ case (iBody ib, iHints ib) of
            (BAssert kc (RBin OAdd u (DCell v)), []) ->
              let lu = oldLoc l b u
                  lv = oldLoc l b v
                  y | lv == OldAp tx = Just lu
                    | lu == OldAp tx = Just lv
                    | otherwise = Nothing
               in case (y, constAt line (oldLoc l b kc)) of
                    (Just yl, Just c)
                      | yl /= OldAp tx
                      , rl /= OldAp tx
                      , sort (onPath (refsOf tx)) == sort [a, b]
                      , all (`Set.member` reachAfter a) (filter (/= a) (onPath (refsOf ta)))
                      , not (Set.member tx frameTop)
                      , not (Set.member ta frameTop)
                      , a `elem` line ->
                          Just (Fuse a b tx yl rl ((c - av) `mod` primeP))
                    _ -> Nothing
            _ -> Nothing
        pure (take 1 [f | Just f <- bs])
      _ -> pure []
  pure (concat cands)
  where
    reachAfter pc0 =
      let go seen [] = seen
          go seen (q : rest)
            | Set.member q seen || q == lBack l = go seen rest
            | otherwise = go (Set.insert q seen) (fromMaybe [] (Map.lookup q (lSuccs l)) <> rest)
       in go Set.empty (fromMaybe [] (Map.lookup pc0 (lSuccs l)))

-- An array cursor loop can have more entry copies than useful work on
-- its empty path. Compare the arguments first, with the empty return
-- in fallthrough. On the taken edge rebuild the same relative frame
-- including the difference cell. This spends one copy once on a
-- nonempty traversal, saves all entry copies and a jump on an empty
-- one, and adds no holes or per-element work. The only relocated inputs
-- are argument cells, with no hints, writes or other incoming edges.
deferFrame :: Loop -> [Instr] -> Maybe [Int] -> [(Maybe Int, NInstr)]
           -> Maybe [(Maybe Int, NInstr)]
deferFrame l g chain code = do
  guard (null (lPre l) && length g >= 2)
  args <- mapM argCopy g
  let width = length args
      atFrame (Cell FP x) | x < -2 = Just (Cell FP x)
      atFrame (Cell AP x) | x < 0 && x >= -width = Just (args !! (x + width))
      atFrame _ = Nothing
  (Just _, NInstr (Instr (BAssert a (RBin OAdd (Cell AP 0) (DCell b))) True []) Nothing)
    : (br, NInstr (Instr (BJnz (DImm _) (Cell AP (-1))) False []) (Just body))
    : (Just ex, NInstr (Instr (BJump (DImm _) True) False []) (Just finish))
    : rest <- pure code
  guard (body == lBody l && ex == lExit l)
  guard (not (any ((== Just ex) . niTarget . snd) rest))
  guard (case rest of (Just c, _) : _ -> c == body; _ -> False)
  result <- chain
  guard (not (null result) && head result == finish)
  let end = take (length result) (dropWhile ((/= Just finish) . fst) rest)
  guard (map fst end == map Just result)
  NInstr (Instr BRet False []) Nothing <- pure (snd (last end))
  outs <- forM (zip [1..] (init end)) $ \(k, (_, ni)) -> do
    guard (niTarget ni == Nothing)
    src <- case niInstr ni of
      Instr (BAssert (Cell AP 0) (RCell (Cell AP x))) True []
        | x + k < 0 -> atFrame (Cell AP (x + k))
      i -> argCopy i
    pure (Nothing, push src)
  x <- atFrame a
  y <- atFrame b
  let test = Instr (BAssert x (RBin OAdd (Cell AP 0) (DCell y))) True []
      branch = Instr (BJnz (DImm 0) (Cell AP (-1))) False []
      glue' = zip (Just ex : repeat Nothing) (map (\i -> NInstr i Nothing) g)
  pure ([(Just (lEntry l), NInstr test Nothing), (br, NInstr branch (Just ex))]
        <> outs <> [(Nothing, snd (last end))]
        <> glue' <> [(Nothing, push (Cell AP (-width - 1)))] <> rest)
  where
    argCopy (Instr (BAssert (Cell AP 0) (RCell c@(Cell FP x))) True [])
      | x < -2 = Just c
    argCopy _ = Nothing
    push c = NInstr (Instr (BAssert (Cell AP 0) (RCell c)) True []) Nothing

build :: Prog -> O2Options -> Loop -> Map.Map Int Repl -> [Fuse] -> P (Loop, [(Maybe Int, NInstr)], Value)
build p opts l consts0 fuses = do
  let consts = Map.union consts0 (Map.fromList [(fuA f, RLoc (OldAp (fuX f))) | f <- fuses])
  let hoisted = [v | (pc, RHome _) <- Map.toList consts, BAssert _ (RImm v) <- [maybe BRet iBody (Map.lookup pc (pMap p))]]
  pl <- plan p opts l consts hoisted fuses
  checkFloating p l pl
  g <- glue l pl
  let regionPcs = sort (Map.keys (lT l) <> Map.keys (lFloat l))
      deleted = Map.keysSet (plDeleted pl)
  unless (null (lPre l)) $ do
    unless (o2Rotate opts) (Left "a preheader needs the rotated loop (the back edge would target the glue)")
    when (any (`elem` regionPcs) (lPre l)) (Left "the preheader shares code with the loop region")
  -- O2-EXITDUP: the straight-line exit block (fallthrough from the header test's exit up to
  -- a ret or jmp, at most 16 instructions, all in the region) is copied after the
  -- rotated back edge, which then needs no jmp. The copy runs at the same ap offset and
  -- deletion list as the original (the back edge reaches the exit exactly as the header does).
  exitChain <-
    if not (o2Rotate opts && o2ExitDup opts) then pure Nothing else do
      -- An empty jump to a shared exit would leave the extra branch in
      -- place. Follow plain forward jumps within the budget. The original
      -- exit stays available to the zero-trip path and any other users.
      let walk fuel pc acc
            | fuel <= (0 :: Int) = pure Nothing
            | not (Map.member pc (lT l)) = pure Nothing
            | otherwise = do
                i <- instrAt p pc
                case iBody i of
                  BRet -> pure (Just (reverse (pc : acc)))
                  BJump (DImm k) True -> do
                    let stop = Just (reverse (pc : acc))
                        target = toInteger pc + k
                    if k > 0 && target <= toInteger (maxBound :: Int) && not (iIncAp i) && null (iHints i)
                      then do
                        more <- walk (fuel - 1) (fromInteger target) acc
                        pure (maybe stop Just more)
                      else pure stop
                  BJump _ _ -> pure Nothing
                  BCall _ _ -> pure Nothing
                  _ -> fallOf p pc >>= \f -> walk (fuel - 1) f (pc : acc)
      walk 16 (lExit l) []
  -- dead code in the function (not prologue, not region) is dropped
  rendered <- forM regionPcs $ \pc ->
    if Set.member pc deleted then pure [] else
      if pc == lBack l then do
        top <- forM [x | x <- lHT l, not (Set.member x deleted)] (render p l pl)
        let rotated = o2Rotate opts
        exitCode <- case exitChain of
          Just chain -> concat <$> forM chain (\q -> if Set.member q deleted then pure [] else (: []) <$> render p l pl q)
          Nothing -> pure [jumpTo (lExit l)]
        if rotated
          then pure (zip (Just pc : repeat Nothing) (init top <> [(last top) {niTarget = Just (lBody l)}] <> exitCode))
          else pure [(Just pc, jumpTo (lHeader l))]
      else (\n -> [(Just pc, n)]) <$> render p l pl pc
  -- labels for deleted pcs fall to the next emitted instruction
  let code0 = concat rendered
      glueCode = [(Just (if null (lPre l) then lEntry l else lHeader l), NInstr i Nothing) | i <- take 1 g] <> [(Nothing, NInstr i Nothing) | i <- drop 1 g]
      -- O2-PREHEADER: the preheader word for word (its jumps to the header land on the glue,
      -- labelled with the header's pc; the header itself is then reached only by fallthrough)
      preCode = [(Just pc, NInstr i (targetOf pc i)) | pc <- lPre l, Just i <- [Map.lookup pc (pMap p)]]
      unlabelHeader = if null (lPre l) || null g then id else map (\(lab, n) -> (if lab == Just (lHeader l) then Nothing else lab, n))
      deferred = deferFrame l g exitChain code0
      code = fromMaybe (preCode <> glueCode <> unlabelHeader code0) deferred
      witness =
        object
          [ "header_pc" .= lHeader l
          , "deferred_frame" .= maybe False (const True) deferred
          , "back_edge_pc" .= lBack l
          , "k_old" .= lKOld l
          , "k_new" .= plKNew pl
          , "deleted_pushes" .= [object ["pc" .= pc, "replaced_by" .= showRepl r] | (pc, r) <- Map.toList (plDeleted pl)]
          , "fp_homes" .= map (\r -> instrText (Instr (BAssert (Cell AP 0) r) True [])) (plHomes pl)
          , "frame" .= [object ["old" .= o, "new" .= showCarry c] | (o, c) <- Map.toList (plCarry pl)]
          , "induction_variable" .= fmap (\v -> object ["slot" .= ivSlot v, "sign" .= ivSign v, "invariant" .= showLoc (ivE v), "test_pc" .= ivTestPc v, "step_pc" .= ivStepPc v, "exit_copies" .= ivExitCopies v, "affine" .= fmap (\af -> object ["slot" .= afSlot af, "a" .= show (afA af), "mul_pc" .= afMulPc af, "add_pc" .= afAddPc af, "exit_copies" .= afExitCopies af, "c_home" .= ("fp:" <> show (lBase l + length (plHomes pl) - 1))]) (ivAffine v)]) (plIV pl)
          , "rotated" .= o2Rotate opts
          , "exit_duplicated" .= maybe [] id exitChain
          , "mid_copies" .= [pc | (pc, RLoc _) <- Map.toList (plDeleted pl), pc `notElem` lTail l, maybe True (\v -> pc /= ivTestPc v) (plIV pl), isCopy pc]
          , "pointer_folds" .= [object ["pc" .= pc, "base" .= showLoc x, "offset" .= show k] | (pc, ROff x k) <- Map.toList (plDeleted pl)]
          , "bound_fusions" .= [object ["deleted_pc" .= fuA f, "assert_pc" .= fuB f, "x" .= fuX f, "home" .= ("fp:" <> show h), "c_minus_a" .= show (fuC f)] | f <- fuses, Just (h, _, _) <- [Map.lookup (fuB f) (plFuse pl)]]
          , "prologue" .= map showSrc (lSrcs l)
          , "preheader" .= lPre l
          , "glue_cells" .= sum [case iBody i of BAddAp (RImm k) -> fromInteger k; _ -> 1 :: Int | i <- g]
          , "glue_gaps_skipped" .= sum [fromInteger k :: Int | Instr (BAddAp (RImm k)) _ _ <- g]
          , "header_test" .= lHT l
          , "tail" .= lTail l
          ]
  when (null g && Map.size (plCarry pl) > 0 && minimum (0 : [q | Frame q <- Map.elems (plCarry pl)]) < 0) (Left "empty glue")
  pure (l, code, witness)
  where
    isCopy pc = case Map.lookup pc (pMap p) of
      Just (Instr (BAssert (Cell AP 0) (RCell _)) True []) -> True
      _ -> False
    jumpTo t = NInstr (Instr (BJump (DImm 0) True) False []) (Just t)
    showLoc = \case OldAp t -> "ap:" <> show t; OldFp c -> "fp:" <> show c
    showRepl = \case RLoc x -> showLoc x; RConst v -> "imm:" <> show v; RHome h -> "home:fp:" <> show h; ROff x k -> showLoc x <> "+" <> show k
    showCarry = \case
      Frame q -> "frame:" <> show q
      Invariant (NFp c) -> "invariant:fp:" <> show c
      Invariant (NAp c) -> "invariant:ap:" <> show c
      Invariant (NImm v) -> "invariant:imm:" <> show v
      Invariant (NOff _ _) -> "invariant:offset"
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
          Nothing
            | old == pSize p -> Left "a call to the end of the code (an end-of-program pointer: get_builtin_costs, box_from_fp); O2 has no relocation rule for it and casm-o2 none for the pointer it yields"
            | otherwise -> Left ("no label for old pc " <> show old)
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

-- * Inlining (O2-INLINE)

-- | One inlined call: the caller, the call's pc (in the program the step started from), the
-- callee, its ap change, and how many caller references below the call were moved up by 2.
data InlineReport = InlineReport
  { irKind :: !String
  -- ^ @inline@ (O2-INLINE) or @range@ (O2-RANGE)
  , irCaller :: !String
  , irCallPc :: !Int
  , irCallee :: !String
  , irCalleeDelta :: !Int
  , irFixed :: !Int
  , irInstrs :: !Int
  , irShared :: !Int
  -- ^ instructions of shared code (reached with and without the call) copied for the call's paths
  }

inlineReportJson :: InlineReport -> Value
inlineReportJson r =
  object
    [ "kind" .= irKind r
    , "caller" .= irCaller r
    , "call_pc" .= irCallPc r
    , "callee" .= irCallee r
    , "callee_ap_change" .= irCalleeDelta r
    , "caller_refs_moved" .= irFixed r
    , "callee_instructions" .= irInstrs r
    , "shared_instructions_copied" .= irShared r
    ]

-- | Labels of the inlined program: an old pc, or a callee pc inside the copy at a call site.
data Label = LOld !Int | LInl !Int !Int | LDup !Int !Int
  deriving stock (Eq, Ord, Show)

-- | Inlines, one site at a time (each step re-analyses the program), every call inside a loop
-- region whose callee is loop-free, at most 96 instructions, reaches every pc with one ap offset,
-- never reads its return frame (@[fp - 1]@, @[fp - 2]@), and whose removal of the call's two frame
-- cells the caller can absorb ('inlineSite'). Returns the new program, the sites and the pc map
-- (every original pc -> its pc in the result; an inlined call maps to its copy's first word).
inlineProgram :: (String -> Bool) -> CasmDoc -> P (CasmDoc, [InlineReport], [(Int, Int)])
inlineProgram ok doc0 = go (0 :: Int) doc0 [] (let pcs = scanl (+) 0 (map instrSize (docInstrs doc0)) in Map.fromList (zip pcs pcs))
  where
    go n doc acc m
      | n >= 16 = pure (doc, reverse acc, Map.toList m)
      | otherwise = do
          let p = mkProg doc
              sites =
                [ (l, c)
                | lp@(name, _, _, _, _) <- findLoops p
                , ok name
                , Right l <- [analyse p lp]
                , (c, _) <- Map.toList (lT l)
                , c /= lBack l
                , Just i <- [Map.lookup c (pMap p)]
                , BCall (DImm _) True <- [iBody i]
                ]
          case [x | Right x <- [inlineSite p l c | (l, c) <- sites]] of
            [] -> pure (doc, reverse acc, Map.toList m)
            (doc', r, step') : _ ->
              let sm = Map.fromList step'
                  move x = case Map.lookupGE x sm of
                    Just (_, y) -> y
                    Nothing -> sum (map instrSize (docInstrs doc'))
               in go (n + 1) doc' (r : acc) (Map.map move m)

-- | Inlines the call at @c@ in loop @l@, or says why not.
inlineSite :: Prog -> Loop -> Int -> P (CasmDoc, InlineReport, [(Int, Int)])
inlineSite p l c = do
  ci <- instrAt p c
  e <- case iBody ci of
    BCall (DImm k) True -> pure (c + fromInteger k)
    _ -> Left "not a relative call"
  callee <- maybe (Left "call target is not a function entry") Right (lookupFunc p e)
  when (e == lEntry l) (Left "recursive call")
  when (Map.member c (lFloat l)) (Left "call in floating code")
  -- the callee: every pc with one ap offset, every ret with the same ap change, no loop
  (seen, exits) <- explore (step p (apDelta p [e])) (const False) e 0
  d <- case Set.toList (Set.fromList exits) of
    [x] -> pure x
    _ -> Left "callee ap change differs by path"
  when (Map.size seen > 96) (Left "callee too large")
  forM_ (Map.keys seen) $ \q -> do
    i <- instrAt p q
    cells <- instrCells i
    when (any (\x -> x == Cell FP (-1) || x == Cell FP (-2)) cells) (Left "callee reads its return frame")
    case targetOf q i of
      Just t | t <= q, not (isCall i) -> Left "callee has a backward jump"
      _ -> pure ()
    case iBody i of
      BJump (DImm _) True -> pure ()
      BJump _ _ -> Left "callee has an absolute or indirect jump"
      BJnz (DImm _) _ -> pure ()
      BJnz _ _ -> Left "callee has an indirect jnz"
      BCall (DImm _) True -> pure ()
      BCall _ _ -> Left "callee has an absolute or indirect call"
      BAddAp (RImm _) -> pure ()
      BAddAp _ -> Left "callee has a non-constant ap += "
      _ -> pure ()
  -- the caller: code after the call sees ap 2 lower; cells pushed before the call keep their
  -- addresses, so references to them move up by 2; nothing may read the call's frame cells
  let tc = lT l Map.! c
      delta = apDelta p []
      succsIn pc ap
        | pc < lHeader l || pc >= lEnd l = Left "the region leaves its function"
        | otherwise = step p delta pc ap
  fallC <- fallOf p c
  -- every (pc, ap) after the call on its paths (the back edge cut), and the pcs code that did
  -- not call also reaches: those (a shared panic tail) are copied for the call's paths
  afterPairs <- reachPairs' succsIn (== lBack l) fallC (tc + 2 + d)
  otherPairs <- reachPairs' succsIn (\q -> q == lBack l || q == c) (lHeader l) 0
  let afterAps = Map.fromListWith (<>) [(q, [a]) | (q, a) <- afterPairs, q /= lBack l]
      other = Set.fromList [q | (q, _) <- otherPairs, q /= c]
      shared = Set.filter (`Set.member` other) (Map.keysSet afterAps)
  -- only calls on the way to the back edge (a call on a panic path runs once; copying it
  -- would only grow the code)
  unless (any ((== lBack l) . fst) afterPairs) (Left "the call is not on the way to the back edge")
  when (any (`Set.member` shared) [q | (q, _) <- afterPairs, lBack l `elem` either (const []) (map edgeTo) (succsIn q 0)]) (Left "shared code reaches the back edge")
  live <- liveHeader p l
  unless (all (\o -> lKOld l + o >= tc + 2) live) (Left "the header frame holds cells pushed before the call")
  moves <- fmap Map.fromList . forM (Map.toList afterAps) $ \(q, aps) -> do
    i <- instrAt p q
    cells <- instrCells i
    let pos j = [a + j | a <- aps]
        lows = [(j, all (< tc) (pos j)) | Cell AP j <- cells]
    when (any (\(Cell _ j) -> any (\x -> x == tc || x == tc + 1) (pos j)) [x | x@(Cell AP _) <- cells]) (Left "the caller reads the call's frame cells")
    unless (and [all (< tc) (pos j) || all (>= tc + 2) (pos j) | Cell AP j <- cells]) (Left "a reference after the call is below it on one path and above on another")
    pure (q, Set.fromList [j | (j, True) <- lows])
  let moveCaller q cell = case cell of
        Cell AP j | maybe False (Set.member j) (Map.lookup q moves) -> Cell AP (j + 2)
        x -> x
      calleePcs = Map.keys seen
      lastPc = last calleePcs
      conv q cell = case cell of
        Cell FP k
          | k >= 0 -> Cell AP (k - seen Map.! q)
          | otherwise -> Cell AP (k + 2 - seen Map.! q)
        x -> x
      -- after the call, a jump into shared code goes to its copy
      afterTarget t = if Set.member t shared then LDup c t else LOld t
      retTo = afterTarget fallC
      fallsInto q = Set.member q shared
  inl <- fmap concat . forM calleePcs $ \q -> do
    i <- instrAt p q
    i' <- mapInstrCells (conv q) i
    let lab = Just (LInl c q)
    pure $ case iBody i of
      BRet
        | q == lastPc, not (fallsInto fallC) -> [(lab, Nothing, Nothing)]
        | otherwise -> [(lab, Just (Instr (BJump (DImm 0) True) False []), Just retTo)]
      _ -> [(lab, Just i', fmap (\t -> if isCall i then LOld t else LInl c t) (targetOf q i))]
  -- the copies of the shared code, laid out at the end of the caller (in pc order, so each
  -- falls through to its successor's copy)
  dups <- fmap concat . forM (Set.toList shared) $ \q -> do
    i <- instrAt p q
    i' <- mapInstrCells (moveCaller q) i
    pure [(Just (LDup c q), Just i', fmap (\t -> if isCall i then LOld t else afterTarget t) (targetOf q i))]
  -- the whole program: the call replaced by the copy, code after it moved, shared code copied
  let lastOfCaller = fst (Map.findMax (fst (Map.split (lEnd l) (pMap p))))
  items <- fmap concat . forM (Map.toList (pMap p)) $ \(q, i) -> do
    body <-
      if q == c
        then pure ((Just (LOld c), Nothing, Nothing) : inl)
        else
          if Map.member q afterAps && not (Set.member q shared)
            then do
              i' <- mapInstrCells (moveCaller q) i
              f <- fallOf p q
              let target = fmap (\t -> if isCall i then LOld t else afterTarget t) (targetOf q i)
                  falls = case iBody i of BRet -> False; BJump _ _ -> False; _ -> True
                  bridge = [(Nothing, Just (Instr (BJump (DImm 0) True) False []), Just (LDup c f)) | falls, fallsInto f]
              pure ((Just (LOld q), Just i', target) : bridge)
            else pure [(Just (LOld q), Just i, LOld <$> targetOf q i)]
    pure (body <> (if q == lastOfCaller then dups else []))
  (doc', labels) <- relocateL p items
  pure
    ( doc'
    , InlineReport "inline" (lFunc l) c (fName callee) d (Map.size (Map.filter (not . Set.null) moves)) (length [() | (_, Just _, _) <- inl]) (Set.size shared)
    , [(old, new) | (LOld old, new) <- Map.toList labels]
    )
  where
    isCall i = case iBody i of BCall _ _ -> True; _ -> False
    edgeTo = \case Next q _ -> q; Exit _ -> -1

-- | Every (pc, ap) pair reachable from @(start, ap0)@, not following @stop@ (whose pairs are kept).
reachPairs' :: (Int -> Int -> P [Edge]) -> (Int -> Bool) -> Int -> Int -> P [(Int, Int)]
reachPairs' succs stop start ap0 = go [(start, ap0)] Set.empty
  where
    go [] seen = pure (Set.toList seen)
    go (x@(pc, ap) : rest) seen
      | Set.member x seen = go rest seen
      | Set.size seen > 20000 = Left "region too large"
      | stop pc = go rest (Set.insert x seen)
      | otherwise = do
          es <- succs pc ap
          go ([(q, a) | Next q a <- es] <> rest) (Set.insert x seen)

-- | Rewrites every cell of an instruction (body and hints).
mapInstrCells :: (Cell -> Cell) -> Instr -> P Instr
mapInstrCells f i = do
  hints <- forM (iHints i) (mapHintCells (pure . HCell . f))
  let doi = \case DCell x -> DCell (f x); x -> x
      res = \case
        RCell x -> RCell (f x)
        RDD x k -> RDD (f x) k
        RImm v -> RImm v
        RBin op a b -> RBin op (f a) (doi b)
      body = case iBody i of
        BAssert a r -> BAssert (f a) (res r)
        BJump t r -> BJump (doi t) r
        BJnz t x -> BJnz (doi t) (f x)
        BCall t r -> BCall (doi t) r
        BRet -> BRet
        BAddAp r -> BAddAp (res r)
  pure i {iBody = body, iHints = hints}

-- | Lays out labelled items (an item without an instruction only labels the next one) and
-- recomputes relative jump and call offsets; function entries follow their old pcs.
relocateL :: Prog -> [(Maybe Label, Maybe Instr, Maybe Label)] -> P (CasmDoc, Map.Map Label Int)
relocateL p items = do
  let go _ [] = []
      go pc ((lab, mi, t) : rest) = case mi of
        Nothing -> (lab, pc, Nothing) : go pc rest
        Just i -> (lab, pc, Just (i, t)) : go (pc + instrSize i) rest
      placed = go 0 items
      labels = Map.fromList [(x, pc) | (Just x, pc, _) <- placed]
  out <- forM [(pc, i, t) | (_, pc, Just (i, t)) <- placed] $ \(pc, i, t) -> case t of
    Nothing -> pure i
    Just x -> do
      new <- maybe (Left ("no label " <> show x)) Right (Map.lookup x labels)
      let off = toInteger (new - pc)
      pure i {iBody = case iBody i of
        BJump _ rel -> BJump (DImm off) rel
        BJnz _ cnd -> BJnz (DImm off) cnd
        BCall _ rel -> BCall (DImm off) rel
        b -> b}
  fs <- forM (pFuncs p) $ \f -> maybe (Left "function entry vanished") (\x -> Right f {fEntry = x}) (Map.lookup (LOld (fEntry f)) labels)
  pure (CasmDoc fs out, labels)

-- * The entry range test (O2-RANGE)

-- | O2-RANGE: in a function no other function calls (an entry point), upstream's lowering of
-- @int_range_try_new(0, end)@ with @end@ the last parameter, whose Sierra type is an unsigned
-- integer of at most 128 bits:
--
-- > P0: [ap + 0] = 0, ap++
-- > P1: [fp + -3] = [ap + 0] + [ap + -1], ap++        d = end - 0
-- > P2: jmp rel T if [ap + 0] != 0, ap++  %{ memory[ap] = d < 2**128 %}
-- > F:  ...                                        d < 0: the empty range (never, by the type)
-- > T:  [ap + -2] = [[fp + r] + 0]                 range check d
-- >     [ap + 0] = [fp + r] + 1, ap++              the range-check pointer after it
--
-- The type invariant @end < 2^128@ makes @F@ unreachable and @T@'s range check redundant: P0,
-- P1, P2 and the check are deleted, the pointer is passed on unchanged (one range-check cell
-- fewer), copies of P0's cell become the immediate 0, the code after them reads cells below the
-- deleted ones 3 deeper, and code only @F@ reached is dropped (a jump to the next instruction
-- left behind is dropped too). The function's ap change drops by 3, so only functions without
-- callers in the program qualify. ASSUMPTION: the caller passes a value of the declared type.
rangeProgram :: (String -> Bool) -> Map.Map String [String] -> CasmDoc -> P (CasmDoc, [InlineReport], [(Int, Int)])
rangeProgram ok types doc0 = go (0 :: Int) doc0 [] (let pcs = scanl (+) 0 (map instrSize (docInstrs doc0)) in Map.fromList (zip pcs pcs))
  where
    go n doc acc m
      | n >= 8 = pure (doc, reverse acc, Map.toList m)
      | otherwise = do
          let p = mkProg doc
              called = Set.fromList [pc + fromInteger k | (pc, i) <- Map.toList (pMap p), BCall (DImm k) True <- [iBody i]]
              cands =
                [ (last tys, f, pc)
                | f <- pFuncs p
                , not (Set.member (fEntry f) called)
                , ok (fName f)
                , Just tys <- [Map.lookup (fName f) types]
                , not (null tys)
                , last tys `elem` ["u8", "u16", "u32", "u64", "u128", "usize"]
                , let (lo, hi) = funcRange p (fEntry f)
                , (pc, _) <- Map.toList (fst (Map.split hi (snd (Map.split (lo - 1) (pMap p)))))
                ]
          case [x | Right x <- [rangeSite p ty f pc | (ty, f, pc) <- cands]] of
            [] -> pure (doc, reverse acc, Map.toList m)
            (doc', r, step') : _ ->
              let sm = Map.fromList step'
                  move x = case Map.lookupGE x sm of
                    Just (_, y) -> y
                    Nothing -> sum (map instrSize (docInstrs doc'))
               in go (n + 1) doc' (r : acc) (Map.map move m)

rangeSite :: Prog -> String -> Func -> Int -> P (CasmDoc, InlineReport, [(Int, Int)])
rangeSite p lastTy f p1 = do
  i1 <- instrAt p p1
  unless (iBody i1 == BAssert (Cell FP (-3)) (RBin OAdd (Cell AP 0) (DCell (Cell AP (-1)))) && iIncAp i1 && null (iHints i1)) (Left "no d = end - start")
  p0 <- case Map.lookupLT p1 (pMap p) of
    Just (q, i) | iBody i == BAssert (Cell AP 0) (RImm 0), iIncAp i, null (iHints i), q + instrSize i == p1 -> pure q
    _ -> Left "start is not a pushed 0"
  p2 <- fallOf p p1
  i2 <- instrAt p p2
  tPc <- case (iBody i2, iIncAp i2, iHints i2) of
    (BJnz (DImm k) (Cell AP 0), True, [h]) | isTestD h -> pure (p2 + fromInteger k)
    _ -> Left "no d < 2^128 test"
  it <- instrAt p tPc
  rcOff <- case (iBody it, iIncAp it, iHints it) of
    (BAssert (Cell AP (-2)) (RDD (Cell FP r) 0), False, []) -> pure r
    _ -> Left "no range check of d"
  pPc <- fallOf p tPc
  ip <- instrAt p pPc
  unless (iBody ip == BAssert (Cell AP 0) (RBin OAdd (Cell FP rcOff) (DImm 1)) && iIncAp ip && null (iHints ip)) (Left "no rc + 1 after the check")
  let (lo, hi) = funcRange p (fEntry f)
      delta = apDelta p []
      unknownCall i = case iBody i of
        BCall (DImm k) True -> either (const True) (const False) . delta . (+ fromInteger k)
        _ -> const False
      -- ap offsets from the entry; P2 goes to T only (F is unreachable by the type); a call
      -- whose callee has no fixed ap change ends the tracked part
      succs pc ap
        | pc < lo || pc >= hi = Left "leaves the function"
        | pc == p2 = pure [Next tPc (ap + 1)]
        | otherwise = do
            i <- instrAt p pc
            if unknownCall i pc then pure [] else step p delta pc ap
  pairs <- reachPairs' succs (const False) (fEntry f) 0
  let apsAt = Map.fromListWith Set.union [(q, Set.singleton a) | (q, a) <- pairs]
  when (any ((> 1) . Set.size) (Map.elems apsAt)) (Left "a pc with two ap offsets")
  let apOf q = Set.findMin (apsAt Map.! q)
      tP0 = apOf p0
      tracked = Map.keysSet apsAt
      succOf q = either (const []) (\es -> [x | Next x _ <- es]) (succs q (apOf q))
      close seen [] = seen
      close seen (q : rest)
        | Set.member q seen = close seen rest
        | otherwise = close (Set.insert q seen) (succOf q <> rest)
      fromT = close Set.empty [tPc]
      deleted = Set.fromList [p0, p1, p2, tPc]
  unless (all (`Set.member` tracked) [p0, p1, p2, tPc, pPc]) (Left "the test is not on a tracked path")
  -- nothing before P0 is reached again after T (a merge would see two ap offsets)
  forM_ (Set.toList tracked) $ \q -> when (not (Set.member q fromT) && any (`Set.member` fromT) (succOf q) && q /= p2) (Left "code after the test merges with code before it")
  -- every reader after T: cells below P0 move 3 deeper; P0's cell is read only by copies (they
  -- become the immediate 0); the deleted d and flag cells are not read
  fixed <- forM (Set.toList (Set.difference fromT deleted)) $ \q -> do
    i <- instrAt p q
    cells <- instrCells i
    let posOf j = apOf q + j
    forM_ [j | Cell AP j <- cells] $ \j ->
      when (posOf j == tP0 + 1 || posOf j == tP0 + 2) (Left "d or the test flag is read")
    let copyOfStart = case iBody i of
          BAssert (Cell AP 0) (RCell (Cell AP j)) -> posOf j == tP0 && iIncAp i && null (iHints i)
          _ -> False
    when (not copyOfStart && any (\j -> posOf j == tP0) [j | Cell AP j <- cells]) (Left "start is read by more than a copy")
    let mv = \case
          Cell AP j | posOf j < tP0 -> Cell AP (j + 3)
          x -> x
    i' <- if copyOfStart then pure i {iBody = BAssert (Cell AP 0) (RImm 0)} else mapInstrCells mv i
    pure (q, if q == pPc then i' {iBody = BAssert (Cell AP 0) (RCell (Cell FP rcOff))} else i')
  -- code after a call with no fixed ap change: it may read the callee's returns and its own
  -- pushes, never a cell pushed before the call (that would have moved)
  let barriers = [(fall, maybe 0 fReturns (lookupFunc p (q + fromInteger k))) | q <- Set.toList fromT, Right i <- [instrAt p q], unknownCall i q, BCall (DImm k) True <- [iBody i], Right fall <- [fallOf p q]]
  forM_ barriers $ \(start, r) -> do
    seg <- reachPairs' (\pc ap -> if pc < lo || pc >= hi then Left "leaves the function" else instrAt p pc >>= \i -> if unknownCall i pc then pure [] else step p delta pc ap) (const False) start 0
    forM_ seg $ \(q, a) -> do
      i <- instrAt p q
      cells <- instrCells i
      unless (all (\case Cell AP j -> a + j >= negate r; _ -> True) cells) (Left "code after a call reads below the call's returns")
      when (unknownCall i q) (Left "two calls with no fixed ap change")
  let fixedMap = Map.fromList fixed
      live = Set.union tracked (Set.fromList (concat [[q | (q, _) <- seg] | (start, _) <- barriers, Right seg <- [reachPairs' (\pc ap -> if pc < lo || pc >= hi then Left "out" else step p delta pc ap) (const False) start 0]]))
      inF q = q >= lo && q < hi
      emitted = [q | q <- Map.keys (pMap p), not (inF q) || (Set.member q live && not (Set.member q deleted))]
      nextEmitted q = case dropWhile (<= q) emitted of x : _ -> Just x; [] -> Nothing
      -- a label of a dropped pc falls to the next emitted instruction
      resolveL t = if t `elem` emitted then t else fromMaybe t (nextEmitted t)
      items =
        [ case Map.lookup q fixedMap of
            _ | inF q, not (q `elem` emitted) -> (Just (LOld q), Nothing, Nothing)
            Just i' -> item q i'
            Nothing -> item q i
        | (q, i) <- Map.toList (pMap p)
        ]
      item q i = case (iBody i, targetOf q i) of
        (BJump (DImm _) True, Just t) | inF q, not (iIncAp i), nextEmitted q == Just (resolveL t) -> (Just (LOld q), Nothing, Nothing)
        _ -> (Just (LOld q), Just i, LOld <$> targetOf q i)
  (doc', labels) <- relocateL p items
  pure
    ( doc'
    , InlineReport "range" (fName f) p1 ("int_range_try_new(0, end), end: " <> lastTy) (-3) (length fixed) 0 0
    , [(old, new) | (LOld old, new) <- Map.toList labels]
    )
  where
    isTestD h = case h of
      Object o -> case KeyMap.toList o of
        [(k, Object b)] -> Key.toString k == "TestLessThan" && KeyMap.lookup (Key.fromString "lhs") b == Just (object ["Deref" .= object ["register" .= ("AP" :: String), "offset" .= (-1 :: Int)]])
          && fmap isTwo128 (KeyMap.lookup (Key.fromString "rhs") b) == Just True
          && KeyMap.lookup (Key.fromString "dst") b == Just (object ["register" .= ("AP" :: String), "offset" .= (0 :: Int)])
        _ -> False
      _ -> False
    isTwo128 v = case v of
      Object o -> case KeyMap.lookup (Key.fromString "Immediate") o of
        Just (String t) -> t == "0x100000000000000000000000000000000"
        _ -> False
      _ -> False

-- * Dead return cells (O2-DEADRET)

-- | O2-DEADRET: a function with one call site in the program and no fixed ap change (a rewritten
-- loop: its caller already reads only cells pushed after the call, or the callee's return cells
-- right below ap) returns only the return cells that caller reads. Every @ret@ of the callee must
-- be preceded by exactly its return pushes (a straight line, no jump into it); the dead pushes are
-- deleted and the kept ones re-addressed; the caller's references to return cells are
-- re-addressed. Refused if any @ret@ or @call@ of the caller consumes a return cell by position.
-- Only applied when both functions are already rewritten by O2 (@touched@).
deadRetProgram :: Set.Set String -> CasmDoc -> P (CasmDoc, [InlineReport], [(Int, Int)])
deadRetProgram touched doc0 = go (0 :: Int) doc0 [] (let pcs = scanl (+) 0 (map instrSize (docInstrs doc0)) in Map.fromList (zip pcs pcs))
  where
    go n doc acc m
      | n >= 8 = pure (doc, reverse acc, Map.toList m)
      | otherwise = do
          let p = mkProg doc
              calls = [(pc, pc + fromInteger k) | (pc, i) <- Map.toList (pMap p), BCall (DImm k) True <- [iBody i]]
              sites =
                [ (c, g)
                | g <- pFuncs p
                , Set.member (fName g) touched
                , [c] <- [[c | (c, e) <- calls, e == fEntry g]]
                , Just caller <- [funcOf p c]
                , Set.member (fName caller) touched
                , fName caller /= fName g
                ]
          case [x | Right x <- [deadRetSite p c g | (c, g) <- sites]] of
            [] -> pure (doc, reverse acc, Map.toList m)
            (doc', r, step') : _ ->
              let sm = Map.fromList step'
                  move x = case Map.lookupGE x sm of
                    Just (_, y) -> y
                    Nothing -> sum (map instrSize (docInstrs doc'))
               in go (n + 1) doc' (r : acc) (Map.map move m)

funcOf :: Prog -> Int -> Maybe Func
funcOf p pc = case [f | f <- pFuncs p, fEntry f <= pc] of
  [] -> Nothing
  fs -> Just (foldr1 (\a b -> if fEntry a >= fEntry b then a else b) fs)

deadRetSite :: Prog -> Int -> Func -> P (CasmDoc, InlineReport, [(Int, Int)])
deadRetSite p c g = do
  let r = fReturns g
      delta = apDelta p []
  when (either (const False) (const True) (delta (fEntry g))) (Left "the callee has a fixed ap change")
  caller <- maybe (Left "no caller function") Right (funcOf p c)
  let (lo, hi) = funcRange p (fEntry caller)
      unknownAt i pc = case iBody i of
        BCall (DImm k) True -> either (const True) (const False) (delta (pc + fromInteger k))
        _ -> False
      succs pc ap
        | pc < lo || pc >= hi = Left "leaves the caller"
        | otherwise = instrAt p pc >>= \i -> if unknownAt i pc then pure [] else step p delta pc ap
  fall <- fallOf p c
  seg <- reachPairs' succs (const False) fall 0
  let apsAt = Map.fromListWith Set.union [(q, Set.singleton a) | (q, a) <- seg]
  when (any ((> 1) . Set.size) (Map.elems apsAt)) (Left "caller code after the call has two ap offsets")
  -- which return cells the caller reads; positional consumers must not reach them
  usedL <- forM (Map.toList apsAt) $ \(q, as) -> do
    let a = Set.findMin as
    i <- instrAt p q
    cells <- instrCells i
    let poss = [a + j | Cell AP j <- cells]
    when (any (< negate r) poss) (Left "the caller reads below the return cells")
    let window n = [a - n .. a - 1]
        overlaps n = any (\x -> x >= negate r && x < 0) (window n)
    case iBody i of
      BRet | overlaps (fReturns caller) -> Left "the caller returns a return cell by position"
      BCall (DImm k) True | overlaps (maybe 1000 fParams (lookupFunc p (q + fromInteger k))) -> Left "the caller passes a return cell by position"
      BCall _ _ -> Left "indirect call"
      _ -> pure [x + r | x <- poss, x < 0]
  let used = Set.fromList (concat usedL)
      dead = [u | u <- [0 .. r - 1], not (Set.member u used)]
      r' = r - length dead
  when (null dead) (Left "every return cell is read")
  -- the callee's rets: each preceded by its r return pushes in a straight line
  let (glo, ghi) = funcRange p (fEntry g)
      gPcs = [q | q <- Map.keys (pMap p), q >= glo, q < ghi]
      targets = Set.fromList [t | q <- Map.keys (pMap p), Just i <- [Map.lookup q (pMap p)], Just t <- [targetOf q i]]
      rets = [q | q <- gPcs, Just i <- [Map.lookup q (pMap p)], iBody i == BRet]
  blocks <- forM rets $ \rp -> do
    let before = reverse (takeWhile (< rp) gPcs)
        block = reverse (take r before)
    unless (length block == r) (Left "a ret without its return pushes")
    forM_ (drop 1 block <> [rp]) $ \q -> when (Set.member q targets) (Left "a jump into the return pushes")
    forM_ block $ \q -> do
      i <- instrAt p q
      cells <- instrCells i
      unless (iIncAp i && null (iHints i) && Cell AP 0 `elem` cells && all (\case Cell AP j -> j <= 0; _ -> True) cells) (Left "a return push is not a plain push")
      f' <- fallOf p q
      unless (f' `elem` (drop 1 block <> [rp])) (Left "return pushes are not a straight line")
      case iBody i of
        BJump _ _ -> Left "jump in the return pushes"
        BJnz _ _ -> Left "jnz in the return pushes"
        BCall _ _ -> Left "call in the return pushes"
        _ -> pure ()
    pure block
  -- re-address: in a block, push i (ap = s + i) reading [ap + j]: a cell before the block keeps its
  -- address; a block cell m (kept) moves to m - #dead below m
  let deadSet = Set.fromList dead
      newIdx u = u - length (filter (< u) dead)
  rewrites <- fmap concat . forM blocks $ \block -> forM (zip [0 ..] block) $ \(ix, q) -> do
    i <- instrAt p q
    if Set.member ix deadSet then pure (q, Nothing) else do
      let apNew = newIdx ix
          mv = \case
            Cell AP j
              | ix + j < 0 -> Right (Cell AP (j + (ix - apNew)))
              | Set.member (ix + j) deadSet -> Left "a kept return push reads a dead one"
              | otherwise -> Right (Cell AP (newIdx (ix + j) - apNew))
            x -> Right x
      cells <- instrCells i
      mapM_ mv cells
      i' <- mapInstrCells (either (const (Cell AP 0)) id . mv) i
      pure (q, Just i')
  -- the caller: a read of return cell u at post-call offset a becomes newIdx u - r' relative
  callerFix <- forM (Map.toList apsAt) $ \(q, as) -> do
    let a = Set.findMin as
        mv = \case
          Cell AP j | a + j < 0 -> Cell AP (newIdx (a + j + r) - r' - a)
          x -> x
    i <- instrAt p q
    i' <- mapInstrCells mv i
    pure (q, Just i')
  let rw = Map.fromList (rewrites <> callerFix)
      items =
        [ case Map.lookup q rw of
            Just Nothing -> (Just (LOld q), Nothing, Nothing)
            Just (Just i') -> (Just (LOld q), Just i', LOld <$> targetOf q i)
            Nothing -> (Just (LOld q), Just i, LOld <$> targetOf q i)
        | (q, i) <- Map.toList (pMap p)
        ]
  (CasmDoc fs out, labels) <- relocateL p items
  let fs' = [if fName f == fName g then f {fReturns = r'} else f | f <- fs]
  pure
    ( CasmDoc fs' out
    , InlineReport "dead-return" (fName caller) c (fName g) (negate (length dead)) (length callerFix) (length [() | (_, Nothing) <- rewrites]) 0
    , [(old, new) | (LOld old, new) <- Map.toList labels]
    )
