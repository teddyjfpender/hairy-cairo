{-# LANGUAGE OverloadedStrings #-}

-- | Rule O1-LOOP: loop-native back edges in Sierra (07 addendum A.6, path S used off-chain).
--
-- Upstream lowers a Cairo loop to a function that calls itself in tail position:
--
-- > F: disable_ap_tracking; ...; store_temp(a_1..a_n); function_call<F>(a_1..a_n) -> (r..); return(r..)
--
-- Each iteration then pays @call@ and @ret@ and re-pushes every argument, including those that
-- never change. This rule replaces each self tail call by a backward @jump@ to a loop header in
-- the same frame:
--
-- > F: disable_ap_tracking; [entry]; H: ...; store_temp(a_j, j not invariant); rename(a_j -> p_j); jump H
--
-- * A parameter is /invariant/ when every tail call passes it back unchanged and nothing on a path
--   to a tail call redefines it except @dup@. It then stays in its caller-frame cell (@[fp - k]@)
--   and is never copied again; its trailing @store_temp@ is removed.
-- * [entry] establishes, before the header, the same stack layout the tail sites leave: either
--   the non-invariant parameters are stored in argument order (@EntryStores@: k steps once), or
--   the first iteration is peeled (@EntryPeel@: no extra step, one copy of the body more).
--
-- Upstream's Sierra->CASM compiler (the oracle) then checks the header merge itself: identical
-- references, stack indices and types on both incoming edges, else it rejects the program.
-- Semantics preservation is the certificate obligation @OBL-O1-LOOP@ (UNCHECKED: no checker entry).
module HairyCairo.Opt.Loop
  ( EntryMode (..)
  , LoopOutcome (..)
  , loopPass
  , validatedLoopPass
  , refusedGasObservers
  , sequentialise
  ) where

import Data.Aeson (Value, object, (.=))
import Data.List (mapAccumL)
import qualified Data.Map.Strict as Map
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import HairyCairo.Opt.Certificate (Obligation (..))
import HairyCairo.Opt.Sierra
import HairyCairo.Sierra.Program

-- | How the loop header's stack layout is established on entry.
data EntryMode = EntryStores | EntryPeel
  deriving stock (Eq, Show)

-- | What happened to one candidate function.
data LoopOutcome = LoopOutcome
  { loFunction :: !String
  , loApplied :: !(Either String Obligation)
  -- ^ the reason it was refused, or the obligation of the applied rewrite
  , loEntryStores :: !Int
  }
  deriving stock (Eq, Show)

-- | Libfuncs that observe gas (ADR 0009 decision 8): a program that calls one is refused.
refusedGasObservers :: [String]
refusedGasObservers =
  ["get_available_gas", "get_unspent_gas", "gas_reserve_create", "gas_reserve_utilize", "withdraw_gas_all"]

-- | Libfuncs a loop body may not contain. Locals live in the frame, which the loop now reuses,
-- and Cairo memory is write-once; ap-tracking changes would invalidate the header's layout.
-- Interior merges (@jump@) are allowed: parameters that were fp-based are now stack cells, and
-- the driver uses the local Sierra compiler to re-check references and stack indices
-- before publishing. A failed merge can disqualify a single function.
forbidden :: [String]
forbidden =
  ["alloc_local", "finalize_locals", "store_local", "enable_ap_tracking", "revoke_ap_tracking"]
    <> refusedGasObservers

-- | Applies O1-LOOP to every function where it applies. Returns the new program and one outcome
-- per function that calls itself.
loopPass :: EntryMode -> Program -> Either String (Program, [LoopOutcome])
loopPass mode p0 = do
  bodies <- splitBodies p0
  let (p1, results) = mapAccumL (rewrite mode) p0 bodies
      outcomes = mapMaybe snd results
  pure (assemble p1 (map fst results), outcomes)

-- | Check the ordinary all-functions result first. Only when it fails,
-- try whole-program lowering after each candidate. A callee with an
-- unknown AP change can invalidate an otherwise valid caller. Every
-- retained prefix and the final set are checked in their full context.
validatedLoopPass :: (Program -> Either String ()) -> EntryMode -> Program -> Either String (Program, [LoopOutcome])
validatedLoopPass validate mode p0 = do
  candidate <- loopPass mode p0
  case validate (fst candidate) of
    Right () -> pure candidate
    Left _ -> do
      validate p0
      bodies <- splitBodies p0
      let kept = retry p0 [] [] bodies
      validate (fst kept)
      pure kept
  where
    retry p done outcomes [] = (assemble p (reverse done), reverse outcomes)
    retry p done outcomes (b : rest) =
      case rewrite mode p b of
        (_, (_, Nothing)) -> retry p (b : done) outcomes rest
        (p', (b', Just outcome)) ->
          let check = case loApplied outcome of
                Left _ -> Right ()
                Right _ -> validate (assemble p' (reverse done <> (b' : rest)))
           in case check of
                Right () -> retry p' (b' : done) (outcome : outcomes) rest
                Left why ->
                  let dropped = outcome {loApplied = Left why, loEntryStores = 0}
                   in retry p (b : done) (dropped : outcomes) rest

selfCallees :: Program -> FunctionId -> Statement -> Bool
selfCallees p f = \case
  Invoke (Invocation l _ _) -> libfuncLong p l == Just (LongId "function_call" [ArgUserFunc f])
  Return _ -> False

rewrite :: EntryMode -> Program -> Body -> (Program, (Body, Maybe LoopOutcome))
rewrite mode p body@(Body f ss)
  | not (any (selfCallees p (fnId f)) ss) = (p, (body, Nothing))
  | otherwise = case plan p body of
      Left why -> (p, (body, Just (LoopOutcome name (Left why) 0)))
      Right pl
        | mode == EntryStores && not (null (plStores pl)) && not (cheapGuard p ss) ->
            (p, (body, Just (LoopOutcome name (Left "no cheap loop guard before entry work") 0)))
        | otherwise ->
            let (p', body', obligation) = build mode p body pl
             in (p', (body', Just (LoopOutcome name (Right obligation) (length (plStores pl)))))
  where
    name = functionName p (fnId f)

-- Entry stores incur a fixed step cost even on a zero-trip call. O2 can
-- usually recover those steps by rotating a cheap initial guard. When
-- substantial work (division, another call, etc.) precedes the first
-- branch, that path is unavailable. Leave such recurrences unchanged
-- unless the caller requested peeling, which has no entry copy cost.
cheapGuard :: Program -> [Statement] -> Bool
cheapGuard p = go
  where
    go (Invoke (Invocation l _ bs) : rest)
      | length bs > 1 = True
      | libfuncGeneric p l `elem`
          [ "disable_ap_tracking", "const_as_immediate", "dup", "rename", "drop"
          , "snapshot_take", "struct_construct", "struct_deconstruct", "store_temp"
          , "felt252_sub", "felt252_add", "upcast", "unwrap_non_zero"
          ] = go rest
    go _ = False

data Plan = Plan
  { plSites :: ![Int]
  -- ^ local indices of the self tail calls (the @return@ follows each)
  , plArgs :: !(Map.Map Int [VarId])
  , plInvariant :: ![Int]
  -- ^ parameter positions kept in place
  , plDropped :: !(Set.Set Int)
  -- ^ local indices of the removed trailing @store_temp@s of invariant parameters
  , plStores :: ![(VarId, TypeId)]
  -- ^ non-invariant parameters, in argument order
  }

plan :: Program -> Body -> Either String Plan
plan p (Body f ss) = do
  let n = length ss
      at i = ss !! i
      generic i = case at i of
        Invoke (Invocation l _ _) -> libfuncGeneric p l
        Return _ -> "return"
      selfCalls = [i | i <- [0 .. n - 1], selfCallees p (fnId f) (at i)]
      tailCall i = case at i of
        Invoke (Invocation _ as [BranchInfo Fallthrough rs])
          | i + 1 < n, at (i + 1) == Return rs -> Just as
        _ -> Nothing
      sites = [i | i <- selfCalls, Just _ <- [tailCall i]]
      params = fnParams f
  require (n > 0 && generic 0 == "disable_ap_tracking") "the body does not start with disable_ap_tracking"
  require (not (null sites)) "no self call in tail position"
  require (sites == selfCalls) "a self call is not in tail position"
  case [g | i <- [0 .. n - 1], let g = generic i, g `elem` forbidden] of
    g : _ -> Left ("the body uses " <> g)
    [] -> pure ()
  let args = Map.fromList [(i, as) | i <- sites, Just as <- [tailCall i]]
      run i = trailingStores i (Set.fromList (args Map.! i))
      trailingStores i vs =
        [ k
        | k <- takeWhile (\k -> isStoreOf vs (at k)) [i - 1, i - 2 .. 1]
        ]
      isStoreOf vs = \case
        Invoke (Invocation l [a] [BranchInfo Fallthrough [r]]) ->
          libfuncGeneric p l == "store_temp" && a == r && a `Set.member` vs
        _ -> False
      reaching = reachingTail ss sites
      redefinedOutsideDup v =
        or
          [ v `elem` concatMap biResults bs && not (isDupOf v l as)
          | k <- Set.toList reaching
          , Invoke (Invocation l as bs) <- [at k]
          , k `notElem` sites
          , k `notElem` concat [storeOf i v | i <- sites]
          ]
      isDupOf v l as = libfuncGeneric p l == "dup" && as == [v]
      storeOf i v = [k | k <- run i, Invoke (Invocation _ [a] _) <- [at k], a == v]
      invariant j =
        let v = fst (params !! j)
         in all (\i -> (args Map.! i) !! j == v && not (null (storeOf i v))) sites
              && not (redefinedOutsideDup v)
      invs = [j | j <- [0 .. length params - 1], invariant j]
      dropped = Set.fromList [k | i <- sites, j <- invs, k <- storeOf i (fst (params !! j))]
  pure
    Plan
      { plSites = sites
      , plArgs = args
      , plInvariant = invs
      , plDropped = dropped
      , plStores = [pt | (j, pt) <- zip [0 ..] params, j `notElem` invs]
      }
  where
    require c why = if c then Right () else Left why

successors :: Int -> Statement -> [Int]
successors i = \case
  Return _ -> []
  Invoke (Invocation _ _ bs) -> [nextStatement i (biTarget b) | b <- bs]

-- | Statements from which some tail site is reachable (the sites included).
reachingTail :: [Statement] -> [Int] -> Set.Set Int
reachingTail ss sites = go (Set.fromList sites)
  where
    edges = [(i, t) | (i, s) <- zip [0 ..] ss, t <- successors i s]
    go acc =
      let acc' = acc <> Set.fromList [i | (i, t) <- edges, t `Set.member` acc]
       in if acc' == acc then acc else go acc'

build :: EntryMode -> Program -> Body -> Plan -> (Program, Body, Obligation)
build mode p0 body@(Body f ss) pl = (p3, Body f newStatements, obligation)
  where
    params = fnParams f
    nonInvariant = [j | j <- [0 .. length params - 1], j `notElem` plInvariant pl]
    (p1, jumpId) = ensureLibfunc (LongId "jump" []) p0
    (p2, storeIds) = mapAccumL (\p t -> ensureLibfunc (LongId "store_temp" [ArgType t]) p) p1 (map snd (plStores pl))
    renameTypes = Set.toList (Set.fromList [snd (params !! j) | j <- nonInvariant])
    (p3, renameIdList) = mapAccumL (\p t -> ensureLibfunc (LongId "rename" [ArgType t]) p) p2 renameTypes
    renameIds = Map.fromList (zip renameTypes renameIdList)
    simple l a r = Invoke (Invocation l [a] [BranchInfo Fallthrough [r]])
    entryStores = [simple l v v | (l, (v, _)) <- zip storeIds (plStores pl)]
    fresh0 = maxVar body + 1
    -- Parallel assignment p_j := a_j for the non-invariant parameters, as a sequence of renames.
    movesAt i =
      let as = plArgs pl Map.! i
       in sequentialise fresh0 [(as !! j, fst (params !! j), snd (params !! j)) | j <- nonInvariant, as !! j /= fst (params !! j)]
    renameStmt (src, dst, t) = simple (renameIds Map.! t) src dst
    jumpTo h = Invoke (Invocation jumpId [] [BranchInfo (ToStatement h) []])
    -- One copy of statements [from ..] with tail sites replaced; the header is @h@ and the copy
    -- starts at new index @base@.
    copy from base h =
      let segment k
            | k `elem` plSites pl = map renameStmt (movesAt k) <> [jumpTo h]
            | k > 0 && (k - 1) `elem` plSites pl = []
            | k `Set.member` plDropped pl = []
            | otherwise = [ss !! k]
          olds = [from .. length ss - 1]
          segs = map segment olds
          starts = Map.fromList (zip olds (scanl (+) base (map length segs)))
          retarget = \case
            Invoke (Invocation l as bs) ->
              Invoke (Invocation l as [b {biTarget = remap (biTarget b)} | b <- bs])
            r -> r
          remap = \case
            Fallthrough -> Fallthrough
            ToStatement t -> ToStatement (starts Map.! t)
          -- A branch target that was removed would be a bug in 'plan'; the oracle would reject.
          fixed = [if k `elem` plSites pl then seg else map retarget seg | (k, seg) <- zip olds segs]
       in concat fixed
    newStatements = case mode of
      EntryStores ->
        let h = 1 + length entryStores
         in take 1 ss <> entryStores <> copy 1 h h
      EntryPeel ->
        let firstLen = length (copy 0 0 0)
         in copy 0 0 firstLen <> copy 1 firstLen firstLen
    header = case mode of
      EntryStores -> 1 + length entryStores
      EntryPeel -> length (copy 0 0 0)
    obligation =
      Obligation
        { oblId = "OBL-O1-LOOP"
        , oblRule = "O1-LOOP/" <> (case mode of EntryStores -> "entry-stores"; EntryPeel -> "entry-peel")
        , oblFunction = functionName p0 (fnId f)
        , oblWitness = witness
        }
    witness :: Value
    witness =
      object
        [ "function_id" .= (\(FunctionId n) -> n) (fnId f)
        , "source_entry" .= fnEntry f
        , "tail_sites" .= plSites pl
        , "header" .= header
        , "invariant_params" .= plInvariant pl
        , "removed_stores" .= Set.toList (plDropped pl)
        , "entry_stores" .= [n | (VarId n, _) <- plStores pl]
        , "moves" .= [[[s, d] | (VarId s, VarId d, _) <- movesAt i] | i <- plSites pl]
        ]

-- | Orders a parallel move so no destination is overwritten before it is read, breaking cycles
-- through fresh variables (rename is free in CASM).
sequentialise :: Integer -> [(VarId, VarId, TypeId)] -> [(VarId, VarId, TypeId)]
sequentialise fresh = go fresh
  where
    go _ [] = []
    go next moves@((s0, d0, t0) : rest0) =
      let sources = Set.fromList [s | (s, _, _) <- moves]
       in case break (\(_, d, _) -> not (d `Set.member` sources)) moves of
            (before, m : after) -> m : go next (before <> after)
            (_, []) ->
              let tmp = VarId next
               in (s0, tmp, t0) : go (next + 1) (rest0 <> [(tmp, d0, t0)])
