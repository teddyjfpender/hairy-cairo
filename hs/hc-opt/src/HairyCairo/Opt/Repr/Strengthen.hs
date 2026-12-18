-- | Check strengthening (docs/spec/07-optimiser.repr-addendum.md §R.4): a range check the
-- program must keep is narrowed, at no runtime cost, to the tightest check that decides the same
-- way on every value the facts allow, so that the value it produces carries the stronger range
-- in its Sierra type and later checks can be discharged by O1-RANGE.
--
-- @downcast<F, T>(rc, v)@ with fact @φ@ on @v@ becomes @downcast<F, BoundedInt<lo', hi'>>@,
-- followed on its success edge by the free @upcast<BoundedInt<lo', hi'>, T>@, where
--
-- * @hi'@ is the largest member of @φ@ that is @<= hi(T)@ (only when @hi(T) < hi(F)@, so the
--   cast still checks above, as before), and
-- * @lo'@ is the smallest member of @φ@ that is @>= lo(T)@ (only when @lo(T) > lo(F)@).
--
-- No member of @φ@ lies in @(hi', hi(T)]@ or @[lo(T), lo')@, so both casts succeed on exactly the
-- same values and return the same value: the obligation @OBL-REPR-STRENGTHEN@, which
-- @hc-check sierra-repr@ re-derives from the certified fact. Upstream lowers both casts with the
-- same instruction shape (same overflow directions), so the cost is unchanged.
module HairyCairo.Opt.Repr.Strengthen
  ( Strengthened (..)
  , strengthen
  ) where

import qualified Data.Map.Strict as Map
import HairyCairo.Opt.Repr.Analysis
import HairyCairo.Opt.Repr.Domain
import HairyCairo.Opt.Sierra
import HairyCairo.Sierra.Program

-- | One strengthened check.
data Strengthened = Strengthened
  { stStatement :: !Int
  -- ^ global index in the source program
  , stFunction :: !String
  , stFrom :: !Rng
  , stTarget :: !Rng
  , stNew :: !Rng
  , stFact :: !Fact
  }
  deriving stock (Eq, Show)

valueInfo :: TypeInfo
valueInfo = TypeInfo True True True False

-- | Strengthens every downcast the facts allow; returns the rewritten program and the sites.
strengthen :: Program -> Analysis -> Either String (Program, [Strengthened])
strengthen p0 a = do
  bodies <- splitBodies p0
  let starts = scanl (+) 0 (map (length . bodyStatements) bodies)
  (p1, bodies', sites) <- go p0 (zip starts bodies) [] []
  pure (if null sites then p0 else assemble p1 bodies', sites)
  where
    go p [] acc sites = Right (p, reverse acc, sites)
    go p ((start, b) : rest) acc sites =
      let (p', b', s) = oneBody p start b
       in go p' rest (b' : acc) (sites <> s)

    oneBody p start b@(Body f ss) =
      let n = length ss
          preds = Map.fromListWith (+) [(t, 1 :: Int) | (i, s) <- zip [0 ..] ss, t <- succs i s]
          candidates =
            [ (i, k, r, from, to, new, site)
            | (i, Invoke (Invocation l [_, v] [BranchInfo okT [_, r], BranchInfo (ToStatement _) [_]])) <- zip [0 ..] ss
            , Just (LongId "downcast" [ArgType from, ArgType to]) <- [libfuncLong p0 l]
            , Just env <- [Map.lookup (start + i) (anEnv a)]
            , Just fr <- [typeRange p0 from]
            , Just tr <- [typeRange p0 to]
            , Just fact <- [maybe (range fr) Just (Map.lookup v env)]
            , let k = nextStatement i okT
            , k < n
            , Map.findWithDefault 0 k preds == 1
            , isAlign (ss !! k)
            , Just new <- [newRange fr tr fact]
            , let site = Strengthened (start + i) (functionName p0 (fnId f)) fr tr new fact
            ]
       in if null candidates
            then (p, b, [])
            else
              let (p', edits) = foldl declareEdit (p, Map.empty) candidates
               in (p', Body f (splice ss edits), [s | (_, _, _, _, _, _, s) <- candidates])

    declareEdit (p, edits) (i, k, r, from, to, (lo, hi), _) =
      let (p1, bt) = ensureType (LongId "BoundedInt" [ArgValue lo, ArgValue hi]) valueInfo p
          (p2, down) = ensureLibfunc (LongId "downcast" [ArgType from, ArgType bt]) p1
          (p3, up) = ensureLibfunc (LongId "upcast" [ArgType bt, ArgType to]) p2
       in (p3, Map.insert i (Retarget down) (Map.insert k (AppendUpcast up r) edits))

    isAlign = \case
      Invoke (Invocation l [] [BranchInfo Fallthrough []]) -> libfuncGeneric p0 l == "branch_align"
      _ -> False

    succs i = \case
      Return _ -> []
      Invoke (Invocation _ _ bs) -> [nextStatement i (biTarget br) | br <- bs]

-- | One statement edit.
data Edit
  = -- | the downcast, with its new libfunc
    Retarget !LibfuncId
  | -- | after this branch_align, @upcast(r) -> r@
    AppendUpcast !LibfuncId !VarId

-- | The strengthened target range, if the fact allows one with the same overflow directions.
newRange :: Rng -> Rng -> Fact -> Maybe Rng
newRange (flo, fhi) (tlo, thi) fact = do
  hi' <- if thi < fhi then strengthenUpper fact thi else Just thi
  lo' <- if tlo > flo then strengthenLower fact tlo else Just tlo
  if lo' <= hi' && (lo' > tlo || hi' < thi) then Just (lo', hi') else Nothing

-- | Applies the edits, retargeting every branch to the start of its statement's new block.
splice :: [Statement] -> Map.Map Int Edit -> [Statement]
splice ss edits = concatMap (map retarget . snd) blocks
  where
    blocks = [(i, block i s) | (i, s) <- zip [0 :: Int ..] ss]
    block i s = case (Map.lookup i edits, s) of
      (Just (Retarget l'), Invoke inv) -> [Invoke inv {invLibfunc = l'}]
      (Just (AppendUpcast up r), _) -> [s, Invoke (Invocation up [r] [BranchInfo Fallthrough [r]])]
      _ -> [s]
    starts = Map.fromList (zip [0 ..] (scanl (+) 0 [length bl | (_, bl) <- blocks]))
    resolve t = Map.findWithDefault t t starts
    retarget = \case
      Invoke (Invocation l as bs) ->
        Invoke (Invocation l as [br {biTarget = case biTarget br of Fallthrough -> Fallthrough; ToStatement t -> ToStatement (resolve t)} | br <- bs])
      r -> r
