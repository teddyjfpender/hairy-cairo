-- | A projected move consumes that field, not its siblings. Split a
-- partially used non-Copy struct or tuple into independent locals at its binding,
-- reassembling it at whole-value uses and at ref returns. A whole borrow
-- or a whole ref call must keep a stable location, so those roots keep
-- the ordinary representation and use Projection.readField.
module HairyCairo.Front.Typecheck.Fields (separate) where

import Control.Monad (forM, zipWithM)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal (bound, captures, children, descendants, mapChildren)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Infer (TC, newVar, walk)
import HairyCairo.Front.Types

-- A struct has a name, and a tuple has none.
data Slot = Local VarId Ty | Split (Maybe QualName) Ty [Slot]

type Path = [Int]
type Layout = Map VarId Slot

root :: Expr -> Maybe (VarId, Ty, Path)
root = go []
  where
    go is (Expr _ _ (EMember parent i)) = go (i:is) parent
    go is (Expr t _ (EVar v)) = Just (v,t,is)
    go _ _ = Nothing

slot :: Slot -> Path -> Maybe Slot
slot x [] = Just x
slot (Split _ _ fields) (i:is) | i >= 0, child:_ <- drop i fields = slot child is
slot _ _ = Nothing

patternOf :: Slot -> Pattern
patternOf (Local v _) = PBind v
patternOf (Split q _ fields) = parts q (map patternOf fields)

parts :: Maybe QualName -> [Pattern] -> Pattern
parts = maybe PTuple PStruct

assemble :: Span -> Slot -> Expr
assemble sp (Local v t) = Expr t sp (EVar v)
assemble sp (Split q t fields) = Expr t sp (maybe ETuple EConstruct q (map (assemble sp) fields))

bind :: Span -> Pattern -> Expr -> Expr -> Expr
bind sp pat rhs body = Expr (exprTy body) sp (ELet pat rhs body)

sequenceOf :: Span -> [Expr] -> Expr -> Expr
sequenceOf sp values following = foldr (\e body -> Expr (exprTy body) sp (ESeq e body)) following values

-- Evaluate the RHS before assigning any destination. This also handles
-- permutations and aliases between the old and the new fields.
assign :: Span -> Slot -> Expr -> TC Expr
assign sp (Local v _) rhs = pure (Expr unit sp (EAssign v rhs))
assign sp branch rhs = do
  (pat, writes) <- prepare branch
  pure (bind sp pat rhs (sequenceOf sp writes (Expr unit sp (ETuple []))))
  where
    prepare (Local v t) = do
      tmp <- newVar
      pure (PBind tmp, [Expr unit sp (EAssign v (Expr t sp (EVar tmp)))])
    prepare (Split q _ fields) = do
      pieces <- traverse prepare fields
      pure (parts q (map fst pieces), concatMap snd pieces)

-- Projection.assign represents a field store as a destructure followed
-- by reconstruction. Identify its single change. Unchanged fields may
-- already have moved, e.g. t = p.a; p.a = p.b; p.b = t.
store :: Expr -> Maybe (VarId, Path, Pattern, Expr)
store (Expr _ _ (ELet pat (Expr _ _ (EVar v)) (Expr _ _ (EAssign w rhs))))
  | v == w, [(is,p,x)] <- differences [] pat rhs, not (null is)
  , Set.disjoint (Map.keysSet (captures x)) (bound pat Set.\\ bound p) = Just (v,is,p,x)
  where
    differences _ (PBind a) (Expr _ _ (EVar b)) | a == b = []
    differences is (PStruct q ps) (Expr _ _ (EConstruct q' xs))
      | q == q', length ps == length xs = inside is ps xs
    differences is (PTuple ps) (Expr _ _ (ETuple xs)) | length ps == length xs = inside is ps xs
    differences is p e = [(is,p,e)]
    inside is ps xs = concat [differences (is <> [i]) p e | (i,(p,e)) <- zip [0..] (zip ps xs)]
store _ = Nothing

-- Preserve whole-value ownership checks. In particular, deriving Copy for
-- the fields does not grant permission to copy the struct itself.
intact :: Expr -> (Set VarId, Map VarId Int)
intact e
  | Just (_,_,_,rhs) <- store e = intact rhs
  | otherwise = case exprKind e of
      EVar v -> (Set.empty, Map.singleton v 1)
      ERef v -> (Set.singleton v, Map.empty)
      ESnapshot (Expr _ _ (EVar v)) -> (Set.singleton v, Map.empty)
      EMember {} | Just _ <- root e -> (Set.empty,Map.empty)
      _ -> let uses = map intact (children e)
            in (Set.unions (map fst uses), Map.unionsWith (+) (map snd uses))

plans :: Program -> (Ty -> Bool) -> Expr -> TC Layout
plans prog eligible body = do
  let existing = progTypes prog
      select e@Expr {exprKind = EMember {}} = do
        (v,t,path) <- root e
        pure (v, (t,[path]))
      select _ = Nothing
      combine (t,xs) (_,ys) = (t,xs <> ys)
      projected = Map.fromListWith combine (mapMaybe select (descendants body))
      (reserved,uses) = intact body
      projectable (QualName [name]) | name `elem` ["Range","RangeInclusive"] = True
      projectable q = case Map.lookup q existing of
        Just StructDecl {} -> True
        _ -> False
      product' = \case
        TyCon q _ | projectable q -> Just (Just q)
        TyTuple _ -> Just Nothing
        _ -> Nothing
      build t paths
        | Just q <- product' t
        , any (not . null) paths
        , Just fields <- members existing t = do
            let next i ty = build ty [rest | j:rest <- paths, i == j]
            Split q t <$> zipWithM next [0..] fields
        | otherwise = Local <$> newVar <*> pure t
      choose (v,(ty,paths)) = do
        t <- walk ty
        -- Reconstructing a non-Copy wrapper from Copy fields loses the
        -- move of the wrapper itself. A later read of one of those fields
        -- must still be checked against the original binding's lifetime.
        let intactUses = Map.findWithDefault 0 v uses
            allCopy = maybe False (all (copyable prog)) (members existing t)
            maySplit = copyable prog t || intactUses == 0 || intactUses == 1 && not allCopy
        if eligible t && Set.notMember v reserved && maySplit
          then build t paths >>= \case
            branch@Split {} -> pure (Just (v,branch))
            Local {} -> pure Nothing
          else pure Nothing
  Map.fromList . mapMaybe id <$> traverse choose (Map.toList projected)

separate :: Program -> (Ty -> Bool) -> [Param] -> Expr -> TC Expr
separate prog eligible params body = do
  layout <- plans prog eligible body
  if Map.null layout then pure body else do
    let unpack sp vars value =
          let introduce v branch = bind sp (patternOf branch) (Expr (slotType branch) sp (EVar v))
           in Map.foldrWithKey introduce value (Map.restrictKeys layout vars)
        mirrored = [(v,branch) | Param v _ True <- params, Just branch <- [Map.lookup v layout]]
        flush sp value after
          | null mirrored = pure (after value)
          | otherwise = do
              tmp <- newVar
              let writes = [Expr unit sp (EAssign v (assemble sp branch)) | (v,branch) <- mirrored]
              pure (bind sp (PBind tmp) value (sequenceOf sp writes (after (Expr (exprTy value) sp (EVar tmp)))))
        rewrite e@(Expr _ sp kind)
          | Just (v,is,pat,x) <- store e, Just field <- Map.lookup v layout >>= (`slot` is) = do
              rhs <- rewrite x
              update <- assign sp field rhs
              pure $ case pat of
                PWild -> update
                _ -> bind sp pat (assemble sp field) update
          | Just (v,_,is) <- root e, Just field <- Map.lookup v layout >>= (`slot` is) =
              pure (assemble sp field)
          | otherwise = case kind of
              EAssign v x | Just fields <- Map.lookup v layout -> rewrite x >>= assign sp fields
              ELet pat value action -> do
                value' <- rewrite value
                action' <- rewrite action
                pure e {exprKind = ELet pat value' (unpack sp (bound pat) action')}
              EMatch val arms -> do
                val' <- rewrite val
                arms' <- forM arms $ \(MatchArmC pat action) ->
                  MatchArmC pat . unpack sp (bound pat) <$> rewrite action
                pure e {exprKind = EMatch val' arms'}
              EReturn x -> do
                value <- rewrite x
                flush sp value (\resultValue -> e {exprKind = EReturn resultValue})
              _ -> mapChildren rewrite e
        parameters = Set.fromList [v | Param v _ _ <- params]
        whereAt = exprSpan body
    expr <- rewrite body
    withReturn <- if exprTy expr == never then pure expr else flush whereAt expr id
    pure (unpack whereAt parameters withReturn)
  where
    slotType (Local _ t) = t
    slotType (Split _ t _) = t
