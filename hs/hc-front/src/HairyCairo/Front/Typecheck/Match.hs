-- | Compile refutable patterns to ordered enum and literal decisions.
-- See cairo-lang-lowering/src/lower/flow_control. Each scrutinee is evaluated
-- once. The remaining columns carry its fields and variant payloads, so
-- later arms never need to evaluate the source expression again.
module HairyCairo.Front.Typecheck.Match
  ( Arm (..)
  , compileMatch
  , compileCondition
  ) where

import Control.Monad (forM, forM_, unless, when)
import Data.List (findIndex, nub)
import Data.Set (Set)
import Data.Set qualified as Set
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Pattern (irrefutable)
import HairyCairo.Front.Types (members, peel, tyName, variants)

-- | Reachability belongs to the arm, including every alternative separated
-- by '|'. A generated loop exit or implicit else has no source span.
data Arm = Arm (Maybe Span) [MatchArmC]

data Row = Row
  { sourceArm :: Int
  , tests :: [Pattern]
  , action :: Expr
  }

type Decision = (Expr, Set Int)

compileMatch :: Env -> Span -> Ty -> Expr -> [Arm] -> TC Expr
compileMatch env sp result value = fmap fst . compile env sp result value

-- | A false edge of a let-chain is reachable if any test can fail. Do
-- not flag a single irrefutable component when the next can still fail.
compileCondition :: Env -> Span -> Ty -> Expr -> [MatchArmC] -> Expr -> TC (Expr, Bool)
compileCondition env sp result value cases no = do
  (tree, used) <- compile env sp result value
    [Arm (Just sp) cases, Arm Nothing [MatchArmC PWild no]]
  pure (tree, Set.member 1 used)

compile :: Env -> Span -> Ty -> Expr -> [Arm] -> TC Decision
compile env sp result value arms = do
  ty <- walk (exprTy value)
  let numbered = zip [0 :: Int ..] arms
      patterns = [(n, p, e) | (n, Arm _ alternatives) <- numbered, MatchArmC p e <- alternatives]
      simple (_, PVariant _ _ payload, _) = irrefutable payload
      simple (_, PLit _, _) = True
      simple (_, p, _) = irrefutable p
      -- A binder following a refutable variant needs the original value.
      -- Keep this use explicit for the ownership pass, including snapshots.
      bindsWhole = any (\(_, p, _) -> case p of PBind {} -> True; _ -> False) (drop 1 patterns)
      testsVariants = any (\(_, p, _) -> case p of PVariant {} -> True; _ -> False) patterns
  case peel ty of
    TyFixedArray {} | any (\(_, p, _) -> case p of PTuple {} -> True; _ -> False) patterns ->
      semError sp "fixed-size array destructuring is unsupported in a match"
    _ -> pure ()
  (tree, used) <- if all simple patterns && not (bindsWhole && testsVariants)
    then direct env sp result value ty patterns
    else do
      root <- newVar
      let rows = [Row n [p] e | (n, p, e) <- patterns]
      (body, seen) <- decide env sp result [Expr ty sp (EVar root)] rows
      pure (bind sp (PBind root) value body, seen)
  forM_ numbered $ \(n, Arm location _) -> forM_ location $ \site ->
    unless (Set.member n used) (semError site "unreachable pattern arm")
  pure (tree, used)

-- Ordinary one-level cases retain the existing Core shape. For finite
-- enums test every tag. A numeric domain also needs a catch-all.
direct :: Env -> Span -> Ty -> Expr -> Ty -> [(Int, Pattern, Expr)] -> TC Decision
direct env sp result value ty rows = do
  let size = length <$> variants (declarations env) ty
      select seen _ | Just (Set.size seen) == size = pure []
      select _ [] = semError sp "non-exhaustive match"
      select seen (row@(_, p, _) : rest) =
        let test k | Set.member k seen = select seen rest
                   | otherwise = (row :) <$> select (Set.insert k seen) rest
        in case p of
          PVariant _ i _ -> test (toInteger i)
          PLit n -> test n
          _ -> pure [row]
  selected <- select Set.empty rows
  let used = Set.fromList [n | (n, _, _) <- selected]
      cases = [MatchArmC p e | (_,p,e) <- selected]
  pure (Expr result sp (EMatch value cases), used)

bind :: Span -> Pattern -> Expr -> Expr -> Expr
bind sp p value body = Expr (exprTy body) sp (ELet p value body)

-- Pick a refutable column in the earliest remaining arm. A successful
-- specialization drops one test or exposes its strictly smaller children.
-- Rows are never reordered, preserving overlap and left-to-right choice.
decide :: Env -> Span -> Ty -> [Expr] -> [Row] -> TC Decision
decide _ sp _ _ [] = semError sp "non-exhaustive match"
decide env sp result columns rows@(first : _) =
  case findIndex (not . irrefutable) (tests first) of
    Nothing -> do
      unless (length columns == length (tests first)) (semError sp "pattern arity mismatch")
      pure (foldr (uncurry (bind sp)) (action first) (zip (tests first) columns),
            Set.singleton (sourceArm first))
    Just pos -> do
      (subject, others) <- extract pos columns
      ty <- walk (exprTy subject)
      choices <- forM rows $ \row -> do
        (p, rest) <- extract pos (tests row)
        pure (p, row {tests = rest})
      let next fields selected = decide env sp result (fields ++ others) selected
          -- A catch-all binding reads the original column. Reusing an
          -- owned non-Copy value after decomposition must fail ownership.
          fallback (PBind v, row) = Just row {action = bind sp (PBind v) subject (action row)}
          fallback (PWild, row) = Just row
          fallback _ = Nothing
          append ps row = row {tests = ps ++ tests row}
          variable t = do
            v <- newVar
            pure (PBind v, Expr t sp (EVar v))
          productCase shape = do
            types <- maybe (semError sp "expected a tuple or struct") pure (members (declarations env) ty)
            let specialize = \case
                  (PTuple ps, row) -> pure (append ps row)
                  (PStruct _ ps, row) -> pure (append ps row)
                  candidate -> case fallback candidate of
                    Just row -> pure (append (map (const PWild) types) row)
                    Nothing -> semError sp "incompatible product patterns"
            (bindings, fields) <- unzip <$> traverse variable types
            branches <- traverse specialize choices
            (body, reached) <- next fields branches
            pure (bind sp (shape bindings) subject body, reached)
          enumCase = do
            types <- maybe (semError sp "expected an enum") pure (variants (declarations env) ty)
            branches <- forM (zip [0..] types) $ \(i, payload) -> do
              (p, field) <- variable payload
              let specialize = \case
                    (PVariant _ k sub, row) | i == k -> [append [sub] row]
                    candidate -> [append [PWild] row | Just row <- [fallback candidate]]
              (body, reached) <- next [field] (concatMap specialize choices)
              pure (MatchArmC (PVariant (QualName [tyName ty]) i p) body, reached)
            pure (joinCases subject branches)
          numericCase = do
            let keys = nub [k | (PLit k, _) <- choices]
                specialize key = \case
                  (PLit n, row) | key == PLit n -> [row]
                  candidate -> [row | Just row <- [fallback candidate]]
            branches <- forM (map PLit keys <> [PWild]) $ \key -> do
              (body, reached) <- next [] (concatMap (specialize key) choices)
              pure (MatchArmC key body, reached)
            pure (joinCases subject branches)
      case choices of
        (PVariant {}, _) : _ -> enumCase
        (PLit _, _) : _ -> numericCase
        (PTuple _, _) : _ -> do
          when (isFixed ty) (semError sp "fixed-size array pattern in a match")
          productCase PTuple
        (PStruct q _, _) : _ -> productCase (PStruct q)
        _ -> semError sp "missing refutable pattern"
  where
    extract :: Int -> [a] -> TC (a, [a])
    extract pos values = case splitAt pos values of
      (before, x : after) -> pure (x, before ++ after)
      _ -> semError sp "pattern column outside product"
    isFixed t = case peel t of TyFixedArray {} -> True; _ -> False
    joinCases subject branches =
      (Expr result sp (EMatch subject (map fst branches)), Set.unions (map snd branches))
