-- | Equality of an aggregate can depend on a source implementation in
-- one of its fields. Resolve those calls before monomorphisation so their
-- bodies, panic behavior, and generic parameters remain part of the graph.
module HairyCairo.Front.Typecheck.DerivedEq
  ( components, compareAggregate
  ) where

import Control.Monad (forM, guard)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Infer (TC, newVar)
import HairyCairo.Front.Types

-- A derivation rule contributes a candidate with these nested obligations.
-- A user struct must opt in. A custom impl is a separate candidate and may
-- be available even when the field layout itself has no such derivation.
components :: Program -> Ty -> Maybe [Ty]
components program t = case t of
  TyCon (QualName ["$parameter", _]) _ -> Nothing
  TySnapshot item -> Just [item]
  App "Array" item -> Just [item]
  App "Span" item -> Just [item]
  App "Option" item -> Just [item]
  App2 "Result" value err -> Just [value,err]
  App family item | family `elem` ["Range","RangeInclusive","RangeIterator"] -> Just [item]
  App "RangeInclusiveIterator" _ -> Nothing
  App "Box" _ -> Nothing
  App "Nullable" _ -> Nothing
  Named "StorageAddress" -> Nothing
  Named "EcPoint" -> Nothing
  App "NonZero" item -> do
    guard (copyable program item && droppable program item)
    pure [item]
  TyTuple fields -> Just fields
  TyFixedArray item _ -> Just [item]
  TyCon q _ | Just traits <- Map.lookup q (progDerives program) -> do
    guard (Set.member "PartialEq" traits)
    map snd . snd <$> shape (progTypes program) t
  _ | derivedTrait program "PartialEq" t -> Just []
    | otherwise -> Nothing

-- Both operands are snapshots. Bind each exactly once before inspecting
-- any member, including when an operand is a function call with ref arguments.
compareAggregate :: Program -> Span -> Ty -> Expr -> Expr
                 -> (Expr -> Expr -> TC Expr) -> TC Expr
compareAggregate program sp carrier left right compareChild = do
  a <- newVar
  b <- newVar
  let lhs = variable (TySnapshot carrier) a
      rhs = variable (TySnapshot carrier) b
  body <- case carrier of
    App family item | family `elem` ["Array","Span"] -> sequences item lhs rhs
    _ -> case shape (progTypes program) carrier of
      Just (False, fields) -> do
        checks <- forM (zip [0..] fields) $ \(i, (_, ty)) -> do
          let member owner = Expr (TySnapshot ty) sp (EMember owner i)
          compareChild (member lhs) (member rhs)
        pure (conjunction checks)
      Just (True, variants') -> do
        arms <- forM (zip [0..] variants') $ \(i, (_, ty)) -> do
          x <- newVar
          y <- newVar
          test <- if ty == unit then pure (truth True)
                  else compareChild (variable (TySnapshot ty) x) (variable (TySnapshot ty) y)
          let variant v = PVariant (QualName [nameOf carrier]) i (PBind v)
              choose = Expr bool sp (EMatch rhs
                [MatchArmC (variant y) test, MatchArmC PWild (truth False)])
          pure (MatchArmC (variant x) choose)
        pure (Expr bool sp (EMatch lhs arms))
      Nothing -> outside sp ("cannot derive nested equality for " <> tyName carrier)
  pure (bind a left (bind b right body))
  where
    variable t = Expr t sp . EVar
    bind v value body = Expr (exprTy body) sp (ELet (PBind v) value body)
    primitive name t = Expr t sp . EIntrinsic name []
    empty = Expr unit sp (ETuple [])
    truth value = Expr bool sp (EEnumVariant (QualName ["bool"]) (if value then 1 else 0) empty)
    branch condition yes no = Expr (exprTy yes) sp (EIf condition yes no)
    conjunction [] = truth True
    conjunction [test] = test
    conjunction (test : rest) = branch test (conjunction rest) (truth False)

    -- Compare lengths before calling any element implementation. In
    -- particular, unequal lengths must not panic on the first element.
    sequences item lhs rhs = do
      first <- newVar
      second <- newVar
      x <- newVar
      y <- newVar
      let view = App "Span" item
          convert arg = case carrier of
            App "Array" _ -> primitive "span" view [arg]
            _ -> Expr view sp (EDesnap arg)
          element = TySnapshot item
          len v = primitive "array_len" usize [variable view v]
          sameSize = primitive "eq" bool [len first, len second]
          pop v = primitive "span_pop_front" (option element) [Expr view sp (ERef v)]
          some v = PVariant (QualName ["Option"]) 0 (PBind v)
          done resultValue = Expr never sp (EBreak (Just (truth resultValue)))
      same <- compareChild (variable element x) (variable element y)
      let inner = Expr unit sp (EMatch (pop second)
            [ MatchArmC (some y) (branch same empty (done False))
            , MatchArmC PWild (done False) ])
          body = Expr unit sp (EMatch (pop first)
            [ MatchArmC (some x) inner
            , MatchArmC PWild (done True) ])
          resultExpr = branch sameSize (Expr bool sp (ELoop body)) (truth False)
      pure (bind first (convert lhs) (bind second (convert rhs) resultExpr))
