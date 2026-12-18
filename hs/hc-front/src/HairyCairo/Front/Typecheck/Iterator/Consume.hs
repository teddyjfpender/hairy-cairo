-- | Terminal iterator methods. A fold threads an owned accumulator through
-- a loop. Predicate methods return immediately, leaving the iterator on
-- the item following the decisive one. nth and advance_by share a single
-- unsigned countdown and never decrement zero.
module HairyCairo.Front.Typecheck.Iterator.Consume
  ( terminal
  ) where

import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Builtin (borrow, intrinsic)
import HairyCairo.Front.Typecheck.Closure qualified as Closure
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Iterator.Core
import HairyCairo.Front.Typecheck.Operator qualified as Operator
import HairyCairo.Front.Types

terminal :: Env -> Span -> Driver -> Text -> VarId -> [Expr] -> TC Expr
terminal env sp driver method self args = do
  let item = element driver
      literalAt = number sp
      call fn = Closure.invokeValue env sp fn
      -- Mutable locals already cross the loop boundary as ref outputs.
      -- Returning the same value via break as well would duplicate linear
      -- accumulators, e.g. the Array constructed by collect.
      accumulate start action = do
        v <- newVar
        loop <- consume sp driver self (empty sp) (action v)
        pure (bind sp v start (after sp loop (value sp (exprTy start) v)))
      foldFrom start combine = do
        accumulate start $ \v x -> do
          let previous = value sp (exprTy start) v
          next <- combine previous x
          unify sp (exprTy next) (exprTy previous)
          pure (store sp v next)
      numeric op identity = do
        start <- literalAt item identity
        foldFrom start (Operator.binary env sp op)
  case (method,args) of
    ("next",[]) -> step driver self
    ("count",[]) -> do
      zero <- literalAt usize 0
      one <- literalAt usize 1
      foldFrom zero (\n _ -> Operator.binary env sp S.BPlus n one)
    ("sum",[]) -> numeric S.BPlus 0
    ("product",[]) -> numeric S.BMul 1
    ("last",[]) -> foldFrom (none sp item) (\_ x -> pure (some sp x))
    ("fold",[start,fn]) -> foldFrom start (\acc x -> call fn [acc,x])
    ("collect",[]) -> do
      require sp "Drop" [item]
      let t = array item
      accumulate (intrinsic sp "array_new" t []) $ \v x ->
        pure (intrinsic sp "array_append" unit [ref sp t v,x])
    ("find",[fn]) -> seek sp driver self (\x -> call fn [borrow x])
    (test,[fn]) | test `elem` ["any","all"] -> do
      let defaultAnswer = test == "all"
      consume sp driver self (truth sp defaultAnswer) $ \x -> do
        condition <- call fn [x]
        unify sp (exprTy condition) bool
        let stop = breakWith sp (truth sp (not defaultAnswer))
            continue = empty sp
        pure (if defaultAnswer then choice sp condition continue stop else choice sp condition stop continue)
    (n,[count]) | n `elem` ["nth","advance_by"] -> advance sp driver self count (n == "nth")
    _ -> semError sp ("invalid iterator method call " <> method)

advance :: Span -> Driver -> VarId -> Expr -> Bool -> TC Expr
advance sp driver self n nth = do
  unify sp (exprTy n) usize
  counter <- newVar
  nz <- newVar
  discard <- newVar
  one <- number sp usize 1
  let remaining = value sp usize counter
      resultTy = result unit (nonzero usize)
      response i = Expr resultTy sp . EEnumVariant (QualName ["Result"]) i
      missing = if nth then none sp (element driver) else response 1 (value sp (nonzero usize) nz)
      decrement = store sp counter (intrinsic sp "sub" usize [remaining,one])
      zeroTest = intrinsic sp "is_zero_result" (App "IsZeroResult" usize) [remaining]
      tag = QualName ["IsZeroResult"]
  done <- if nth then step driver self else pure (response 0 (empty sp))
  next <- step driver self
  let skip = matchSome sp next discard decrement (breakWith sp missing)
      arms = [ MatchArmC (PVariant tag 0 PWild) (breakWith sp done)
             , MatchArmC (PVariant tag 1 (PBind nz)) skip ]
      body = Expr unit sp (EMatch zeroTest arms)
  pure (bind sp counter n (Expr (exprTy done) sp (ELoop body)))
