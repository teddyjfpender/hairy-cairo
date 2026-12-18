-- | Shared traversal of Core expressions. Captures are free variables,
-- excluding lexical binders introduced by lets and pattern alternatives.
module HairyCairo.Front.Core.Traversal
  ( children, descendants, mapChildren, bound, captures, written
  ) where

import Data.Foldable (toList)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import HairyCairo.Front.Core

children :: Expr -> [Expr]
children expr = case exprKind expr of
  ELet _ a b -> [a,b]
  ESeq a b -> [a,b]
  ECall _ xs -> xs
  EIntrinsic _ _ xs -> xs
  EConstruct _ xs -> xs
  EEnumVariant _ _ a -> [a]
  ETuple xs -> xs
  EMember a _ -> [a]
  EMatch a arms -> a : [b | MatchArmC _ b <- arms]
  EIf a b c -> [a,b,c]
  ELoop a -> [a]
  EBreak x -> toList x
  EReturn a -> [a]
  EAssign _ a -> [a]
  ESnapshot a -> [a]
  EDesnap a -> [a]
  EPanic a -> [a]
  _ -> []

descendants :: Expr -> [Expr]
descendants e = e : concatMap descendants (children e)

mapChildren :: Monad m => (Expr -> m Expr) -> Expr -> m Expr
mapChildren f e = do
  k <- case exprKind e of
    ELet p a b -> ELet p <$> f a <*> f b
    ESeq a b -> ESeq <$> f a <*> f b
    ECall dst xs -> ECall dst <$> traverse f xs
    EIntrinsic n gs xs -> EIntrinsic n gs <$> traverse f xs
    EConstruct n xs -> EConstruct n <$> traverse f xs
    EEnumVariant n i a -> EEnumVariant n i <$> f a
    ETuple xs -> ETuple <$> traverse f xs
    EMember a i -> (\x -> EMember x i) <$> f a
    EMatch a arms -> EMatch <$> f a <*> traverse (\(MatchArmC p b) -> MatchArmC p <$> f b) arms
    EIf a b c -> EIf <$> f a <*> f b <*> f c
    ELoop a -> ELoop <$> f a
    EBreak x -> EBreak <$> traverse f x
    EReturn a -> EReturn <$> f a
    EAssign v a -> EAssign v <$> f a
    ESnapshot a -> ESnapshot <$> f a
    EDesnap a -> EDesnap <$> f a
    EPanic a -> EPanic <$> f a
    other -> pure other
  pure e {exprKind = k}

bound :: Pattern -> Set VarId
bound = \case
  PBind v -> Set.singleton v
  PTuple xs -> foldMap bound xs
  PStruct _ xs -> foldMap bound xs
  PVariant _ _ p -> bound p
  _ -> Set.empty

captures :: Expr -> Map VarId Ty
captures e = case exprKind e of
  EVar v -> Map.singleton v (exprTy e)
  ERef v -> Map.singleton v (exprTy e)
  EAssign v rhs -> Map.insert v (exprTy rhs) (captures rhs)
  ELet p rhs body -> captures rhs <> Map.withoutKeys (captures body) (bound p)
  EMatch value arms -> captures value <> Map.unions [Map.withoutKeys (captures a) (bound p) | MatchArmC p a <- arms]
  _ -> foldMap captures (children e)

written :: Expr -> Set VarId
written body = Set.fromList ([v | Expr _ _ (EAssign v _) <- nodes] <> [v | Expr _ _ (ERef v) <- nodes])
  where nodes = descendants body
