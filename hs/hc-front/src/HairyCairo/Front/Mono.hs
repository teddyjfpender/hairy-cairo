-- | Demand-driven monomorphisation and loop lifting. An instance is marked
-- seen before its callees are visited, so mutually recursive functions are
-- finite. Every loop carries only its lexical captures. A loop containing a
-- non-local return uses core::internal::LoopResult to forward that value.
module HairyCairo.Front.Mono (monomorphise, liftLoops, calls, descendants, mapChildren) where

import Control.Monad.State.Strict (State, get, put, runState)
import Data.Foldable (toList)
import Data.Functor.Identity (Identity (..))
import Data.List (nub)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Library (install)
import HairyCairo.Front.Resolve
import HairyCairo.Front.Typecheck (checkFunction, validateGenericBodies)
import HairyCairo.Front.Typecheck.Infer (resolveTypes, runTC)
import HairyCairo.Front.Typecheck.Lint (validateUser)
import HairyCairo.Front.Typecheck.Traits (validateSignatures)
import HairyCairo.Front.Types

monomorphise :: Index -> Either FrontError Program
monomorphise user = do
  validateUser user
  table <- install user
  prog <- runTC (resolveTypes table)
  validateSignatures table prog
  validateGenericBodies table prog
  let build seen done queue = case Seq.viewl queue of
        Seq.EmptyL -> pure prog {progFns = reverse done, progRoots = rootFns table}
        key@(q, args) Seq.:< rest
          | Set.member key seen -> build seen done rest
          | Set.size seen >= 4096 || length (show args) > 16384 ->
              outside unknownSpan ("unbounded instantiation of " <> nameText q)
          | otherwise -> do
              fn <- checkFunction table prog q args
              let edges = [(n, gs) | Expr _ _ (ECall (CallFn n gs) _) <- descendants (fnBody fn)]
                  fn' = fn {fnBody = specialise (fnBody fn)}
              build (Set.insert key seen) (fn' : done) (rest <> Seq.fromList edges)
  build Set.empty [] (Seq.fromList [(q, []) | q <- rootFns table])
  where
    specialise expr =
      let e = runIdentity (mapChildren (Identity . specialise) expr)
      in case exprKind e of
        ECall (CallFn q gs) xs -> e {exprKind = ECall (CallFn (instantiate q gs) []) xs}
        _ -> e

calls :: Expr -> [QualName]
calls e = [q | Expr _ _ (ECall (CallFn q _) _) <- descendants e]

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

liftLoops :: Program -> Program
liftLoops p = p {progFns = concatMap perFn (progFns p)}
  where
    perFn fn =
      let (body, (_, helpers)) = runState (liftExpr fn (fnBody fn)) (0, [])
      in fn {fnBody = body} : reverse helpers
    liftExpr :: FnDecl -> Expr -> State (Int, [FnDecl]) Expr
    liftExpr fn raw = do
      outer <- mapChildren (liftExpr fn) raw
      case exprKind outer of
        ELoop body -> do
          (i, generated) <- get
          let sp = exprSpan outer
              output = exprTy outer
              nonlocal = any (\e -> case exprKind e of EReturn _ -> True; _ -> False) (descendants body)
              ret = if nonlocal then App2 "LoopResult" output (fnReturn fn) else output
              fnId = QualName [nameText (fnName fn) <> "[" <> decimal i <> "]"]
              writes = Set.fromList ([v | Expr _ _ (EAssign v _) <- descendants body]
                                  <> [v | Expr _ _ (ERef v) <- descendants body])
              byRef v t = Set.member v writes || not (copyable p t)
              free = captures body
              access e = case exprKind e of
                EVar v -> [v]
                ERef v -> [v]
                EAssign v _ -> [v]
                _ -> []
              -- Equality takes snapshots. Order ordinary uses first,
              -- followed by variables referenced only through snapshots.
              direct e = case exprKind e of
                ESnapshot _ -> []
                EIntrinsic op _ _ | op `elem` ["eq","ne"] -> []
                _ -> access e <> concatMap direct (children e)
              distinct = nub (direct body <> concatMap access (descendants body))
              params = [Param v t (byRef v t) | v <- distinct, Just t <- [Map.lookup v free]]
              args = [Expr t sp (if ref then ERef v else EVar v) | Param v t ref <- params]
              call = Expr ret sp (ECall (CallFn fnId []) args)
              returning e = Expr never sp (EReturn e)
              wrap n x = Expr ret sp (EEnumVariant (QualName ["LoopResult"]) n x)
              rewrite e = case exprKind e of
                EContinue -> returning call
                EBreak mx ->
                  let x = maybe (Expr unit sp (ETuple [])) rewrite mx
                  in returning (if nonlocal then wrap 0 x else x)
                EReturn x -> returning (wrap 1 (rewrite x))
                _ -> runIdentity (mapChildren (Identity . rewrite) e)
              body' = Expr ret sp (ESeq (rewrite body) call)
              helper = FnDecl fnId [] [] params ret [] False InlineDefault body'
              resultId = VarId (-2 * i - 1)
              errorId = VarId (-2 * i - 2)
              ok = MatchArmC (PVariant (QualName ["LoopResult"]) 0 (PBind resultId)) (Expr output sp (EVar resultId))
              err = MatchArmC (PVariant (QualName ["LoopResult"]) 1 (PBind errorId)) (returning (Expr (fnReturn fn) sp (EVar errorId)))
          put (i + 1, helper : generated)
          pure (if nonlocal then Expr output sp (EMatch call [ok, err]) else call)
        _ -> pure outer
