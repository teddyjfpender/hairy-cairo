-- | Expand eligible calls after checking ownership in the original
-- functions. The argument bindings are ordinary Core lets. Ref arguments
-- denote caller bindings, read after all explicit values are evaluated.
module HairyCairo.Front.Lower.Inline (inlineCalls, referenceLimit, reachable, variables) where

import Control.Monad.State.Strict (State, evalState, get, put)
import Data.Functor.Identity (Identity (..))
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (foldl')
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic (FrontError, lowError)
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Mono (calls, descendants, mapChildren)
import HairyCairo.Front.Types (couponTargets, instantiate, nameOf, nameText, unit, unknownSpan)

-- Keep declarations in breadth-first discovery order. Only non-generic
-- source roots are mandatory. Specialized callees, loop bodies, generated
-- trait methods and panic helpers are emitted on their first live use.
reachable :: [QualName] -> LProgram -> Either FrontError LProgram
reachable [] program = pure program
reachable roots program
  | Map.size allFns /= length (lprogFunctions program) =
      lowError unknownSpan "duplicate function after call expansion"
  | otherwise = do
      live <- walk Set.empty (Seq.fromList roots)
      pure program {lprogFunctions = live}
  where
    allFns = Map.fromList [(lfnName f,f) | f <- lprogFunctions program]
    references (LBlock ss end) =
      let ops = [op | Invoke op _ _ <- ss] <> case end of
            EndMatch op _ _ -> [op]
            _ -> []
      in [q | Op _ args <- ops, arg <- args, q <- case arg of
            UserFn target -> [target]
            Type t -> tickets t
            Value _ -> []]
    tickets t = [instantiate target gs | (target,gs) <- couponTargets (lprogTypes program) t]
    walk done pending = case Seq.viewl pending of
      Seq.EmptyL -> pure []
      q Seq.:< rest | Set.member q done -> walk done rest
                    | Just f <- Map.lookup q allFns ->
                         let signature = lfnReturns f <> [lvarTy info | v <- lfnParams f,
                                            Just info <- [Map.lookup v (lfnVars f)]]
                             uses = concat [references b | bid <- blockOrder f,
                                            Just b <- [Map.lookup bid (lfnBlocks f)]] <> concatMap tickets signature
                         in (f :) <$> walk (Set.insert q done) (rest <> Seq.fromList uses)
                    | otherwise -> lowError unknownSpan ("missing reachable function " <> nameText q)

patternVars :: Pattern -> Set VarId
patternVars pat = case pat of
  PBind v -> Set.singleton v
  PStruct _ ps -> foldMap patternVars ps
  PTuple ps -> foldMap patternVars ps
  PVariant _ _ p -> patternVars p
  _ -> Set.empty

variables :: FnDecl -> Set VarId
variables fn = Set.fromList (map paramVar (fnParams fn)) <> foldMap occurrence (descendants (fnBody fn))
  where
    occurrence e = case exprKind e of
      ERef v -> Set.singleton v
      EVar v -> Set.singleton v
      EAssign v _ -> Set.singleton v
      ELet p _ _ -> patternVars p
      EMatch _ arms -> foldMap (\(MatchArmC p _) -> patternVars p) arms
      _ -> Set.empty

rename :: (VarId -> VarId) -> Expr -> Expr
rename key = go
  where
    pat = \case
      PBind v -> PBind (key v)
      PStruct q ps -> PStruct q (map pat ps)
      PTuple ps -> PTuple (map pat ps)
      PVariant q i p -> PVariant q i (pat p)
      other -> other
    go e =
      let inner = runIdentity (mapChildren (Identity . go) e)
      in inner {exprKind = case exprKind inner of
          EVar v -> EVar (key v)
          ERef v -> ERef (key v)
          EAssign v rhs -> EAssign (key v) rhs
          ELet p x y -> ELet (pat p) x y
          EMatch x arms -> EMatch x [MatchArmC (pat p) b | MatchArmC p b <- arms]
          other -> other}

-- A tail return becomes the value of the inlined expression. Keep a real
-- call for non-tail early exits so a return cannot escape into the caller.
tailValue :: Expr -> Expr
tailValue e = case exprKind e of
  EReturn x -> tailValue x
  ESeq (Expr _ _ (EReturn x)) _ -> tailValue x
  ESeq a b -> e {exprKind = ESeq a (tailValue b)}
  ELet p x b -> e {exprKind = ELet p x (tailValue b)}
  EIf c yes no -> e {exprKind = EIf c (tailValue yes) (tailValue no)}
  EMatch x arms -> e {exprKind = EMatch x [MatchArmC p (tailValue b) | MatchArmC p b <- arms]}
  _ -> e

data Candidate = Candidate [Param] [VarId] Int Expr

-- A unit-valued Result is common in the formatter protocol. Once a
-- producer has been inlined, the last expression may be literally
-- Ok(()). Remove only its match or unwrap. Keep every leading binding,
-- assignment, fallible call and panic at its original evaluation point.
-- Expansion has already made all such binders fresh in the caller.
exposeSuccess :: Expr -> Expr
exposeSuccess e = case exprKind e of
  EMatch value (MatchArmC (PVariant _ 0 PWild) action : _) -> replace value action
  EIntrinsic "unwrap" _ [value] | exprTy e == unit ->
    replace value (e {exprKind = ETuple []})
  _ -> e
  where
    replace value action
      | nameOf (exprTy value) == "Result", Just simplified <- visit value = simplified
      | otherwise = e
      where
        visit (Expr _ sp (ELet pat rhs rest)) =
          (\next -> Expr (exprTy e) sp (ELet pat rhs next)) <$> visit rest
        visit (Expr _ sp (ESeq prior rest)) =
          (\next -> Expr (exprTy e) sp (ESeq prior next)) <$> visit rest
        visit (Expr _ _ (EEnumVariant _ 0 (Expr inner _ (ETuple [])))) | inner == unit = Just action
        visit _ = Nothing

type Expansion = State (Int,Int)

-- | The reference compiler inlines a function without an attribute if its
-- body has fewer words than this.
referenceLimit :: Int
referenceLimit = 120

inlineCalls :: Int -> (Expr -> Expr) -> [Int] -> [FnDecl] -> [FnDecl]
inlineCalls limit simplify sizes fns
  | Map.null eligible = fns
  | otherwise = map expand fns
  where
    graph = [(fnName f,fnName f,calls (fnBody f)) | f <- fns]
    cyclic = Set.fromList [q | CyclicSCC qs <- stronglyConnComp graph, q <- qs]
    called = Set.fromList (concat [uses | (_,_,uses) <- graph])
    measured = Map.fromList (zip (map fnName fns) sizes)
    allowed f = case fnInline f of
      InlineNever -> False
      InlineHint -> True
      InlineAlways -> True
      InlineDefault -> maybe False (< limit) (Map.lookup (fnName f) measured)
    -- A non-terminal return must leave the innermost call only. Keep
    -- scalar literal exits inside a private delimiter and put argument
    -- evaluation outside it. Leave ref effects and computed exits as
    -- actual calls until their more general ownership transfer is priced.
    scoped f value body = case [x | Expr _ _ (EReturn x) <- body] of
      [] -> Just value
      exits | not (any paramRef (fnParams f)), all (literalExit (fnReturn f)) exits ->
        Just (Expr (fnReturn f) (exprSpan value) (EIntrinsic "$inline" [] [value]))
      _ -> Nothing
    literalExit ty (Expr t _ (ELit _)) = t == ty
    literalExit _ _ = False
    eligible = Map.fromList
      [(q,Candidate (fnParams f) (Set.toAscList (variables f)) (length body) expansion)
      | f <- fns, let q = fnName f
      , Set.member q called, Set.notMember q cyclic, allowed f
      , let value = tailValue (fnBody f)
      , let body = descendants value
      , Just expansion <- [scoped f value body]]
    expand f =
      let initial = case Set.lookupMax (variables f) of
            Just (VarId v) -> max 0 (v+1)
            Nothing -> 0
          -- Leave residual calls if a fan-out of tiny functions would
          -- otherwise expand exponentially in the size of the input.
          budget = max 4096 (4 * length (descendants (fnBody f)))
      in f {fnBody = evalState (visit (fnBody f)) (initial,budget)}
    visit :: Expr -> Expansion Expr
    visit original = do
      e <- mapChildren visit original
      (start,remaining) <- get
      case exprKind e of
        ECall (CallFn q []) args
          | Just (Candidate params vars size body) <- Map.lookup q eligible
          , size <= remaining, length params == length args
          , let supplied = zip params args
                refs = [(v,w) | (Param v _ True, Expr _ _ (ERef w)) <- supplied]
          , length refs == length (filter paramRef params)
          , Set.size (Set.fromList (map snd refs)) == length refs -> do
              let mapping :: Map VarId VarId
                  mapping = Map.fromList refs <> Map.fromList (zip vars (map VarId [start..]))
                  key v = Map.findWithDefault v v mapping
                  bindValue inner (Param _ _ True,_) = inner
                  bindValue inner (Param v _ False,arg) =
                    Expr (exprTy e) (exprSpan e) (ELet (PBind (key v)) arg inner)
              put (start + length vars,remaining-size)
              expanded <- visit (rename key body)
              pure (simplify (foldl' bindValue expanded (reverse supplied)))
        _ -> pure (exposeSuccess e)
