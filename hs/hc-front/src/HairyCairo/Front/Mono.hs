-- | Demand-driven monomorphisation and loop lifting. An instance is marked
-- seen before its callees are visited, so mutually recursive functions are
-- finite. Every loop carries only its lexical captures. A loop containing a
-- non-local return uses core::internal::LoopResult to forward that value.
module HairyCairo.Front.Mono (monomorphise, monomorphiseWarned, liftLoops, calls, descendants, mapChildren) where

import Control.Monad.State.Strict (State, get, put, runState)
import Data.Functor.Identity (Identity (..))
import Data.List (nub, sortOn)
import Data.Map.Strict qualified as Map
import Data.Sequence qualified as Seq
import Data.Set qualified as Set
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Lint (lintCore)
import HairyCairo.Front.Core.Traversal (captures, children, descendants, mapChildren, written)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Library (install)
import HairyCairo.Front.Resolve
import HairyCairo.Front.Typecheck (checkInstance, validateGenericBodies)
import HairyCairo.Front.Typecheck.Infer (resolveTypes, runTC)
import HairyCairo.Front.Typecheck.Lint (validateUser)
import HairyCairo.Front.Typecheck.Markers qualified as Markers
import HairyCairo.Front.Typecheck.Traits (validateSignatures)
import HairyCairo.Front.Types

-- | Refuse a program with warnings, as the official compiler does without
-- @--allow-warnings@. An error comes first, because a warning is often its
-- consequence: a misspelt use of a variable also leaves the variable unused.
-- What this compiler does not support comes last. It says nothing about the source.
monomorphise :: Index -> Either FrontError Program
monomorphise user = case monomorphiseWarned user of
  Left err | unsupported err, Right (found : _) <- validateUser user -> refuse found
  Right (_, found : _) -> refuse found
  checked -> fst <$> checked
  where
    refuse (FrontError code sp message) = Left (FrontError code sp (message <> " (a warning, accepted with --allow-warnings)"))

-- | Return the warnings in the order of their places.
monomorphiseWarned :: Index -> Either FrontError (Program, [FrontError])
monomorphiseWarned user = do
  unused <- validateUser user
  loaded <- install user
  prog <- runTC (resolveTypes loaded >>= Markers.install loaded)
  let table = loaded {explicitMarkers = progMarkers prog}
  validateSignatures table prog
  general <- validateGenericBodies table prog
  -- A closure need not be called in the function which defined it.
  -- Retain its checked declaration for later generic instances without
  -- lowering unused closures or typechecking their bodies a second time.
  let tickets t
        | Set.null (couponPackages table) = []
        | otherwise = couponTargets (progTypes prog) t
      build seen known found done queue = case Seq.viewl queue of
        Seq.EmptyL -> pure (prog {progFns = reverse done, progRoots = rootFns table}, found)
        key@(q, args) Seq.:< rest
          | Set.member key seen -> build seen known found done rest
          | Set.size seen >= 4096 || length (show args) > 16384 ->
              outside unknownSpan ("unbounded instantiation of " <> nameText q)
          | otherwise -> do
              ((fn,nested),warnings) <- case Map.lookup q known of
                Just lifted | null args -> pure ((lifted,[]),[])
                _ -> checkInstance table prog q args
              let locals = Map.fromList [(fnName f,f) | f <- nested]
                  reach visited [] = visited
                  reach visited (n:ns)
                    | Just f <- Map.lookup n locals, Set.notMember n visited =
                        reach (Set.insert n visited) (calls (fnBody f) <> ns)
                    | otherwise = reach visited ns
                  needed = reach Set.empty (calls (fnBody fn))
                  emitted = Set.insert key (seen <> Set.map (,[]) needed)
                  declarations = fn : [f | f <- nested, Set.member (fnName f) needed]
                  -- A buy or refund can be the only reference to a generic
                  -- function. Its Sierra ID must still name a real body.
                  edges = [key' | f <- declarations, node <- descendants (fnBody f)
                            , key'@(n,_) <- callSite node <> tickets (exprTy node)
                            , Map.notMember n locals]
                       <> [key' | f <- declarations, t <- fnReturn f : map paramTy (fnParams f)
                                , key' <- tickets t]
                  closed f = f {fnBody = specialise (fnBody f)}
              build emitted (locals <> known) (warnings <> found) (reverse (map closed declarations) <> done) (rest <> Seq.fromList edges)
  (assembled, found) <- build Set.empty Map.empty [] [] (Seq.fromList [(q, []) | q <- rootFns table])
  lintCore assembled
  pure (assembled, sortOn (\(FrontError _ sp _) -> sp) (nub (unused <> general <> found)))
  where
    specialise expr =
      let e = runIdentity (mapChildren (Identity . specialise) expr)
      in case exprKind e of
        ECall (CallFn q gs) xs -> e {exprKind = ECall (CallFn (instantiate q gs) []) xs}
        ECall (CallCoupon q gs) xs -> e {exprKind = ECall (CallCoupon (instantiate q gs) []) xs}
        _ -> e

callSite :: Expr -> [(QualName,[GenericArgC])]
callSite e = case exprKind e of
  ECall (CallFn q args) _ -> [(q,args)]
  ECall (CallCoupon q args) _ -> [(q,args)]
  _ -> []

calls :: Expr -> [QualName]
calls e = [q | node <- descendants e, (q,_) <- callSite node]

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
              fnId = case Map.lookup sp (fnLoopLabels fn) of
                Just label | all ((/= QualName [label]) . fnName) generated -> QualName [label]
                _ -> QualName [nameText (fnName fn) <> "[" <> decimal i <> "]"]
              writes = written body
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
                ESnapshot x -> borrowed x
                EIntrinsic op _ terms | op `elem` ["eq","ne"] -> concatMap borrowed terms
                _ -> access e <> concatMap direct (children e)
              -- Borrowing the result of a calculation does not borrow
              -- the operands from which that result was computed.
              borrowed x = case exprKind x of
                EVar _ -> []
                _ -> direct x
              uses = direct body
              distinct = nub (uses <> concatMap access (descendants body))
              -- A value mentioned only behind @ or an equality borrow
              -- enters the loop as a snapshot. Recur with that snapshot
              -- directly, taking it only once outside the helper.
              snapshots = Map.filterWithKey (\v t -> v `notElem` uses && peel t == t
                                && not (byRef v t)) free
              param v ty = case Map.lookup v snapshots of
                Just t -> Param v (TySnapshot t) False
                Nothing -> Param v ty (byRef v ty)
              params = [param v t | v <- distinct, Just t <- [Map.lookup v free]]
              changes = nub [v | e <- descendants body,
                                  v <- case exprKind e of ERef x -> [x]; EAssign x _ -> [x]; _ -> [],
                                  Map.member v free]
              args = [Expr t sp (if ref then ERef v else EVar v) | Param v t ref <- params]
              atEntry arg = case exprKind arg of
                EVar v | Just t <- Map.lookup v snapshots ->
                  Expr (TySnapshot t) sp (ESnapshot (Expr t sp (EVar v)))
                _ -> arg
              call = Expr ret sp (ECall (CallFn fnId []) args)
              entryCall = Expr ret sp (ECall (CallFn fnId []) (map atEntry args))
              returning e = Expr never sp (EReturn e)
              wrap n x = Expr ret sp (EEnumVariant (QualName ["LoopResult"]) n x)
              rewrite e = case exprKind e of
                ESnapshot (Expr _ _ (EVar v)) | Map.member v snapshots -> e {exprKind = EVar v}
                EVar v | Just t <- Map.lookup v snapshots ->
                  e {exprKind = EDesnap (Expr (TySnapshot t) (exprSpan e) (EVar v))}
                EContinue -> returning call
                EBreak mx ->
                  let x = maybe (Expr unit sp (ETuple [])) rewrite mx
                  in returning (if nonlocal then wrap 0 x else x)
                EReturn x -> returning (wrap 1 (rewrite x))
                _ -> runIdentity (mapChildren (Identity . rewrite) e)
              body' = Expr ret sp (ESeq (rewrite body) call)
              helper = FnDecl fnId [] [] params changes Map.empty ret [] False InlineDefault body'
              resultId = VarId (-2 * i - 1)
              errorId = VarId (-2 * i - 2)
              ok = MatchArmC (PVariant (QualName ["LoopResult"]) 0 (PBind resultId)) (Expr output sp (EVar resultId))
              err = MatchArmC (PVariant (QualName ["LoopResult"]) 1 (PBind errorId)) (returning (Expr (fnReturn fn) sp (EVar errorId)))
          put (i + 1, helper : generated)
          pure (if nonlocal then Expr output sp (EMatch entryCall [ok, err]) else entryCall)
        _ -> pure outer
