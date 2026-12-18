{-# LANGUAGE PatternSynonyms #-}

-- | Type a local Cairo closure once at its definition. Capture only the
-- places it uses, moving owned values at that point and retaining snapshots
-- for read-only access. The resulting private function has its own return
-- and loop scope and a single inferred signature shared by all calls.
module HairyCairo.Front.Typecheck.Closure
  ( define, defineExpected, alias, apply, bind, arguments, resolve, valueOf, invokeValue, checkArgs
  ) where

import Control.Monad (foldM, forM, forM_, unless, when, zipWithM_)
import Data.List (isPrefixOf, nub, sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal (captures, children, mapChildren, written)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Nopanic qualified as Nopanic
import HairyCairo.Front.Typecheck.Pattern (bindFresh)
import HairyCairo.Front.Types (pattern Callable)

type Place = (VarId,[Int])
type Bindings = [(VarId,Expr)]

data Access = ReadOnly | Moved deriving stock (Eq, Ord)

place :: Expr -> Maybe Place
place = path []
  where
    path fields (Expr _ _ (EVar v)) = Just (v,fields)
    path fields (Expr _ _ (EMember x i)) = path (i:fields) x
    path _ _ = Nothing

snapshot :: Expr -> Expr
snapshot e = Expr (TySnapshot (exprTy e)) (exprSpan e) (ESnapshot e)

-- Conditional captures still occur at the point the closure is created.
-- An owned capture subsumes projections of the same place in the body.
capturePlan :: Set VarId -> Expr -> [(Place,Access,Expr)]
capturePlan free body = sortOn priority
    [(key,mode,value) | (key,(mode,value)) <- Map.toList uses, not (covered key)]
  where
    uses = scan Moved body
    priority (_,mode,_) = mode
    covered key@(v,is) = any (\(w,js) -> v == w && js `isPrefixOf` is && key /= (w,js)) moves
    moves = [key | (key,(Moved,_)) <- Map.toList uses]
    scan mode e
      | Just key@(v,_) <- place e, Set.member v free = Map.singleton key (mode,e)
      | otherwise = case exprKind e of
          ESnapshot x -> scan ReadOnly x
          EIntrinsic op _ args | op `elem` ["eq","ne"] -> merge (map (scan ReadOnly) args)
          _ -> merge (map (scan Moved) (children e))
    merge = Map.unionsWith (\a b -> if fst a >= fst b then a else b)

-- Calls to a closure always supply the captured parameters first. A name
-- which was shadowed after definition does not change those arguments.
arguments :: Closure -> [Param]
arguments cl = closureCaptures cl <> closureInputs cl

local :: Span -> Param -> Expr
local sp (Param v t _) = Expr t sp (EVar v)

replace :: Map Place (Access,Param) -> Expr -> TC Expr
replace env = rewrite
  where
    captured mode expr = do
      key <- place expr
      (kind,param) <- Map.lookup key env
      if kind == mode then Just (local (exprSpan expr) param) else Nothing
    rewrite e
      | Just x <- captured Moved e = pure x
      | otherwise = case exprKind e of
          ESnapshot value | Just x <- captured ReadOnly value -> pure x
          EIntrinsic op gs args
            | op `elem` ["eq","ne"], any (maybe False (const True) . captured ReadOnly) args -> do
                xs <- traverse (rewrite . snapshot) args
                pure e {exprKind = EIntrinsic op gs xs}
          _ -> mapChildren rewrite e

define :: (Env -> S.Expr Span -> TC Expr) -> Env -> Span -> [S.Param Span]
       -> Maybe (S.Expr Span) -> S.Expr Span -> TC (Closure,Bindings)
define = defineExpected Nothing

defineExpected :: Maybe [Ty] -> (Env -> S.Expr Span -> TC Expr) -> Env -> Span -> [S.Param Span]
               -> Maybe (S.Expr Span) -> S.Expr Span -> TC (Closure,Bindings)
defineExpected expected expression outer sp raw annotation body = do
  let names = [S.identText n | S.Param _ _ n _ <- raw]
  unless (length names == length (nub names)) (semError sp "E2054: duplicate closure parameter")
  ret <- maybe freshType (parseType outer) annotation
  let start = outer {returnType = ret, declaredNopanic = False, loopType = Nothing}
  (env,params) <- foldM addParameter (start,[]) raw
  forM_ expected (unifyList sp [t | Param _ t _ <- params])
  typed <- expression env body
  unify sp (exprTy typed) ret
  let free = Map.keysSet (captures typed) Set.\\ Set.fromList [v | Param v _ _ <- params]
      mutable = Set.fromList [v | Binding v _ True <- Map.elems (locals outer)]
  unless (Set.disjoint free (mutable <> written typed))
    (semError sp "E2188: cannot capture a mutable variable in a closure")
  entries <- forM (capturePlan free typed) $ \(key,mode,value) -> do
    v <- newVar
    let input = if mode == Moved then value else snapshot value
        param = Param v (exprTy input) False
    pure ((key,(mode,param)),(v,input))
  let (slots,initializers) = unzip entries
      captures' = map (snd . snd) slots
  rewritten <- replace (Map.fromList slots) typed
  cl <- registerClosure sp captures' params ret rewritten
  pure (cl,initializers)
  where
    addParameter (ctx,params) (S.Param s mods name ty) = do
      when (S.ModRef `elem` mods) (semError s "E2186: closure parameter cannot be a reference")
      t <- maybe freshType (parseType ctx) ty
      (ctx',v) <- bindFresh ctx (S.identText name) t (S.ModMut `elem` mods)
      pure (ctx',params <> [Param v t False])

alias :: Span -> Closure -> TC (Closure,Bindings)
alias sp cl = do
  items <- forM (closureCaptures cl) $ \p@(Param _ t _) -> do
    v <- newVar
    pure (Param v t False,(v,local sp p))
  pure (cl {closureCaptures = map fst items},map snd items)

-- A named local closure normally passes its captures directly. An adapter
-- or a generic function can also store it as a first-class value, carrying
-- the same lifted function identity across the call boundary.
valueOf :: Span -> (Closure,Bindings) -> Expr
valueOf sp (cl,bs) =
  let types ps = [ty | Param _ ty _ <- ps]
      t = Callable (closureName cl) (types (closureInputs cl)) (closureOutput cl) (types (closureCaptures cl))
  in Expr t sp (EConstruct (closureName cl) (map snd bs))

invokeValue :: Env -> Span -> Expr -> [Expr] -> TC Expr
invokeValue env sp fn args = walk (exprTy fn) >>= \case
  TySnapshot inner -> do
    require sp "Copy" [inner]
    invokeValue env sp (Expr inner sp (EDesnap fn)) args
  Callable q inputs output captured -> do
    Nopanic.closureCall sp (declaredNopanic env)
    unifyList sp (map exprTy args) inputs
    vars <- traverse (const newVar) captured
    let pat = PStruct q (map PBind vars)
        saved = zipWith (\t v -> Expr t sp (EVar v)) captured vars
        call = Expr output sp (ECall (CallFn q []) (saved <> args))
    pure (Expr output sp (ELet pat fn call))
  _ -> semError sp "expected a callable closure"

bind :: Env -> Span -> Maybe Text -> (Closure,Bindings) -> (Env -> TC Expr) -> TC Expr
bind env sp name (cl,bindings) next = do
  let insert n = env {closures = Map.insert n cl (closures env), locals = Map.delete n (locals env)}
  after <- next (maybe env insert name)
  let capture (v,input) rest = Expr (exprTy rest) sp (ELet (PBind v) input rest)
  pure (foldr capture after bindings)

resolve :: Env -> S.Path Span -> Maybe Closure
resolve env path = case S.pathIdents path of
  [n] -> Map.lookup n (closures env)
  _ -> Nothing

checkArgs :: [S.Arg Span] -> TC ()
checkArgs raw =
  forM_ raw $ \(S.Arg at mods item) -> do
    when (S.ModRef `elem` mods) (semError at "E2185: closure arguments cannot be references")
    case item of
      S.ArgUnnamed {} -> pure ()
      _ -> semError at "E2121: closure arguments cannot be named"

apply :: Env -> Span -> Closure -> [S.Arg Span] -> [Expr] -> TC Expr
apply env sp cl raw values = do
  Nopanic.closureCall sp (declaredNopanic env)
  checkArgs raw
  let params = closureInputs cl
  unless (length params == length values) (semError sp "closure argument count mismatch")
  zipWithM_ (\(Param _ t _) value -> unify sp (exprTy value) t) params values
  let actuals = map (local sp) (closureCaptures cl) <> values
  pure (Expr (closureOutput cl) sp (ECall (CallFn (closureName cl) []) actuals))
