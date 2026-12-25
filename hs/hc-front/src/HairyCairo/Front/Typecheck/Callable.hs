-- | Resolve invocation of a first-class closure or a generic callable.
-- Generic declarations use their lexical bound even when the concrete
-- function supplied by one caller would have weaker move restrictions.
module HairyCairo.Front.Typecheck.Callable (local, dispatch) where

import Control.Monad (forM_, unless, when, zipWithM_)
import Data.List (find)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve (Index (items), itemScope, traitInScope)
import HairyCairo.Front.Resolve.Function (Bound (..), Mode (..))
import HairyCairo.Front.Resolve.Function qualified as Function
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Closure qualified as Closure
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Nopanic qualified as Nopanic
import HairyCairo.Front.Types

opaque :: Ty -> Bool
opaque (TyCon (QualName ["$parameter",_]) _) = True
opaque (TySnapshot t) = opaque t
opaque _ = False

-- A snapshot of F is callable if F implements Fn. FnOnce by itself
-- gives no such guarantee, even when the caller happens to pass Copy.
bounds :: Env -> Ty -> [Bound]
bounds env t = direct <> inherited
  where
    direct = [b | b@(Bound _ receiver _ _) <- functionBounds env, receiver == t]
    inherited = case t of
      TySnapshot inner -> [Bound Shared t args out | Bound Shared _ args out <- bounds env inner]
      _ -> []

local :: Env -> Span -> Expr -> [S.Arg Span] -> [Expr] -> TC Expr
local env sp fn raw args = do
  Closure.checkArgs raw
  t <- walk (exprTy fn)
  if opaque t
    then case bounds env t of
      b : _ -> abstract env sp b fn (Expr (TyTuple (map exprTy args)) sp (ETuple args))
      [] -> semError sp ("E2138: type is not callable " <> tyName t)
    else Closure.invokeValue env sp fn args

-- This expression is used exclusively in declaration-level checking.
-- The concrete pass replaces it with a call to the private lifted body.
abstract :: Env -> Span -> Bound -> Expr -> Expr -> TC Expr
abstract env sp (Bound mode t inputs output) fn tuple = do
  Nopanic.closureCall sp (declaredNopanic env)
  unify sp (exprTy tuple) inputs
  let owned = if mode == Shared then Expr (TySnapshot t) sp (ESnapshot fn) else fn
  pure (Expr output sp (EIntrinsic "$abstract_function_call" [] [owned,tuple]))

dispatch :: Env -> Span -> QualName -> Bool -> S.Path Span -> [S.Arg Span] -> [Expr] -> TC (Maybe Expr)
dispatch env sp q method path raw args
  | lastName q /= "call" = pure Nothing
  | not method, Nothing <- explicit = case owner of
      QualName [_] | Map.notMember owner (items (index env)) ->
        semError sp ("E0006: trait not found " <> nameText owner)
      _ -> pure Nothing
  | [fn,tuple] <- args = do
      actual <- walk (exprTy fn)
      let candidates = bounds env actual
          available m = visible m || any (\(Bound m' _ _ _) -> m == m') candidates
          choice = case explicit of
            Just m -> Just m
            Nothing -> find available [Once,Shared]
          -- Every closure has both traits. A generic type has the ones of its bounds.
          both = all visible [Once,Shared] && (not (opaque actual) || or [m == Shared | Bound m _ _ _ <- candidates])
      if method && not (opaque actual || isJust (Function.shapeOf Shared actual))
        then pure Nothing
        else if method && both then semError sp "E2046: ambiguous method call from Fn and FnOnce" else case choice of
          Nothing -> semError sp "E0002: call requires Fn or FnOnce in scope"
          Just mode -> Just <$> invoke mode fn actual tuple
  | method = pure Nothing
  | otherwise = semError sp "expected a function and its argument tuple"
  where
    owner = QualName (itemScope q)
    explicit = Function.mode owner
    visible = traitInScope (index env) (scope env) sp [["core","ops"],["core","ops","function"]]
              . lastName . Function.owner
    label name (S.Arg at mods clause) = do
      unless (null mods) (semError at "unexpected argument modifier")
      let check written = unless (S.identText written == name) (semError at ("E2124: expected " <> name))
      case clause of
        S.ArgUnnamed _ -> pure ()
        S.ArgNamed _ written _ -> check written
        S.ArgFieldInitShorthand _ written -> check written
    invoke mode fn actual tuple = do
      zipWithM_ label (if method then ["args"] else ["self","args"]) raw
      (value,t) <- case (method,mode,actual) of
        (False,Shared,TySnapshot inner) -> pure (Expr inner sp (EDesnap fn),inner)
        (False,Shared,_) -> semError sp "E2041: Fn::call expects a snapshot of the closure"
        _ -> pure (fn,actual)
      argTy <- walk (exprTy tuple)
      case genericArgs path of
        [] -> pure ()
        [f,a] | not method -> do
          parseType env f >>= unify sp t
          parseType env a >>= unify sp argTy
        _ -> semError sp "incorrect type arguments for call"
      forM_ (take 1 (S.pathIdents path)) $ \key ->
        case Map.lookup key (generics env) >>= Function.project of
          Just (Bound _ ownerTy inputs _) -> unify sp t ownerTy >> unify sp argTy inputs
          Nothing -> pure ()
      if opaque t
        then case find (\(Bound m _ _ _) -> mode == m) (bounds env t) of
          Just b -> abstract env sp b value tuple
          Nothing -> semError sp "E2138: no matching function trait in the generic bounds"
        else do
          when (mode == Shared) (require sp "Copy" [t])
          case Function.shapeOf mode t of
            Just (Bound _ _ inputs@(TyTuple ts) _) -> do
              unify sp argTy inputs
              -- Evaluate the receiver before the tuple, even for a tuple
              -- expression which mutates one of the receiver's captures.
              v <- newVar
              keys <- traverse (const newVar) ts
              let vars = zipWith (\ty k -> Expr ty sp (EVar k)) ts keys
              call <- Closure.invokeValue env sp (Expr t sp (EVar v)) vars
              let bind pat x body = Expr (exprTy body) sp (ELet pat x body)
              pure (bind (PBind v) value (bind (PTuple (map PBind keys)) tuple call))
            _ -> semError sp "expected a callable closure"
