-- | Read-only receiver adjustments. Member access tries the original
-- receiver first and follows Deref implementations only if lookup fails.
-- Each step consumes its input exactly once. The resulting binding cannot
-- be passed by ref, even if the original wrapper was mutable.
module HairyCairo.Front.Typecheck.Deref (implicit) where

import Control.Monad.Except (catchError, throwError)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Builtin (intrinsic)
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Traits qualified as Traits
import HairyCairo.Front.Types

implicit :: Env -> Span -> Text -> Expr -> (Expr -> TC Expr) -> TC Expr
implicit env sp operation input use = search Set.empty input
  where
    search seen x = do
      t <- walk (exprTy x)
      let more original = dereference env sp t x >>= \case
            Nothing -> original
            Just next -> do
              v <- newVar
              e <- search (Set.insert t seen) (Expr (exprTy next) sp (EVar v))
              pure (Expr (exprTy e) sp (ELet (PBind v) next e))
          direct = use x `catchError` \err ->
            if unavailable err then more (throwError err) else throwError err
      if Set.member t seen || Set.size seen > 64
        then semError sp ("cyclic Deref chain involving " <> tyName t)
        else if operation == "clone" && adjustable t && Set.null (freeTypes t)
          then do
            -- Clone selection is ordinarily delayed until all surrounding
            -- constraints have settled. A missing impl on a known wrapper
            -- instead permits lookup on the target of Deref.
            missing <- isNothing <$> Traits.protocol env sp "Clone" (peel t)
            if missing then more (use x) else use x
          else if adjustable t && operation /= "deref" then direct else use x
    adjustable t = case t of
      TySnapshot {} -> True
      App "Box" _ -> True
      App "Nullable" _ -> True
      TyCon q _ -> Map.member q (declarations env)
      _ -> False
    unavailable (FrontError code at detail) = at == sp &&
      (code == "FE-SEM-0" || any (`T.isPrefixOf` detail)
        ["E0002:", "E2137:", "no indexing implementation", "expected a struct", "unknown field", "expected "])

dereference :: Env -> Span -> Ty -> Expr -> TC (Maybe Expr)
dereference env sp t x = case t of
  App "Box" item -> pure (Just (intrinsic sp "unbox" item [x]))
  App "Nullable" item -> pure (Just (intrinsic sp "nullable_deref" item [x]))
  _ -> Traits.protocol env sp "Deref" t >>= \case
    Just witness@(GImpl (QualName ns) gs) -> do
      out <- Traits.projection env sp witness "Target"
      let callee = CallFn (QualName (ns <> ["deref"])) gs
      pure (Just (Expr out sp (ECall callee [x])))
    Just _ -> outside sp "abstract Deref witness"
    Nothing | TySnapshot item <- t -> Traits.protocol env sp "Copy" item >>= \case
      Nothing -> pure Nothing
      Just _ -> pure (Just (Expr item sp (EDesnap x)))
    Nothing -> pure Nothing
