-- | Resolve pattern constructors, payloads and alternative bindings.
-- Pattern variables get fresh ids, so a shadowing let cannot change a
-- previously resolved reference.
module HairyCairo.Front.Typecheck.Pattern
  ( bindPattern, bindAlternatives, bindLocal, bindFresh, constructor, variant, enumFields, productFields, irrefutable
  ) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Data.List (findIndex)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Lint (checkField)
import HairyCairo.Front.Types

bindLocal :: Env -> Text -> VarId -> Ty -> Bool -> Env
bindLocal env n v t mutable = env
  {locals = Map.insert n (Binding v t mutable) (locals env), closures = Map.delete n (closures env)}

bindFresh :: Env -> Text -> Ty -> Bool -> TC (Env, VarId)
bindFresh env n t mut = do
  v <- newVar
  pure (bindLocal env n v t mut, v)

enumFields, productFields :: Env -> Span -> Ty -> TC [(Text, Ty)]
enumFields env s t = walk t >>= \a -> case shape (declarations env) a of
  Just (True, fs) -> pure fs
  _ -> semError s ("expected an enum, found " <> tyName a)
productFields env s t = walk t >>= \a -> case shape (declarations env) a of
  Just (False, fs) -> pure fs
  _ -> semError s ("expected a struct, found " <> tyName a)

-- | Infer the parent type from an enum path, or from a prelude variant.
constructor :: Env -> S.Path Span -> TC (Maybe (Ty, Int, Ty))
constructor env path = do
  q@(QualName names) <- lookupName env path
  let s = S.pathAnn path
      n = lastName q
      owner = QualName (itemScope q)
      parent = lastName owner
      explicit k = do
        ts <- traverse (parseType env) (genericArgs path)
        when (length ts > k) (semError s "too many constructor arguments")
        holes <- traverse (const freshType) [length ts + 1 .. k]
        pure (ts <> holes)
      builtin key k = Just . TyCon (QualName [key]) . map GType <$> explicit k
  candidate <- case Map.lookup owner (items (index env)) of
    Just (Definition _ def@S.ItemEnum{} _) -> do
      gs <- bindGenerics env s (paramsOf def) (genericArgs path)
      pure (Just (TyCon owner (map snd gs)))
    _ | n `elem` ["Some", "None"] && (length names == 1 || parent == "Option") -> builtin "Option" 1
      | n `elem` ["Ok", "Err"] && (length names == 1 || parent == "Result") -> builtin "Result" 2
      | parent == "FromNullableResult" -> builtin "FromNullableResult" 1
      | parent == "IsZeroResult" -> builtin "IsZeroResult" 1
      | otherwise -> pure Nothing
  forM candidate $ \ty -> do
    fields <- enumFields env s ty
    i <- maybe (semError s ("unknown enum variant " <> nameText q)) pure (findIndex ((== n) . fst) fields)
    case drop i fields of
      (_, payload) : _ -> pure (ty, i, payload)
      [] -> semError s "variant index outside enum"

variant :: Ty -> Int -> Expr -> Span -> Expr
variant ty i payload s = Expr ty s (EEnumVariant (QualName [tyName ty]) i payload)

irrefutable :: Pattern -> Bool
irrefutable = \case
  PBind _ -> True
  PWild -> True
  PTuple xs -> all irrefutable xs
  PStruct _ xs -> all irrefutable xs
  PVariant {} -> False
  PLit _ -> False

bindPattern :: Env -> Ty -> S.Pattern Span -> TC (Env, Pattern)
bindPattern env ty pattern0 = go env ty pattern0
  where
    go e ty0 pat = do
      t <- walk ty0
      let s = S.patternAnn pat
          snapshot u = if peel t /= t then TySnapshot u else u
          bind n mods = do
            when (Map.member n (introduced env e)) (semError s ("duplicate pattern binding " <> n))
            when (S.ModRef `elem` mods) (outside s "ref binding pattern")
            (e', v) <- bindFresh e n t (S.ModMut `elem` mods)
            pure (e', PBind v)
          lit (n, suffix) = do
            when (peel t /= t) (semError s "a numeric pattern cannot match a snapshot")
            forM_ suffix (\name -> ctor s name [] >>= unify s t)
            _ <- number s t n
            pure (e, PLit n)
          truth b = do
            unify s (peel t) bool
            pure (e, PVariant (QualName ["bool"]) (if b then 1 else 0) PWild)
          unpack path inner = constructor e path >>= \case
            Nothing -> case S.pathIdents path of
              [n] | Nothing <- inner -> bind n []
              _ -> semError s "unknown variant"
            Just (parent, i, payload) -> do
              unify s (peel t) parent
              (e', p) <- case inner of
                Nothing -> unify s payload unit >> pure (e, PWild)
                Just p -> go e (snapshot payload) p
              pure (e', PVariant (QualName [tyName parent]) i p)
          fields ts ps = do
            unless (length ts == length ps) (semError s "wrong pattern arity")
            foldM (\(e0, acc) (field, p) -> do
              (e1, p') <- go e0 field p
              pure (e1, acc <> [p'])) (e, []) (zip ts ps)
      case pat of
        S.PUnderscore _ -> pure (e, PWild)
        S.PIdentifier _ mods n -> bind (S.identText n) mods
        S.PPath path -> unpack path Nothing
        S.PEnum _ path p -> unpack path p
        S.PTrue _ -> truth True
        S.PFalse _ -> truth False
        S.PLiteral _ raw -> literal s False raw >>= lit
        S.PShortString _ raw -> literal s True raw >>= lit
        S.PTuple _ ps -> do
          ts <- traverse (const freshType) ps
          unify s (peel t) (TyTuple ts)
          (e', pats) <- fields (map snapshot ts) ps
          pure (e', PTuple pats)
        S.PFixedSizeArray _ ps -> do
          a <- freshType
          unify s (peel t) (TyFixedArray a (toInteger (length ps)))
          (e', pats) <- fields (map (const (snapshot a)) ps) ps
          pure (e', PTuple pats)
        S.PStruct _ path clauses -> do
          parent <- typeApplication e path
          unify s (peel t) parent
          fs <- productFields e s parent
          let specified = [(S.identText n, S.PIdentifier sp mods n) | S.PSPIdentifier sp mods n <- clauses]
                       <> [(S.identText n, p) | S.PSPWithPattern _ _ n p <- clauses]
              hasTail = any (\case S.PSPTail _ -> True; _ -> False) clauses
              ns = map fst specified
          unless (all (`elem` map fst fs) ns && length ns == Set.size (Set.fromList ns) && (hasTail || length ns == length fs))
            (semError s "invalid or missing field in struct pattern")
          mapM_ (checkField e s parent) ns
          let ps = [fromMaybe (S.PUnderscore s) (lookup n specified) | (n, _) <- fs]
          (e', pats) <- fields (map (snapshot . snd) fs) ps
          pure (e', PStruct (QualName [tyName parent]) pats)

-- Count actual binders, excluding imported enum variants with the same
-- spelling. Comparing ids also handles shadowing of an outer variable.
introduced :: Env -> Env -> Map.Map Text Binding
introduced outer inner = Map.differenceWith changed (locals inner) (locals outer)
  where
    changed binding@(Binding here _ _) (Binding previous _ _)
      | here == previous = Nothing
      | otherwise = Just binding

-- | Alternatives share a body. They must bind exactly the same names, types
-- and mutability even when the body ignores some of those names.
bindAlternatives :: Env -> Ty -> [S.Pattern Span] -> TC [(Env, Pattern)]
bindAlternatives env ty alternatives = do
  results <- traverse (bindPattern env ty) alternatives
  case results of
    [] -> semError unknownSpan "empty pattern alternative"
    (first, _) : _ -> do
      let required = introduced env first
      forM_ (zip alternatives results) $ \(pat, (local, _)) -> do
        let actual = introduced env local
            sp = S.patternAnn pat
        unless (Map.keysSet actual == Map.keysSet required)
          (semError sp "inconsistent names in pattern alternatives")
        forM_ (Map.intersectionWith (,) required actual) $ \(Binding _ t mut, Binding _ u mutable) -> do
          unless (mut == mutable) (semError sp "inconsistent mutability in pattern alternatives")
          unify sp t u
  pure results
