-- | Check user-written implementations of the marker traits. Distinct
-- instantiations of a generic struct can have different capabilities.
-- See cairo-lang-semantic/src/items/imp.rs for the source obligation.
module HairyCairo.Front.Typecheck.Markers (install) where

import Control.Monad (forM, forM_, unless)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve (Definition (..), Index (impls), itemScope, withinSource)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Types

install :: Index -> Program -> TC Program
install table program = do
  entries <- catMaybes <$> traverse collect (impls table)
  let updated = program {progMarkers = [rule | (_, _, rule) <- entries]}
  forM_ entries $ \(ns, sp, rule) -> withinSource table ns (validate updated (sp, rule))
  pure updated
  where
    collect (_,Definition ns item@(S.ItemImpl sp _ _ _ _ path body) _) = withinSource table ns $ do
      let ps = paramsOf item
          names = typeParamNames ps
          ids = take (length names) (map TyVarId [-1,-2..])
          env = (initial table) {scope = ns, declarations = progTypes program,
                  generics = Map.fromList (zip names (map (GType . TyVar) ids))}
      name <- lookupName env path
      if not (marker name) then pure Nothing else do
        unless (maybe True null body) (semError sp "a Copy or Drop implementation cannot define members")
        target <- subject env path
        bounds <- catMaybes <$> forM ps (\case
          S.GPType {} -> pure Nothing
          S.GPImplNamed _ _ p Nothing -> Just <$> bound env p
          S.GPImplAnonymous _ p Nothing -> Just <$> bound env p
          _ -> outside sp "non-type or associated constraint on Copy or Drop")
        case target of
          Coupon _ _ | freeTypes target == Set.fromList ids ->
            pure (Just (ns,sp,Marker (lastName name) target bounds))
          TyCon q _ | Map.member q (progTypes program), freeTypes target == Set.fromList ids ->
            pure (Just (ns,sp,Marker (lastName name) target bounds))
          _ -> pure Nothing
    collect _ = pure Nothing

    subject env path = case genericArgs path of
      [arg] -> parseType env arg
      _ -> semError (S.pathAnn path) "a marker trait expects one type argument"
    bound env path = do
      name <- lookupName env path
      unless (marker name) (outside (S.pathAnn path) "non-memory bound on Copy or Drop")
      (lastName name,) <$> subject env path

marker :: QualName -> Bool
marker name = lastName name `elem` ["Copy","Drop"] &&
  (null (itemScope name) || take 1 (itemScope name) == ["core"])

-- Validate the fields at the declaration site, including never-instantiated
-- implementations. Rigid placeholders prevent an unconstrained parameter
-- from inheriting capabilities from a later concrete instantiation.
validate :: Program -> (Span,Marker) -> TC ()
validate _ (sp,Marker trait (Coupon _ _) _) =
  -- A marker has no inner fields to check here. However, even a user
  -- Copy marker cannot make Sierra's linear coupon duplicatable.
  unless (trait == "Drop") (outside sp "Copy for a non-duplicatable Sierra coupon")
validate program (sp,Marker trait target constraints) = do
  let ids = Set.toList (freeTypes target)
      key (TyVarId n) = QualName ["$marker",decimal n]
      fixed = Map.fromList [(v,TyCon (key v) []) | v <- ids]
      facts = Map.fromList [(key v,Set.fromList [tr | (tr,TyVar w) <- constraints, w == v]) | v <- ids]
      abstract = program {progDerives = facts <> progDerives program}
      known :: Text -> Ty -> Bool
      known name t = (name,t) `elem` constraints || hasTrait abstract name (substitute fixed t)
      code = if trait == "Copy" then "E2110" else "E2111"
  case shape (progTypes program) target of
    Nothing -> outside sp "marker target without a structural type"
    Just (_,fields) -> forM_ fields $ \(field,t) ->
      unless (known trait t)
        (semError sp (code <> ": invalid " <> trait <> " implementation, field " <> field <> " lacks " <> trait))
