-- | Configuration and trait generation before name resolution.
-- Reference contracts: cairo-lang-plugins/src/plugins/{config,generate_trait}.rs.
module HairyCairo.Front.Expand.Attributes
  ( configure
  , enabled
  , enabledWith
  , itemAttributes
  ) where

import Control.Monad (filterM, unless)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Expand.Construct (Expansion, invalid)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate
import HairyCairo.Front.Syntax.Literal (decodeString)

itemAttributes :: Item a -> [Attribute a]
itemAttributes = \case
  ItemConst _ attrs _ _ _ _ -> attrs
  ItemModule _ attrs _ _ _ -> attrs
  ItemUse _ attrs _ _ _ -> attrs
  ItemFunction _ attrs _ _ _ -> attrs
  ItemExternFunction _ attrs _ _ -> attrs
  ItemExternType _ attrs _ _ _ -> attrs
  ItemTrait _ attrs _ _ _ _ -> attrs
  ItemImpl _ attrs _ _ _ _ _ -> attrs
  ItemImplAlias _ attrs _ _ _ _ -> attrs
  ItemStruct _ attrs _ _ _ _ -> attrs
  ItemEnum _ attrs _ _ _ _ -> attrs
  ItemTypeAlias _ attrs _ _ _ _ -> attrs
  ItemInlineMacro _ attrs _ _ -> attrs
  ItemMacroDeclaration _ attrs _ _ _ -> attrs

named :: Text -> Attribute a -> Bool
named name attr = pathIdents (attrPath attr) == [name]

-- | A regular compilation has no test configuration. The gas-disabled flag
-- selects the alternate definitions in the core library.
enabled :: Bool -> [Attribute Span] -> Expansion Bool
enabled metered = enabledWith metered compilerConfig

enabledWith :: Bool -> Configuration -> [Attribute Span] -> Expansion Bool
enabledWith metered config attrs = and <$> traverse condition (filter (named "cfg") attrs)
  where
    keys = case config of
      ExplicitConfig values -> values
      InheritConfig values | metered -> values
                           | otherwise -> Set.insert ("gas", Just "disabled") values
    condition attr = and <$> traverse predicate (maybe [] id (attrArgs attr))
    predicate (Arg a [] clause) = case clause of
      ArgNamed _ name value -> do
        word <- case value of
          EString _ text -> either (invalid a) pure (decodeString text)
          EShortString _ text -> either (invalid a) pure (decodeString text)
          _ -> invalid a "expected a string configuration value"
        pure (Set.member (identText name, Just word) keys)
      ArgUnnamed (EPath p) | [name] <- pathIdents p -> pure (Set.member (name, Nothing) keys)
      ArgUnnamed (EFunctionCall _ p args) -> case (pathIdents p, args) of
        (["not"], [arg]) -> not <$> predicate arg
        (["and"], _ : _ : _) -> and <$> traverse predicate args
        (["or"], _ : _ : _) -> or <$> traverse predicate args
        _ -> invalid a "invalid configuration operator or argument count"
      _ -> invalid a "invalid configuration predicate"
    predicate (Arg a _ _) = invalid a "unexpected configuration modifier"

-- | Produce a declaration surface without evaluating any function bodies.
-- The corelib index uses this same pass as project compilation.
configure :: Bool -> Crate Span -> Expansion (Crate Span)
configure metered crate = do
  root <- file [] (crateFile crate)
  modules <- Map.traverseWithKey (\key -> traverse (file key)) (crateModules crate)
  dependencies <- traverse (configure metered) (crateDependencies crate)
  pure crate {crateFile = root, crateModules = modules, crateDependencies = dependencies}
  where
    file key (SyntaxFile a body) = inSourceFile crate key (SyntaxFile a <$> declarations body)
    keep = enabledWith metered (crateConfig crate)
    declarations body = filterM (keep . itemAttributes) body >>= fmap concat . traverse declaration
    declaration item = do
      kept <- case item of
        ItemModule a attrs vis n body -> ItemModule a attrs vis n <$> traverse declarations body
        ItemImpl a attrs vis n ps p body -> ItemImpl a attrs vis n ps p <$> traverse declarations body
        ItemTrait a attrs vis n ps body ->
          ItemTrait a attrs vis n ps <$> traverse (filterM (keep . traitAttrs)) body
        -- The upstream config plugin rewrites trait and impl bodies.
        -- Attributes on struct members and enum variants do not remove them.
        _ -> pure item
      generateTrait kept
    traitAttrs = \case
      TraitFunction _ attrs _ _ -> attrs
      TraitType _ attrs _ _ -> attrs
      TraitConst _ attrs _ _ -> attrs
      TraitImpl _ attrs _ _ -> attrs

generateTrait :: Item Span -> Expansion [Item Span]
generateTrait item = case filter (named "generate_trait") (itemAttributes item) of
  [] -> pure [item]
  [attr] -> case item of
    ItemImpl a attrs vis n ps p body -> do
      name <- case pathSegments p of
        [Segment _ traitName args] | matches args ps -> pure traitName
        _ -> invalid (pathAnn p) "generated trait path must match the impl parameters"
      extra <- concat <$> traverse traitAttrs (maybe [] id (attrArgs attr))
      members <- traverse (traverse member) body
      let implementation = ItemImpl a (filter (not . named "generate_trait") attrs) vis n ps p body
      pure [implementation, ItemTrait a extra vis name ps members]
    _ -> invalid (attrAnn attr) "generate_trait requires an impl"
  _ -> invalid (itemAnn item) "duplicate generate_trait attribute"
  where
    matches Nothing Nothing = True
    matches (Just args) (Just ps) =
      let values = gaArgs args
       in length values <= length ps && and (zipWith same values ps)
            && all implicit (drop (length values) ps)
    matches _ _ = False
    implicit GPImplAnonymous {} = True
    implicit GPImplNamed {} = True
    implicit GPNegativeImpl {} = True
    implicit _ = False
    same (GenericArgUnnamed _ (EPath (Path _ False [Segment _ name Nothing]))) param =
      case param of
        GPType _ n -> identText n == identText name
        GPConst _ n _ -> identText n == identText name
        GPImplNamed _ n _ _ -> identText n == identText name
        _ -> False
    same _ _ = False
    traitAttrs (Arg a [] (ArgUnnamed (EFunctionCall _ p args))) = do
      unless (pathIdents p == ["trait_attrs"]) (invalid a "expected trait_attrs(...)")
      traverse attribute args
    traitAttrs (Arg a _ _) = invalid a "expected trait_attrs(...)"
    attribute (Arg a [] (ArgUnnamed (EPath p))) = pure (Attribute a p Nothing)
    attribute (Arg a [] (ArgUnnamed (EFunctionCall _ p args))) = pure (Attribute a p (Just args))
    attribute (Arg a _ _) = invalid a "invalid generated trait attribute"
    member = \case
      ItemFunction a attrs _ f _ ->
        let stripMut (Param b mods name ty) = Param b (filter (/= ModMut) mods) name ty
         in pure (TraitFunction a attrs f {fnParams = map stripMut (fnParams f)} Nothing)
      ItemTypeAlias a attrs _ name _ _ -> pure (TraitType a attrs name Nothing)
      ItemConst a attrs _ name ty _ -> pure (TraitConst a attrs name ty)
      other -> invalid (itemAnn other) "expected a function, type or constant in a generated trait"
