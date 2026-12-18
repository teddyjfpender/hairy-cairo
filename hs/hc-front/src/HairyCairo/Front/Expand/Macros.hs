-- | Resolve user macros by module path before type checking. Item expansions
-- can emit further declarations, so repeat collection until no invocation
-- remains. Unused function bodies stay unevaluated in a corelib-only index.
module HairyCairo.Front.Expand.Macros
  ( Macros, prepare, inline, generatedPrefix, definitions
  ) where

import Control.Monad (forM, forM_, unless, when)
import Data.Bifunctor (first)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (QualName)
import HairyCairo.Front.Diagnostic (FrontError (..))
import HairyCairo.Front.Expand.Attributes (configure)
import HairyCairo.Front.Expand.Construct (Expansion, decimal, invalid, unsupported)
import HairyCairo.Front.Expand.Hygiene (generatedTokens)
import HairyCairo.Front.Expand.Match
import HairyCairo.Front.Expand.Starknet qualified as Starknet
import HairyCairo.Front.Parser (SyntaxError (..), parseTokensFor, treeTokens)
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate
import HairyCairo.Front.Syntax.Token (Token, TokenKind (..))
import HairyCairo.Front.Types (lastName)

data Macros = Macros
  { definitions :: Index
  , sites :: Map QualName Text
  , generatedPrefix :: Text
  }

syntax :: Either FrontError a -> Expansion a
syntax = first (\(FrontError code sp msg) -> SyntaxError code sp msg)

-- | Identifier namespace disjoint from all input files, including inline
-- arguments which have yet to be parsed and local dependencies.
freshPrefix :: Crate Span -> Text
freshPrefix crate = choose (0 :: Int)
  where
    texts unit =
      let source = case Map.elems (crateSources unit) of
            [] -> [T.pack (show (crateFile unit, crateModules unit))]
            files -> files
       in source <> concatMap texts (Map.elems (crateDependencies unit))
    sources = texts crate
    choose n =
      let candidate = "__hc_macro_" <> decimal n <> "_"
       in if any (T.isInfixOf candidate) sources then choose (n + 1) else candidate

prepare :: Bool -> Crate Span -> Expansion (Macros, Crate Span)
prepare metered input = configure metered input >>= go (0 :: Int)
  where
    prefix = freshPrefix input
    go depth crate = do
      when (depth > 64) (invalid (fileAnn (crateFile crate)) "recursive item macro expansion")
      table <- syntax (collectLibrary crate)
      let declarations =
            [(q, ns, rules) | (q, Definition ns (ItemMacroDeclaration _ _ _ _ rules) _) <- Map.toList (items table)]
          namespace = prefix <> "d" <> decimal depth <> "_"
          bindings = zipWith (\i (q, ns, _) -> (q, ns, namespace <> decimal i)) [0 :: Int ..] declarations
          names = Map.fromList [(q, marker) | (q, _, marker) <- bindings]
          scopes = Map.fromList [(marker, ns) | (_, ns, marker) <- bindings] <> macroScopes table
          registry = Macros table {macroScopes = scopes} names prefix
          indexed = crate {crateMacroScopes = scopes}
      forM_ declarations $ \(_, _, rules) -> validateRules rules
      if pending indexed
        then expandItems registry indexed >>= configure metered >>= go (depth + 1)
        else pure (registry, indexed)
    pending unit = any (any (invocation False) . fileItems) (crateFile unit : map snd (Map.elems (crateModules unit)))
                   || any pending (crateDependencies unit)
    invocation inContract item@ItemInlineMacro {} = not (inContract && Starknet.componentMacro item)
    invocation _ (ItemModule _ attrs _ _ (Just body)) = any (invocation (Starknet.contract attrs)) body
    invocation _ _ = False

lookupRule :: Macros -> [Text] -> Path Span -> Expansion (Maybe (Text, [MacroRule Span]))
lookupRule registry scope path
  | Map.null (sites registry) = pure Nothing
  | otherwise = do
      let table = definitions registry
      q <- syntax (resolve table scope (pathAnn path) (pathIdents path))
      pure $ do
        marker <- Map.lookup q (sites registry)
        Definition _ (ItemMacroDeclaration _ _ _ _ rules) _ <- Map.lookup q (items table)
        pure (marker, rules)

-- | Template references cannot implicitly capture caller bindings. The
-- caller can opt in via $callsite, or pass an expression as an argument.
inline :: Macros -> [Text] -> Set Text -> Text -> Span -> Path Span -> TokenTree Span
       -> Expansion (Maybe [Token])
inline registry scope locals prefix site path tree = lookupRule registry scope path >>= \case
  Nothing -> pure Nothing
  Just (marker, rules) -> do
    let table = definitions registry
        keys = Map.keys (items table) <> Map.keys (aliases table)
        blocked = locals <> Set.fromList [lastName q | q <- keys, itemScope q == scope]
    output <- instantiate (indexTarget table) site marker rules tree
    Just <$> generatedTokens (indexTarget table) site prefix blocked Map.empty output

expandItems :: Macros -> Crate Span -> Expansion (Crate Span)
expandItems registry crate = do
  top <- file [] (crateFile crate)
  nested <- Map.traverseWithKey (\key (path, contents) -> (path,) <$> file key contents) (crateModules crate)
  deps <- traverse (expandItems registry) (crateDependencies crate)
  pure crate {crateFile = top, crateModules = nested, crateDependencies = deps}
  where
    file key (SyntaxFile sp body) =
      inSourceFile crate key (SyntaxFile sp <$> declarations False (cratePrefix crate ++ key) body)
    declarations inContract ns body = do
      let expand item | inContract && Starknet.componentMacro item = pure [item]
                      | otherwise = declaration ns item
      expanded <- concat <$> traverse expand body
      when (length expanded > 65536) (invalid (fileAnn (crateFile crate)) "too many generated items")
      pure expanded
    declaration ns = \case
      ItemModule sp attrs vis n (Just body) -> do
        children <- declarations (Starknet.contract attrs) (ns ++ [identText n]) body
        pure [ItemModule sp attrs vis n (Just children)]
      ItemInlineMacro sp _ path tree -> lookupRule registry ns path >>= \case
        Nothing | pathIdents path == ["expose"], TTNode _ _ children <- tree ->
          fileItems <$> parseTokensFor (crateTarget crate) (concatMap treeTokens children)
        Nothing | pathIdents path == ["component"] ->
          invalid sp "E0006: component! requires a #[starknet::contract] module"
        Nothing -> unsupported sp ("unresolved item macro " <> T.intercalate "::" (pathIdents path))
        Just (marker, rules) -> do
          unless (Set.member "user_defined_inline_macros" (crateFeatures crate)) $
            invalid sp "user_defined_inline_macros is disabled for this crate"
          let prefix = marker <> "_item_" <> decimal (spanStart sp) <> "_"
          output <- instantiate (crateTarget crate) sp marker rules tree
          let slots = sections output
              parse names body = generatedTokens (crateTarget crate) sp prefix Set.empty names body >>= fmap fileItems . parseTokensFor (crateTarget crate)
          private <- concat <$> traverse (parse Map.empty) [body | (False, body) <- slots]
          let hidden = Map.fromList [(name, prefix <> name) | item <- private, Just (name, _) <- [itemName item]]
          concat <$> forM slots (\(_, body) -> parse hidden body)
      item -> pure [item]

-- Items in expose! are visible from the caller. Other generated items have
-- private expansion names, but exposed functions can still refer to them.
sections :: [TokenTree Origin] -> [(Bool, [TokenTree Origin])]
sections = gather []
  where
    gather current [] = finish current
    gather current (TTLeaf _ TIdentifier "expose" : TTLeaf _ TNot _ : TTNode _ _ body : rest) =
      finish current <> [(True, body)] <> gather [] (skipSemi rest)
    gather current (t : rest) = gather (t : current) rest
    finish [] = []
    finish body = [(False, reverse body)]
    skipSemi (TTLeaf _ TSemicolon _ : rest) = rest
    skipSemi rest = rest
