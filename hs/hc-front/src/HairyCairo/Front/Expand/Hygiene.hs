-- | Keep macro-local bindings inside their expansion. Explicit $callsite
-- paths bypass generated locals. Definition-site paths retain a fresh module
-- alias which the resolver evaluates in the declaring module's scope.
module HairyCairo.Front.Expand.Hygiene
  ( generatedTokens, patternNames
  ) where

import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Construct (Expansion, invalid)
import HairyCairo.Front.Expand.Match (Origin (..))
import HairyCairo.Sierra.Target (CairoTarget)
import HairyCairo.Front.Parser (parsePatternTokensFor, treeTokens)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Token (Token, TokenKind (..))

type Tree = TokenTree Origin

patternNames :: Pattern a -> Set Text
patternNames = \case
  PPath p | [name] <- pathIdents p -> Set.singleton name
  PIdentifier _ _ name -> Set.singleton (identText name)
  PStruct _ _ fields -> foldMap field fields
  PTuple _ ps -> foldMap patternNames ps
  PFixedSizeArray _ ps -> foldMap patternNames ps
  PEnum _ _ payload -> foldMap patternNames payload
  _ -> Set.empty
  where
    field (PSPIdentifier _ _ name) = Set.singleton (identText name)
    field (PSPWithPattern _ _ _ pat) = patternNames pat
    field (PSPTail _) = Set.empty

-- | Resolve generated tokens before re-entering the parser. A macro expands
-- at a single call-site span, even if its body came from a different file.
generatedTokens :: CairoTarget -> Span -> Text -> Set Text -> Map Text Text -> [Tree] -> Expansion [Token]
generatedTokens version site prefix blocked hidden raw = do
  trees <- qualify raw
  pure (tokens (rewrite True Nothing hidden trees))
  where
    tokens = concatMap (treeTokens . (site <$))
    qualify [] = pure []
    qualify (TTLeaf CallSite _ _ : TTLeaf _ TColonColon _ : TTLeaf _ TIdentifier name : rest) =
      (TTLeaf CallSite TIdentifier name :) <$> qualify rest
    qualify (TTLeaf CallSite _ _ : _) = invalid site "expected $callsite::name"
    qualify (TTNode origin delim body : rest) =
      (:) <$> (TTNode origin delim <$> qualify body) <*> qualify rest
    qualify (leaf : rest) = (leaf :) <$> qualify rest

    -- Only the initializer sees the old bindings. Identifiers captured as
    -- arguments resolve against a preceding generated binding when the same
    -- name is shadowed, unless the expansion explicitly uses $callsite.
    rewrite _ _ _ [] = []
    rewrite True _ names (keyword@(TTLeaf Template TLet _) : afterLet)
      | (annotation, eq@(TTLeaf _ TEq _) : afterEquals) <- break (is TEq) afterLet
      , (inner, end@(TTLeaf _ TSemicolon _) : rest) <- break (is TSemicolon) afterEquals
      , Right pat <- parsePatternTokensFor version (tokens (takeWhile (not . is TColon) annotation)) =
          let fresh name
                | "_" `T.isPrefixOf` name = prefix <> name
                | otherwise = "macro" <> prefix <> name
              local = Map.fromSet fresh (patternNames pat) <> names
           in [keyword] <> rewrite False Nothing local annotation <> [eq]
                <> rewrite True Nothing names inner <> [end] <> rewrite True Nothing local rest
    rewrite private _ names
      (name@(TTLeaf _ TIdentifier "expose") : mark@(TTLeaf _ TNot _) : TTNode origin d body : rest) =
        name : mark : TTNode origin d (rewrite False Nothing names body) : rewrite private Nothing names rest
    rewrite private previous names (tree : rest) = case tree of
      TTNode origin delim body ->
        TTNode origin delim (rewrite private Nothing names body) : rewrite private Nothing names rest
      TTLeaf origin kind word ->
        let renamed
              | kind /= TIdentifier || origin `elem` [CallSite, DefSite] = word
              | previous `elem` [Just TDot, Just TColonColon] = word
              | Just target <- Map.lookup word names = target
              | origin == Template && private && Set.member word blocked && not (label rest) = prefix <> word
              | otherwise = word
         in TTLeaf origin kind renamed : rewrite private (Just kind) names rest
    is k (TTLeaf _ kind _) = k == kind
    is _ _ = False
    label (next : _) = is TColon next
    label _ = False
