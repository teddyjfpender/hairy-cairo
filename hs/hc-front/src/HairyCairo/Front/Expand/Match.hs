-- | Token-tree matching for Cairo declarative macros. The pinned matcher
-- recognises expression fragments with the language parser and substitutes
-- their tokens without adding parentheses. Captures belong to repetitions,
-- so unrelated lists may not be zipped by an expansion.
module HairyCairo.Front.Expand.Match
  ( Origin (..)
  , validateRules
  , instantiate
  ) where

import Control.Monad (foldM, forM_, guard, unless, when)
import Control.Monad.State.Strict (StateT, evalStateT, get, put, lift)
import Data.List (isPrefixOf)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (listToMaybe)
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import Data.Text (Text)
import HairyCairo.Front.Expand.Construct (Expansion, invalid)
import HairyCairo.Sierra.Target (CairoTarget)
import HairyCairo.Front.Parser (parseExprPrefixFor, treeTokens)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Token (SyntaxError, TokenKind (..))

type Element = MacroElement Span
type Tree = TokenTree Span
type Captures = Map Text (Seq [Tree])

-- | A repetition is identified by its position in the matcher. Names carry
-- the ordered list of repetition scopes enclosing their declaration.
type Repetition = [Int]
type Ownership = Map Text [Repetition]

data Origin = Template | Argument | CallSite | DefSite
  deriving stock (Eq, Show)

matcher :: [Element] -> Expansion Ownership
matcher = walk [] []
  where
    walk prefix scopes elements = Map.unions <$> traverse visit (zip [0 ..] elements)
      where
        visit (i, element) = case element of
          METoken {} -> pure Map.empty
          MEParam _ name (Just _) -> pure (Map.singleton (identText name) scopes)
          MEParam sp _ Nothing -> invalid sp "macro matcher requires a fragment kind"
          MESubtree _ _ body -> walk (i : prefix) scopes body
          MERepetition sp body _ _ -> do
            when (nullable body) (invalid sp "macro repetition must consume input")
            walk (i : prefix) (scopes ++ [i : prefix]) body
    nullable = all $ \case
      MERepetition _ body _ RepOneOrMore -> nullable body
      MERepetition {} -> True
      _ -> False

validateRules :: [MacroRule Span] -> Expansion ()
validateRules rules = forM_ rules $ \(MacroRule _ (_, pattern') expansion) -> do
  ownership <- matcher pattern'
  _ <- check ownership 0 [] expansion
  pure ()
  where
    check owners depth = foldM $ \known -> \case
      METoken {} -> pure known
      MEParam sp ident kind -> do
        unless (kind == Nothing) (invalid sp "unexpected matcher kind in expansion")
        let name = identText ident
        case Map.lookup name owners of
          Nothing | name `elem` ["defsite", "callsite"] -> pure known
                  | otherwise -> invalid sp ("undefined macro placeholder " <> name)
          Just path -> do
            when (length path > depth) (invalid sp ("macro placeholder at insufficient repetition depth " <> name))
            if known `isPrefixOf` path then pure path
              else if path `isPrefixOf` known then pure known
              else invalid sp ("unrelated macro repetition for " <> name)
      MESubtree _ _ body -> check owners depth known body
      MERepetition _ body _ _ -> take depth <$> check owners (depth + 1) known body

-- All of a subtree must match. Cairo accepts any of the three delimiter
-- pairs at a group boundary, both at the call and inside a rule.
match :: CairoTarget -> [Element] -> [Tree] -> Maybe Captures
match version elements input = do
  (captures, rest) <- consume version elements input
  guard (null rest)
  pure captures

merge :: Captures -> Captures -> Captures
merge = Map.unionWith (Seq.><)

consume :: CairoTarget -> [Element] -> [Tree] -> Maybe (Captures, [Tree])
consume version elements input = foldM step (Map.empty, input) elements
  where
    step (captures, pending) element = do
      (new, rest) <- case (element, pending) of
        (METoken _ k spelling, TTLeaf _ k' spelling' : more)
          | k == k' && spelling == spelling' -> Just (Map.empty, more)
        (MESubtree _ _ inner, TTNode _ _ children : more) -> (,more) <$> match version inner children
        (MEParam _ i (Just ParamIdent), t@(TTLeaf _ TIdentifier _) : more) ->
          Just (capture i [t], more)
        (MEParam _ i (Just ParamExpr), _ : _) -> do
          (expr, more) <- expressionPrefix version pending
          pure (capture i expr, more)
        (MERepetition _ body separator op, _) -> repeatBody version body separator op pending
        _ -> Nothing
      pure (merge captures new, rest)
    capture i = Map.singleton (identText i) . Seq.singleton

repeatBody :: CairoTarget -> [Element] -> Bool -> RepetitionOp -> [Tree] -> Maybe (Captures, [Tree])
repeatBody version body separated op = loop False Map.empty
  where
    loop anyMatched bindings xs = case consume version body xs of
      Nothing -> do
        guard (anyMatched || op /= RepOneOrMore)
        pure (bindings, xs)
      Just (part, rest) -> do
        let next = merge bindings part
        case (op, separated, rest) of
          (RepOptional, _, _) -> pure (next, rest)
          (_, True, TTLeaf _ TComma _ : more) -> loop True next more
          (_, True, _) -> pure (next, rest)
          _ -> loop True next rest

expressionPrefix :: CairoTarget -> [Tree] -> Maybe ([Tree], [Tree])
expressionPrefix version trees = do
  let tokens = concatMap treeTokens trees
  (_, count) <- either (const Nothing) Just (parseExprPrefixFor version tokens)
  let takeTokens 0 done rest = Just (reverse done, rest)
      takeTokens n done (tree : rest) | n > 0 = takeTokens (n - length (treeTokens tree)) (tree : done) rest
      takeTokens _ _ _ = Nothing
  guard (count > 0)
  takeTokens count [] trees

-- | Match the first applicable rule. The expansion budget counts every
-- emitted leaf, including repeated arguments and nested delimiters.
instantiate :: CairoTarget -> Span -> Text -> [MacroRule Span] -> Tree -> Expansion [TokenTree Origin]
instantiate version sp defsite rules tree = case tree of
  TTLeaf {} -> invalid sp "expected macro arguments in a token group"
  TTNode _ _ input -> choose input rules
  where
    choose _ [] = invalid sp "no matching macro rule"
    choose input (MacroRule _ (_, pattern') expansion : more) = do
      -- Validate that repetition bodies consume input before matching.
      owners <- matcher pattern'
      case match version pattern' input of
        Nothing -> choose input more
        Just captures -> evalStateT (render sp defsite owners captures Map.empty expansion) 262144

type Render = StateT Int (Either SyntaxError)

render :: Span -> Text -> Ownership -> Captures -> Map Repetition Int -> [Element] -> Render [TokenTree Origin]
render location defsite owners captures positions = fmap concat . traverse element
  where
    recurse = render location defsite owners captures
    spend n = do
      remaining <- get
      when (n > remaining) (lift (invalid location "macro expansion exceeds the token limit"))
      put (remaining - n)
    element = \case
      METoken _ k word -> spend 1 >> pure [TTLeaf Template k word]
      MESubtree _ delim inner -> do
        spend 2
        children <- recurse positions inner
        pure [TTNode Template delim children]
      MEParam _ name _ -> do
        let key = identText name
            index = maybe 0 (\rep -> Map.findWithDefault 0 rep positions) (owner key)
        case Map.lookup key captures >>= Seq.lookup index of
          Just values -> do
            spend (sum (map (length . treeTokens) values))
            pure (map (Argument <$) values)
          Nothing | key == "defsite" -> spend 1 >> pure [TTLeaf DefSite TIdentifier defsite]
                  | key == "callsite" -> spend 1 >> pure [TTLeaf CallSite TIdentifier key]
                  | otherwise -> lift (invalid location ("missing expansion value " <> key))
      MERepetition _ inner separator _ -> case listToMaybe (drivers inner) of
        Nothing -> pure []
        Just (key, rep) -> do
          let count = maybe 0 Seq.length (Map.lookup key captures)
          spend count
          pieces <- traverse (\i -> recurse (Map.insert rep i positions) inner) [0 .. count - 1]
          pure (concat (if separator then punctuate pieces else pieces))
    punctuate [] = []
    punctuate (first : rest) = first : map (TTLeaf Template TComma "," :) rest
    owner key = Map.lookup key owners >>= listToMaybe . reverse
    drivers = concatMap $ \case
      MEParam _ name _ -> let key = identText name in maybe [] (\rep -> [(key, rep)]) (owner key)
      MESubtree _ _ body -> drivers body
      MERepetition _ body _ _ -> drivers body
      _ -> []
