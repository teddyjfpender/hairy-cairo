-- | Canonical Cairo source (INV-SYN-2). Expressions retain their source
-- parenthesization and token boundaries. Comments and whitespace are discarded.
module HairyCairo.Front.Pretty
  ( pretty
  , prettyExpr
  , prettyItem
  , prettyPattern
  , prettyTokenTree
  ) where

import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Lazy qualified as Lazy
import Data.Text.Lazy.Builder qualified as Builder
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Render

pretty :: SyntaxFile a -> Text
pretty = render . document

prettyExpr :: Expr a -> Text
prettyExpr = render . expression

prettyItem :: Item a -> Text
prettyItem = render . item

prettyPattern :: Pattern a -> Text
prettyPattern = render . patternExpr

prettyTokenTree :: TokenTree a -> Text
prettyTokenTree = render . tokenTree

render :: Doc a -> Text
render = Lazy.toStrict . Builder.toLazyText . go 0
  where
    go depth = \case
      Empty -> mempty
      Cat x y -> go depth x <> go depth y
      Punctuation word -> Builder.fromText word
      Terminal word -> Builder.fromText word
      Mark _ _ inner -> go depth inner
      Line -> "\n" <> Builder.fromText (T.replicate depth "    ")
      Indent inner -> go (depth + 1) inner
