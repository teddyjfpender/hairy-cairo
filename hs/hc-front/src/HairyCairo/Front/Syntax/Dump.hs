-- | Canonical §15.6 preorder dump and parent/child span validation.
-- The independent oracle is rs/hc-oracle/src/bin/hc-parse-dump.rs.
module HairyCairo.Front.Syntax.Dump
  ( dump
  , validateSpans
  ) where

import Control.Monad (unless)
import Data.Foldable (toList)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Lazy qualified as Lazy
import Data.Text.Lazy.Builder qualified as Builder
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Render
import HairyCairo.Front.Syntax.Token (SyntaxError (..))

-- | Each file occupies one line, even if it includes multiline literals.
dump :: SyntaxFile a -> Text
dump = T.drop 1 . Lazy.toStrict . Builder.toLazyText . go . document
  where
    escape = T.replace "\r" "\\r" . T.replace "\n" "\\n" . T.replace "\\" "\\\\"
    go = \case
      Empty -> mempty
      Cat x y -> go x <> go y
      Punctuation _ -> mempty
      Terminal word -> " " <> Builder.fromText (escape word)
      Mark _ "" inner -> go inner
      Mark _ label inner -> " (" <> Builder.fromText label <> go inner <> ")"
      Line -> mempty
      Indent inner -> go inner

-- | INV-SYN-1. Check containment and verify that the walk visits /every/
-- annotation in AST preorder, including nodes not emitted by the projection.
validateSpans :: Int -> SyntaxFile Span -> Either SyntaxError ()
validateSpans byteCount file = do
  let bounds = Span 0 byteCount
  unless (fileAnn file == bounds) (bad (fileAnn file) "file range differs from UTF-8 length")
  rest <- check bounds (document file) (toList file)
  unless (null rest) (bad bounds "missing source range in structural walk")
  where
    bad a message = Left (SyntaxError "INV-SYN-1" a message)
    check parent doc ranges = case doc of
      Cat x y -> check parent x ranges >>= check parent y
      Mark (Just a) _ inner -> do
        unless (spanStart parent <= spanStart a && spanStart a <= spanEnd a && spanEnd a <= spanEnd parent) $
          bad a ("invalid range inside " <> T.pack (show parent))
        case ranges of
          expected : rest | a == expected -> check a inner rest
          _ -> bad a "source ranges visited out of order"
      Mark Nothing _ inner -> check parent inner ranges
      Indent inner -> check parent inner ranges
      _ -> Right ranges
