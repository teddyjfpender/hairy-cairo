-- | Source-relative helper names use the parser's full token spans.
-- Diagnostics use the narrower, trivia-free spans in the syntax tree.
-- Reconstruct the wider boundaries lazily per file so compiling an
-- unrelated crate never depends on source locations in a loaded corelib.
module HairyCairo.Front.Resolve.Source (Boundaries, boundaries, loopLabel, sourceLocation) where

import Control.Monad (guard)
import Data.ByteString qualified as BS
import Data.ByteString.Char8 qualified as B
import Data.IntMap.Strict qualified as IntMap
import Data.List (inits)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import HairyCairo.Front.Lexer (lexCairo)
import HairyCairo.Front.Syntax.Crate (sourcePosition)
import HairyCairo.Front.Syntax.Token (Span (..), Token (..), TokenKind (..))

data Boundaries = Boundaries FilePath Text (IntMap.IntMap (Int,TokenKind)) (IntMap.IntMap Int)
  deriving stock (Show)

-- Non-doc comments at the beginning of a file belong to the header.
-- A /// doc comment starts the trivia of the following declaration.
header :: BS.ByteString -> Int
header bytes = walk False 0
  where
    walk seen pos =
      let rest = B.dropWhile (`elem` [' ', '\r', '\n', '\t']) (BS.drop pos bytes)
          start = BS.length bytes - BS.length rest
      in if "//" `BS.isPrefixOf` rest && not ("///" `BS.isPrefixOf` rest)
         then walk True (start + BS.length (B.takeWhile (/= '\n') rest))
         else if seen then start else 0

boundaries :: FilePath -> Text -> Boundaries
boundaries path text = case lexCairo text of
  Right tokens@(Token _ _ (Span first _) : _) ->
    let bytes = encodeUtf8 text
        -- The preceding token consumes whitespace and comments through
        -- the first newline. Remaining trivia belongs to the next token.
        gapEnd (Token _ _ (Span _ a)) (Token _ _ (Span b _)) =
          maybe b ((a + 1) +) (B.elemIndex '\n' (BS.take (b-a) (BS.drop a bytes)))
        ends = zipWith gapEnd tokens (drop 1 tokens)
        starts = header (BS.take first bytes) : ends
        leading = IntMap.fromList [(a,(start,k)) | (Token k _ (Span a _), start) <- zip tokens starts]
        trailing = IntMap.fromList [(b,end) | (Token TRBrace _ (Span _ b), end) <- zip tokens ends]
    in Boundaries path text leading trailing
  _ -> Boundaries path text IntMap.empty IntMap.empty

enclosingFile :: Map [Text] Boundaries -> [Text] -> Maybe Boundaries
enclosingFile sources scope = firstFile (reverse (inits scope))
  where
    firstFile [] = Nothing
    firstFile (key:rest) = case Map.lookup key sources of
      Just info -> Just info
      Nothing -> firstFile rest

sourceLocation :: Map [Text] Boundaries -> [Text] -> Span -> Maybe Text
sourceLocation sources scope sp = do
  Boundaries path text _ _ <- enclosingFile sources scope
  pure (sourcePosition path text sp)

-- An inline module shares the nearest enclosing file. Synthetic loops
-- (macro expansion, derived implementations) keep a unique ordinal when
-- they do not correspond to an actual source token.
loopLabel :: Map [Text] Boundaries -> [Text] -> Span -> Span -> Maybe Text
loopLabel sources scope (Span function _) (Span a b) = do
  Boundaries _ _ leading trailing <- enclosingFile sources scope
  (base,_) <- IntMap.lookup function leading
  (start,kind) <- IntMap.lookup a leading
  guard (kind `elem` [TFor,TLoop,TWhile] && start >= base)
  end <- IntMap.lookup b trailing
  pure (T.pack (show (start-base) <> "-" <> show (end-base)))
