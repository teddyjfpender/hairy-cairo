-- | Cairo 2.22.0 lexical grammar (cairo-lang-parser/src/lexer.rs).
-- Offsets count UTF-8 bytes, even inside comments. Literal validation belongs to
-- the parser because an inline macro receives raw tokens before expansion.
module HairyCairo.Front.Lexer
  ( lexCairo
  , SyntaxError (..)
  ) where

import Data.Char (isAsciiLower, isAsciiUpper, isDigit, isHexDigit, isOctDigit)
import Data.List (find, sortOn)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Ord (Down (..))
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Foreign (lengthWord8, takeWord8)
import HairyCairo.Front.Syntax.Token

-- | Includes a final zero-width 'TEndOfFile' after trailing trivia.
lexCairo :: Text -> Either SyntaxError [Token]
lexCairo source = scan [] source
  where
    offset s = lengthWord8 source - lengthWord8 s
    scan acc remaining =
      let s = T.dropWhile whitespace remaining
          start = offset s
          emit kind rest =
            let end = offset rest
                word = takeWord8 (fromIntegral (end - start)) s
                !token = Token kind word (Span start end)
             in scan (token : acc) rest
       in case T.uncons s of
            Nothing -> Right (reverse (Token TEndOfFile "" (Span start start) : acc))
            Just (c, rest)
              | T.isPrefixOf "//" s -> scan acc (T.dropWhile (/= '\n') rest)
              | isDigit c -> emit TLiteralNumber (numberEnd s)
              | identChar c ->
                  let (word, suffix) = T.span identChar s
                   in emit (fromMaybe TIdentifier (keywordKind word)) suffix
              | c == '\'' -> emit TShortString (dropSuffix (stringEnd c rest))
              | c == '"' -> emit TString (stringEnd c rest)
              | Just (kind, spelling) <- Map.lookup c punctuation >>= find ((`T.isPrefixOf` s) . snd) ->
                  emit kind (T.drop (T.length spelling) s)
              -- Raw macro token trees may contain otherwise invalid characters.
              | otherwise -> emit TBadCharacters rest

    whitespace c = c == ' ' || c == '\n' || c == '\t' || c == '\r'

identChar :: Char -> Bool
identChar c = isAsciiLower c || isAsciiUpper c || isDigit c || c == '_'

-- Longest match, e.g. '..=' before '..' before '.'.
punctuation :: Map.Map Char [(TokenKind, Text)]
punctuation =
  fmap (sortOn (Down . T.length . snd)) $
    Map.fromListWith (<>)
      [ (c, [(kind, spelling)])
      | kind <- [TAnd .. TDollar]
      , let spelling = tokenKindText kind
      , Just (c, _) <- [T.uncons spelling]
      ]

dropSuffix :: Text -> Text
dropSuffix s
  | T.isPrefixOf "_" s = T.dropWhile identChar s
  | otherwise = s

numberEnd :: Text -> Text
numberEnd s = dropSuffix digits
  where
    digits
      | Just rest <- T.stripPrefix "0x" s = T.dropWhile isHexDigit rest
      | Just rest <- T.stripPrefix "0o" s = T.dropWhile isOctDigit rest
      | Just rest <- T.stripPrefix "0b" s = T.dropWhile (\c -> c == '0' || c == '1') rest
      | otherwise = T.dropWhile isDigit s

stringEnd :: Char -> Text -> Text
stringEnd delim s = case T.uncons (T.dropWhile (\c -> c /= delim && c /= '\\') s) of
  Nothing -> ""
  Just ('\\', rest) -> stringEnd delim (T.drop 1 rest)
  Just (_, rest) -> rest
