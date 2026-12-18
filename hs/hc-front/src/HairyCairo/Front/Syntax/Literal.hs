-- | Cairo literal checking (cairo-lang-parser/src/validation.rs) and decoding.
-- Syntax retains the original spelling. Consumers share these operations to
-- interpret suffixes, quoted bytes and the escape repertoire consistently.
module HairyCairo.Front.Syntax.Literal
  ( validateNumber
  , decodeNumber
  , decodeString
  ) where

import Control.Monad (unless, when)
import Data.Char (chr, isAscii, isAsciiLower, isAsciiUpper, isDigit, isOctDigit, ord)
import Data.List (foldl')
import Data.Text (Text)
import Data.Text qualified as T

-- | Syntax checks without allocating an unbounded integer.
validateNumber :: Text -> Either Text ()
validateNumber word = () <$ numberParts word

-- | A number token is unsigned. A leading minus belongs to the expression.
-- Syntax checks the first group. Semantic interpretation (syntax/ast_ext.rs)
-- uses every whole group valid in this radix before the type suffix.
decodeNumber :: Text -> Either Text (Integer, Maybe Text)
decodeNumber word = do
  (radix, digits, suffix) <- numberParts word
  let groups = maybe [] (T.splitOn "_") suffix
      (moreDigits, typeGroups) = span (T.all ((< radix) . digit)) groups
      value = foldl' (T.foldl' (accumulate radix)) 0 (digits : moreDigits)
      ty = if null typeGroups then Nothing else Just (T.intercalate "_" typeGroups)
  pure (value, ty)

numberParts :: Text -> Either Text (Integer, Text, Maybe Text)
numberParts word = do
  let (base, rest) = T.breakOn "_" word
      (radix, digits)
        | Just d <- T.stripPrefix "0x" base = (16, d)
        | Just d <- T.stripPrefix "0o" base = (8, d)
        | Just d <- T.stripPrefix "0b" base = (2, d)
        | otherwise = (10, base)
  when (T.null digits || T.any ((>= radix) . digit) digits) (Left "invalid numeric literal")
  suffix <- case T.stripPrefix "_" rest of
    Nothing -> pure Nothing
    Just s
      | T.null s -> Left "missing numeric literal suffix"
      | T.all suffixChar s -> pure (Just s)
      | otherwise -> Left "invalid numeric literal suffix"
  pure (radix, digits, suffix)

suffixChar :: Char -> Bool
suffixChar c = isAsciiLower c || isAsciiUpper c || isDigit c || c == '_'

-- A non-digit is larger than any accepted digit.
digit :: Char -> Integer
digit c
  | isDigit c = toInteger (ord c - ord '0')
  | 'a' <= c && c <= 'f' = toInteger (ord c - ord 'a' + 10)
  | 'A' <= c && c <= 'F' = toInteger (ord c - ord 'A' + 10)
  | otherwise = 16

accumulate :: Integer -> Integer -> Char -> Integer
accumulate radix n c = radix * n + digit c

-- | Decode a quoted token, excluding the optional short-string type suffix.
-- Both string forms must be ASCII /after/ decoding.
decodeString :: Text -> Either Text Text
decodeString word = case T.uncons word of
  Just (quote, rest) | quote == '\'' || quote == '"' -> do
    let (withClose, suffix) = T.breakOnEnd (T.singleton quote) rest
    when (T.null withClose) (Left "unterminated string literal")
    unless (T.null suffix || (quote == '\'' && T.isPrefixOf "_" suffix && T.all suffixChar suffix)) $
      Left "invalid string literal suffix"
    T.pack <$> decode quote [] (T.unpack (T.dropEnd 1 withClose))
  _ -> Left "expected a quoted literal"
  where
    decode _ acc [] = Right (reverse acc)
    decode q acc ('\\' : cs) = do
      (c, rest) <- escape cs
      decode q (c : acc) rest
    decode q acc (c : cs)
      | c == q = Left "unexpected quote in string literal"
      | isAscii c = decode q (c : acc) cs
      | otherwise = Left "string literal must be ASCII"

escape :: String -> Either Text (Char, String)
escape [] = Left "incomplete escape"
escape (c : rest)
  | Just value <- lookup c escapes = Right (value, rest)
  | c == 'x' = fixedHex 2 rest
  | c == 'u' = case rest of
      '{' : cs ->
        let (digits, after) = break (== '}') cs
         in numericEscape 16 digits (drop 1 after)
      cs -> fixedHex 4 cs
  | isOctDigit c =
      let digits = takeWhile isOctDigit (take (if c < '4' then 2 else 1) rest)
       in numericEscape 8 (c : digits) (drop (length digits) rest)
  | otherwise = Left "invalid string escape"
  where
    escapes = zip ("bfnrtv'\"\\/" :: String) "\b\f\n\r\t\v'\"\\/"
    fixedHex n cs = case splitAt n cs of
      (digits, after) | length digits == n -> numericEscape 16 digits after
      _ -> Left "incomplete hexadecimal escape"

numericEscape :: Integer -> String -> String -> Either Text (Char, String)
numericEscape radix digits rest = do
  let ds = case digits of
        '+' : xs -> xs
        _ -> digits
  when (null ds || any ((>= radix) . digit) ds) (Left "invalid numeric escape")
  let n = foldl' (\acc c -> min 128 (accumulate radix acc c)) 0 ds
  when (n > 127) (Left "string literal must be ASCII")
  pure (chr (fromInteger n), rest)
