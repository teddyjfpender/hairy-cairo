-- | Load and parse the structural subset of TOML used by Cairo project and local
-- Scarb manifests. Keep tables, dotted keys, arrays and quoted strings distinct
-- so comments or unrelated metadata cannot be mistaken for crate roots.
module HairyCairo.Front.Resolve.Manifest
  ( Load
  , problem
  , unavailable
  , fileIO
  , manifest
  , Manifest
  , Value (..)
  , readManifest
  , stringAt
  , entries
  ) where

import Control.Monad (foldM, void, when)
import Control.Monad.Except (ExceptT (..), throwError)
import Data.ByteString qualified as BS
import Data.Char (chr, digitToInt)
import Data.List (foldl', inits, isPrefixOf)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8')
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Syntax.Token (SyntaxError (..))
import System.IO.Error (tryIOError)
import Text.Parsec
  ( alphaNum, anyChar, between, char, choice, count, eof, hexDigit, many, many1, manyTill
  , noneOf, oneOf, option
  , parse, sepBy1, sepEndBy, skipMany, string, try, (<|>)
  )
import Text.Parsec.Text (Parser)

type Load = ExceptT SyntaxError IO

problem :: Text -> Load a
problem = throwError . SyntaxError "FE-SYN-6" (Span 0 0)

unavailable :: Text -> Load a
unavailable = throwError . SyntaxError "FE-SEM-0" (Span 0 0)

fileIO :: IO a -> Load a
fileIO action = ExceptT $ do
  result <- tryIOError action
  pure $ case result of
    Left ex -> Left (SyntaxError "FE-SYN-6" (Span 0 0) (T.pack (show ex)))
    Right a -> Right a

manifest :: FilePath -> Load Manifest
manifest file = do
  bytes <- fileIO (BS.readFile file)
  text <- either (const (problem ("invalid UTF-8 in " <> T.pack file))) pure (decodeUtf8' bytes)
  either problem pure (readManifest file text)

type Key = [Text]
type Manifest = [(Key, Value)]

data Value = Quoted Text | Record Manifest | Array [Value] | Scalar Text
  deriving stock (Eq, Show)

data Entry = Header Bool Key | Entry Key Value

-- A table introduced by a child header can be defined later. A dotted
-- assignment already defines its parents. Inline tables are closed just
-- like scalar values. Each array-of-tables row has a fresh namespace.
data Defined = Implicit | Section | Dotted | Rows | Field

readManifest :: FilePath -> Text -> Either Text Manifest
readManifest file text = do
  statements <- either (Left . T.pack . show) Right (parse document file text)
  (_, _, result) <- foldM add ([], Map.empty, []) statements
  pure (reverse result)
  where
    duplicate path = Left (T.pack file <> ": duplicate manifest field " <> T.intercalate "." path)
    add (_, known, acc) (Header repeated path) = do
      parents <- foldM parent known (proper path)
      current <- case Map.lookup path parents of
        Nothing -> pure parents
        Just Implicit | not repeated -> pure parents
        Just Rows | repeated -> pure (Map.filterWithKey (\key _ -> not (path `isPrefixOf` key)) parents)
        _ -> duplicate path
      pure (path, Map.insert path (if repeated then Rows else Section) current, acc)
    add (section, known, acc) (Entry key v) = do
      let full = section ++ key
      parents <- foldM dotted known (map (section <>) (proper key))
      when (Map.member full parents) (duplicate full)
      validate v
      pure (section, Map.insert full Field parents, (full, v) : acc)
    proper key = [prefix | prefix@(_ : _) <- inits key, prefix /= key]
    parent known path = case Map.lookup path known of
      Nothing -> pure (Map.insert path Implicit known)
      Just Field -> duplicate path
      _ -> pure known
    dotted known path = case Map.lookup path known of
      Nothing -> pure (Map.insert path Dotted known)
      Just Dotted -> pure known
      Just Implicit -> pure (Map.insert path Dotted known)
      _ -> duplicate path
    validate (Record fields) = void (foldM add ([], Map.empty, []) [Entry k v | (k, v) <- fields])
    validate (Array values) = mapM_ validate values
    validate _ = pure ()

stringAt :: Key -> Manifest -> Maybe Text
stringAt path fields = case lookup path fields of
  Just (Quoted value) -> Just value
  _ -> Nothing

entries :: Text -> Manifest -> Manifest
entries table fields =
  [(rest, value) | (key : rest, value) <- fields, key == table, not (null rest)]
  ++ case lookup [table] fields of
    Just (Record pairs) -> pairs
    _ -> []

document :: Parser [Entry]
document = spaceAndComments *> many (line <* spaceAndComments) <* eof
  where
    line = (header <|> uncurry Entry <$> pair) <* horizontal <* option () comment
      <* (void (oneOf "\r\n") <|> eof)
    header = choice
      [ Header True <$> between (try (string "[[")) (string "]]") keyPath
      , Header False <$> between (char '[') (char ']') keyPath
      ]

horizontal :: Parser ()
horizontal = skipMany (oneOf " \t")

comment :: Parser ()
comment = char '#' *> skipMany (noneOf "\n\r")

spaceAndComments :: Parser ()
spaceAndComments = skipMany (void (oneOf " \t\r\n") <|> comment)

keyPath :: Parser Key
keyPath = horizontal *> (key <* horizontal) `sepBy1` (char '.' *> horizontal)
  where
    key = quoted <|> T.pack <$> many1 (alphaNum <|> oneOf "_-")

pair :: Parser (Key, Value)
pair = (,) <$> keyPath <* char '=' <* horizontal <*> fieldValue

fieldValue :: Parser Value
fieldValue = choice
  [ Quoted <$> (multiline <|> quoted)
  , Array <$> collection '[' ']' fieldValue
  , Record <$> collection '{' '}' pair
  , Scalar . T.pack <$> many1 (alphaNum <|> oneOf "._+-:")
  ]
  where
    collection open close p =
      between (char open *> spaceAndComments) (char close)
        ((p <* spaceAndComments) `sepEndBy` (char ',' *> spaceAndComments))

quoted :: Parser Text
quoted = T.pack <$> (between (char '\'') (char '\'') (many (noneOf "'\r\n"))
                 <|> between (char '"') (char '"') (many (noneOf "\"\\\r\n" <|> escaped)))

escaped :: Parser Char
escaped = char '\\' *> choice
  ([valueChar <$ char spelling | (spelling, valueChar) <- zip ("\"\\bfnrt" :: String) "\"\\\b\f\n\r\t"]
   ++ [char 'u' *> unicode 4, char 'U' *> unicode 8])
  where
    unicode digits = do
      hex <- count digits hexDigit
      let value = foldl' (\acc n -> 16 * acc + toInteger (digitToInt n)) 0 hex
      when (value > 0x10ffff || (0xd800 <= value && value <= 0xdfff))
        (fail "invalid Unicode scalar in manifest")
      pure (chr (fromInteger value))

-- Multi-line metadata is common in [package]. Keep comments and section
-- names inside these strings out of the surrounding manifest parser.
multiline :: Parser Text
multiline = basic <|> literal
  where
    basic = delimited '"' (continuation <|> (: []) <$> (escaped <|> noneOf "\\"))
    literal = delimited '\'' ((: []) <$> anyChar)
    newline = void (try (string "\r\n")) <|> void (char '\n')
    continuation = try (char '\\' *> horizontal *> newline) *> skipMany (oneOf " \t\r\n") *> pure []
    delimited quote piece = do
      let delimiter = try (string (replicate 3 quote))
      _ <- delimiter
      _ <- option () newline
      chunks <- manyTill piece delimiter
      -- One or two quotes immediately before the delimiter are literal.
      extra <- option "" ((: []) <$> char quote)
      more <- option "" ((: []) <$> char quote)
      pure (T.replace "\r\n" "\n" (T.pack (concat chunks ++ extra ++ more)))
