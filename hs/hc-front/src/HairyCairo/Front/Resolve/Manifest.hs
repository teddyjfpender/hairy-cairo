-- | Parse the structural subset of TOML used by Cairo project and local
-- Scarb manifests. Keep tables, dotted keys, arrays and quoted strings distinct
-- so comments or unrelated metadata cannot be mistaken for crate roots.
module HairyCairo.Front.Resolve.Manifest
  ( Manifest
  , Value (..)
  , readManifest
  , stringAt
  , entries
  ) where

import Control.Monad (foldM, void, when)
import Data.Text (Text)
import Data.Text qualified as T
import Text.Parsec
  ( alphaNum, between, char, choice, eof, many, many1, noneOf, oneOf, option
  , parse, sepBy1, sepEndBy, skipMany, string, try, (<|>)
  )
import Text.Parsec.Text (Parser)

type Key = [Text]
type Manifest = [(Key, Value)]

data Value = Quoted Text | Record Manifest | Array [Value] | Scalar Text
  deriving stock (Eq, Show)

data Entry = Header Bool Key | Entry Key Value

readManifest :: FilePath -> Text -> Either Text Manifest
readManifest file text = do
  statements <- either (Left . T.pack . show) Right (parse document file text)
  (_, _, result) <- foldM add ([], False, []) statements
  pure (reverse result)
  where
    add (_, _, acc) (Header repeated path) = pure (path, repeated, acc)
    add (section, repeated, acc) (Entry key v) = do
      let full = section ++ key
      when (not repeated && any ((== full) . fst) acc)
        (Left ("duplicate manifest field " <> T.intercalate "." full))
      pure (section, repeated, (full, v) : acc)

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
  [ Quoted <$> quoted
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
  where
    escaped = char '\\' *> choice
      [valueChar <$ char spelling | (spelling, valueChar) <- zip ("\"\\bfnrt" :: String) "\"\\\b\f\n\r\t"]
