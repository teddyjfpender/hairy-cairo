-- | Sierra assembly parser. See cairo-lang-sierra 2.19.6, src/parser.lalrpop
-- and src/ids.rs for the syntax and the two name-to-ID conventions. Numeric
-- identifiers are preserved. All functions share the statement index space.
module HairyCairo.Sierra.Assembly (readSierra, parseText, userTypeId) where

import Control.Monad (unless, void, when)
import Crypto.Hash (Digest, Keccak_256, hash)
import Data.Bits (xor, (.&.))
import qualified Data.ByteString as BS
import Data.Char (isAscii, isAlpha, isAlphaNum)
import qualified Data.Map.Strict as Map
import qualified Data.Sequence as Seq
import qualified Data.Text as Text
import qualified Data.Text.Encoding as UTF8
import Data.Word (Word64)
import HairyCairo.Sierra.Json (decodeProgram)
import HairyCairo.Sierra.Program
import qualified Text.Parsec as P
import Text.Parsec ((<|>))
import Text.Read (readMaybe)

type Parser = P.Parsec String Names

-- | Select the decoder by content, regardless of extension.
readSierra :: BS.ByteString -> Either String Program
readSierra input = do
  text <- either (Left . show) Right (UTF8.decodeUtf8' input)
  let raw = Text.stripStart (Text.dropWhile (== '\xfeff') text)
  case Text.uncons raw of
    Just ('{', _) -> decodeProgram (UTF8.encodeUtf8 raw)
    _ -> parseText (Text.unpack raw)

-- | Parse both numbered and symbolic branches, including forward references.
parseText :: String -> Either String Program
parseText = either (Left . show) Right . P.runParser parser (Names mempty mempty mempty mempty mempty) "<sierra>"

space :: Parser ()
space = P.skipMany (void P.space <|> (P.try (P.string "//") *> P.skipMany (P.noneOf "\n\r")))

lexeme :: Parser a -> Parser a
lexeme p = p <* space

symbol :: String -> Parser ()
symbol = void . lexeme . P.try . P.string

keyword :: String -> Parser ()
keyword s = lexeme (P.try (P.string s *> P.notFollowedBy identChar))

identChar :: Parser Char
identChar = P.satisfy (\c -> isAscii c && isAlphaNum c || c == '_')

basic :: Parser String
basic = (:) <$> P.satisfy (\c -> isAscii c && isAlpha c || c == '_') <*> P.many identChar

csv :: Parser a -> Parser [a]
csv p = P.sepEndBy p (symbol ",")

parens :: Parser a -> Parser a
parens = P.between (symbol "(") (symbol ")")

-- Preserve the spelling of nested monomorphisation data. It may contain
-- array lengths, tuples, paths, specialised constants and source locations.
balanced :: Int -> Parser String
balanced n = do
  when (n >= 256) (fail "excessive nesting")
  start <- P.oneOf "([{<"
  let end = case start of
        '(' -> ')'
        '[' -> ']'
        '{' -> '}'
        _ -> '>'
      piece = P.many1 (P.noneOf "[]{}()<>") <|> balanced (n + 1)
  chunks <- P.many piece
  void (P.char end)
  pure (start : concat chunks <> [end])

atom :: Parser String
atom = P.many1 (identChar <|> P.oneOf ".!") <|> P.try (P.string "::")
  <|> (P.lookAhead (P.oneOf "<[{") *> balanced 0)

concrete :: Parser String
concrete = lexeme ((<>) <$> first <*> (concat <$> P.many atom))
  where
    first = (P.lookAhead (P.char '(') *> balanced 0) <|> atom

numeric :: String -> Maybe String
numeric ('[' : xs) = case span (\c -> '0' <= c && c <= '9') (filter (/= ' ') xs) of
  (n@(_ : _), "]") -> Just n
  _ -> Nothing
numeric _ = Nothing

-- FNV-1a on UTF-8 bytes, modulo 2^64.
hashName :: String -> Integer
hashName = toInteger . BS.foldl' step (14695981039346656037 :: Word64) . UTF8.encodeUtf8 . Text.pack
  where
    step h c = xor h (fromIntegral c) * 1099511628211

-- | Sierra's 250-bit struct and enum discriminator.
userTypeId :: String -> UserTypeId
userTypeId s = UserTypeId (read ("0x" <> show digest) .&. (2 ^ (250 :: Int) - 1))
  where
    digest = hash (UTF8.encodeUtf8 (Text.pack s)) :: Digest Keccak_256

identifier :: Ord k => (Integer -> k) -> (Names -> Map.Map k String)
  -> (Names -> Map.Map k String -> Names) -> String -> Parser k
identifier key table update s = case numeric s of
  Just digits -> case readMaybe digits :: Maybe Integer of
    Just n | n <= toInteger (maxBound :: Word64) -> pure (key n)
    _ -> fail "id outside u64"
  Nothing -> do
    ns <- P.getState
    let i = key (hashName s)
    case Map.lookup i (table ns) of
      Just old | old /= s -> fail "ambiguous numeric ID"
      _ -> P.putState (update ns (Map.insert i s (table ns)))
    pure i

ty :: Parser TypeId
ty = do
  prefix <- P.many (P.char '@')
  s <- concrete
  identifier TypeId namesTypes (\ns m -> ns {namesTypes = m}) (prefix <> s)

lf :: Parser LibfuncId
lf = concrete >>= identifier LibfuncId namesLibfuncs (\ns m -> ns {namesLibfuncs = m})

functionId :: String -> Parser FunctionId
functionId = identifier FunctionId namesFunctions (\ns m -> ns {namesFunctions = m})

variable :: Parser VarId
variable = do
  s <- lexeme (basic <|> P.between (symbol "[") (symbol "]") ((\n -> "[" <> n <> "]") <$> lexeme (P.many1 P.digit)))
  identifier VarId namesVars (\ns m -> ns {namesVars = m}) s

userType :: Parser UserTypeId
userType = do
  s <- concrete
  case numeric s of
    Just n -> pure (UserTypeId (read n))
    Nothing -> do
      let i = userTypeId s
      P.modifyState (\ns -> ns {namesUserTypes = Map.insert i s (namesUserTypes ns)})
      pure i

argument :: Parser GenericArg
argument =
  (symbol "ut@" *> (ArgUserType <$> userType))
    <|> (symbol "lib@" *> (ArgLibfunc <$> lf))
    <|> (symbol "user@" *> (ArgUserFunc <$> (concrete >>= functionId)))
    <|> (ArgValue <$> lexeme integer)
    <|> (ArgType <$> ty)
  where
    integer = do
      sign <- P.option id (negate <$ P.char '-')
      sign . read <$> P.many1 P.digit

longId :: Parser LongId
longId = do
  g <- lexeme ((<>) <$> basic <*> (concat <$> P.many ((<>) <$> P.string "::" <*> basic)))
  args <- P.option [] (P.between (symbol "<") (symbol ">") (csv argument))
  pure (LongId g args)

info :: Parser TypeInfo
info = P.between (symbol "[") (symbol "]")
  (TypeInfo <$> flag "storable" <* symbol "," <*> flag "drop" <* symbol "," <*> flag "dup" <* symbol "," <*> flag "zero_sized")
  where
    flag s = symbol s *> symbol ":" *> ((True <$ keyword "true") <|> (False <$ keyword "false"))

typeDecl :: Parser TypeDecl
typeDecl = keyword "type" *> (TypeDecl <$> ty <* symbol "=" <*> longId <*> P.optionMaybe info) <* symbol ";"

libDecl :: Parser LibfuncDecl
libDecl = keyword "libfunc" *> (LibfuncDecl <$> lf <* symbol "=" <*> longId) <* symbol ";"

data Pre = Mark String | Ret [VarId] | Call LibfuncId [VarId] [(Maybe String, [VarId])]

location :: Parser String
location = lexeme (P.many1 P.digit <|> basic)

vars :: Parser [VarId]
vars = parens (csv variable)

statement :: Parser Pre
statement = P.try (Mark <$> lexeme basic <* P.char ':' <* P.notFollowedBy (P.char ':') <* space)
  <|> (((keyword "return" *> (Ret <$> vars)) <|> invoke) <* symbol ";")
  where
    invoke = do
      ident <- P.try (lf <* P.lookAhead (P.char '('))
      args <- vars
      edges <- (symbol "->" *> ((\vs -> [(Nothing, vs)]) <$> vars))
        <|> P.between (symbol "{") (symbol "}") (P.many branch)
      pure (Call ident args edges)
    branch = (,) <$> ((Nothing <$ keyword "fallthrough") <|> (Just <$> location)) <*> vars

type Labels = Map.Map String Int

resolve :: Labels -> String -> Parser Int
resolve labels s = case Map.lookup s labels of
  Just pc -> pure pc
  Nothing -> case readMaybe s :: Maybe Integer of
    Just pc | pc >= 0 && pc <= toInteger (maxBound :: Int) -> pure (fromInteger pc)
    _ -> fail ("unknown statement label " <> s)

link :: Labels -> Pre -> Parser Statement
link labels = \case
  Mark _ -> fail "unresolved label"
  Ret vs -> pure (Return vs)
  Call l args edges -> Invoke . Invocation l args <$> traverse edge edges
  where
    edge (dest, vs) = do
      t <- maybe (pure Fallthrough) (fmap ToStatement . resolve labels) dest
      pure (BranchInfo t vs)

func :: Labels -> Parser Function
func labels = do
  f <- concrete >>= functionId
  symbol "@"
  pc <- location >>= resolve labels
  params <- parens (csv ((,) <$> variable <* symbol ":" <*> ty))
  symbol "->"
  rets <- parens (csv ty)
  symbol ";"
  pure (Function f (map snd params) rets params pc)

parser :: Parser Program
parser = do
  space
  ts <- P.many typeDecl
  ls <- P.many libDecl
  (labels, pending) <- records 0 Map.empty []
  ss <- traverse (link labels) pending
  fs <- P.many (func labels)
  P.eof
  unless (any (> 0) [length ts, length ls, length ss, length fs]) (fail "empty Sierra input")
  Program ts ls (Seq.fromList ss) fs <$> P.getState
  where
    records i labels acc =
      (statement >>= \case
        Mark s -> do
          when (Map.member s labels) (fail ("duplicate label " <> s))
          records i (Map.insert s i labels) acc
        s -> records (i + 1) labels (s : acc))
      <|> pure (labels, reverse acc)
