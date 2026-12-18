-- | Deterministic token cursor used by the Cairo grammar. A production either
-- consumes one of its advertised prefixes or reports an error at that token.
-- There is no recovery or speculative backtracking.
module HairyCairo.Front.Parser.Stream
  ( Parser
  , runParser
  , runParserFor
  , runPrefixFor
  , parserTarget
  , current
  , peek
  , lookahead
  , advance
  , splitToken
  , consume
  , expect
  , token
  , identifier
  , position
  , through
  , located
  , following
  , optionalAt
  , wrapped
  , manyUntil
  , separated1
  , commaList
  , commaListWithTrailing
  , delimited
  , unexpected
  , reject
  ) where

import Control.Monad (ap, when, void)
import Data.Text (Text)
import HairyCairo.Front.Syntax (Ident (..))
import HairyCairo.Front.Syntax.Token
import HairyCairo.Sierra.Target (CairoTarget, defaultCairoTarget)

-- Byte offset after the last token, count of original tokens consumed and
-- remaining stream. Keeping the count avoids repeatedly measuring the tail
-- while matching long lists of expression fragments.
data Cursor = Cursor !CairoTarget !Int !Int [Token]

newtype Parser a = Parser {step :: Cursor -> Either SyntaxError (a, Cursor)}

instance Functor Parser where
  fmap f p = Parser $ \s -> do
    (x, rest) <- step p s
    pure (f x, rest)

instance Applicative Parser where
  pure a = Parser (Right . (a,))
  (<*>) = ap

instance Monad Parser where
  p >>= f = Parser $ \s -> do
    (x, rest) <- step p s
    step (f x) rest

-- | A declarative macro's expr fragment ends at the first token that the
-- grammar did not consume. Only this prefix interface permits trailing tokens.
runPrefixFor :: CairoTarget -> Parser a -> [Token] -> Either SyntaxError (a, Int)
runPrefixFor target p ts = do
  (value, Cursor _ _ count _) <- step p (Cursor target 0 0 ts)
  pure (value, count)

-- | Accept either a lexer stream or a slice of macro tokens with no EOF marker.
-- A stray EOF in the middle of a stream must never truncate a macro expansion.
runParser :: Parser a -> [Token] -> Either SyntaxError a
runParser = runParserFor defaultCairoTarget

runParserFor :: CairoTarget -> Parser a -> [Token] -> Either SyntaxError a
runParserFor target p ts = do
  (x, Cursor _ _ _ rest) <- step p (Cursor target 0 0 ts)
  case rest of
    [] -> pure x
    [Token TEndOfFile _ _] -> pure x
    t : _ -> Left (SyntaxError "FE-SYN-2" (tokSpan t) "unexpected trailing tokens")

current :: Parser Token
current = Parser $ \s@(Cursor _ n _ ts) ->
  let t = case ts of
        [] -> Token TEndOfFile "" (Span n n)
        next : _ -> next
   in Right (t, s)

parserTarget :: Parser CairoTarget
parserTarget = Parser $ \s@(Cursor target _ _ _) -> Right (target,s)

peek :: Parser TokenKind
peek = tokKind <$> current

lookahead :: Parser (TokenKind, TokenKind)
lookahead = Parser $ \s@(Cursor _ _ _ ts) ->
  let pair = case ts of
        a : b : _ -> (tokKind a, tokKind b)
        [a] -> (tokKind a, TEndOfFile)
        [] -> (TEndOfFile, TEndOfFile)
   in Right (pair, s)

advance :: Parser Token
advance = Parser $ \s@(Cursor target _ count ts) -> case ts of
  t : rest | tokKind t /= TEndOfFile -> Right (t, Cursor target (spanEnd (tokSpan t)) (count + 1) rest)
  _ -> step (unexpected "a token") s

-- | In specific grammar positions the scanner's longest match splits into
-- two ASCII punctuation marks, e.g. a generic '>' and an assignment '='.
splitToken :: TokenKind -> TokenKind -> TokenKind -> Parser ()
splitToken fused left right = Parser $ \s@(Cursor target n count ts) -> case ts of
  Token k _ (Span a b) : rest | k == fused ->
    let first = Token left (tokenKindText left) (Span a (min (a + 1) b))
        second = Token right (tokenKindText right) (Span (min (a + 1) b) b)
     in Right ((), Cursor target n (count - 1) (first : second : rest))
  _ -> Right ((), s)

consume :: TokenKind -> Parser Bool
consume k = do
  next <- peek
  if k == next then True <$ advance else pure False

expect :: TokenKind -> Parser ()
expect = void . token

token :: TokenKind -> Parser Token
token k = do
  next <- peek
  if k == next then advance else unexpected (tokenKindText k)

identifier :: Parser (Ident Span)
identifier = do
  t <- token TIdentifier
  pure (Ident (tokSpan t) (tokText t))

position :: Parser Int
position = spanStart . tokSpan <$> current

through :: Int -> Parser Span
through start = Parser $ \s@(Cursor _ end _ _) -> Right (Span start (max start end), s)

-- | Attach the range of all tokens consumed by the enclosed production.
located :: Parser (Span -> a) -> Parser a
located p = do
  start <- position
  build <- p
  build <$> through start

following :: TokenKind -> Parser a -> Parser (Maybe a)
following k p = optionalAt k (expect k *> p)

optionalAt :: TokenKind -> Parser a -> Parser (Maybe a)
optionalAt k p = do
  next <- peek
  if next == k then Just <$> p else pure Nothing

wrapped :: TokenKind -> TokenKind -> Parser a -> Parser a
wrapped open close p = expect open *> p <* expect close

manyUntil :: TokenKind -> Parser a -> Parser [a]
manyUntil close p = go []
  where
    go acc = do
      k <- peek
      if k == close
        then pure (reverse acc)
        else do
          when (k == TEndOfFile) (unexpected (tokenKindText close))
          x <- p
          go (x : acc)

-- | Nonempty alternatives, with no trailing separator (e.g. match patterns).
separated1 :: TokenKind -> Parser a -> Parser [a]
separated1 separator p = do
  x <- p
  more <- consume separator
  if more then (x :) <$> separated1 separator p else pure [x]

commaList :: [TokenKind] -> Parser a -> Parser [a]
commaList end p = fst <$> commaListWithTrailing end p

-- | Keep the last comma until we have distinguished @(x)@ from @(x,)@.
commaListWithTrailing :: [TokenKind] -> Parser a -> Parser ([a], Bool)
commaListWithTrailing end p = go []
  where
    go acc = do
      done <- (`elem` end) <$> peek
      if done
        then pure (reverse acc, not (null acc))
        else do
          x <- p
          more <- consume TComma
          if more then go (x : acc) else pure (reverse (x : acc), False)

delimited :: TokenKind -> TokenKind -> Parser a -> Parser [a]
delimited open close p = wrapped open close (commaList [close] p)

unexpected :: Text -> Parser a
unexpected expected = do
  t <- current
  let found = if tokKind t == TEndOfFile then "end of file" else "'" <> tokText t <> "'"
  let code = if tokKind t == TBadCharacters then "FE-SYN-1" else "FE-SYN-2"
  reject code (tokSpan t) ("expected " <> expected <> ", found " <> found)

reject :: Text -> Span -> Text -> Parser a
reject code location message = Parser $ \_ -> Left (SyntaxError code location message)
