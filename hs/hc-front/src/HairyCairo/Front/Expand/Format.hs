-- | Format-string checking and expansion to ordinary Cairo calls.
-- See cairo-lang-semantic/src/inline_macros/{write,panic,assert}.rs.
module HairyCairo.Front.Expand.Format (formatting) where

import Control.Monad (unless, when)
import Data.Char (isAscii, isAsciiLower, isAsciiUpper, isDigit, ord)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Foreign (dropWord8, lengthWord8, takeWord8)
import Data.Text.Read qualified as Text
import HairyCairo.Front.Expand.Construct
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Literal (decodeString)
import HairyCairo.Front.Syntax.Token (keywordKind)

data Field = Index Int | Named Text
data Part = Bytes Text | Hole Field Text

formatting :: Maybe Text -> Text -> Span -> Text -> [Arg Span] -> Expansion (Expr Span)
formatting source prefix a name arguments = do
  values <- traverse unnamed arguments
  case (name, values) of
    ("assert", condition : rest) -> do
      failure <- case rest of
        [] -> do
          original <- sourceText source (exprAnn condition)
          pure (panicLiteral a prefix ("assertion failed: `" <> original <> "`."))
        _ -> formatted "panic" Nothing rest
      let test = EUnary a UNot (EParenthesized a condition)
      pure (EIf (IfExpr a [CondExpr a test] (Block a [statement a failure]) Nothing))
    ("assert", []) -> invalid a "assert! expects a boolean expression"
    ("panic", []) -> pure (panicLiteral a prefix "")
    (_, fmt : rest) | name == "write" || name == "writeln" -> case fmt of
      EString s _ -> invalid s "expected a formatter"
      _ -> formatted name (Just fmt) rest
    _ -> formatted name Nothing values
  where
    unnamed (Arg _ [] (ArgUnnamed e)) = Right e
    unnamed (Arg s _ _) = invalid s "expected an unnamed argument"
    formatted operation target values = do
      (formatText, args) <- case values of
        EString s word : rest -> do
          text <- either (invalid s) Right (decodeString word)
          pure (text, rest)
        [] | newline -> pure ("", [])
        _ -> invalid a "expected a literal format string"
      parts <- pieces a (length args) (if newline then formatText <> "\n" else formatText)
      case (operation, parts) of
        ("panic", []) -> pure (panicLiteral a prefix "")
        ("panic", [Bytes text]) -> pure (panicLiteral a prefix text)
        _ -> pure (render a prefix operation target args parts)
      where newline = operation == "println" || operation == "writeln"

-- The default assertion payload includes the exact spelling between the first
-- and last tokens. Reprinting the expression would change observable panics.
sourceText :: Maybe Text -> Span -> Expansion Text
sourceText source a@(Span lo hi) = case source of
  Just whole | lo >= 0 && hi > lo && hi <= lengthWord8 whole -> do
    let text = takeWord8 (fromIntegral (hi - lo)) (dropWord8 (fromIntegral lo) whole)
    unless (T.all isAscii text) (invalid a "assertion message must be ASCII")
    pure text
  _ -> unsupported a "default assert! message requires the original source"

-- Explicit positional and named holes do not advance the implicit cursor.
-- Every positional argument must be used, but it is evaluated only once.
pieces :: Span -> Int -> Text -> Expansion [Part]
pieces a count = go [] [] 0 Set.empty . T.unpack
  where
    flush [] acc = acc
    flush chars acc = Bytes (T.pack (reverse chars)) : acc
    go acc chars next used = \case
      [] -> do
        when (Set.size used /= count) (invalid a "unused formatting argument")
        pure (reverse (flush chars acc))
      '{' : '{' : rest -> go acc ('{' : chars) next used rest
      '}' : '}' : rest -> go acc ('}' : chars) next used rest
      '}' : _ -> invalid a "unmatched '}' in format string"
      '{' : rest -> case break (== '}') rest of
        (_, []) -> invalid a "unterminated format placeholder"
        (hole, _ : after) -> do
          let (name, spec) = T.breakOn ":" (T.pack hole)
          trait <- case spec of
            "" -> pure "Display"
            ":" -> pure "Display"
            ":?" -> pure "Debug"
            ":x" -> pure "LowerHex"
            _ -> invalid a "unsupported formatting trait"
          (field, next') <- case T.uncons name of
            Nothing -> pure (Index next, next + 1)
            Just (c, _) | isDigit c -> case Text.decimal name of
              Right (n, "") | n < toInteger count -> pure (Index (fromInteger n), next)
              _ -> invalid a "invalid formatting argument index"
            _ | T.all identifierChar name && keywordKind name == Nothing -> pure (Named name, next)
            _ -> invalid a "invalid name in format placeholder"
          newUsed <- case field of
            Index n | n >= count -> invalid a "missing formatting argument"
            Index n -> pure (Set.insert n used)
            Named _ -> pure used
          go (Hole field trait : flush chars acc) [] next' newUsed after
      c : rest -> go acc (c : chars) next used rest
    identifierChar c = isAsciiLower c || isAsciiUpper c || isDigit c || c == '_'

-- Cairo's ByteArray serialization is an Array<bytes31> followed by the remaining
-- partial word and its byte count. The panic convention prepends BYTE_ARRAY_MAGIC
-- (corelib/src/byte_array.cairo). A multiple of 31 still has an empty pending word.
panicLiteral :: Span -> Text -> Text -> Expr Span
panicLiteral a prefix text =
  call a "core::panics::panic" [arg (array a prefix (map (arg . integer a) payload))]
  where
    magic = 0x46a6158a16a947e5916b2a2ca68501a45e93d7110e81aa2d6438b1c57c879a3
    (full, pending) = T.splitAt (T.length text - T.length text `mod` 31) text
    words31 = map packWord (T.chunksOf 31 full)
    payload = magic : toInteger (length words31) : words31 ++ [packWord pending, toInteger (T.length pending)]

packWord :: Text -> Integer
packWord = T.foldl' (\n c -> 256 * n + toInteger (ord c)) 0

render :: Span -> Text -> Text -> Maybe (Expr Span) -> [Expr Span] -> [Part] -> Expr Span
render a prefix operation target values parts = case target of
  Just _ -> written
  Nothing -> block a [binding, statement a unwrap] result
  where
    name = prefix <> "fmt"
    formatter = maybe (variable a name) id target
    buffer = EBinary a formatter BDot (variable a "buffer")
    binding = local a [ModMut] name (Just (variable a "core::fmt::Formatter")) (call a "core::traits::Default::default" [])
    slot n = prefix <> "arg" <> decimal n
    snapshot = EUnary a UAt . EParenthesized a
    bindings = [local a [] (slot n) Nothing (snapshot v) | (n, v) <- zip [0 :: Int ..] values]
    written = block a bindings (writeParts parts)
    resultCall ty fn args = EFunctionCall a resultPath args
      where
        params = GenericArgs True (map (GenericArgUnnamed a) [ETuple a [], variable a "core::fmt::Error"])
        resultPath = Path a False
          [ Segment a (Ident a "core") Nothing, Segment a (Ident a "result") Nothing
          , Segment a (Ident a ty) (Just params), Segment a (Ident a fn) Nothing
          ]
    unwrap = resultCall "ResultTrait" "unwrap" [arg written]
    result = case operation of
      "panic" -> call a "core::panics::panic_with_byte_array" [arg (snapshot buffer)]
      "format" -> buffer
      _ -> call a "core::debug::print_byte_array_as_string" [arg (snapshot buffer)]
    writeParts [] = resultCall "Result" "Ok" [arg (ETuple a [])]
    writeParts (Bytes bytes : rest) =
      let append chunk = statement a (call a "core::byte_array::ByteArrayTrait::append_word"
            [refArg buffer, arg (integer a (packWord chunk)), arg (integer a (toInteger (T.length chunk)))])
       in block a (map append (T.chunksOf 31 bytes)) (writeParts rest)
    writeParts (Hole field trait : rest) =
      let value = case field of
            Index n -> variable a (slot n)
            Named ident -> snapshot (variable a ident)
          fmt = call a ("core::fmt::" <> trait <> "::fmt") [arg value, refArg formatter]
          err = prefix <> "err"
          arm variant pat rhs = MatchArm a [PEnum a (path a ("core::result::Result::" <> variant)) (Just pat)] rhs
       in EMatch a fmt
            [ arm "Ok" (PUnderscore a) (writeParts rest)
            , arm "Err" (PPath (path a err)) (call a "core::result::Result::Err" [arg (variable a err)])
            ]
