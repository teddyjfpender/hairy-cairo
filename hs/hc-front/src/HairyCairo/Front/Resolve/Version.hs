-- | Local Scarb dependency version checks. A package version is a full
-- SemVer value. Requirements use the Rust semver comparator syntax, with
-- caret compatibility by default and comma-separated intersections.
module HairyCairo.Front.Resolve.Version
  ( Version
  , parseVersion
  , parseRequirement
  ) where

import Control.Monad (guard)
import Data.Char (isAsciiLower, isAsciiUpper, isDigit)
import Data.List (find, isPrefixOf)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Word (Word64)
import Text.Read (readMaybe)

-- Core components are bounded unsigned integers. Numeric prerelease
-- identifiers are unbounded, so compare them by length and then digits.
data Identifier = Numeric Int Text | Alpha Text
  deriving stock (Eq, Ord)

data Version = Version [Word64] [Identifier]

data Operator = Exact | Greater | GreaterEq | Less | LessEq | Tilde | Caret
  deriving stock (Eq)

data Comparator = Comparator Operator [Word64] [Identifier]

number :: Text -> Maybe Word64
number value = do
  guard (T.length value <= 20 && numeric value)
  n <- readMaybe (T.unpack value) :: Maybe Integer
  guard (n <= toInteger (maxBound :: Word64))
  pure (fromInteger n)

numeric :: Text -> Bool
numeric text = not (T.null text) && T.all isDigit text && (text == "0" || not ("0" `T.isPrefixOf` text))

identifier :: Bool -> Text -> Maybe Identifier
identifier prerelease text = do
  let valid c = isAsciiLower c || isAsciiUpper c || isDigit c || c == '-'
  guard (not (T.null text) && T.all valid text)
  if prerelease && T.all isDigit text
    then guard (numeric text) >> pure (Numeric (T.length text) text)
    else pure (Alpha text)

-- Split at the first '+' and then the first '-'. All remaining hyphens
-- belong to the prerelease or build identifiers. Build metadata is
-- validated but does not participate in precedence.
parts :: Text -> Maybe ([Text], [Identifier], Bool)
parts text = do
  let (base, build) = T.breakOn "+" text
      (core, pre) = T.breakOn "-" base
      suffix release raw
        | T.null raw = pure []
        | otherwise = traverse (identifier release) (T.splitOn "." (T.drop 1 raw))
  _ <- suffix False build
  labels <- suffix True pre
  let values = T.splitOn "." core
      full = not (null labels && T.null build)
  guard (length values <= 3 && (not full || length values == 3))
  pure (values, labels, full)

parseVersion :: Text -> Maybe Version
parseVersion text = do
  (values, labels, _) <- parts text
  guard (length values == 3)
  Version <$> traverse number values <*> pure labels

wildcard :: Text -> Bool
wildcard value = value `elem` ["*", "x", "X"]

comparator :: Text -> Maybe Comparator
comparator input = do
  let operators = [(">=", GreaterEq), ("<=", LessEq), (">", Greater), ("<", Less),
                   ("=", Exact), ("~", Tilde), ("^", Caret)]
      prefix = find ((`T.isPrefixOf` input) . fst) operators
      rest = T.dropWhile (== ' ') (T.drop (maybe 0 (T.length . fst) prefix) input)
  (values, labels, full) <- parts rest
  let (concrete, omitted) = break wildcard values
      defaultOp = if null omitted then Caret else Exact
      op = maybe defaultOp snd prefix
  guard (not (null concrete) && all wildcard omitted && (not full || null omitted))
  Comparator op <$> traverse number concrete <*> pure labels

-- A release sorts after every prerelease of the same core version.
compareLabels :: [Identifier] -> [Identifier] -> Ordering
compareLabels [] [] = EQ
compareLabels [] _ = GT
compareLabels _ [] = LT
compareLabels left right = compare left right

matches :: Version -> Comparator -> Bool
matches (Version numbers labels) (Comparator op required pre) = case op of
  Exact -> order == EQ
  Greater -> order == GT
  GreaterEq -> order /= LT
  Less -> order == LT
  LessEq -> order /= GT
  Tilde -> order /= LT && take 2 required `isPrefixOf` numbers
  Caret -> order /= LT && compatible required `isPrefixOf` numbers
  where
    order = compare (take (length required) numbers) required <> compareLabels labels pre
    -- Keep the first non-zero component and any preceding zeroes.
    compatible (0 : rest) = 0 : compatible rest
    compatible values = take 1 values

-- A prerelease only matches if a comparator explicitly opts in for its
-- exact major/minor/patch. Wildcards alone never opt in.
parseRequirement :: Text -> Maybe (Version -> Bool)
parseRequirement raw = do
  let trim = T.dropAround (== ' ')
      text = trim raw
      optIn numbers (Comparator _ required pre) = numbers == required && not (null pre)
  constraints <- if wildcard text then pure [] else traverse (comparator . trim) (T.splitOn "," text)
  pure $ \version@(Version numbers labels) ->
    all (matches version) constraints && (null labels || any (optIn numbers) constraints)
