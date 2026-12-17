-- | A reader for the textual Sierra format, written independently of the Rust reader so the two
-- can be differentially tested.
module HairyCairo.Sierra.Text
  ( ParseError (..)
  , parseSections
  ) where

import Data.Char (isAsciiLower, isAsciiUpper, isDigit, isSpace)
import qualified Data.Map.Strict as Map
import Data.List (isPrefixOf, stripPrefix)
import HairyCairo.Sierra.Sections

-- | A line that does not fit its section.
data ParseError = ParseError
  { errorLine :: !Int
  , errorExpected :: !String
  }
  deriving stock (Eq, Show)

trim :: String -> String
trim = f . f where f = reverse . dropWhile isSpace

stripComment :: String -> String
stripComment = trim . go
  where
    go ('/' : '/' : _) = []
    go (c : cs) = c : go cs
    go [] = []

splitOn :: String -> String -> Maybe (String, String)
splitOn sep = go []
  where
    go acc rest
      | sep `isPrefixOf` rest = Just (reverse acc, drop (length sep) rest)
    go acc (c : cs) = go (c : acc) cs
    go _ [] = Nothing

declaration :: Int -> String -> Either ParseError (String, String)
declaration n body = do
  inner <- maybe (Left (ParseError n "`;`")) Right (stripSuffix ";" body)
  (lhs, rhs) <- maybe (Left (ParseError n "` = `")) Right (splitOn " = " inner)
  pure (trim lhs, trim rhs)
  where
    stripSuffix s x = reverse <$> stripPrefix (reverse s) (reverse x)

isLabelChar :: Char -> Bool
isLabelChar c = isAsciiUpper c || isAsciiLower c || isDigit c || c == '_'

-- | @F3:@ or @F3_B1:@ on its own line names the next statement.
label :: String -> Maybe String
label body = case reverse body of
  ':' : name@(_ : _) | all isLabelChar name -> Just (reverse name)
  _ -> Nothing

-- | A function declaration is the only line containing @\@<label>(@, where the label is a
-- statement index or a label name; the id precedes the @\@@. Statements may contain @\@@ (as in
-- @function_call<user\@a::b>@), but never followed by a bare label and @(@.
function :: String -> Maybe (String, String)
function = go []
  where
    go acc ('@' : rest)
      | (name@(_ : _), '(' : _) <- span isLabelChar rest = Just (trim (reverse acc), name)
    go acc (c : cs) = go (c : acc) cs
    go _ [] = Nothing

-- | Splits the textual Sierra format into its sections.
parseSections :: String -> Either ParseError Sections
parseSections source = do
  (program, labels, pending) <- go (emptySections, Map.empty, []) (zip [1 ..] (lines source))
  functions <- traverse (resolve labels) (reverse pending)
  pure (finish program) {sectionFunctions = functions}
  where
    finish (Sections ts ls ss fs) = Sections (reverse ts) (reverse ls) (reverse ss) (reverse fs)
    resolve labels (n, fid, entry) = case Map.lookup entry labels of
      Just idx -> Right (FunctionDecl fid idx)
      Nothing
        | not (null entry), all isDigit entry -> Right (FunctionDecl fid (read entry))
        | otherwise -> Left (ParseError n "a known label")
    go state [] = Right state
    go state@(acc, labels, pending) ((n, raw) : rest) = case stripComment raw of
      [] -> go state rest
      body
        | Just decl <- stripPrefix "type " body -> do
            (i, rhs) <- declaration n decl
            go (acc {sectionTypes = TypeDecl i rhs : sectionTypes acc}, labels, pending) rest
        | Just decl <- stripPrefix "libfunc " body -> do
            (i, rhs) <- declaration n decl
            let generic = takeWhile (`notElem` "< ") rhs
            go (acc {sectionLibfuncs = LibfuncDecl i generic : sectionLibfuncs acc}, labels, pending) rest
        | Just name <- label body ->
            go (acc, Map.insert name (length (sectionStatements acc)) labels, pending) rest
        | Just (fid, entry) <- function body -> go (acc, labels, (n, fid, entry) : pending) rest
        | otherwise -> go (acc {sectionStatements = body : sectionStatements acc}, labels, pending) rest
