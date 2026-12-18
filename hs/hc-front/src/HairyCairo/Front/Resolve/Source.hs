-- | Cairo 2.19 helper names use full token spans. Cairo 2.22 names
-- generated functions by their lexical positions in the syntax tree.
-- Diagnostics use the narrower, trivia-free spans in the syntax tree.
-- Reconstruct the wider boundaries lazily per file so compiling an
-- unrelated crate never depends on source locations in a loaded corelib.
module HairyCairo.Front.Resolve.Source (Boundaries, boundaries, loopLabel, generatedLoopPaths, sourceLocation) where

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
import HairyCairo.Front.Syntax qualified as S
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

-- Cairo 2.22 names each generated function by its lexical position within
-- its owner. Collect the sites before elaboration can reorder arguments,
-- lower a for-loop iterator or lift a closure out of its parent.
data Site = LoopSite Span [Site] | ClosureSite [Site]

-- | Paths of loops, including those nested in closures. The two kinds
-- have separate counters at each level. A for-loop owns only its body.
generatedLoopPaths :: S.Block Span -> Map Span Text
generatedLoopPaths source = Map.mapMaybe id (Map.fromListWith duplicate
    [(at, Just path) | (at,path) <- names "" 0 0 (block source)])
  -- A macro can assign the same source span to multiple generated loops.
  -- Use the lifter's fresh local names for these ambiguous sites.
  where
    duplicate _ _ = Nothing
    names :: Text -> Int -> Int -> [Site] -> [(Span, Text)]
    names _ _ _ [] = []
    names owner loops closures (site:rest) = case site of
      LoopSite at body ->
        let path = owner <> "::{loop#" <> T.pack (show loops) <> "}"
        in (at,path) : names path 0 0 body <> names owner (loops + 1) closures rest
      ClosureSite body ->
        let path = owner <> "::{closure#" <> T.pack (show closures) <> "}"
        in names path 0 0 body <> names owner loops (closures + 1) rest
    block (S.Block _ xs) = concatMap stmt xs
    stmt = \case
      S.SLet _ _ _ _ value other -> expr value <> foldMap block other
      S.SExpr _ _ x _ -> expr x
      S.SContinue {} -> []
      S.SReturn _ _ x -> foldMap expr x
      S.SBreak _ _ x -> foldMap expr x
      S.SItem {} -> []
    expr = \case
      S.ELoop at body -> [LoopSite at (block body)]
      S.EWhile at tests body -> [LoopSite at (concatMap condition tests <> block body)]
      S.EFor at _ iter body -> LoopSite at (block body) : expr iter
      S.EClosure _ _ _ _ body -> [ClosureSite (expr body)]
      S.EParenthesized _ x -> expr x
      S.EUnary _ _ x -> expr x
      S.EBinary _ a _ b -> expr a <> expr b
      S.ETuple _ xs -> concatMap expr xs
      S.EFunctionCall _ _ xs -> concatMap arg xs
      S.EStructCtor _ _ xs -> concatMap field xs
      S.EBlock body -> block body
      S.EMatch _ x arms -> expr x <> concat [expr y | S.MatchArm _ _ y <- arms]
      S.EIf x -> branch x
      S.EErrorPropagate _ x -> expr x
      S.EIndexed _ a b -> expr a <> expr b
      S.EFixedSizeArray _ xs _ -> concatMap expr xs
      _ -> []
    condition (S.CondExpr _ x) = expr x
    condition (S.CondLet _ _ x) = expr x
    branch (S.IfExpr _ tests body other) = concatMap condition tests <> block body <> foldMap alt other
    alt (S.ElseIf _ x) = branch x
    alt (S.ElseBlock _ body) = block body
    arg (S.Arg _ _ clause) = case clause of
      S.ArgUnnamed x -> expr x
      S.ArgNamed _ _ x -> expr x
      S.ArgFieldInitShorthand {} -> []
    field (S.StructArgSingle _ _ x) = foldMap expr x
    field (S.StructArgTail _ x) = expr x
