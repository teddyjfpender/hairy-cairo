-- | Source positions, and the names of generated functions, which Cairo 2.22
-- derives from their lexical positions in the syntax tree.
module HairyCairo.Front.Resolve.Source (SourceFile (..), generatedLoopPaths, sourceLocation, sourceName) where

import Data.ByteString qualified as BS
import Data.Char (isAlphaNum)
import Data.List (inits)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8', encodeUtf8)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Syntax.Crate (sourcePosition)
import HairyCairo.Front.Syntax.Token (Span (..))

data SourceFile = SourceFile FilePath Text
  deriving stock (Show)

-- An inline module shares the nearest enclosing file.
enclosingFile :: Map [Text] SourceFile -> [Text] -> Maybe SourceFile
enclosingFile sources scope = firstFile (reverse (inits scope))
  where
    firstFile [] = Nothing
    firstFile (key:rest) = case Map.lookup key sources of
      Just info -> Just info
      Nothing -> firstFile rest

sourceLocation :: Map [Text] SourceFile -> [Text] -> Span -> Maybe Text
sourceLocation sources scope sp = do
  SourceFile path text <- enclosingFile sources scope
  pure (sourcePosition path text sp)

-- | The variable at a place, for a message. Generated code has other text there.
sourceName :: Map [Text] SourceFile -> [Text] -> Span -> Maybe Text
sourceName sources scope (Span start end) = do
  SourceFile _ text <- enclosingFile sources scope
  let bytes = BS.take (end - start) (BS.drop start (encodeUtf8 text))
  name <- either (const Nothing) Just (decodeUtf8' bytes)
  if start >= 0 && not (T.null name) && T.all (\c -> isAlphaNum c || c == '_') name then Just name else Nothing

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
