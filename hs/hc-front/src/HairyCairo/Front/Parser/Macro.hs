-- | Bracket-preserving token trees and declarative macro grammar.
-- Expansion sees exact token boundaries, including punctuation and '$'.
module HairyCairo.Front.Parser.Macro
  ( tokenTree
  , macroRules
  , treeTokens
  ) where

import Data.Maybe (isJust)
import HairyCairo.Front.Parser.Stream
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Token
import HairyCairo.Sierra.Target (CairoTarget (..))

delimiters :: Delim -> (TokenKind, TokenKind)
delimiters = \case
  DParen -> (TLParen, TRParen)
  DBrace -> (TLBrace, TRBrace)
  DBrack -> (TLBrack, TRBrack)

opening :: TokenKind -> Maybe Delim
opening = \case
  TLParen -> Just DParen
  TLBrace -> Just DBrace
  TLBrack -> Just DBrack
  _ -> Nothing

group :: Parser a -> Parser (Delim, [a])
group inner = do
  k <- peek
  case opening k of
    Nothing -> unexpected "a delimited token tree"
    Just d -> do
      let (open, close) = delimiters d
      (d,) <$> wrapped open close (manyUntil close inner)

leaf :: Parser Token
leaf = peek >>= \case
  k | k `elem` [TRBrace, TRBrack, TRParen] -> unexpected "a matching delimiter"
  _ -> advance

tokenTree :: Parser (TokenTree Span)
tokenTree = located $ do
  (d, children) <- group child
  pure (\a -> TTNode a d children)
  where
    child = do
      k <- peek
      if isJust (opening k)
        then tokenTree
        else do
          t <- leaf
          pure (TTLeaf (tokSpan t) (tokKind t) (tokText t))

-- | Recover a stream for parsing embedded expressions without re-lexing them.
-- The bracket pair belongs to the node, not to its children.
treeTokens :: TokenTree Span -> [Token]
treeTokens tree = go tree []
  where
    go (TTLeaf a k word) rest = Token k word a : rest
    go (TTNode (Span lo hi) d children) rest =
      let (open, close) = delimiters d
          first = Token open (tokenKindText open) (Span lo (min hi (lo + 1)))
          lastToken = Token close (tokenKindText close) (Span (max lo (hi - 1)) hi)
       in first : foldr go (lastToken : rest) children

macroRules :: Parser [MacroRule Span]
macroRules = wrapped TLBrace TRBrace (manyUntil TRBrace rule)
  where
    rule = located $ do
      lhs <- group element
      checkParameters True (snd lhs)
      expect TMatchArrow
      rhs <- wrapped TLBrace TRBrace (manyUntil TRBrace element)
      checkParameters False rhs
      expect TSemicolon
      pure (\a -> MacroRule a lhs rhs)

-- Cairo 2.19 clears the rule context after the first parameter. As of
-- 2.22 all nested groups retain it through the end of the rule.
checkParameters :: Bool -> [MacroElement Span] -> Parser ()
checkParameters _ [] = pure ()
checkParameters lhs (e : es) = case e of
  MEParam a _ kind
    | lhs && not (isJust kind) -> reject "FE-SYN-5" a "missing matcher kind"
    | not lhs && isJust kind -> reject "FE-SYN-5" a "unexpected kind in expansion"
    | otherwise -> parserTarget >>= \case
        Cairo219 -> pure ()
        Cairo222 -> checkParameters lhs es
  MESubtree _ _ children -> checkParameters lhs (children ++ es)
  MERepetition _ children _ _ -> checkParameters lhs (children ++ es)
  METoken {} -> checkParameters lhs es

element :: Parser (MacroElement Span)
element = located $ peek >>= \case
  TDollar -> do
    expect TDollar
    peek >>= \case
      TLParen -> do
        children <- wrapped TLParen TRParen (manyUntil TRParen element)
        comma <- consume TComma
        op <- peek >>= \case
          TQuestionMark -> RepOptional <$ advance
          TPlus -> RepOneOrMore <$ advance
          TMul -> RepZeroOrMore <$ advance
          _ -> unexpected "a repetition operator"
        pure (\a -> MERepetition a children comma op)
      _ -> do
        name <- identifier
        kind <- following TColon paramKind
        pure (\a -> MEParam a name kind)
  k | isJust (opening k) -> do
    (d, children) <- group element
    pure (\a -> MESubtree a d children)
  _ -> do
    t <- leaf
    pure (\a -> METoken a (tokKind t) (tokText t))
  where
    paramKind = do
      name <- identifier
      case identText name of
        "expr" -> pure ParamExpr
        "ident" -> pure ParamIdent
        _ -> reject "FE-SYN-5" (identAnn name) "expected macro parameter kind 'expr' or 'ident'"
