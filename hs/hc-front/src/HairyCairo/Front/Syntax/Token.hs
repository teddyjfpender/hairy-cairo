-- | Cairo tokens and source spans, as upstream's lexer produces them
-- (@cairo-lang-parser-2.22.0/src/lexer.rs@, cited, not copied). Trivia (whitespace, newlines,
-- comments) is not a token here; the lexer drops it.
module HairyCairo.Front.Syntax.Token
  ( Span (..)
  , joinSpan
  , SyntaxError (..)
  , TokenKind (..)
  , Token (..)
  , keywordKind
  , isKeyword
  , tokenKindText
  ) where

import Data.Text (Text)

-- | A half-open byte range @[spanStart, spanEnd)@ into a file, as upstream's @TextSpan@.
data Span = Span {spanStart :: !Int, spanEnd :: !Int}
  deriving stock (Eq, Ord, Show)

-- | The smallest span covering both.
joinSpan :: Span -> Span -> Span
joinSpan (Span a b) (Span c d) = Span (min a c) (max b d)

-- | A diagnostic at a source range. The lexer and parser stop at the first error.
data SyntaxError = SyntaxError {errId :: Text, errSpan :: Span, errMessage :: Text}
  deriving stock (Eq, Show)

-- | Terminal kinds, one per upstream @TokenKind@.
data TokenKind
  = TIdentifier
  | TLiteralNumber
  | TShortString
  | TString
  | -- keywords
    TAs
  | TConst
  | TFalse
  | TTrue
  | TExtern
  | TType
  | TFunction
  | TTrait
  | TImpl
  | TOf
  | TModule
  | TStruct
  | TEnum
  | TLet
  | TReturn
  | TMatch
  | TMacro
  | TIf
  | TWhile
  | TFor
  | TLoop
  | TContinue
  | TBreak
  | TElse
  | TUse
  | TImplicits
  | TNoPanic
  | TPub
  | TRef
  | TMut
  | TUnderscore
  | -- punctuation and operators
    TAnd
  | TAndAnd
  | TAt
  | TOr
  | TOrOr
  | TXor
  | TEqEq
  | TNeq
  | TGE
  | TGT
  | TLE
  | TLT
  | TNot
  | TBitNot
  | TPlus
  | TPlusEq
  | TMinus
  | TMinusEq
  | TMul
  | TMulEq
  | TDiv
  | TDivEq
  | TMod
  | TModEq
  | TColon
  | TColonColon
  | TComma
  | TDot
  | TDotDot
  | TDotDotEq
  | TEq
  | THash
  | TSemicolon
  | TQuestionMark
  | TLBrace
  | TRBrace
  | TLBrack
  | TRBrack
  | TLParen
  | TRParen
  | TArrow
  | TMatchArrow
  | TDollar
  | TBadCharacters
  | TEndOfFile
  deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | A token: its kind, its exact source text and where it is.
data Token = Token {tokKind :: !TokenKind, tokText :: !Text, tokSpan :: !Span}
  deriving stock (Eq, Show)

-- | The keyword an identifier-shaped word lexes to, if any (upstream @take_token_identifier@).
keywordKind :: Text -> Maybe TokenKind
keywordKind = \case
  "as" -> Just TAs
  "const" -> Just TConst
  "false" -> Just TFalse
  "true" -> Just TTrue
  "extern" -> Just TExtern
  "type" -> Just TType
  "fn" -> Just TFunction
  "trait" -> Just TTrait
  "impl" -> Just TImpl
  "of" -> Just TOf
  "mod" -> Just TModule
  "struct" -> Just TStruct
  "enum" -> Just TEnum
  "let" -> Just TLet
  "return" -> Just TReturn
  "match" -> Just TMatch
  "macro" -> Just TMacro
  "if" -> Just TIf
  "loop" -> Just TLoop
  "continue" -> Just TContinue
  "break" -> Just TBreak
  "else" -> Just TElse
  "while" -> Just TWhile
  "use" -> Just TUse
  "implicits" -> Just TImplicits
  "ref" -> Just TRef
  "mut" -> Just TMut
  "for" -> Just TFor
  "nopanic" -> Just TNoPanic
  "pub" -> Just TPub
  "_" -> Just TUnderscore
  _ -> Nothing

-- | Keyword terminals (upstream @SyntaxKind::is_keyword_terminal@); @_@ is not one.
isKeyword :: TokenKind -> Bool
isKeyword k = k >= TAs && k <= TMut

-- | The fixed text of a punctuation or keyword kind (for printing and messages).
tokenKindText :: TokenKind -> Text
tokenKindText = \case
  TIdentifier -> "identifier"
  TLiteralNumber -> "number"
  TShortString -> "short string"
  TString -> "string"
  TAs -> "as"
  TConst -> "const"
  TFalse -> "false"
  TTrue -> "true"
  TExtern -> "extern"
  TType -> "type"
  TFunction -> "fn"
  TTrait -> "trait"
  TImpl -> "impl"
  TOf -> "of"
  TModule -> "mod"
  TStruct -> "struct"
  TEnum -> "enum"
  TLet -> "let"
  TReturn -> "return"
  TMatch -> "match"
  TMacro -> "macro"
  TIf -> "if"
  TWhile -> "while"
  TFor -> "for"
  TLoop -> "loop"
  TContinue -> "continue"
  TBreak -> "break"
  TElse -> "else"
  TUse -> "use"
  TImplicits -> "implicits"
  TNoPanic -> "nopanic"
  TPub -> "pub"
  TRef -> "ref"
  TMut -> "mut"
  TUnderscore -> "_"
  TAnd -> "&"
  TAndAnd -> "&&"
  TAt -> "@"
  TOr -> "|"
  TOrOr -> "||"
  TXor -> "^"
  TEqEq -> "=="
  TNeq -> "!="
  TGE -> ">="
  TGT -> ">"
  TLE -> "<="
  TLT -> "<"
  TNot -> "!"
  TBitNot -> "~"
  TPlus -> "+"
  TPlusEq -> "+="
  TMinus -> "-"
  TMinusEq -> "-="
  TMul -> "*"
  TMulEq -> "*="
  TDiv -> "/"
  TDivEq -> "/="
  TMod -> "%"
  TModEq -> "%="
  TColon -> ":"
  TColonColon -> "::"
  TComma -> ","
  TDot -> "."
  TDotDot -> ".."
  TDotDotEq -> "..="
  TEq -> "="
  THash -> "#"
  TSemicolon -> ";"
  TQuestionMark -> "?"
  TLBrace -> "{"
  TRBrace -> "}"
  TLBrack -> "["
  TRBrack -> "]"
  TLParen -> "("
  TRParen -> ")"
  TArrow -> "->"
  TMatchArrow -> "=>"
  TDollar -> "$"
  TBadCharacters -> "bad characters"
  TEndOfFile -> "end of file"
