-- | Cairo 2.19.6 and 2.22.0 grammar (cairo-lang-parser/src/parser.rs, §15.2).
-- Recursive descent for items, statements, types and patterns, with a precedence
-- climber for expressions. Macro token streams enter the very same grammar.
module HairyCairo.Front.Parser
  ( SyntaxError (..)
  , parseCairo
  , parseTokens
  , parseExpression
  , parseExprTokens
  , parseExprPrefix
  , parseStatementTokens
  , parseArgTokens
  , parseTypeExpression
  , parsePattern
  , parsePatternTokens
  , parseStatements
  , parseCairoFor
  , parseTokensFor
  , parseExprTokensFor
  , parseExprPrefixFor
  , parseStatementTokensFor
  , parseArgTokensFor
  , parsePatternTokensFor
  , treeTokens
  ) where

import Control.Monad (unless, when)
import Data.Maybe (isJust)
import Data.Text (Text)
import HairyCairo.Front.Lexer (lexCairo)
import HairyCairo.Front.Parser.Macro (macroRules, tokenTree, treeTokens)
import HairyCairo.Front.Parser.Stream
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Literal (decodeString, validateNumber)
import HairyCairo.Front.Syntax.Operator
import HairyCairo.Front.Syntax.Token
import HairyCairo.Sierra.Target (CairoTarget (..), defaultCairoTarget)

parseCairo :: Text -> Either SyntaxError (SyntaxFile Span)
parseCairo = parseCairoFor defaultCairoTarget

parseCairoFor :: CairoTarget -> Text -> Either SyntaxError (SyntaxFile Span)
parseCairoFor target source = lexCairo source >>= parseTokensFor target

parseTokens :: [Token] -> Either SyntaxError (SyntaxFile Span)
parseTokens = parseTokensFor defaultCairoTarget

parseTokensFor :: CairoTarget -> [Token] -> Either SyntaxError (SyntaxFile Span)
parseTokensFor target = runParserFor target $ do
  items <- manyUntil TEndOfFile (item ModuleScope)
  end <- position
  pure (SyntaxFile (Span 0 end) items)

parseExpression :: Text -> Either SyntaxError (Expr Span)
parseExpression source = lexCairo source >>= parseExprTokens

parseExprTokens :: [Token] -> Either SyntaxError (Expr Span)
parseExprTokens = parseExprTokensFor defaultCairoTarget

parseExprTokensFor :: CairoTarget -> [Token] -> Either SyntaxError (Expr Span)
parseExprTokensFor target = runParserFor target expression

parseExprPrefix :: [Token] -> Either SyntaxError (Expr Span, Int)
parseExprPrefix = parseExprPrefixFor defaultCairoTarget

parseExprPrefixFor :: CairoTarget -> [Token] -> Either SyntaxError (Expr Span, Int)
parseExprPrefixFor target = runPrefixFor target expression

parseStatementTokens :: [Token] -> Either SyntaxError [Statement Span]
parseStatementTokens = parseStatementTokensFor defaultCairoTarget

parseStatementTokensFor :: CairoTarget -> [Token] -> Either SyntaxError [Statement Span]
parseStatementTokensFor target = runParserFor target (manyUntil TEndOfFile statement)

-- | Contents of a macro argument group, without the outer delimiters.
parseArgTokens :: [Token] -> Either SyntaxError [Arg Span]
parseArgTokens = parseArgTokensFor defaultCairoTarget

parseArgTokensFor :: CairoTarget -> [Token] -> Either SyntaxError [Arg Span]
parseArgTokensFor target = runParserFor target (commaList [TEndOfFile] argument)

parseTypeExpression :: Text -> Either SyntaxError (Expr Span)
parseTypeExpression source = lexCairo source >>= runParser typeExpr

parsePattern :: Text -> Either SyntaxError (Pattern Span)
parsePattern source = lexCairo source >>= parsePatternTokens

parsePatternTokens :: [Token] -> Either SyntaxError (Pattern Span)
parsePatternTokens = parsePatternTokensFor defaultCairoTarget

parsePatternTokensFor :: CairoTarget -> [Token] -> Either SyntaxError (Pattern Span)
parsePatternTokensFor target = runParserFor target patternExpr

parseStatements :: Text -> Either SyntaxError [Statement Span]
parseStatements source = lexCairo source >>= parseStatementTokens

-- Items ----------------------------------------------------------------------

data Scope = ModuleScope | ImplScope deriving stock (Eq)

attributes :: Parser [Attribute Span]
attributes = peek >>= \case
  THash -> (:) <$> attribute <*> attributes
  _ -> pure []
  where
    attribute = located $ do
      expect THash
      expect TLBrack
      name <- valuePath
      args <- optionalAt TLParen arguments
      expect TRBrack
      pure (\a -> Attribute a name args)

visibility :: Parser Visibility
visibility = consume TPub >>= \case
  False -> pure VisDefault
  True -> do
    arg <- optionalAt TLParen (wrapped TLParen TRParen identifier)
    pure (maybe VisPub (VisPubIn . identText) arg)

optionalBody :: Parser a -> Parser (Maybe [a])
optionalBody p = consume TSemicolon >>= \case
  True -> pure Nothing
  False -> Just <$> wrapped TLBrace TRBrace (manyUntil TRBrace p)

item :: Scope -> Parser (Item Span)
item scope = located $ do
  attrs <- attributes
  vis <- if scope == ModuleScope then visibility else pure VisDefault
  lookahead >>= \case
    (k, next) | k == TFunction || (k == TConst && next == TFunction) -> do
      decl <- functionDecl
      body <- block
      pure (\a -> ItemFunction a attrs vis decl body)
    (k, _) | k `elem` [TConst, TUse, TType] -> localItem attrs vis
    (TModule, _) -> do
      name <- expect TModule *> identifier
      items <- optionalBody (item ModuleScope)
      pure (\a -> ItemModule a attrs vis name items)
    (TStruct, _) -> do
      name <- expect TStruct *> identifier
      params <- genericParams
      fields <- delimited TLBrace TRBrace member
      pure (\a -> ItemStruct a attrs vis name params fields)
    (TEnum, _) -> do
      name <- expect TEnum *> identifier
      params <- genericParams
      variants <- delimited TLBrace TRBrace variant
      pure (\a -> ItemEnum a attrs vis name params variants)
    (TExtern, TType) -> do
      name <- expect TExtern *> expect TType *> identifier
      params <- genericParams <* expect TSemicolon
      pure (\a -> ItemExternType a attrs vis name params)
    (TExtern, _) -> do
      decl <- expect TExtern *> functionDecl <* expect TSemicolon
      pure (\a -> ItemExternFunction a attrs vis decl)
    (TTrait, _) -> do
      name <- expect TTrait *> identifier
      params <- genericParams
      body <- optionalBody traitItem
      pure (\a -> ItemTrait a attrs vis name params body)
    (TImpl, _) -> do
      name <- expect TImpl *> identifier
      params <- genericParams
      alias <- consume TEq
      if alias
        then do
          path <- typePath <* expect TSemicolon
          pure (\a -> ItemImplAlias a attrs vis name params path)
        else do
          when (scope == ImplScope) (unexpected "an impl alias")
          path <- expect TOf *> typePath
          body <- optionalBody (item ImplScope)
          pure (\a -> ItemImpl a attrs vis name params path body)
    (TMacro, _) | scope == ModuleScope -> do
      name <- expect TMacro *> identifier
      rules <- macroRules
      pure (\a -> ItemMacroDeclaration a attrs vis name rules)
    (k, _) | scope == ModuleScope && startsPath k -> do
      name <- valuePath <* expect TNot
      tree <- tokenTree <* expect TSemicolon
      pure (\a -> ItemInlineMacro a attrs name tree)
    _ -> unexpected "a declaration"

-- These three declarations are also statements. The caller supplies their
-- starting position so that attributes belong to the declaration's span.
localItem :: [Attribute Span] -> Visibility -> Parser (Span -> Item Span)
localItem attrs vis = peek >>= \case
  TConst -> do
    name <- expect TConst *> identifier
    ty <- expect TColon *> typeExpr
    value <- expect TEq *> expression <* expect TSemicolon
    pure (\a -> ItemConst a attrs vis name ty value)
  TUse -> do
    dollar <- expect TUse *> consume TDollar
    imported <- usePath <* expect TSemicolon
    pure (\a -> ItemUse a attrs vis dollar imported)
  TType -> do
    name <- expect TType *> identifier
    params <- genericParams
    ty <- expect TEq *> typeExpr <* expect TSemicolon
    pure (\a -> ItemTypeAlias a attrs vis name params ty)
  _ -> unexpected "a const, use or type declaration"

usePath :: Parser (UsePath Span)
usePath = located $ peek >>= \case
  TLBrace -> do
    children <- delimited TLBrace TRBrace usePath
    pure (\a -> UseMulti a children)
  TMul -> UseStar <$ advance
  _ -> do
    name <- identifier
    consume TColonColon >>= \case
      True -> do
        child <- usePath
        pure (\a -> UseSingle a name child)
      False -> do
        alias <- following TAs identifier
        pure (\a -> UseLeaf a name alias)

member :: Parser (Member Span)
member = located $ do
  attrs <- attributes
  vis <- visibility
  name <- identifier
  ty <- expect TColon *> typeExpr
  pure (\a -> Member a attrs vis name ty)

variant :: Parser (Variant Span)
variant = located $ do
  attrs <- attributes
  name <- identifier
  ty <- following TColon typeExpr
  pure (\a -> Variant a attrs name ty)

traitItem :: Parser (TraitItem Span)
traitItem = located $ do
  attrs <- attributes
  lookahead >>= \case
    (k, next) | k == TFunction || (k == TConst && next == TFunction) -> do
      decl <- functionDecl
      semicolon <- consume TSemicolon
      body <- if semicolon then pure Nothing else Just <$> block
      pure (\a -> TraitFunction a attrs decl body)
    (TType, _) -> do
      name <- expect TType *> identifier
      params <- genericParams <* expect TSemicolon
      pure (\a -> TraitType a attrs name params)
    (TConst, _) -> do
      name <- expect TConst *> identifier
      ty <- expect TColon *> typeExpr <* expect TSemicolon
      pure (\a -> TraitConst a attrs name ty)
    (TImpl, _) -> do
      name <- expect TImpl *> identifier
      ty <- expect TColon *> typePath <* expect TSemicolon
      pure (\a -> TraitImpl a attrs name ty)
    _ -> unexpected "a trait item"

functionDecl :: Parser (FunctionDecl Span)
functionDecl = located $ do
  constant <- consume TConst
  name <- expect TFunction *> identifier
  generics <- genericParams
  params <- delimited TLParen TRParen (param False)
  result <- following TArrow typeExpr
  implicits <- following TImplicits (delimited TLParen TRParen valuePath)
  noPanic <- consume TNoPanic
  pure (\a -> FunctionDecl a constant name generics params result implicits noPanic)

param :: Bool -> Parser (Param Span)
param closureParam = located $ do
  mods <- modifiers
  name <- identifier
  ty <- if closureParam then following TColon typeExpr else Just <$> (expect TColon *> typeExpr)
  pure (\a -> Param a mods name ty)

modifiers :: Parser [Modifier]
modifiers = peek >>= \case
  TRef -> expect TRef *> ((ModRef :) <$> modifiers)
  TMut -> expect TMut *> ((ModMut :) <$> modifiers)
  _ -> pure []

-- Types and generic arguments ------------------------------------------------

startsPath :: TokenKind -> Bool
startsPath k = k == TIdentifier || k == TDollar

valuePath, typePath :: Parser (Path Span)
valuePath = pathWith False
typePath = pathWith True

pathWith :: Bool -> Parser (Path Span)
pathWith typePosition = located $ do
  dollar <- consume TDollar
  segments <- pathSegmentsP
  pure (\a -> Path a dollar segments)
  where
    pathSegmentsP = do
      segment <- located $ do
        name <- identifier
        args <- lookahead >>= \case
          (TColonColon, TLT) -> expect TColonColon *> (Just <$> genericArgs True)
          (TLT, _) | typePosition -> Just <$> genericArgs False
          _ -> pure Nothing
        pure (\a -> Segment a name args)
      -- A bare <...> ends a type path. An intermediate specialized segment
      -- uses the explicit ::<...> spelling.
      case segGenerics segment of
        Just (GenericArgs False _) -> pure [segment]
        _ -> consume TColonColon >>= \case
          True -> (segment :) <$> pathSegmentsP
          False -> pure [segment]

genericArgs :: Bool -> Parser (GenericArgs Span)
genericArgs turbo = do
  expect TLT
  args <- commaList [TGT, TGE] genericArg
  splitToken TGE TGT TEq
  expect TGT
  pure (GenericArgs turbo args)

simpleName :: Expr a -> Maybe (Ident a)
simpleName (EPath (Path _ _ [Segment _ name Nothing])) = Just name
simpleName _ = Nothing

genericArg :: Parser (GenericArg Span)
genericArg = located $ do
  expr <- peek >>= \case
    TMinus -> located $ do
      expect TMinus
      t <- token TLiteralNumber
      -- 2.19 parsed this position as a raw token. 2.22 validates the
      -- digits and suffix just as it does for positive const arguments.
      target <- parserTarget
      when (target == Cairo222) $
        either (reject "FE-SYN-3" (tokSpan t)) pure (validateNumber (tokText t))
      pure (\a -> EUnary a UMinus (ELiteral (tokSpan t) (tokText t)))
    k | k `elem` [TLiteralNumber, TShortString, TTrue, TFalse] -> literal
    TLBrace -> EBlock <$> block
    _ -> typeExpr
  next <- peek
  case simpleName expr of
    Just name | next == TColon -> do
      value <- expect TColon *> typeExpr
      pure (\a -> GenericArgNamed a name value)
    _ -> pure (\a -> GenericArgUnnamed a expr)

genericParams :: Parser (Maybe [GenericParam Span])
genericParams = optionalAt TLT (delimited TLT TGT genericParam)

genericParam :: Parser (GenericParam Span)
genericParam = located $ peek >>= \case
  TConst -> do
    name <- expect TConst *> identifier
    ty <- expect TColon *> typeExpr
    pure (\a -> GPConst a name ty)
  TImpl -> do
    name <- expect TImpl *> identifier
    path <- expect TColon *> typePath
    constraints <- assocConstraints
    pure (\a -> GPImplNamed a name path constraints)
  TPlus -> do
    path <- expect TPlus *> typePath
    constraints <- assocConstraints
    pure (\a -> GPImplAnonymous a path constraints)
  TMinus -> do
    path <- expect TMinus *> typePath
    pure (\a -> GPNegativeImpl a path)
  _ -> do
    name <- identifier
    pure (\a -> GPType a name)
  where
    assocConstraints = optionalAt TLBrack (delimited TLBrack TRBrack constraint)
    constraint = located $ do
      name <- identifier
      ty <- expect TColon *> typeExpr
      pure (\a -> AssocConstraint a name ty)

data Position = TypePosition | ValuePosition deriving stock (Eq)

typeExpr :: Parser (Expr Span)
typeExpr = do
  splitToken TAndAnd TAnd TAnd
  peek >>= \case
    TUnderscore -> EUnderscore . tokSpan <$> advance
    TAt -> prefix UAt
    TAnd -> prefix URef
    k | startsPath k -> EPath <$> typePath
    TLParen -> parenthesized TypePosition
    TLBrack -> arrayExpr TypePosition
    _ -> unexpected "a type"
  where
    prefix op = located $ do
      operand <- advance *> typeExpr
      pure (\a -> EUnary a op operand)

elementExpr :: Position -> Parser (Expr Span)
elementExpr TypePosition = typeExpr
elementExpr ValuePosition = expression

parenthesized :: Position -> Parser (Expr Span)
parenthesized mode = located $ do
  expect TLParen
  (es, trailing) <- commaListWithTrailing [TRParen] (elementExpr mode)
  build <- case es of
    [e] | not trailing -> case mode of
      TypePosition -> unexpected "a comma in a singleton tuple type"
      ValuePosition -> pure (\a -> EParenthesized a e)
    _ -> pure (\a -> ETuple a es)
  expect TRParen
  pure build

arrayExpr :: Position -> Parser (Expr Span)
arrayExpr mode = located $ do
  expect TLBrack
  es <- commaList [TRBrack, TSemicolon] (elementExpr mode)
  size <- case mode of
    ValuePosition -> following TSemicolon expression
    TypePosition -> Just <$> (expect TSemicolon *> expression)
  expect TRBrack
  pure (\a -> EFixedSizeArray a es size)

-- Expressions ----------------------------------------------------------------

-- A head before a block (match, for, if, while) cannot consume a brace as the
-- start of a constructor. Parentheses and argument lists restore full parsing.
data ExprContext = Full | BeforeBlock | ConditionHead deriving stock (Eq)

expression :: Parser (Expr Span)
expression = infixExpr Full expressionPrecedence

infixExpr :: ExprContext -> Int -> Parser (Expr Span)
infixExpr context limit = do
  start <- position
  splitToken TAndAnd TAnd TAnd
  op <- unaryOperator <$> peek
  lhs <- case op of
    Just prefix -> do
      rhs <- advance *> infixExpr context unaryPrecedence
      a <- through start
      pure (EUnary a prefix rhs)
    Nothing -> atom context
  continue start False lhs
  where
    continue start compared lhs = do
      (k, next) <- lookahead
      case k of
        TAndAnd | context == ConditionHead && next == TLet -> pure lhs
        TQuestionMark | postfixPrecedence < limit -> do
          a <- advance *> through start
          continue start compared (EErrorPropagate a lhs)
        TLBrack | postfixPrecedence < limit -> do
          index <- wrapped TLBrack TRBrack expression
          a <- through start
          continue start compared (EIndexed a lhs index)
        _ | Just op <- binaryOperator k, precedence op < limit -> do
          let comparison = precedence op == precedence BEqEq
          t <- advance
          when (compared && comparison) $
            reject "FE-SYN-4" (tokSpan t) "comparison operators cannot be chained"
          rhs <- infixExpr context (precedence op)
          a <- through start
          continue start comparison (EBinary a lhs op rhs)
        _ -> pure lhs

atom :: ExprContext -> Parser (Expr Span)
atom context = peek >>= \case
  k | startsPath k -> do
    path <- valuePath
    let finish = through (spanStart (pathAnn path))
    peek >>= \case
      TLParen -> do
        args <- arguments
        a <- finish
        pure (EFunctionCall a path args)
      TLBrace | context == Full -> do
        fields <- delimited TLBrace TRBrace structArg
        a <- finish
        pure (EStructCtor a path fields)
      TNot -> do
        tree <- expect TNot *> tokenTree
        a <- finish
        pure (EInlineMacro a path tree)
      _ -> pure (EPath path)
  k | k `elem` [TLiteralNumber, TShortString, TString, TTrue, TFalse] -> literal
  TLParen -> parenthesized ValuePosition
  TLBrack -> arrayExpr ValuePosition
  _ | context /= Full -> unexpected "an expression before a block"
  TLBrace -> EBlock <$> block
  TIf -> EIf <$> ifExpr
  TMatch -> located $ do
    scrutinee <- expect TMatch *> infixExpr BeforeBlock expressionPrecedence
    arms <- delimited TLBrace TRBrace matchArm
    pure (\a -> EMatch a scrutinee arms)
  TLoop -> located $ do
    body <- expect TLoop *> block
    pure (\a -> ELoop a body)
  TWhile -> located $ do
    tests <- expect TWhile *> conditions
    body <- block
    pure (\a -> EWhile a tests body)
  TFor -> located $ do
    pat <- expect TFor *> patternExpr
    word <- current
    unless (tokText word == "in") (unexpected "'in'")
    iterable <- expect TIdentifier *> infixExpr BeforeBlock expressionPrecedence
    body <- block
    pure (\a -> EFor a pat iterable body)
  TOr -> closure
  TOrOr -> closure
  _ -> unexpected "an expression"

literal :: Parser (Expr Span)
literal = do
  t <- current
  let a = tokSpan t
      word = tokText t
      validate result expr = case result of
        Left msg -> reject "FE-SYN-3" a msg
        Right _ -> expr <$ advance
  case tokKind t of
    TLiteralNumber -> validate (validateNumber word) (ELiteral a word)
    TShortString -> validate (decodeString word) (EShortString a word)
    TString -> validate (decodeString word) (EString a word)
    TTrue -> ETrue a <$ advance
    TFalse -> EFalse a <$ advance
    _ -> unexpected "a literal"

arguments :: Parser [Arg Span]
arguments = delimited TLParen TRParen argument

argument :: Parser (Arg Span)
argument = located $ do
  mods <- modifiers
  clause <- peek >>= \case
    TColon -> located $ do
      name <- expect TColon *> identifier
      pure (\a -> ArgFieldInitShorthand a name)
    _ -> do
      value <- expression
      next <- peek
      case simpleName value of
        Just name | next == TColon -> do
          rhs <- expect TColon *> expression
          a <- through (spanStart (exprAnn value))
          pure (ArgNamed a name rhs)
        _ -> pure (ArgUnnamed value)
  pure (\a -> Arg a mods clause)

structArg :: Parser (StructArg Span)
structArg = located $ consume TDotDot >>= \case
  True -> do
    value <- expression
    pure (\a -> StructArgTail a value)
  False -> do
    name <- identifier
    value <- following TColon expression
    pure (\a -> StructArgSingle a name value)

closure :: Parser (Expr Span)
closure = located $ do
  splitToken TOrOr TOr TOr
  params <- delimited TOr TOr (param True)
  result <- following TArrow typeExpr
  noPanic <- consume TNoPanic
  body <- if isJust result || noPanic then EBlock <$> block else expression
  pure (\a -> EClosure a params result noPanic body)

matchArm :: Parser (MatchArm Span)
matchArm = located $ do
  pats <- separated1 TOr patternExpr
  body <- expect TMatchArrow *> expression
  pure (\a -> MatchArm a pats body)

ifExpr :: Parser (IfExpr Span)
ifExpr = located $ do
  tests <- expect TIf *> conditions
  yes <- block
  no <- optionalAt TElse elseClause
  pure (\a -> IfExpr a tests yes no)
  where
    elseClause = located $ expect TElse *> peek >>= \case
      TIf -> do
        other <- ifExpr
        pure (\a -> ElseIf a other)
      _ -> do
        other <- block
        pure (\a -> ElseBlock a other)

-- Plain conjunctions stay binary expressions. Only "&& let" starts a chain,
-- after which each subsequent top-level "&&" separates conditions.
conditions :: Parser [Condition Span]
conditions = do
  first <- condition expressionPrecedence
  more <- consume TAndAnd
  if not more
    then pure [first]
    else do
      case first of
        CondExpr a (EBinary _ _ op _) | precedence op > limit ->
          reject "FE-SYN-4" a "parenthesize the expression preceding '&& let'"
        _ -> pure ()
      (first :) <$> separated1 TAndAnd (condition limit)
  where
    limit = precedence BAndAnd
    condition maximumPrecedence = located $ consume TLet >>= \case
      True -> do
        pats <- separated1 TOr patternExpr
        rhs <- expect TEq *> infixExpr ConditionHead limit
        pure (\a -> CondLet a pats rhs)
      False -> do
        test <- infixExpr ConditionHead maximumPrecedence
        pure (\a -> CondExpr a test)

-- Statements and patterns ----------------------------------------------------

block :: Parser (Block Span)
block = located $ do
  statements <- wrapped TLBrace TRBrace (manyUntil TRBrace statement)
  pure (\a -> Block a statements)

statement :: Parser (Statement Span)
statement = located $ do
  attrs <- attributes
  peek >>= \case
    TLet -> do
      pat <- expect TLet *> patternExpr
      ty <- following TColon typeExpr
      value <- expect TEq *> expression
      fallback <- following TElse block <* expect TSemicolon
      pure (\a -> SLet a attrs pat ty value fallback)
    TContinue -> do
      expect TContinue
      expect TSemicolon
      pure (\a -> SContinue a attrs)
    TReturn -> do
      value <- expect TReturn *> optionalValue
      pure (\a -> SReturn a attrs value)
    TBreak -> do
      value <- expect TBreak *> optionalValue
      pure (\a -> SBreak a attrs value)
    k | k `elem` [TConst, TType, TUse] -> do
      decl <- localItem attrs VisDefault
      pure (\a -> SItem a (decl a))
    _ -> do
      value <- expression
      terminated <- consume TSemicolon
      pure (\a -> SExpr a attrs value terminated)
  where
    optionalValue = consume TSemicolon >>= \case
      True -> pure Nothing
      False -> Just <$> expression <* expect TSemicolon

patternExpr :: Parser (Pattern Span)
patternExpr = located $ peek >>= \case
  TUnderscore -> PUnderscore <$ advance
  TTrue -> PTrue <$ advance
  TFalse -> PFalse <$ advance
  k | k == TLiteralNumber || k == TShortString -> do
    word <- tokText <$> current
    let build = if k == TLiteralNumber then PLiteral else PShortString
    (\a -> build a word) <$ literal
  k | k == TRef || k == TMut -> do
    mods <- modifiers
    name <- identifier
    pure (\a -> PIdentifier a mods name)
  k | startsPath k -> do
    path <- valuePath
    peek >>= \case
      TLBrace -> do
        params <- delimited TLBrace TRBrace patternField
        pure (\a -> PStruct a path params)
      TLParen -> do
        pat <- wrapped TLParen TRParen patternExpr
        pure (\a -> PEnum a path (Just pat))
      _ -> case pathSegments path of
        [_] -> pure (const (PPath path))
        _ -> pure (\a -> PEnum a path Nothing)
  TLParen -> do
    pats <- delimited TLParen TRParen patternExpr
    pure (\a -> PTuple a pats)
  TLBrack -> do
    pats <- delimited TLBrack TRBrack patternExpr
    pure (\a -> PFixedSizeArray a pats)
  _ -> unexpected "a pattern"

patternField :: Parser (PatternStructParam Span)
patternField = located $ consume TDotDot >>= \case
  True -> pure PSPTail
  False -> do
    mods <- modifiers
    name <- identifier
    following TColon patternExpr >>= \case
      Nothing -> pure (\a -> PSPIdentifier a mods name)
      Just pat -> pure (\a -> PSPWithPattern a mods name pat)
