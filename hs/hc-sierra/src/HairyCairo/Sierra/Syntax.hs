{-# LANGUAGE TemplateHaskell #-}

-- | The operation descriptions of @libfuncs/operations.sierra-ops@ as syntax trees. The format
-- is documented in @libfuncs/README.md@. The Rust backend reads the same file with its own
-- parser, so neither reader can hide a mistake of the other.
module HairyCairo.Sierra.Syntax
  ( Expr (..)
  , Mode (..)
  , Pattern (..)
  , Param (..)
  , Item (..)
  , Out (..)
  , Line (..)
  , Code (..)
  , Operation (..)
  , Stmt (..)
  , Procedure (..)
  , Descriptions (..)
  , parseDescriptions
  , extendDescriptions
  , descriptions
  , descriptionText
  ) where

import Data.Char (isAlpha, isAlphaNum, isDigit, isSpace)
import Data.List (isPrefixOf, stripPrefix)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import HairyCairo.Sierra.Embed (embedText)
import Numeric (readHex)

data Expr
  = Num !Integer
  | Str !String
  | Tag !String
  | Name !String
  | Call !String ![Expr]
  | Binary !String !Expr !Expr
  | Unary !Char !Expr
  | Index !Expr !Expr
  | List ![Expr]
  | Spread !Expr
  deriving stock (Eq, Show)

-- | How a template reads one argument cell.
data Mode = Deref | DerefOrImm | Buffer !Expr | DerefAll | RawAll
  deriving stock (Eq, Show)

data Pattern = Whole !(String, Mode) | Cells ![(String, Mode)]
  deriving stock (Eq, Show)

-- | A parameter, possibly one per list element, or a list of unnamed parameter types.
data Param = Param !(Maybe (String, Expr)) !Pattern !Expr | Params !Expr
  deriving stock (Eq, Show)

-- | Output cells, their type and their reference kind.
data Item = Item !(Maybe (String, Expr)) !Expr !Expr !Expr
  deriving stock (Eq, Show)

data Out = Out
  { outEach :: !(Maybe (String, Expr))
  , outLabel :: !String
  , outItems :: ![Item]
  , outAp :: ![Expr]
  , outCost :: ![Expr]
  , outNewVars :: !Expr
  }
  deriving stock (Eq, Show)

data Line
  = Let !String !Expr
  | Need !Expr !Expr
  | Only !Expr
  | In ![Param]
  | Fact ![Expr]
  | NoFallthrough
  | Branch !Out
  deriving stock (Eq, Show)

data Code
  = NoCode
  | Template !Expr ![Stmt]
  -- ^ Used when the condition holds. Otherwise the outputs reuse the argument cells.
  | Native !String ![Expr]
  deriving stock (Eq, Show)

data Operation = Operation
  { opParams :: ![(Char, String)]
  -- ^ @T@ype, @i@nteger, @f@unction or @*@ (the rest), with its name.
  , opLines :: ![Line]
  , opCode :: !Code
  }
  deriving stock (Eq, Show)

data Stmt
  = Bind ![String] !Expr
  | Temps ![String]
  | Store !String !Expr
  | StoreMaybe !String !Expr
  | Equal !Expr !Expr
  | QmEqual !Expr !Expr
  | Put !Expr ![Expr]
  | Get !Expr ![String]
  | IfNonZero !Expr !Expr
  | Goto !Expr
  | At !Expr
  | Fail
  | AddAp !Expr
  | EmitHint !String ![(String, Expr)] ![(String, Expr)]
  | When !Expr ![Stmt] ![Stmt]
  | Each !String !Expr ![Stmt]
  | Pad ![Stmt]
  | Do ![String] !String ![Expr]
  deriving stock (Eq, Show)

data Procedure = Procedure ![String] ![String] ![Stmt]
  deriving stock (Eq, Show)

data Descriptions = Descriptions
  { dsOperations :: !(Map String Operation)
  , dsExtensions :: !(Set String)
  -- ^ Operations outside the pinned inventory of supported ids.
  , dsFunctions :: !(Map String ([String], Expr))
  , dsProcedures :: !(Map String Procedure)
  , dsTags :: !(Map String Integer)
  }
  deriving stock (Eq, Show)

descriptionText :: String
descriptionText = $(embedText "../../libfuncs/operations.sierra-ops")

-- | The shipped descriptions. A syntax error is found by the first use and by the test suite.
descriptions :: Either String Descriptions
descriptions = parseDescriptions descriptionText

-- | The shipped descriptions with those of a text in place of or beside them.
extendDescriptions :: String -> Either String Descriptions
extendDescriptions text = do
  Descriptions ops exts fns procs tags <- parseDescriptions text
  Descriptions ops' exts' fns' procs' tags' <- descriptions
  pure (Descriptions (ops <> ops') (exts <> exts') (fns <> fns') (procs <> procs') (tags <> tags'))

parseDescriptions :: String -> Either String Descriptions
parseDescriptions text = do
  numbered <- expand (zip [1 ..] (map stripComment (lines text)))
  toks <- concat <$> traverse lexLine numbered
  topLevel (joinBrackets 0 toks) (Descriptions Map.empty Set.empty Map.empty Map.empty Map.empty)

stripComment :: String -> String
stripComment = reverse . dropWhile isSpace . reverse . takeWhile (/= '#')

-- Rows ------------------------------------------------------------------------------------------

-- | Repeats each @for ... in rows ... done@ block with every row's fields substituted.
expand :: [(Int, String)] -> Either String [(Int, String)]
expand [] = Right []
expand ((n, l) : rest)
  | "for " `isPrefixOf` l = do
      let (more, body0) = header l rest
          (before, rows) = breakOn " in" (l <> concatMap ((' ' :) . snd) more)
          names = drop 1 (words before)
          (body, after) = break ((== "done") . snd) body0
      fields <- traverse (row names) (split ';' rows)
      if null after || any (isPrefixOf "for " . snd) body then Left (located n "unterminated for") else do
        let copies = [(k, substitute env s) | env <- fields, (k, s) <- body]
        (copies <>) <$> expand (drop 1 after)
  | otherwise = ((n, l) :) <$> expand rest
  where
    header line ls
      | any (`elem` ["in", ";"]) (take 1 (reverse (words line))), next : ls' <- ls = let (a, b) = header (snd next) ls' in (next : a, b)
      | otherwise = ([], ls)
    breakOn pat s
      | Just r <- stripPrefix pat s, all isSpace (take 1 r) = ("", r)
      | c : cs <- s = let (a, b) = breakOn pat cs in (c : a, b)
      | otherwise = ("", "")
    row names s =
      let vs = columns s
       in if length vs == length names then Right (zip names vs) else Left (located n ("row does not match " <> unwords names <> ": " <> s))

split :: Char -> String -> [String]
split c s = case break (== c) s of
  (a, _ : b) -> a : split c b
  (a, []) -> [a]

columns :: String -> [String]
columns s = case dropWhile isSpace s of
  "" -> []
  '"' : r -> let (a, b) = break (== '"') r in a : columns (drop 1 b)
  r -> let (a, b) = break isSpace r in a : columns b

substitute :: [(String, String)] -> String -> String
substitute env s = case s of
  '{' : r | (k, '}' : r') <- break (== '}') r, Just v <- lookup k env -> v <> substitute env r'
  c : cs -> c : substitute env cs
  [] -> []

-- Tokens ----------------------------------------------------------------------------------------

-- | The flag records that no space precedes the token: @f(x)@ is a call and @f (x)@ is not.
data Token = Token !Int !Bool !Lexeme

data Lexeme = Word !String | Number !Integer | Quoted !String | TagName !String | Symbol !String | Newline
  deriving stock (Eq, Show)

located :: Int -> String -> String
located n msg = "operations.sierra-ops:" <> show n <> ": " <> msg

lexLine :: (Int, String) -> Either String [Token]
lexLine (n, line) = go False line
  where
    end = Token n False Newline
    go _ [] = Right [end]
    go glued s@(c : cs)
      | isSpace c = go False cs
      | '0' : 'x' : r <- s, [(v, r')] <- readHex r = add (Number v) r'
      | isDigit c = let (a, b) = span isDigit s in add (Number (read a)) b
      | isAlpha c || c == '_' = let (a, b) = span word s in add (Word a) b
      | c == '"' = let (a, b) = break (== '"') cs in add (Quoted a) (drop 1 b)
      | c == '$' = let (a, b) = span word cs in add (TagName a) b
      | c == '@' = let (a, b) = span word cs in add (Quoted ('@' : a)) b
      | op : _ <- [o | o <- symbols, o `isPrefixOf` s] = add (Symbol op) (drop (length op) s)
      | otherwise = Left (located n ("unexpected character " <> show c))
      where
        add t r = (Token n glued t :) <$> go True r
    word x = isAlphaNum x || x == '_'
    symbols = ["->", "=>", ":=", "?=", "==", "!=", "<=", ">=", "&&", "||"] <> map pure "+-*/%^<>()[],:;=!?~&"

-- | A line continues inside brackets.
joinBrackets :: Int -> [Token] -> [Token]
joinBrackets depth = \case
  t@(Token _ _ (Symbol s)) : ts
    | s `elem` ["(", "["] -> t : joinBrackets (depth + 1) ts
    | s `elem` [")", "]"] -> t : joinBrackets (depth - 1) ts
  Token _ _ Newline : ts | depth > 0 -> joinBrackets depth ts
  t : ts -> t : joinBrackets depth ts
  [] -> []

-- Grammar ---------------------------------------------------------------------------------------

newtype P a = P {runP :: [Token] -> Either String (a, [Token])}

instance Functor P where fmap f (P p) = P (\s -> (\(a, r) -> (f a, r)) <$> p s)

instance Applicative P where
  pure a = P (\s -> Right (a, s))
  P f <*> P p = P (\s -> f s >>= \(g, r) -> (\(a, r') -> (g a, r')) <$> p r)

instance Monad P where P p >>= f = P (\s -> p s >>= \(a, r) -> runP (f a) r)

failP :: String -> P a
failP msg = P $ \case
  Token n _ t : _ -> Left (located n (msg <> ", found " <> show t))
  [] -> Left (msg <> " at the end of the file")

peek :: P (Maybe (Bool, Lexeme))
peek = P $ \s -> Right (case s of Token _ g t : _ -> Just (g, t); [] -> Nothing, s)

peekLexeme :: P Lexeme
peekLexeme = maybe Newline snd <$> peek

advance :: P ()
advance = P (\s -> Right ((), drop 1 s))

accept :: Lexeme -> P Bool
accept t = peekLexeme >>= \u -> if t == u then True <$ advance else pure False

sym :: String -> P Bool
sym = accept . Symbol

expect :: Lexeme -> P ()
expect t = accept t >>= \ok -> if ok then pure () else failP ("expected " <> show t)

ident :: P String
ident = peekLexeme >>= \case
  Word w -> w <$ advance
  _ -> failP "expected a name"

sepBy1 :: P a -> P [a]
sepBy1 p = do
  a <- p
  more <- sym ","
  if more then (a :) <$> sepBy1 p else pure [a]

-- | Comma-separated items up to a closing symbol.
listUntil :: String -> P a -> P [a]
listUntil close p = sym close >>= \done -> if done then pure [] else sepBy1 p <* expect (Symbol close)

-- | Whether the logical line, or its current section, has ended.
sectionEnd :: P Bool
sectionEnd = (`elem` [Newline, Symbol ";", Symbol ","]) <$> peekLexeme

juxtaposed :: P [Expr]
juxtaposed = sectionEnd >>= \e -> if e then pure [] else (:) <$> expr <*> juxtaposed

expr, additive :: P Expr
expr = climb 0
additive = climb 3

climb :: Int -> P Expr
climb level
  | level > 5 = unary
  | otherwise = climb (level + 1) >>= loop
  where
    ops = [["||"], ["&&"], ["==", "!=", "<=", ">=", "<", ">"], ["+", "-"], ["*", "/", "%"], ["^"]] !! level
    loop a = peekLexeme >>= \case
      Symbol o | o `elem` ops -> do
        advance
        b <- climb (level + 1)
        loop (Binary o a b)
      _ -> pure a

unary :: P Expr
unary = peekLexeme >>= \case
  Symbol "-" -> advance >> Unary '-' <$> climb 5
  Symbol "!" -> advance >> Unary '!' <$> unary
  Symbol "*" -> advance >> Spread <$> unary
  _ -> primary >>= postfix
  where
    postfix e = peek >>= \case
      Just (True, Symbol "[") -> advance *> expr <* expect (Symbol "]") >>= postfix . Index e
      _ -> pure e

primary :: P Expr
primary = peekLexeme >>= \case
  Number n -> Num n <$ advance
  Quoted s -> Str s <$ advance
  TagName s -> Tag s <$ advance
  Symbol "(" -> advance *> expr <* expect (Symbol ")")
  Symbol "[" -> advance >> List <$> listUntil "]" expr
  Word w -> do
    advance
    peek >>= \case
      Just (True, Symbol "(") -> advance >> Call w <$> listUntil ")" expr
      _ -> pure (Name w)
  _ -> failP "expected an expression"

-- Declarations ------------------------------------------------------------------------------------

topLevel :: [Token] -> Descriptions -> Either String Descriptions
topLevel [] ds = Right ds
topLevel toks@(Token n _ t : rest) ds = case t of
  Newline -> topLevel rest ds
  Word "tag" -> do
    ((k, digits), r) <- runP ((,) <$> (advance *> ident) <*> numbers) toks
    topLevel r ds {dsTags = Map.insert k (foldr (\d acc -> acc * 2 ^ (32 :: Int) + d) 0 digits) (dsTags ds)}
  Word "fn" -> do
    ((k, ps, e), r) <- runP ((,,) <$> (advance *> ident) <*> optionalNames <* expect (Symbol "=") <*> expr) toks
    unique k (dsFunctions ds)
    topLevel r ds {dsFunctions = Map.insert k (ps, e) (dsFunctions ds)}
  Word "def" -> do
    ((k, p), r) <- runP procedure toks
    unique k (dsProcedures ds)
    topLevel r ds {dsProcedures = Map.insert k p (dsProcedures ds)}
  Word "extension" -> do
    (k, r) <- runP (advance *> ident) toks
    topLevel r ds {dsExtensions = Set.insert k (dsExtensions ds)}
  -- The compact variants belong to the Rust backend's optional off-chain profiles.
  Word "variant" -> do
    (_, r) <- runP (advance *> ident *> newlines *> operation) toks
    topLevel r ds
  Word "op" -> do
    ((k, o), r) <- runP operation toks
    unique k (dsOperations ds)
    topLevel r ds {dsOperations = Map.insert k o (dsOperations ds)}
  _ -> Left (located n ("unexpected " <> show t))
  where
    unique k m = if Map.member k m then Left (located n ("duplicate " <> k)) else Right ()
    numbers = peekLexeme >>= \case
      Number v -> advance >> (v :) <$> numbers
      _ -> pure []

newlines :: P ()
-- The end of the file also reads as a newline, so look at the token itself.
newlines = peek >>= \case
  Just (_, Newline) -> advance >> newlines
  _ -> pure ()

optionalNames :: P [String]
optionalNames = sym "(" >>= \open -> if open then listUntil ")" ident else pure []

procedure :: P (String, Procedure)
procedure = do
  advance
  k <- ident
  ps <- optionalNames
  arrow <- sym "->"
  outs <- if arrow then sepBy1 ident else pure []
  body <- statements
  expect (Word "end")
  pure (k, Procedure ps outs body)

operation :: P (String, Operation)
operation = do
  expect (Word "op")
  k <- ident
  expect (Symbol "(")
  ps <- listUntil ")" $ sym "&" >>= \isF -> if isF then ('f',) <$> ident else
    sym "*" >>= \rest -> if rest then ('*',) <$> ident else
      (\w -> (if take 1 w < "a" then 'T' else 'i', w)) <$> ident
  (ls, code) <- body
  pure (k, Operation ps ls code)
  where
    body = newlines >> peekLexeme >>= \case
      Word "code" -> do
        advance
        guarded <- accept (Word "if")
        cond <- if guarded then expr else pure (Binary "==" (Num 0) (Num 0))
        (\ss -> ([], Template cond ss)) <$> statements
      Word "native" -> advance >> (\n es -> ([], Native n es)) <$> ident <*> juxtaposed
      Word w | w `elem` ["let", "const", "need", "only", "in", "fact", "nofall", "out", "branch"] -> do
        advance
        l <- line w
        (ls, code) <- body
        pure (l : ls, code)
      _ -> pure ([], NoCode)
    line = \case
      "let" -> Let <$> ident <* expect (Symbol "=") <*> expr
      "const" -> Let <$> ident <* expect (Symbol "=") <*> expr
      "need" -> Need <$> expr <* expect (Symbol ",") <*> expr
      "only" -> Only <$> expr
      "in" -> In <$> sepBy1 param
      "fact" -> Fact <$> juxtaposed'
      "nofall" -> pure NoFallthrough
      "branch" -> Branch <$> (binder >>= out)
      _ -> Branch <$> out Nothing
    -- The first word names the fact.
    juxtaposed' = peekLexeme >>= \case
      Word w | w /= "if" -> advance >> (Str w :) <$> juxtaposed
      _ -> juxtaposed

-- | @each i list =>@
binder :: P (Maybe (String, Expr))
binder = accept (Word "each") >>= \case
  True -> Just <$> ((,) <$> ident <*> expr <* expect (Symbol "=>"))
  False -> pure Nothing

param :: P Param
param = sym "*" >>= \splat -> if splat then Params <$> expr else do
  b <- binder
  open <- sym "["
  p <- if open then Cells <$> listUntil "]" cell else Whole <$> cell
  expect (Symbol ":")
  Param b p <$> expr
  where
    cell = do
      w <- ident
      m <- peekLexeme >>= \case
        Symbol "?" -> DerefOrImm <$ advance
        Symbol "*" -> DerefAll <$ advance
        Symbol "~" -> RawAll <$ advance
        Symbol "+" -> advance >> Buffer <$> unary
        _ -> pure Deref
      pure (w, m)

out :: Maybe (String, Expr) -> P Out
out each = do
  lbl <- peekLexeme >>= \case
    Quoted ('@' : w) -> w <$ advance
    _ -> pure ""
  none <- sectionEnd
  items <- if none then pure [] else sepBy1 item
  attributes (Out each lbl items [Num 0] [Num 0] (Binary "!=" (Num 0) (Num 0)))
  where
    item = Item <$> binder <*> expr <* expect (Symbol ":") <*> expr <*> expr
    attributes o = sym ";" >>= \more -> if not more then pure o else ident >>= \case
      "ap" -> juxtaposed >>= \es -> attributes o {outAp = es}
      "cost" -> juxtaposed >>= \es -> attributes o {outCost = es}
      "newvars" -> juxtaposed >>= \es -> attributes o {outNewVars = case es of e : _ -> e; [] -> Binary "==" (Num 0) (Num 0)}
      w -> failP ("unknown attribute " <> w)

-- | Statements up to a word that cannot start one.
statements :: P [Stmt]
statements = newlines >> peekLexeme >>= \case
  Word w | w `elem` ["end", "else", "op", "fn", "def", "tag", "variant", "extension"] -> pure []
  Newline -> pure []
  Word w -> (:) <$> statement w <*> statements
  _ -> failP "expected a statement"

statement :: String -> P Stmt
statement w = case w of
  "let" -> advance >> bind
  "const" -> advance >> bind
  "put" -> advance >> Put <$> additive <*> sepBy1 additive
  "get" -> advance >> Get <$> additive <*> sepBy1 ident
  "ifnz" -> advance >> IfNonZero <$> additive <*> additive
  "goto" -> advance >> Goto <$> additive
  "at" -> advance >> At <$> additive
  "fail" -> Fail <$ advance
  "ap" -> advance >> AddAp <$> expr
  "hint" -> do
    advance
    k <- ident
    expect (Symbol "(")
    ins <- listUntil ")" named
    arrow <- sym "->"
    outs <- if arrow then sepBy1 named else pure []
    pure (EmitHint k ins outs)
  "when" -> do
    advance
    c <- expr
    yes <- statements
    other <- accept (Word "else")
    no <- if other then statements else pure []
    expect (Word "end")
    pure (When c yes no)
  "each" -> do
    advance
    k <- ident
    expect (Word "in")
    Each k <$> expr <*> statements <* expect (Word "end")
  "pad" -> advance >> Pad <$> statements <* expect (Word "end")
  "do" -> advance >> doCall []
  "qm31" -> advance >> QmEqual <$> additive <* expect (Symbol "==") <*> additive
  _ -> do
    targets <- sepBy1 additive
    peekLexeme >>= \case
      Symbol "==" | [a] <- targets -> advance >> Equal a <$> additive
      Symbol ":=" | [Name a] <- targets -> advance >> Store a <$> additive
      Symbol "?=" | [Name a] <- targets -> advance >> StoreMaybe a <$> additive
      Symbol "=" | Just names <- traverse (\case Name a -> Just a; _ -> Nothing) targets -> do
        advance
        peekLexeme >>= \case
          Word "tmp" -> Temps names <$ advance
          Word "do" -> advance >> doCall names
          _ -> failP "expected tmp or do"
      _ -> failP "malformed statement"
  where
    bind = Bind <$> (pure <$> ident) <* expect (Symbol "=") <*> expr
    named = (,) <$> ident <* expect (Symbol "=") <*> expr
    doCall outs = expr >>= \case
      Call k as -> pure (Do outs k as)
      _ -> failP "expected a call"
