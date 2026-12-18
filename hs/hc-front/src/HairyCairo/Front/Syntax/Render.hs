-- | One structural walk for Cairo source, canonical syntax dumps, and span
-- checking. Marks with no label are invisible in the §15.6 projection. They
-- still check containment, including spans of identifiers and path segments.
module HairyCairo.Front.Syntax.Render
  ( Doc (..)
  , document
  , expression
  , item
  , patternExpr
  , tokenTree
  ) where

import Data.List (intersperse)
import Data.String (IsString (..))
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Operator
import HairyCairo.Front.Syntax.Token

data Doc a
  = Empty
  | Cat (Doc a) (Doc a)
  | Punctuation Text
  | Terminal Text
  | Mark (Maybe a) Text (Doc a)
  | Line
  | Indent (Doc a)

instance Semigroup (Doc a) where
  Empty <> x = x
  x <> Empty = x
  x <> y = Cat x y

instance Monoid (Doc a) where
  mempty = Empty

instance IsString (Doc a) where
  fromString = Punctuation . T.pack

node :: a -> Text -> Doc a -> Doc a
node a = Mark (Just a)

range :: a -> Doc a -> Doc a
range a = node a ""

group :: Text -> Doc a -> Doc a
group = Mark Nothing

spelling :: TokenKind -> Doc a
spelling = Terminal . tokenKindText

ident :: Ident a -> Doc a
ident (Ident a name) = range a (Terminal name)

joinDocs :: Doc a -> [Doc a] -> Doc a
joinDocs sep = mconcat . intersperse sep

comma :: (b -> Doc a) -> [b] -> Doc a
comma f = joinDocs ", " . map f

braced :: [Doc a] -> Doc a
braced [] = "{}"
braced body = "{" <> Indent (Line <> joinDocs Line body) <> Line <> "}"

bodyOrSemi :: (b -> Doc a) -> Maybe [b] -> Doc a
bodyOrSemi f = maybe ";" (\xs -> " " <> braced (map f xs))

parens, brackets, angles :: Doc a -> Doc a
parens x = "(" <> x <> ")"
brackets x = "[" <> x <> "]"
angles x = "<" <> x <> ">"

opt :: Doc a -> Maybe (Expr a) -> Doc a
opt sep = foldMap ((sep <>) . expression)

flag :: Bool -> Doc a -> Doc a
flag enabled x = if enabled then x else mempty

tuple :: [Expr a] -> Doc a
tuple [x] = parens (expression x <> ",")
tuple xs = parens (comma expression xs)

-- Declarations ----------------------------------------------------------------

document :: SyntaxFile a -> Doc a
document (SyntaxFile a items) = node a "SyntaxFile" (joinDocs (Line <> Line) (map item items))

visibility :: Visibility -> Doc a
visibility = \case
  VisDefault -> mempty
  VisPub -> "pub "
  VisPubIn name -> "pub" <> parens (Terminal name) <> " "

attributes :: [Attribute a] -> Doc a
attributes = foldMap attribute
  where
    attribute (Attribute a p args) =
      node a "Attribute" ("#" <> brackets (path p <> foldMap arguments args)) <> Line

item :: Item a -> Doc a
item declaration = case declaration of
  ItemConst a attrs vis name ty value ->
    header a "ItemConstant" attrs vis "const " name $ ": " <> expression ty <> " = " <> expression value <> ";"
  ItemModule a attrs vis name items ->
    header a "ItemModule" attrs vis "mod " name $ bodyOrSemi item items
  ItemUse a attrs vis dollar tree -> node a "ItemUse" $
    attributes attrs <> visibility vis <> "use " <> flag dollar "$" <> usePath tree <> ";"
  ItemFunction a attrs vis fn body -> node a "FunctionWithBody" $
    attributes attrs <> visibility vis <> function fn <> " " <> block body
  ItemExternFunction a attrs vis fn -> node a "ItemExternFunction" $
    attributes attrs <> visibility vis <> "extern " <> function fn <> ";"
  ItemExternType a attrs vis name ps ->
    header a "ItemExternType" attrs vis "extern type " name $ generics ps <> ";"
  ItemTrait a attrs vis name ps body ->
    header a "ItemTrait" attrs vis "trait " name $ generics ps <> bodyOrSemi traitItem body
  ItemImpl a attrs vis name ps p body ->
    header a "ItemImpl" attrs vis "impl " name $ generics ps <> " of " <> path p <> bodyOrSemi item body
  ItemImplAlias a attrs vis name ps p ->
    header a "ItemImplAlias" attrs vis "impl " name $ generics ps <> " = " <> path p <> ";"
  ItemStruct a attrs vis name ps members ->
    header a "ItemStruct" attrs vis "struct " name $ generics ps <> " " <> braced (map member members)
  ItemEnum a attrs vis name ps variants ->
    header a "ItemEnum" attrs vis "enum " name $ generics ps <> " " <> braced (map variant variants)
  ItemTypeAlias a attrs vis name ps ty ->
    header a "ItemTypeAlias" attrs vis "type " name $ generics ps <> " = " <> expression ty <> ";"
  ItemInlineMacro a attrs p tree -> node a "ItemInlineMacro" $
    attributes attrs <> path p <> "!" <> tokenTree tree <> ";"
  ItemMacroDeclaration a attrs vis name rules ->
    header a "ItemMacroDeclaration" attrs vis "macro " name $ " " <> braced (map macroRule rules)
  where
    header a label attrs vis keyword name body = node a label $
      attributes attrs <> visibility vis <> keyword <> ident name <> body
    member (Member a attrs vis name ty) = node a "Member" $
      attributes attrs <> visibility vis <> ident name <> ": " <> expression ty <> ","
    variant (Variant a attrs name ty) = node a "Variant" $
      attributes attrs <> ident name <> opt ": " ty <> ","

usePath :: UsePath a -> Doc a
usePath = \case
  UseLeaf a name alias -> node a "UsePathLeaf" (ident name <> foldMap ((" as " <>) . ident) alias)
  UseSingle a name child -> node a "UsePathSingle" (ident name <> "::" <> usePath child)
  UseMulti a paths -> node a "UsePathMulti" ("{" <> comma usePath paths <> "}")
  UseStar a -> node a "UsePathStar" "*"

traitItem :: TraitItem a -> Doc a
traitItem = \case
  TraitFunction a attrs fn body -> node a "TraitItemFunction" $
    attributes attrs <> function fn <> maybe ";" ((" " <>) . block) body
  TraitType a attrs name ps -> node a "TraitItemType" $
    attributes attrs <> "type " <> ident name <> generics ps <> ";"
  TraitConst a attrs name ty -> node a "TraitItemConstant" $
    attributes attrs <> "const " <> ident name <> ": " <> expression ty <> ";"
  TraitImpl a attrs name p -> node a "TraitItemImpl" $
    attributes attrs <> "impl " <> ident name <> ": " <> path p <> ";"

function :: FunctionDecl a -> Doc a
function (FunctionDecl a constant name ps params result implicits noPanic) = node a "FunctionDeclaration" $
  flag constant "const " <> "fn " <> ident name <> generics ps <> parens (comma param params)
    <> opt " -> " result <> foldMap ((" implicits" <>) . parens . comma path) implicits
    <> flag noPanic " nopanic"

param :: Param a -> Doc a
param (Param a mods name ty) = node a "Param" (modifiers mods <> ident name <> opt ": " ty)

modifiers :: [Modifier] -> Doc a
modifiers = foldMap $ \case
  ModRef -> "ref "
  ModMut -> "mut "

path :: Path a -> Doc a
path (Path a dollar segments) = node a "ExprPath" $
  flag dollar "$" <> joinDocs "::" (map segment segments)
  where
    segment (Segment s name args) = range s (ident name <> foldMap genericArgs args)
    genericArgs (GenericArgs turbo args) =
      flag turbo "::" <> group "GenericArgs" (angles (comma genericArg args))
    genericArg = \case
      GenericArgNamed s name ty -> node s "GenericArgNamed" (ident name <> ": " <> expression ty)
      GenericArgUnnamed s ty -> node s "GenericArgUnnamed" (expression ty)

generics :: Maybe [GenericParam a] -> Doc a
generics = foldMap (angles . comma generic)
  where
    generic = \case
      GPType a name -> node a "GenericParamType" (ident name)
      GPConst a name ty -> node a "GenericParamConst" ("const " <> ident name <> ": " <> expression ty)
      GPImplNamed a name p cs -> node a "GenericParamImplNamed" $
        "impl " <> ident name <> ": " <> path p <> constraints cs
      GPImplAnonymous a p cs -> node a "GenericParamImplAnonymous" ("+" <> path p <> constraints cs)
      GPNegativeImpl a p -> node a "GenericParamNegativeImpl" ("-" <> path p)
    constraints = foldMap (brackets . comma constraint)
    constraint (AssocConstraint a name ty) = node a "AssociatedItemConstraint" (ident name <> ": " <> expression ty)

-- Expressions and patterns ----------------------------------------------------

expression :: Expr a -> Doc a
expression = \case
  EPath p -> path p
  ELiteral a word -> range a (Terminal word)
  EShortString a word -> range a (Terminal word)
  EString a word -> range a (Terminal word)
  ETrue a -> range a (spelling TTrue)
  EFalse a -> range a (spelling TFalse)
  EParenthesized a e -> node a "ExprParenthesized" (parens (expression e))
  EUnary a op e -> node a "ExprUnary" (spelling (unaryKind op) <> expression e)
  EBinary a left op right -> node a "ExprBinary" $
    expression left <> space <> spelling (binaryKind op) <> space <> expression right
    where space = flag (op /= BDot) " "
  ETuple a es -> node a "ExprListParenthesized" (tuple es)
  EFunctionCall a p args -> node a "ExprFunctionCall" (path p <> arguments args)
  EStructCtor a p fields -> node a "ExprStructCtorCall" (path p <> " { " <> comma field fields <> " }")
  EBlock body -> block body
  EMatch a value arms -> node a "ExprMatch" ("match " <> expression value <> " " <> braced (map arm arms))
  EIf e -> ifExpr e
  ELoop a body -> node a "ExprLoop" ("loop " <> block body)
  EWhile a tests body -> node a "ExprWhile" ("while " <> conditions tests <> " " <> block body)
  EFor a pat iterable body -> node a "ExprFor" $
    "for " <> patternExpr pat <> " " <> Terminal "in" <> " " <> expression iterable <> " " <> block body
  EClosure a ps result noPanic e -> node a "ExprClosure" $
    "|" <> comma param ps <> "|" <> opt " -> " result <> flag noPanic " nopanic" <> " " <> expression e
  EErrorPropagate a e -> node a "ExprErrorPropagate" (expression e <> "?")
  EIndexed a value index -> node a "ExprIndexed" (expression value <> brackets (expression index))
  EInlineMacro a p tree -> node a "ExprInlineMacro" (path p <> "!" <> tokenTree tree)
  EFixedSizeArray a es size -> node a "ExprFixedSizeArray" $
    brackets (comma expression es <> foldMap (group "FixedSizeArraySize" . ("; " <>) . expression) size)
  EUnderscore a -> range a (spelling TUnderscore)
  where
    field = \case
      StructArgSingle a name value -> node a "StructArgSingle" (ident name <> opt ": " value)
      StructArgTail a value -> node a "StructArgTail" (".." <> expression value)
    arm (MatchArm a pats e) = node a "MatchArm" (patterns pats <> " => " <> expression e <> ",")

arguments :: [Arg a] -> Doc a
arguments = parens . comma argument
  where
    argument (Arg a mods clause) = node a "Arg" $ modifiers mods <> case clause of
      ArgUnnamed e -> group "ArgClauseUnnamed" (expression e)
      ArgNamed b name e -> node b "ArgClauseNamed" (ident name <> ": " <> expression e)
      ArgFieldInitShorthand b name -> node b "ArgClauseFieldInitShorthand" (":" <> ident name)

ifExpr :: IfExpr a -> Doc a
ifExpr (IfExpr a tests yes no) = node a "ExprIf" $
  "if " <> conditions tests <> " " <> block yes <> foldMap alternative no
  where
    alternative = \case
      ElseBlock b body -> node b "ElseClause" (" else " <> block body)
      ElseIf b other -> node b "ElseClause" (" else " <> ifExpr other)

conditions :: [Condition a] -> Doc a
conditions = joinDocs " && " . map condition
  where
    condition = \case
      CondExpr a e -> node a "ConditionExpr" (expression e)
      CondLet a pats e -> node a "ConditionLet" ("let " <> patterns pats <> " = " <> expression e)

block :: Block a -> Doc a
block (Block a statements) = node a "ExprBlock" (braced (map statement statements))

statement :: Statement a -> Doc a
statement = \case
  SLet a attrs pat ty value fallback -> node a "StatementLet" $
    attributes attrs <> "let " <> patternExpr pat <> opt ": " ty <> " = " <> expression value
      <> foldMap ((" else " <>) . block) fallback <> ";"
  SExpr a attrs e terminated -> node a "StatementExpr" (attributes attrs <> expression e <> flag terminated ";")
  SContinue a attrs -> node a "StatementContinue" (attributes attrs <> "continue;")
  SReturn a attrs e -> node a "StatementReturn" (attributes attrs <> "return" <> opt " " e <> ";")
  SBreak a attrs e -> node a "StatementBreak" (attributes attrs <> "break" <> opt " " e <> ";")
  SItem a decl -> node a "StatementItem" (item decl)

patterns :: [Pattern a] -> Doc a
patterns = joinDocs " | " . map patternExpr

patternExpr :: Pattern a -> Doc a
patternExpr = \case
  PUnderscore a -> range a (spelling TUnderscore)
  PLiteral a word -> range a (Terminal word)
  PFalse a -> range a (spelling TFalse)
  PTrue a -> range a (spelling TTrue)
  PShortString a word -> range a (Terminal word)
  PIdentifier a mods name -> node a "PatternIdentifier" (modifiers mods <> ident name)
  PStruct a p fields -> node a "PatternStruct" (path p <> " { " <> comma field fields <> " }")
  PTuple a pats -> node a "PatternTuple" (parens (comma patternExpr pats))
  PEnum a p child -> node a "PatternEnum" (path p <> foldMap (parens . patternExpr) child)
  PFixedSizeArray a pats -> node a "PatternFixedSizeArray" (brackets (comma patternExpr pats))
  PPath p -> path p
  where
    field = \case
      PSPIdentifier a mods name -> node a "PatternIdentifier" (modifiers mods <> ident name)
      PSPWithPattern a mods name pat -> node a "PatternStructParamWithExpr" $
        modifiers mods <> ident name <> ": " <> patternExpr pat
      PSPTail a -> range a ".."

-- Macro tokens ---------------------------------------------------------------

wrapped :: Text -> Delim -> [Doc a] -> Doc a
wrapped suffix delim children = case delim of
  DParen -> group ("Parenthesized" <> suffix) (parens contents)
  DBrace -> group ("Braced" <> suffix) ("{" <> contents <> "}")
  DBrack -> group ("Bracketed" <> suffix) (brackets contents)
  where
    -- Distinct tokens must never fuse into a new operator or a line comment.
    contents = joinDocs " " children

leaf :: a -> TokenKind -> Text -> Doc a
leaf a k word = node a "TokenTreeLeaf" $
  if k `elem` [TIdentifier, TLiteralNumber, TShortString, TString, TTrue, TFalse, TUnderscore]
    then Terminal word
    else Punctuation word

tokenTree :: TokenTree a -> Doc a
tokenTree = \case
  TTLeaf a k word -> leaf a k word
  TTNode a delim children -> range a (wrapped "TokenTree" delim (map tokenTree children))

macroRule :: MacroRule a -> Doc a
macroRule (MacroRule a (delim, lhs) rhs) = node a "MacroRule" $
  wrapped "Macro" delim (map element lhs) <> " => " <> wrapped "Macro" DBrace (map element rhs) <> ";"
  where
    element = \case
      METoken b k word -> leaf b k word
      MEParam b name kind -> node b "MacroParam" ("$" <> ident name <> foldMap paramKind kind)
      MESubtree b d children -> range b (wrapped "Macro" d (map element children))
      MERepetition b children sep op -> node b "MacroRepetition" $
        "$" <> parens (joinDocs " " (map element children)) <> flag sep "," <> repeatOp op
    paramKind ParamIdent = ":" <> Terminal "ident"
    paramKind ParamExpr = ":" <> Terminal "expr"
    repeatOp RepOptional = "?"
    repeatOp RepOneOrMore = "+"
    repeatOp RepZeroOrMore = "*"
