-- | The Cairo abstract syntax tree (docs/spec/15-front-end.md §15.2). It keeps every distinction
-- upstream's green tree makes (@cairo-lang-syntax-2.19.6/src/node/ast.rs@, cited, not copied)
-- and drops trivia and separators. Every node carries an annotation @a@: the parser produces
-- 'Span's; @() <$ t@ erases them (INV-SYN-2 compares trees that way).
--
-- Types are expressions, as upstream has them: a type is an 'Expr' built from paths, tuples,
-- fixed-size arrays, @\@T@, @&T@ and @_@.
module HairyCairo.Front.Syntax
  ( -- * Files
    SyntaxFile (..)
  , Span (..)
    -- * Names and paths
  , Ident (..)
  , Path (..)
  , Segment (..)
  , GenericArgs (..)
  , GenericArg (..)
  , pathIdents
    -- * Items
  , Visibility (..)
  , Attribute (..)
  , Item (..)
  , FunctionDecl (..)
  , Param (..)
  , Modifier (..)
  , Member (..)
  , Variant (..)
  , GenericParam (..)
  , AssocConstraint (..)
  , TraitItem (..)
  , UsePath (..)
    -- * Expressions
  , Expr (..)
  , UnaryOp (..)
  , BinaryOp (..)
  , Arg (..)
  , ArgClause (..)
  , StructArg (..)
  , Block (..)
  , IfExpr (..)
  , ElseClause (..)
  , Condition (..)
  , MatchArm (..)
  , Statement (..)
    -- * Patterns
  , Pattern (..)
  , PatternStructParam (..)
    -- * Macros
  , Delim (..)
  , TokenTree (..)
  , MacroRule (..)
  , MacroElement (..)
  , MacroParamKind (..)
  , RepetitionOp (..)
    -- * Annotations
  , exprAnn
  , patternAnn
  , itemAnn
  ) where

import Data.Text (Text)
import HairyCairo.Front.Syntax.Token (Span (..), TokenKind)

-- | A parsed file: its module items.
data SyntaxFile a = SyntaxFile {fileAnn :: a, fileItems :: [Item a]}
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | An identifier (never a keyword, never @_@).
data Ident a = Ident {identAnn :: a, identText :: Text}
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | A path @$?a::b::<T>::c@. 'pathDollar' marks a macro placeholder (@$crate::x@).
data Path a = Path {pathAnn :: a, pathDollar :: Bool, pathSegments :: [Segment a]}
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | One path segment, with generic arguments if written.
data Segment a = Segment {segAnn :: a, segName :: Ident a, segGenerics :: Maybe (GenericArgs a)}
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @::<..>@ ('gaTurbofish' true) or @<..>@ (type position only).
data GenericArgs a = GenericArgs {gaTurbofish :: Bool, gaArgs :: [GenericArg a]}
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | A generic argument: a type or value expression, optionally named (@T: u8@).
data GenericArg a
  = GenericArgUnnamed a (Expr a)
  | GenericArgNamed a (Ident a) (Expr a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | The identifiers of a path's segments.
pathIdents :: Path a -> [Text]
pathIdents = map (identText . segName) . pathSegments

-- | Item visibility: default, @pub@, or @pub(arg)@ (e.g. @pub(crate)@).
data Visibility = VisDefault | VisPub | VisPubIn Text
  deriving stock (Eq, Show)

-- | @#[path(args)]@; 'attrArgs' is 'Nothing' without parentheses.
data Attribute a = Attribute {attrAnn :: a, attrPath :: Path a, attrArgs :: Maybe [Arg a]}
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Module items; impl bodies use the subset upstream's @ImplItem@ allows.
data Item a
  = ItemConst a [Attribute a] Visibility (Ident a) (Expr a) (Expr a)
  | -- | 'Nothing': @mod m;@ (file module); 'Just': inline body.
    ItemModule a [Attribute a] Visibility (Ident a) (Maybe [Item a])
  | -- | The 'Bool' is a leading @$@ (@use $crate::...@ in macro expansions).
    ItemUse a [Attribute a] Visibility Bool (UsePath a)
  | ItemFunction a [Attribute a] Visibility (FunctionDecl a) (Block a)
  | ItemExternFunction a [Attribute a] Visibility (FunctionDecl a)
  | ItemExternType a [Attribute a] Visibility (Ident a) (Maybe [GenericParam a])
  | -- | 'Nothing' body: @trait T;@.
    ItemTrait a [Attribute a] Visibility (Ident a) (Maybe [GenericParam a]) (Maybe [TraitItem a])
  | -- | @impl I of Trait<..> { .. }@; 'Nothing' body: @impl I of T;@.
    ItemImpl a [Attribute a] Visibility (Ident a) (Maybe [GenericParam a]) (Path a) (Maybe [Item a])
  | ItemImplAlias a [Attribute a] Visibility (Ident a) (Maybe [GenericParam a]) (Path a)
  | ItemStruct a [Attribute a] Visibility (Ident a) (Maybe [GenericParam a]) [Member a]
  | ItemEnum a [Attribute a] Visibility (Ident a) (Maybe [GenericParam a]) [Variant a]
  | ItemTypeAlias a [Attribute a] Visibility (Ident a) (Maybe [GenericParam a]) (Expr a)
  | ItemInlineMacro a [Attribute a] (Path a) (TokenTree a)
  | ItemMacroDeclaration a [Attribute a] Visibility (Ident a) [MacroRule a]
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | A function header: @const? fn name<..>(params) -> ret implicits(..) nopanic@.
data FunctionDecl a = FunctionDecl
  { fnAnn :: a
  , fnConst :: Bool
  , fnName :: Ident a
  , fnGenerics :: Maybe [GenericParam a]
  , fnParams :: [Param a]
  , fnReturn :: Maybe (Expr a)
  , fnImplicits :: Maybe [Path a]
  , fnNoPanic :: Bool
  }
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | A parameter; the type is optional only for closure parameters.
data Param a = Param a [Modifier] (Ident a) (Maybe (Expr a))
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @ref@ or @mut@.
data Modifier = ModRef | ModMut
  deriving stock (Eq, Show)

-- | A struct member.
data Member a = Member a [Attribute a] Visibility (Ident a) (Expr a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | An enum variant; no type means unit.
data Variant a = Variant a [Attribute a] (Ident a) (Maybe (Expr a))
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Generic parameters.
data GenericParam a
  = GPType a (Ident a)
  | GPConst a (Ident a) (Expr a)
  | GPImplNamed a (Ident a) (Path a) (Maybe [AssocConstraint a])
  | GPImplAnonymous a (Path a) (Maybe [AssocConstraint a])
  | GPNegativeImpl a (Path a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @[Assoc: T]@ on an impl generic parameter.
data AssocConstraint a = AssocConstraint a (Ident a) (Expr a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Trait items.
data TraitItem a
  = TraitFunction a [Attribute a] (FunctionDecl a) (Maybe (Block a))
  | TraitType a [Attribute a] (Ident a) (Maybe [GenericParam a])
  | TraitConst a [Attribute a] (Ident a) (Expr a)
  | TraitImpl a [Attribute a] (Ident a) (Path a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @use@ trees.
data UsePath a
  = UseLeaf a (Ident a) (Maybe (Ident a))
  | UseSingle a (Ident a) (UsePath a)
  | UseMulti a [UsePath a]
  | UseStar a
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Expressions (and types).
data Expr a
  = EPath (Path a)
  | -- | Number literal, exact text (radix prefix, digits, @_suffix@).
    ELiteral a Text
  | -- | Short string, exact text including quotes and suffix.
    EShortString a Text
  | -- | String literal, exact text including quotes.
    EString a Text
  | EFalse a
  | ETrue a
  | EParenthesized a (Expr a)
  | EUnary a UnaryOp (Expr a)
  | -- | Binary operators, member access (@.@) and assignments.
    EBinary a (Expr a) BinaryOp (Expr a)
  | -- | Tuples (and tuple types); a 1-tuple prints as @(x,)@.
    ETuple a [Expr a]
  | EFunctionCall a (Path a) [Arg a]
  | EStructCtor a (Path a) [StructArg a]
  | EBlock (Block a)
  | EMatch a (Expr a) [MatchArm a]
  | EIf (IfExpr a)
  | ELoop a (Block a)
  | EWhile a [Condition a] (Block a)
  | EFor a (Pattern a) (Expr a) (Block a)
  | -- | Closure: parameters, return type, @nopanic@, body (a block if either of those is set).
    EClosure a [Param a] (Maybe (Expr a)) Bool (Expr a)
  | EErrorPropagate a (Expr a)
  | EIndexed a (Expr a) (Expr a)
  | EInlineMacro a (Path a) (TokenTree a)
  | -- | @[a, b]@ or @[a; n]@ (and @[T; N]@ types).
    EFixedSizeArray a [Expr a] (Maybe (Expr a))
  | EUnderscore a
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Prefix operators.
data UnaryOp = UNot | UBitNot | UMinus | UAt | UDesnap | URef
  deriving stock (Eq, Show, Enum, Bounded)

-- | Infix operators, including member access and compound assignment.
data BinaryOp
  = BDot
  | BMul
  | BMulEq
  | BDiv
  | BDivEq
  | BMod
  | BModEq
  | BPlus
  | BPlusEq
  | BMinus
  | BMinusEq
  | BEqEq
  | BNeq
  | BEq
  | BAnd
  | BAndAnd
  | BOr
  | BOrOr
  | BXor
  | BLE
  | BGE
  | BLT
  | BGT
  | BDotDot
  | BDotDotEq
  deriving stock (Eq, Show, Enum, Bounded)

-- | A call argument with its modifiers (@ref x@).
data Arg a = Arg a [Modifier] (ArgClause a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @e@, @name: e@ or @:name@.
data ArgClause a
  = ArgUnnamed (Expr a)
  | ArgNamed a (Ident a) (Expr a)
  | ArgFieldInitShorthand a (Ident a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Struct constructor arguments: @x@, @x: e@, @..base@.
data StructArg a
  = StructArgSingle a (Ident a) (Maybe (Expr a))
  | StructArgTail a (Expr a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @{ statements }@.
data Block a = Block a [Statement a]
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @if conditions { .. } else ..@.
data IfExpr a = IfExpr a [Condition a] (Block a) (Maybe (ElseClause a))
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @else { .. }@ or @else if ..@.
data ElseClause a = ElseBlock a (Block a) | ElseIf a (IfExpr a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | One @&&@-separated condition of @if@ / @while@.
data Condition a
  = CondExpr a (Expr a)
  | -- | @let p1 | p2 = e@.
    CondLet a [Pattern a] (Expr a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @p1 | p2 => e@.
data MatchArm a = MatchArm a [Pattern a] (Expr a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Statements.
data Statement a
  = -- | @let p: T = e else { .. };@
    SLet a [Attribute a] (Pattern a) (Maybe (Expr a)) (Expr a) (Maybe (Block a))
  | -- | Expression statement; the 'Bool' is a trailing @;@.
    SExpr a [Attribute a] (Expr a) Bool
  | SContinue a [Attribute a]
  | SReturn a [Attribute a] (Maybe (Expr a))
  | SBreak a [Attribute a] (Maybe (Expr a))
  | -- | @const@, @use@ or @type@ item in a block.
    SItem a (Item a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Patterns.
data Pattern a
  = PUnderscore a
  | PLiteral a Text
  | PFalse a
  | PTrue a
  | PShortString a Text
  | -- | Identifier pattern with modifiers (@ref x@, @mut x@); a bare @x@ is a 'PPath'.
    PIdentifier a [Modifier] (Ident a)
  | PStruct a (Path a) [PatternStructParam a]
  | PTuple a [Pattern a]
  | -- | @A::B(p)@; a multi-segment path without parentheses has 'Nothing'.
    PEnum a (Path a) (Maybe (Pattern a))
  | PFixedSizeArray a [Pattern a]
  | -- | A single-segment path: a binding or a unit variant, decided by resolution.
    PPath (Path a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Struct pattern fields: @x@, @ref x@, @x: p@, @..@.
data PatternStructParam a
  = PSPIdentifier a [Modifier] (Ident a)
  | PSPWithPattern a [Modifier] (Ident a) (Pattern a)
  | PSPTail a
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Bracket kinds of token trees and macro rules.
data Delim = DParen | DBrace | DBrack
  deriving stock (Eq, Show)

-- | Inline macro arguments, kept as tokens (expansion parses them).
data TokenTree a
  = TTLeaf a TokenKind Text
  | TTNode a Delim [TokenTree a]
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @(pattern) => { expansion };@
data MacroRule a = MacroRule a (Delim, [MacroElement a]) [MacroElement a]
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | Elements of macro rule patterns and expansions.
data MacroElement a
  = METoken a TokenKind Text
  | MEParam a (Ident a) (Maybe MacroParamKind)
  | MESubtree a Delim [MacroElement a]
  | -- | @$( .. ) sep? op@; the 'Bool' is a @,@ separator.
    MERepetition a [MacroElement a] Bool RepetitionOp
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | @$x: ident@ or @$x: expr@.
data MacroParamKind = ParamIdent | ParamExpr
  deriving stock (Eq, Show)

-- | @?@, @+@, @*@.
data RepetitionOp = RepOptional | RepOneOrMore | RepZeroOrMore
  deriving stock (Eq, Show)

-- | An expression's annotation.
exprAnn :: Expr a -> a
exprAnn = \case
  EPath p -> pathAnn p
  ELiteral a _ -> a
  EShortString a _ -> a
  EString a _ -> a
  EFalse a -> a
  ETrue a -> a
  EParenthesized a _ -> a
  EUnary a _ _ -> a
  EBinary a _ _ _ -> a
  ETuple a _ -> a
  EFunctionCall a _ _ -> a
  EStructCtor a _ _ -> a
  EBlock (Block a _) -> a
  EMatch a _ _ -> a
  EIf (IfExpr a _ _ _) -> a
  ELoop a _ -> a
  EWhile a _ _ -> a
  EFor a _ _ _ -> a
  EClosure a _ _ _ _ -> a
  EErrorPropagate a _ -> a
  EIndexed a _ _ -> a
  EInlineMacro a _ _ -> a
  EFixedSizeArray a _ _ -> a
  EUnderscore a -> a

-- | A pattern's annotation.
patternAnn :: Pattern a -> a
patternAnn = \case
  PUnderscore a -> a
  PLiteral a _ -> a
  PFalse a -> a
  PTrue a -> a
  PShortString a _ -> a
  PIdentifier a _ _ -> a
  PStruct a _ _ -> a
  PTuple a _ -> a
  PEnum a _ _ -> a
  PFixedSizeArray a _ -> a
  PPath p -> pathAnn p

-- | An item's annotation.
itemAnn :: Item a -> a
itemAnn = \case
  ItemConst a _ _ _ _ _ -> a
  ItemModule a _ _ _ _ -> a
  ItemUse a _ _ _ _ -> a
  ItemFunction a _ _ _ _ -> a
  ItemExternFunction a _ _ _ -> a
  ItemExternType a _ _ _ _ -> a
  ItemTrait a _ _ _ _ _ -> a
  ItemImpl a _ _ _ _ _ _ -> a
  ItemImplAlias a _ _ _ _ _ -> a
  ItemStruct a _ _ _ _ _ -> a
  ItemEnum a _ _ _ _ _ -> a
  ItemTypeAlias a _ _ _ _ _ -> a
  ItemInlineMacro a _ _ _ -> a
  ItemMacroDeclaration a _ _ _ _ -> a
