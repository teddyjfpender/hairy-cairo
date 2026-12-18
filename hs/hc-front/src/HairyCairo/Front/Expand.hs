-- | Expand a Cairo crate before type checking (§15.1). Declarations are
-- indexed first so imported macros and forward references are order-independent.
module HairyCairo.Front.Expand (expand, expandWith) where

import Control.Monad (when)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Attributes (enabled)
import HairyCairo.Front.Expand.Builtin (builtin)
import HairyCairo.Front.Expand.Construct (Expansion, decimal, invalid, unsupported)
import HairyCairo.Front.Expand.Hygiene (patternNames)
import HairyCairo.Front.Expand.Macros
import HairyCairo.Front.Parser (parseExprTokens, parseStatementTokens, treeTokens)
import HairyCairo.Front.Resolve (cratePrefix)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate

data Context = Context
  { source :: Maybe Text
  , prefix :: Text
  , active :: [([Text], TokenTree ())]
  , registry :: Macros
  , scope :: [Text]
  , locals :: Set Text
  , metered :: Bool
  }

expand :: Crate Span -> Expansion (Crate Span)
expand = expandWith True

expandWith :: Bool -> Crate Span -> Expansion (Crate Span)
expandWith gas crate = do
  (macros, prepared) <- prepare gas crate
  expandConfigured gas macros prepared

expandConfigured :: Bool -> Macros -> Crate Span -> Expansion (Crate Span)
expandConfigured gas macros crate = do
  root <- expandFile [] (crateFile crate)
  modules <- Map.traverseWithKey expandModule (crateModules crate)
  dependencies <- traverse (expandConfigured gas macros) (crateDependencies crate)
  pure crate {crateFile = root, crateModules = modules, crateDependencies = dependencies}
  where
    expandModule key (file, syntax) = (file,) <$> expandFile key syntax
    expandFile key (SyntaxFile a items) = do
      let text = Map.lookup key (crateSources crate)
          ctx = Context text (generatedPrefix macros) [] macros (cratePrefix crate ++ key) Set.empty gas
      SyntaxFile a <$> moduleItems ctx items

moduleItems :: Context -> [Item Span] -> Expansion [Item Span]
moduleItems ctx = traverse (expandItem (walk ctx))

withLocals :: Context -> Set Text -> Context
withLocals ctx names = ctx {locals = locals ctx <> names}

parameters :: [Param a] -> Set Text
parameters ps = Set.fromList [identText name | Param _ _ name _ <- ps]

descend :: Context -> Span -> Path Span -> TokenTree Span -> Expansion Context
descend ctx site path tree = do
  let key = (pathIdents path, () <$ tree)
      stack = active ctx
  when (length stack >= 128 || key `elem` stack) (invalid site "recursive macro expansion")
  pure ctx {active = key : stack, prefix = prefix ctx <> decimal (spanStart site) <> "_"}

expandBlock :: Context -> Block Span -> Expansion (Block Span)
expandBlock ctx (Block a body) = Block a <$> statements ctx body

-- | Macro invocations in statement position may emit several statements.
-- The caller's semicolon discards the generated tail value. Exposed bindings
-- are visible to following statements in the surrounding source block.
statements :: Context -> [Statement Span] -> Expansion [Statement Span]
statements _ [] = pure []
statements ctx (current : rest) = do
  include <- enabled (metered ctx) (attrs current)
  expanded <- if include then expandStatement else pure []
  let next = withLocals ctx (foldMap names expanded)
  (expanded ++) <$> statements next rest
  where
    attrs = \case
      SLet _ as _ _ _ _ -> as
      SExpr _ as _ _ -> as
      SContinue _ as -> as
      SReturn _ as _ -> as
      SBreak _ as _ -> as
      SItem {} -> []
    names (SLet _ _ pat _ _ _) = patternNames pat
    names _ = Set.empty
    ordinary = (: []) <$> statement (walk ctx) current
    expandStatement = case current of
      SExpr _ _ (EInlineMacro site path tree) terminated -> do
        child <- descend ctx site path tree
        inline (registry ctx) (scope ctx) (locals ctx) (prefix child) site path tree >>= \case
          Just tokens -> do
            generated <- parseStatementTokens tokens
            body <- statements child {source = Nothing} generated
            pure (terminate terminated body)
          Nothing | pathIdents path == ["expose"], terminated, TTNode _ _ children <- tree ->
            parseStatementTokens (concatMap treeTokens children) >>= statements child
          Nothing -> ordinary
      _ -> ordinary
    terminate False body = body
    terminate True body = case reverse body of
      SExpr sp as value _ : before -> reverse (SExpr sp as value True : before)
      _ -> body

data Walker = Walker
  { expandItem :: Item Span -> Expansion (Item Span)
  , statement :: Statement Span -> Expansion (Statement Span)
  , expression :: Expr Span -> Expansion (Expr Span)
  }

walk :: Context -> Walker
walk ctx = Walker declaration oneStatement expr
  where
    block = expandBlock ctx
    bodyOf fn = expandBlock (withLocals ctx (parameters (fnParams fn)))
    declaration = \case
      ItemConst a attrs vis n ty value -> ItemConst a attrs vis n <$> expr ty <*> expr value
      ItemModule a attrs vis n body -> ItemModule a attrs vis n <$> traverse (moduleItems ctx {scope = scope ctx <> [identText n]}) body
      item@ItemUse {} -> pure item
      ItemFunction a attrs vis fn body -> ItemFunction a attrs vis <$> decl fn <*> bodyOf fn body
      ItemExternFunction a attrs vis fn -> ItemExternFunction a attrs vis <$> decl fn
      ItemExternType a attrs vis n ps -> ItemExternType a attrs vis n <$> generics ps
      ItemTrait a attrs vis n ps body -> ItemTrait a attrs vis n <$> generics ps <*> traverse (traverse trait) body
      ItemImpl a attrs vis n ps p body ->
        ItemImpl a attrs vis n <$> generics ps <*> path p <*> traverse (moduleItems ctx) body
      ItemImplAlias a attrs vis n ps p -> ItemImplAlias a attrs vis n <$> generics ps <*> path p
      ItemStruct a attrs vis n ps fields -> ItemStruct a attrs vis n <$> generics ps <*> traverse member fields
      ItemEnum a attrs vis n ps cases -> ItemEnum a attrs vis n <$> generics ps <*> traverse variant cases
      ItemTypeAlias a attrs vis n ps ty -> ItemTypeAlias a attrs vis n <$> generics ps <*> expr ty
      ItemInlineMacro a _ p _ -> unsupported a ("unresolved item macro " <> T.intercalate "::" (pathIdents p))
      item@ItemMacroDeclaration {} -> pure item
    member (Member a attrs vis n ty) = Member a attrs vis n <$> expr ty
    variant (Variant a attrs n ty) = Variant a attrs n <$> traverse expr ty
    trait = \case
      TraitFunction a attrs fn body -> TraitFunction a attrs <$> decl fn <*> traverse (bodyOf fn) body
      TraitType a attrs n ps -> TraitType a attrs n <$> generics ps
      TraitConst a attrs n ty -> TraitConst a attrs n <$> expr ty
      TraitImpl a attrs n p -> TraitImpl a attrs n <$> path p
    decl (FunctionDecl a constant n ps args ret implicits noPanic) =
      FunctionDecl a constant n <$> generics ps <*> traverse param args <*> traverse expr ret
        <*> traverse (traverse path) implicits <*> pure noPanic
    param (Param a mods n ty) = Param a mods n <$> traverse expr ty
    path (Path a dollar segments) = Path a dollar <$> traverse segment segments
    segment (Segment a n args) = Segment a n <$> traverse genericArgs args
    genericArgs (GenericArgs turbo args) = GenericArgs turbo <$> traverse genericArg args
    genericArg = \case
      GenericArgNamed a n ty -> GenericArgNamed a n <$> expr ty
      GenericArgUnnamed a value -> GenericArgUnnamed a <$> expr value
    generics = traverse (traverse generic)
    generic = \case
      p@GPType {} -> pure p
      GPConst a n ty -> GPConst a n <$> expr ty
      GPImplNamed a n p cs -> GPImplNamed a n <$> path p <*> constraints cs
      GPImplAnonymous a p cs -> GPImplAnonymous a <$> path p <*> constraints cs
      GPNegativeImpl a p -> GPNegativeImpl a <$> path p
    constraints = traverse (traverse (\(AssocConstraint a n ty) -> AssocConstraint a n <$> expr ty))

    oneStatement = \case
      SLet a attrs pat ty value otherwiseBlock ->
        SLet a attrs <$> patternExpr pat <*> traverse expr ty <*> expr value <*> traverse block otherwiseBlock
      SExpr a attrs e terminated -> SExpr a attrs <$> expr e <*> pure terminated
      s@SContinue {} -> pure s
      SReturn a attrs value -> SReturn a attrs <$> traverse expr value
      SBreak a attrs value -> SBreak a attrs <$> traverse expr value
      SItem a item -> SItem a <$> declaration item

    expr = \case
      EPath p -> EPath <$> path p
      EParenthesized a e -> EParenthesized a <$> expr e
      EUnary a op e -> EUnary a op <$> expr e
      EBinary a x op y -> EBinary a <$> expr x <*> pure op <*> expr y
      ETuple a es -> ETuple a <$> traverse expr es
      EFunctionCall a p args -> EFunctionCall a <$> path p <*> traverse argument args
      EStructCtor a p fields -> EStructCtor a <$> path p <*> traverse field fields
      EBlock body -> EBlock <$> block body
      EMatch a e arms -> EMatch a <$> expr e <*> traverse arm arms
      EIf condition -> EIf <$> branch condition
      ELoop a body -> ELoop a <$> block body
      EWhile a tests body -> EWhile a <$> traverse test tests <*> block body
      EFor a pat range body -> EFor a <$> patternExpr pat <*> expr range <*> expandBlock (withLocals ctx (patternNames pat)) body
      EClosure a ps ret noPanic body ->
        EClosure a <$> traverse param ps <*> traverse expr ret <*> pure noPanic
          <*> expression (walk (withLocals ctx (parameters ps))) body
      EErrorPropagate a e -> EErrorPropagate a <$> expr e
      EIndexed a x index -> EIndexed a <$> expr x <*> expr index
      EFixedSizeArray a es size -> EFixedSizeArray a <$> traverse expr es <*> traverse expr size
      EInlineMacro a p tree -> do
        child <- descend ctx a p tree
        inline (registry ctx) (scope ctx) (locals ctx) (prefix child) a p tree >>= \case
          Just tokens -> parseExprTokens tokens >>= expression (walk child {source = Nothing})
          Nothing -> builtin (source ctx) (prefix child) a p tree >>= expression (walk child)
      atomic -> pure atomic
    argument (Arg a mods clause) = Arg a mods <$> case clause of
      ArgUnnamed e -> ArgUnnamed <$> expr e
      ArgNamed b n e -> ArgNamed b n <$> expr e
      c@ArgFieldInitShorthand {} -> pure c
    field = \case
      StructArgSingle a n e -> StructArgSingle a n <$> traverse expr e
      StructArgTail a e -> StructArgTail a <$> expr e
    arm (MatchArm a pats e) = MatchArm a <$> traverse patternExpr pats
      <*> expression (walk (withLocals ctx (foldMap patternNames pats))) e
    branch (IfExpr a tests yes no) = IfExpr a <$> traverse test tests <*> block yes <*> traverse fallback no
    test = \case
      CondExpr a e -> CondExpr a <$> expr e
      CondLet a pats e -> CondLet a <$> traverse patternExpr pats <*> expr e
    fallback = \case
      ElseBlock a body -> ElseBlock a <$> block body
      ElseIf a e -> ElseIf a <$> branch e
    patternExpr = \case
      PPath p -> PPath <$> path p
      PStruct a p fields -> PStruct a <$> path p <*> traverse patternField fields
      PTuple a pats -> PTuple a <$> traverse patternExpr pats
      PEnum a p child -> PEnum a <$> path p <*> traverse patternExpr child
      PFixedSizeArray a pats -> PFixedSizeArray a <$> traverse patternExpr pats
      atomic -> pure atomic
    patternField = \case
      PSPWithPattern a mods n pat -> PSPWithPattern a mods n <$> patternExpr pat
      atomic -> pure atomic
