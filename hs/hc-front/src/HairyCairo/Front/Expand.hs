-- | Expand a Cairo crate before resolution (§15.1). The parser keeps macro
-- input as token trees. Expansion re-enters that same parser for arguments.
module HairyCairo.Front.Expand (expand, expandWith) where

import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Builtin (builtin)
import HairyCairo.Front.Expand.Attributes (configure)
import HairyCairo.Front.Expand.Construct (Expansion, decimal, unsupported)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate

data Context = Context
  { source :: Maybe Text
  , prefix :: Text
  , depth :: Int
  }

expand :: Crate Span -> Expansion (Crate Span)
expand = expandWith True

expandWith :: Bool -> Crate Span -> Expansion (Crate Span)
expandWith metered crate = configure metered crate >>= expandConfigured

expandConfigured :: Crate Span -> Expansion (Crate Span)
expandConfigured crate = do
  root <- expandFile [] (crateFile crate)
  modules <- Map.traverseWithKey expandModule (crateModules crate)
  dependencies <- traverse expandConfigured (crateDependencies crate)
  pure crate {crateFile = root, crateModules = modules, crateDependencies = dependencies}
  where
    expandModule key (file, syntax) = (file,) <$> expandFile key syntax
    expandFile key (SyntaxFile a items) = do
      let text = Map.lookup key (crateSources crate)
          ctx = Context text (freshPrefix (maybe (T.pack (show items)) id text)) 0
      SyntaxFile a <$> moduleItems ctx items

-- Choose a deterministic namespace disjoint from the original source. Nested
-- expansions use distinct suffixes. The source-free AST entry point still
-- accounts for every name and every unexpanded token in the tree.
freshPrefix :: Text -> Text
freshPrefix text = choose (0 :: Int)
  where
    choose n =
      let candidate = "__hc_macro_" <> decimal n <> "_"
       in if candidate `T.isInfixOf` text then choose (n + 1) else candidate

moduleItems :: Context -> [Item Span] -> Expansion [Item Span]
moduleItems ctx = traverse (expandItem ctx)

expandItem :: Context -> Item Span -> Expansion (Item Span)
expandItem ctx = \case
  ItemConst a attrs vis n ty value -> ItemConst a attrs vis n <$> expr ty <*> expr value
  ItemModule a attrs vis n body -> ItemModule a attrs vis n <$> traverse (moduleItems ctx) body
  item@ItemUse {} -> pure item
  ItemFunction a attrs vis fn body -> ItemFunction a attrs vis <$> decl fn <*> block body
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
  where
    member (Member a attrs vis n ty) = Member a attrs vis n <$> expr ty
    variant (Variant a attrs n ty) = Variant a attrs n <$> traverse expr ty
    trait = \case
      TraitFunction a attrs fn body -> TraitFunction a attrs <$> decl fn <*> traverse block body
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

    block (Block a body) = Block a <$> traverse statement body
    statement = \case
      SLet a attrs pat ty value otherwiseBlock ->
        SLet a attrs <$> patternExpr pat <*> traverse expr ty <*> expr value <*> traverse block otherwiseBlock
      SExpr a attrs e terminated -> SExpr a attrs <$> expr e <*> pure terminated
      s@SContinue {} -> pure s
      SReturn a attrs value -> SReturn a attrs <$> traverse expr value
      SBreak a attrs value -> SBreak a attrs <$> traverse expr value
      SItem a item -> SItem a <$> expandItem ctx item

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
      EFor a pat range body -> EFor a <$> patternExpr pat <*> expr range <*> block body
      EClosure a ps ret noPanic body ->
        EClosure a <$> traverse param ps <*> traverse expr ret <*> pure noPanic <*> expr body
      EErrorPropagate a e -> EErrorPropagate a <$> expr e
      EIndexed a x index -> EIndexed a <$> expr x <*> expr index
      EFixedSizeArray a es size -> EFixedSizeArray a <$> traverse expr es <*> traverse expr size
      EInlineMacro a p tree -> do
        let namespace = prefix ctx <> decimal (spanStart a) <> "_" <> decimal (depth ctx) <> "_"
        generated <- builtin (source ctx) namespace a p tree
        expr generated
      atomic -> pure atomic
    argument (Arg a mods clause) = Arg a mods <$> case clause of
      ArgUnnamed e -> ArgUnnamed <$> expr e
      ArgNamed b n e -> ArgNamed b n <$> expr e
      c@ArgFieldInitShorthand {} -> pure c
    field = \case
      StructArgSingle a n e -> StructArgSingle a n <$> traverse expr e
      StructArgTail a e -> StructArgTail a <$> expr e
    arm (MatchArm a pats e) = MatchArm a <$> traverse patternExpr pats <*> expr e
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
