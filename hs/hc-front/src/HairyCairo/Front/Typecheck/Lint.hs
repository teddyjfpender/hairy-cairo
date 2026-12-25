-- | Source diagnostics that must run before demand-driven monomorphisation.
-- Upstream checks unused locals even in uninstantiated generic functions.
-- A separate field check uses the actual receiver type after inference.
module HairyCairo.Front.Typecheck.Lint
  ( validateUser, checkField, checkIgnored, checkLayout
  ) where

import Control.Monad (forM_, unless, void, when)
import Control.Monad.State.Strict (StateT, execStateT, lift, modify')
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (QualName (..), Ty (..))
import HairyCairo.Front.Core qualified as C
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve
import HairyCairo.Front.Resolve.Function qualified as Function
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Syntax.Render qualified as Render
import HairyCairo.Front.Typecheck.Builtin.Signature (traitMethods)
import HairyCairo.Front.Typecheck.Infer (Env (..), TC, genericArgs, walk, warn)
import HairyCairo.Front.Typecheck.Nopanic qualified as Nopanic
import HairyCairo.Front.Types (lastName, nameOf, tyName, typedArgs)
import HairyCairo.Front.Types qualified as Types

-- Array indexing requires a nonzero stride. This is a semantic restriction
-- on the source type, including closure environments and nested products.
-- An enum has a discriminant even when all its payloads are empty.
checkLayout :: C.Program -> Span -> Ty -> TC ()
checkLayout program sp = check
  where
    check = \case
      Types.App family item | family `elem` ["Array","Span"] -> do
        when (empty Set.empty item) (semError sp ("E2053: zero-sized " <> family <> " element " <> tyName item))
        check item
      TyTuple items -> mapM_ check items
      TySnapshot item -> check item
      TyFixedArray item _ -> check item
      TyCon _ args -> mapM_ check (typedArgs args)
      _ -> pure ()
    empty seen t = case t of
      Types.Coupon _ _ -> True
      TySnapshot item -> empty seen item
      TyFixedArray item n -> n == 0 || empty seen item
      TyTuple items -> all (empty seen) items
      Types.Callable _ _ _ captures -> all (empty seen) captures
      TyCon key _ | Set.notMember key seen, Just C.StructDecl {} <- Map.lookup key (C.progTypes program)
                  , Just fields <- Types.members (C.progTypes program) t ->
                      all (empty (Set.insert key seen)) fields
      _ -> False

-- The official compiler warns here. A discarded expression statement is
-- different from an explicit `let _ = ...` acknowledgement. The type-level
-- check applies to compound expressions as well as direct calls.
checkIgnored :: Env -> S.Expr Span -> C.Expr -> TC ()
checkIgnored env raw expr = when (scope env /= ["core","native"]) $ do
  t <- walk (C.exprTy expr)
  let table = index env
      marker = any ((== ["must_use"]) . S.pathIdents . S.attrPath)
      markedType = case t of
        TyCon (QualName [name]) _ -> name `elem` ["Option","Result","Take","Enumerate","Map","Filter","Peekable","Zip"]
        TyCon q _ -> case Map.lookup q (items table) of
          Just (Definition _ (S.ItemStruct _ attrs _ _ _ _) _) -> marker attrs
          Just (Definition _ (S.ItemEnum _ attrs _ _ _ _) _) -> marker attrs
          _ -> False
        _ -> False
      directCall = case raw of
        S.EFunctionCall {} -> True
        S.EBinary _ _ S.BDot S.EFunctionCall {} -> True
        _ -> False
      marked q = case Map.lookup q (items table) of
          Just (Definition _ (S.ItemFunction _ attrs _ _ _) _) -> marker attrs
          _ -> False
      markedCall = case C.exprKind expr of
        C.ECall (C.CallFn q _) _ -> marked q
        C.ECall (C.CallCoupon q _) _ -> marked q
        C.EIntrinsic name _ _ -> name `elem` ["array_len","is_empty","span","fixed_span","is_some","is_none","clone"]
        C.EMatch (C.Expr _ _ (C.EIntrinsic "match_nullable" _ _)) _ -> True
        _ -> False
  when markedType (warn env (S.exprAnn raw) ("E2064: unhandled #[must_use] type " <> tyName t))
  when (directCall && markedCall) (warn env (S.exprAnn raw) "E2069: unhandled #[must_use] function")

checkField :: Env -> Span -> Ty -> Text -> TC ()
checkField env sp ty field = walk ty >>= inspect
  where
    table = index env
    inspect (TySnapshot t) = inspect t
    inspect (TyCon (QualName ["EthAddress"]) []) =
      unless (visibleFrom table (scope env) ["core","starknet","eth_address"] S.VisDefault)
        (semError sp ("E2059: private struct member " <> field))
    inspect (TyCon (QualName ["core","starknet","storage",name]) [_])
      | name `elem` ["StoragePath","PendingStoragePath"] =
        unless (visibleFrom table (scope env) ["core","starknet","storage"] S.VisDefault)
          (semError sp ("E2059: private struct member " <> field))
    inspect (TyCon (QualName [n]) []) | n `elem` ["ByteArrayIter","ByteSpanIter","ShortString"] =
      -- Ordinary source files and 2023 editions ignore visibility on
      -- core items. A package in a modern edition still checks privacy.
      unless (scope env == ["core","native"]
              || visibleFrom table (scope env) ["core","byte_array"] S.VisDefault)
        (semError sp ("E2059: private struct member " <> field))
    inspect t | nameOf t `elem` ["RangeIterator","RangeInclusiveIterator","ArrayIter","SpanIter","OptionIter",
                                  "Take","Enumerate","Map","Zip","Peekable"]
              , TyCon (QualName [_]) _ <- t =
      semError sp ("private struct member " <> field)
    inspect (TyCon q _) = case Map.lookup q (items table) of
      Just (Definition owner (S.ItemStruct _ _ _ _ _ fields) _) ->
        forM_ fields $ \(S.Member _ _ visibility ident _) ->
          unless (S.identText ident /= field || visibleFrom table (scope env) owner visibility)
            (semError sp ("private struct member " <> field))
      _ -> pure ()
    inspect _ = pure ()

-- | An error ends the check. Warnings are collected.
type Lint = StateT [FrontError] (Either FrontError)
type Uses = Lint (Set Text)
type Names = [(Text, Span)]

union :: Uses -> Uses -> Uses
union = liftA2 (<>)

gather :: Foldable f => (a -> Uses) -> f a -> Uses
gather f = foldr (union . f) (pure Set.empty)

unused :: Index -> [Text] -> Span -> Text -> Text -> Lint ()
unused table ns sp kind name = modify' (located table ns (warning sp ("unused " <> kind <> " " <> name)) :)

-- | Lexical free-name analysis. Walk a block backwards, removing each
-- binding before adding uses from its initializer. Equal spellings in nested
-- or consecutive scopes therefore cannot discharge the wrong obligation.
-- The result has the warnings.
validateUser :: Index -> Either FrontError [FrontError]
validateUser table = flip execStateT [] $ do
  validateImports table
  forM_ (Map.elems (items table)) $ \(Definition ns item _) -> withinSource table ns $ do
    let external sp attrs = unless (any permitsExtern (attrs <> inheritedAttributes table ns)) $
          semError sp "E2201: extern types and functions outside core require #[allow(extern_outside_corelib)]"
        permitsExtern attr@(S.Attribute _ _ (Just [_])) = allows "extern_outside_corelib" [attr]
        permitsExtern _ = False
        check attrs fn body = do
          when (allows "unused_must_use" attrs)
            (semError (S.fnAnn fn) "E2153: unsupported allow attribute unused_must_use")
          void (block table ns fn (allows "unused_variables" attrs) body)
    case item of
      S.ItemFunction _ attrs _ fn body | ns /= ["core", "native"] -> check attrs fn body
      S.ItemExternFunction sp attrs _ fn -> lift (Nopanic.extern sp fn) >> external sp attrs
      S.ItemExternType sp attrs _ _ _ -> external sp attrs
      S.ItemTrait _ attrs _ _ _ (Just members) -> forM_ members $ \case
        S.TraitFunction _ local fn (Just body) -> check (local <> attrs) fn body
        _ -> pure ()
      _ -> pure ()

block :: Index -> [Text] -> S.FunctionDecl Span -> Bool -> S.Block Span -> Uses
block table ns fn permitted (S.Block _ body) = statements body
  where
    statements xs = do
      forM_ (take (length xs - 1) xs) $ \case
        S.SExpr sp _ value False -> case value of
          S.EBlock {} -> pure ()
          S.EIf {} -> pure ()
          S.EMatch {} -> pure ()
          S.ELoop {} -> pure ()
          S.EWhile {} -> pure ()
          S.EFor {} -> pure ()
          _ -> semError sp "E2133: missing semicolon after expression"
        _ -> pure ()
      foldr statement (pure Set.empty) xs
    nested = block table ns fn permitted

    bind :: Text -> Bool -> Names -> Uses -> Uses
    bind kind suppressed names following = do
      uses <- following
      forM_ names $ \(name, sp) ->
        unless (suppressed || "_" `T.isPrefixOf` name || Set.member name uses)
          (unused table ns sp kind name)
      pure (uses Set.\\ Set.fromList (map fst names))

    variables attrs = bind "variable" (permitted || allows "unused_variables" attrs)
    symbol i = (S.identText i, S.identAnn i)
    bindings = \case
      S.PIdentifier _ _ i -> [symbol i]
      S.PPath path | [name] <- S.pathIdents path, not (constructor path) -> [(name, S.pathAnn path)]
      S.PEnum _ _ payload -> foldMap bindings payload
      S.PStruct _ _ fields -> concatMap field fields
      S.PTuple _ ps -> concatMap bindings ps
      S.PFixedSizeArray _ ps -> concatMap bindings ps
      _ -> []
    field (S.PSPIdentifier _ _ i) = [symbol i]
    field (S.PSPWithPattern _ _ _ p) = bindings p
    field (S.PSPTail _) = []
    constructor path
      | S.pathIdents path == ["None"] = True
      | Right q <- resolve table ns (S.pathAnn path) (S.pathIdents path)
      , Just (Definition _ S.ItemEnum {} _) <- lookupSignature table (QualName (itemScope q)) = True
      | otherwise = False

    statement current after = case current of
      S.SLet _ attrs pat ann value elseBody ->
        gather expr ann `union` expr value `union` gather nested elseBody
          `union` variables attrs (bindings pat) after
      S.SExpr _ _ value _ -> expr value `union` after
      S.SReturn _ _ value -> gather expr value `union` after
      S.SBreak _ _ value -> gather expr value `union` after
      S.SContinue {} -> after
      S.SItem sp item -> case item of
        S.ItemConst _ _ _ i ty val -> expr ty `union` expr val `union` bind "constant" False [symbol i] after
        S.ItemUse _ _ _ _ path -> do
          let imports = importPaths path
          forM_ imports $ \(_, target) -> do
            q <- lift (resolve table ns sp target)
            case lookupSignature table q of
              Just (Definition _ S.ItemStruct {} _) -> pure ()
              Just (Definition _ S.ItemEnum {} _) -> pure ()
              Just (Definition _ S.ItemModule {} _) -> pure ()
              Just (Definition _ S.ItemExternType {} _) -> pure ()
              Just (Definition _ S.ItemConst {} _) -> pure ()
              Nothing | builtinImport q -> pure ()
              _ -> semError sp "unsupported local import"
          bind "import" False [(name, sp) | (Just name, _) <- imports] after
        _ -> semError sp "unsupported item in statement position"

    -- Unlike module-level imports, a local use cannot bring a trait,
    -- function or enum variant into scope. With no corelib attached, the
    -- built-in type and module paths are still available for annotations.
    builtinImport q@(QualName ("core" : _))
      | Nothing <- corelib table =
        itemScope q /= ["core", "traits"] &&
        not ("Trait" `T.isSuffixOf` lastName q) &&
        lastName q `notElem` ["Some", "None", "Ok", "Err"]
    builtinImport _ = False

    use i = pure (Set.singleton (S.identText i))
    pathUses path = pure (Set.fromList (take 1 (S.pathIdents path))) `union` gather expr (genericArgs path)
    argument (S.Arg _ _ clause) = case clause of
      S.ArgUnnamed e -> expr e
      S.ArgNamed _ _ e -> expr e
      S.ArgFieldInitShorthand _ name -> use name
    member = \case
      S.StructArgSingle _ name Nothing -> use name
      S.StructArgSingle _ _ (Just e) -> expr e
      S.StructArgTail _ e -> expr e
    arm (S.MatchArm _ pats value) = variables [] (concatMap bindings pats) (expr value)
    conditions tests success = foldr condition success tests
    condition test after = case test of
      S.CondExpr _ e -> expr e `union` after
      S.CondLet _ pats value -> expr value `union` variables [] (concatMap bindings pats) after
    branch (S.IfExpr _ tests yes no) = conditions tests (nested yes) `union` gather fallback no
    fallback (S.ElseBlock _ b) = nested b
    fallback (S.ElseIf _ next) = branch next

    expr syntax = do
      when (S.fnNoPanic fn) (lift (Nopanic.source table ns fn syntax))
      references syntax
    references = \case
      S.EPath p -> pathUses p
      S.EParenthesized _ e -> expr e
      S.EUnary _ _ e -> expr e
      -- A field or method name is not a use of a local with that spelling.
      S.EBinary _ x S.BDot (S.EPath _) -> expr x
      S.EBinary _ x S.BDot (S.EFunctionCall _ p args) ->
        expr x `union` gather expr (genericArgs p) `union` gather argument args
      S.EBinary _ x _ y -> expr x `union` expr y
      S.ETuple _ values -> gather expr values
      S.EFunctionCall _ p args -> pathUses p `union` gather argument args
      S.EStructCtor _ p fields -> pathUses p `union` gather member fields
      S.EBlock b -> nested b
      S.EMatch _ e arms -> expr e `union` gather arm arms
      S.EIf test -> branch test
      S.ELoop _ b -> nested b
      S.EWhile _ tests b -> conditions tests (nested b)
      S.EFor _ pat values b -> expr values `union` variables [] (bindings pat) (nested b)
      S.EClosure _ params ret _ e ->
        let arguments = [symbol i | S.Param _ _ i _ <- params]
         in gather expr ret `union` variables [] arguments (expr e)
      S.EErrorPropagate _ e -> expr e
      S.EIndexed _ collection offset -> expr collection `union` expr offset
      S.EFixedSizeArray _ values size -> gather expr values `union` gather expr size
      _ -> pure Set.empty

-- | Modern editions report private imports that are never mentioned.
-- Count implicit trait method selection and re-exports as uses. A wildcard
-- has no single bound name. An erased macro use cannot be recovered from
-- the expanded tree, so it is excluded from this post-expansion check.
validateImports :: Index -> Lint ()
validateImports table = forM_ (Map.toList (importSites table)) $ \(q, (sp, visibility)) -> do
  let ns = itemScope q
      name = lastName q
      exempt = visibility == S.VisPub || Set.member q (allowedImports table)
               || moduleEdition table ns `elem` ["2023_01", "2023_10"]
      wordsInScope = Set.unions [refs | (owner, refs) <- Map.toList uses, ns `isPrefixOf` owner]
      mentioned = Set.member name wordsInScope || any (refersTo q) (Map.toList (aliases table))
  unless (exempt || mentioned) $ withinSource table ns $ do
    target <- lift (resolve table ns sp [name])
    let implicit = case lookupSignature table target of
          _ | Just mode <- Function.mode target ->
              Set.member "call" wordsInScope &&
               (mode == Function.Once || not (traitInScope table ns sp [["core","ops"],["core","ops","function"]] "FnOnce"))
          Just (Definition _ S.ItemMacroDeclaration {} _) -> True
          Just (Definition _ (S.ItemTrait _ _ _ _ _ (Just body)) _) ->
            any (\member -> Set.member (traitItemName member) wordsInScope) body
          Just (Definition _ S.ItemImpl {} _) -> True
          Nothing | Just methods <- traitMethods target -> any (`Set.member` wordsInScope) methods
          Nothing -> Set.member "." wordsInScope
          _ -> False
    unless implicit (unused table ns sp "import" name)
  where
    refersTo q (other, target) = q /= other && lastName q `elem` target
    -- Reuse the syntax visitor for declaration headers, bodies, generic
    -- arguments, attributes and patterns. No source re-lexing is involved.
    uses = Map.fromListWith (<>)
      [ (ns, terminals False (Render.item item))
      | Definition ns item _ <- Map.elems (items table), not (moduleItem item) ]
    moduleItem S.ItemModule {} = True
    moduleItem _ = False
    terminals inPath = \case
      Render.Empty -> Set.empty
      Render.Line -> Set.empty
      Render.Punctuation _ -> Set.empty
      Render.Terminal token
        | inPath || token == "." -> Set.singleton token
        | otherwise -> Set.empty
      -- Only the first component is resolved via this scope's imports.
      -- A qualified path such as core::qm31::QM31Trait::unpack therefore
      -- does not consume an unrelated local import of QM31Trait. Generic
      -- type expressions nested in the path still count independently.
      Render.Mark _ "ExprPath" doc -> firstName doc <> terminals False doc
      Render.Mark _ label doc ->
        terminals (inPath || label `elem` ["UsePathSingle", "UsePathLeaf"]) doc
      Render.Indent doc -> terminals inPath doc
      Render.Cat lhs rhs -> terminals inPath lhs <> terminals inPath rhs
    firstName = \case
      Render.Terminal token -> Set.singleton token
      Render.Mark _ _ doc -> firstName doc
      Render.Indent doc -> firstName doc
      Render.Cat lhs rhs ->
        let names = firstName lhs in if Set.null names then firstName rhs else names
      _ -> Set.empty
