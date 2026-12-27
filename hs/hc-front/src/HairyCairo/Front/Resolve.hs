-- | Collect module, item, import, and impl scopes before type checking.
-- Lookup follows aliases and module visibility, independent of source order.
module HairyCairo.Front.Resolve
  ( Index (..), Definition (..), collect, collectWithCorelib, collectLibrary
  , resolve, itemName, itemScope, lookupSignature, lookupTrait, visibleFrom, moduleEdition, cratePrefix, traitInScope
  , resolvePath, qualified, rootFns, attributeNames, importPaths, traitItemName, allows, enabledFeatures, withinSource, located
  , inheritedAttributes, couponsEnabled
  ) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, forM, forM_, unless, when)
import Control.Monad.Except (MonadError, catchError, throwError)
import Data.List (inits, isPrefixOf, nub)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (Marker, QualName (..))
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve.Function qualified as Function
import HairyCairo.Front.Resolve.Iterator qualified as Iterator
import HairyCairo.Front.Resolve.Operator qualified as Operator
import HairyCairo.Front.Resolve.Source (SourceFile (..), sourceLocation)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate (Crate (..), Package (..), sourcePath)
import HairyCairo.Front.Syntax.Literal (decodeString)
import HairyCairo.Front.Types (lastName, nameText, unknownSpan)
import HairyCairo.Sierra.Target (CairoTarget)
import System.FilePath (takeBaseName)

data Definition = Definition
  { defScope :: [Text]
  , defItem :: Item Span
  , defVisibility :: Visibility
  }
  deriving stock (Eq, Show)

data Index = Index
  { root :: [Text]
  , items :: Map QualName Definition
  , aliases :: Map QualName [Text]
  , wildcards :: Map [Text] [[Text]]
  , impls :: [(QualName, Definition)]
  , freeFns :: [QualName]
  , importSites :: Map QualName (Span, Visibility)
  , wildcardSites :: Map ([Text], [Text]) (Span, Visibility)
  , packageRoots :: Map Text ([Text], Text, FilePath)
  , packageAliases :: Map (Text, Text) Text
  , allowedImports :: Set QualName
  , macroScopes :: Map Text [Text]
  , corelib :: Maybe Index
  , withdrawGas :: Bool
  , explicitMarkers :: [Marker]
  , sourceRanges :: Map [Text] SourceFile
  , indexTarget :: CairoTarget
  -- Experimental features come from each package manifest.
  , couponPackages :: Set Text
  }
  deriving stock (Show)

couponsEnabled :: Index -> [Text] -> Bool
couponsEnabled table ns = Set.member (packageOf ns) (couponPackages table)

-- Source files have independent byte coordinates. Resolve the nearest
-- enclosing file while the owning module is still known, including for
-- inline modules, generic functions and their concrete instantiations.
withinSource :: MonadError FrontError m => Index -> [Text] -> m a -> m a
withinSource table scope action = catchError action (throwError . located table scope)

located :: Index -> [Text] -> FrontError -> FrontError
located table scope err@(FrontError code sp detail) =
  case sourceLocation (sourceRanges table) scope sp of
    Just position -> FrontError code sp (position <> ": " <> detail)
    Nothing -> err

itemScope :: QualName -> [Text]
itemScope (QualName ns) = reverse (drop 1 (reverse ns))

itemName :: Item a -> Maybe (Text, Visibility)
itemName = \case
  ItemConst _ _ vis i _ _ -> named i vis
  ItemModule _ _ vis i _ -> named i vis
  ItemFunction _ _ vis fn _ -> named (fnName fn) vis
  ItemExternFunction _ _ vis fn -> named (fnName fn) vis
  ItemExternType _ _ vis i _ -> named i vis
  ItemTrait _ _ vis i _ _ -> named i vis
  ItemImpl _ _ vis i _ _ _ -> named i vis
  ItemImplAlias _ _ vis i _ _ -> named i vis
  ItemStruct _ _ vis i _ _ -> named i vis
  ItemEnum _ _ vis i _ _ -> named i vis
  ItemTypeAlias _ _ vis i _ _ -> named i vis
  ItemMacroDeclaration _ _ vis i _ -> named i vis
  _ -> Nothing
  where
    named i vis = Just (identText i, vis)

attributeNames :: [Attribute a] -> Set Text
attributeNames attrs = Set.fromList
  [lastName (QualName (pathIdents path)) | Attribute _ attr (Just args) <- attrs, pathIdents attr == ["derive"]
  , Arg _ _ (ArgUnnamed (EPath path)) <- args]

allows :: Text -> [Attribute a] -> Bool
allows lint attrs = or
  [ pathIdents value == [lint]
  | Attribute _ path (Just args) <- attrs, pathIdents path == ["allow"]
  , Arg _ _ (ArgUnnamed (EPath value)) <- args
  ]

importPaths :: UsePath a -> [(Maybe Text, [Text])]
importPaths = go []
  where
    go ns (UseSingle _ i next) = go (ns <> [identText i]) next
    go ns (UseMulti _ paths) = concatMap (go ns) paths
    go ns (UseLeaf _ i alias)
      | identText i == "self", name : _ <- reverse ns = [(Just (maybe name identText alias), ns)]
      | otherwise = [(Just (identText (fromMaybe i alias)), ns <> [identText i])]
    go ns (UseStar _) = [(Nothing, ns)]

traitItemName :: TraitItem a -> Text
traitItemName = \case
  TraitFunction _ _ fn _ -> identText (fnName fn)
  TraitType _ _ n _ -> identText n
  TraitConst _ _ n _ -> identText n
  TraitImpl _ _ n _ -> identText n

-- | Keep the library surface separate. Unused standard-library functions and
-- declarations do not become compilation roots or user type definitions.
lookupSignature :: Index -> QualName -> Maybe Definition
lookupSignature table q = Map.lookup q (items table) <|> (corelib table >>= Map.lookup q . items)

-- The declaration of a built-in operator is part of the source language
-- contract. Retain the pinned signature when the source index is present.
lookupTrait :: Index -> QualName -> Maybe Definition
lookupTrait table name
  | Operator.standard name || isJust (Operator.legacy name) = lookupSignature table q <|>
      (Definition (itemScope q) <$> Operator.interface q <*> pure VisPub)
  | otherwise = Map.lookup name (items table)
  where
    q = Operator.canonical name

collect :: Crate Span -> Either FrontError Index
collect = collectProject Nothing

collectWithCorelib :: Index -> Crate Span -> Either FrontError Index
collectWithCorelib library = collectProject (Just library)

collectProject :: Maybe Index -> Crate Span -> Either FrontError Index
collectProject library crate = do
  declarations <- collectPackages False library crate
  table <- installDefaults declarations
  validateImports table
  when (null (freeFns table)) (outside unknownSpan "no non-generic free function in this crate")
  pure table

-- | Index declarations without requiring any executable root. The declaration
-- pass does not type-check or instantiate the bodies of unused dependencies.
collectLibrary :: Crate Span -> Either FrontError Index
collectLibrary = collectPackages True Nothing

cratePrefix :: Crate a -> [Text]
cratePrefix crate = case cratePackage crate of
  Just package -> [packageName package]
  Nothing -> [stem, stem]
  where
    stem = case T.pack (takeBaseName (crateRoot crate)) of
      "" -> "program"
      name -> name

packageOf :: [Text] -> Text
packageOf [] = ""
packageOf (n : _) = n

moduleEdition :: Index -> [Text] -> Text
moduleEdition table scope = case Map.lookup (packageOf scope) (packageRoots table) of
  Just (_, edition, _) -> edition
  Nothing | packageOf scope == "core" -> "2025_12"
  _ -> "2023_01"

legacy :: Index -> [Text] -> Bool
legacy table scope = moduleEdition table scope `elem` ["2023_01", "2023_10"]

-- Editions through 2023_10 ignored visibility. Legacy users also see private
-- core items. See cairo-lang-semantic/src/resolve/mod.rs, ignore_visibility_checks.
visibleFrom :: Index -> [Text] -> [Text] -> Visibility -> Bool
visibleFrom table user owner vis =
  legacy table owner || (packageOf owner == "core" && legacy table user) || case vis of
    VisPub -> True
    VisPubIn "crate" -> packageOf owner == packageOf user
    VisPubIn _ -> False
    VisDefault -> owner `isPrefixOf` user

collectPackages :: Bool -> Maybe Index -> Crate Span -> Either FrontError Index
collectPackages library attached crate = do
  let initial = Index (cratePrefix crate) Map.empty Map.empty Map.empty [] []
                      Map.empty Map.empty Map.empty Map.empty Set.empty (crateMacroScopes crate) attached
                      (crateMetered crate) [] Map.empty (crateTarget crate) Set.empty
  result <- addPackage initial crate
  pure result {impls = reverse (impls result), freeFns = reverse (freeFns result)}
  where
    addPackage table unit = do
      let prefix = cratePrefix unit
          name = packageOf prefix
          edition = maybe (crateEdition unit) packageEdition (cratePackage unit)
          source = crateRoot unit
          entry = not library && not (maybe False packageDependency (cratePackage unit))
          deps = crateDependencies unit
          bindings = fromMaybe (Map.map (packageOf . cratePrefix) deps) (crateImports unit)
          mappings = Map.mapKeys (name,) bindings
      case Map.lookup name (packageRoots table) of
        Just (_, _, previous)
          | source == previous -> pure table
          | otherwise -> semError unknownSpan ("conflicting packages named " <> name)
        Nothing -> do
          let withRoot = table
                { packageRoots = Map.insert name (prefix, edition, source) (packageRoots table)
                , couponPackages = if Set.member "coupons" (crateFeatures unit)
                    then Set.insert name (couponPackages table) else couponPackages table
                , packageAliases = Map.union mappings (packageAliases table)
                , sourceRanges = Lazy.union (Lazy.fromList [(prefix <> key,SourceFile (sourcePath unit key) text)
                                      | (key,text) <- Map.toList (crateSources unit)]) (sourceRanges table)
                }
          current <- addModule unit entry prefix withRoot (fileItems (crateFile unit))
          foldM addPackage current (Map.elems deps)

    -- Roots are enumerated module-first, then recursively in declaration order,
    -- matching find_all_free_function_ids in the pinned Sierra generator.
    addModule unit entry scope table body = do
      declared <- withinSource table scope $ do
        unless library (mapM_ (checkFeatures (crateFeatures unit)) body)
        foldM (add entry scope False) table body
      foldM (descend unit entry scope) declared body

    descend unit entry scope table (ItemModule sp _ _ name body) = do
      let ns = scope ++ [identText name]
          key = drop (length (cratePrefix unit)) ns
      children <- case body of
        Just contents -> pure contents
        Nothing -> maybe (semError sp ("module not loaded: " <> identText name)) (pure . fileItems . snd)
          (Map.lookup key (crateModules unit))
      addModule unit entry ns table children
    descend _ _ _ table _ = pure table

    add entry scope method table item = case item of
      ItemUse sp attrs vis _ path -> do
        visibility sp vis
        let imports = importPaths path
            exempt = Set.fromList [QualName (scope ++ [name]) | (Just name, _) <- imports,
                                    allows "unused_imports" attrs]
        foldM (addUse sp scope vis) table {allowedImports = allowedImports table <> exempt} imports
      ItemInlineMacro sp _ _ _ | not library -> outside sp "unexpanded item macro"
      _ -> case itemName item of
        Nothing -> pure table
        Just (name, vis) -> do
          let ns = scope ++ [name]
              q = QualName ns
              owner = if method then parent scope else scope
              definition = Definition owner item (if method then VisPub else vis)
              current = table {items = Map.insert q definition (items table)}
          visibility (itemAnn item) vis
          checkUnique (itemAnn item) table q
          case item of
            ItemImpl _ _ _ _ _ _ body -> do
              let withImpl = current {impls = (q, definition) : impls table}
              foldM (add False ns True) withImpl (fromMaybe [] body)
            ItemTrait sp _ _ _ _ (Just members) -> do
              let names = map traitItemName members
              when (length names /= Set.size (Set.fromList names)) (semError sp "duplicate trait member")
              pure current
            ItemFunction _ _ _ fn _ | entry, null (fromMaybe [] (fnGenerics fn)) ->
              pure current {freeFns = q : freeFns table}
            _ -> pure current

    visibility sp (VisPubIn name) | name /= "crate" = semError sp ("unsupported visibility pub(" <> name <> ")")
    visibility _ _ = pure ()
    checkUnique sp table q =
      when (Map.member q (items table) || Map.member q (aliases table)) (semError sp ("duplicate item " <> nameText q))
    addUse sp scope vis table (Nothing, path) = do
      when (null path) (semError sp "wildcard import requires a module")
      when (legacy table scope) (semError sp "wildcard imports require Cairo edition 2023_11 or later")
      pure table
        { wildcards = Map.insertWith (++) scope [path] (wildcards table)
        , wildcardSites = Map.insert (scope, path) (sp, vis) (wildcardSites table)
        }
    addUse sp scope vis table (Just n, path) = do
      let q = QualName (scope ++ [n])
      checkUnique sp table q
      pure table
        { aliases = Map.insert q path (aliases table)
        , importSites = Map.insert q (sp, vis) (importSites table)
        }

rootFns :: Index -> [QualName]
rootFns = freeFns

parent :: [Text] -> [Text]
parent = reverse . drop 1 . reverse

packageRoot :: Index -> [Text] -> [Text]
packageRoot table scope = case Map.lookup (packageOf scope) (packageRoots table) of
  Just (prefix, _, _) -> prefix
  Nothing | packageOf scope == "core" -> ["core"]
  _ -> root table

qualified :: Index -> [Text] -> [Text] -> [Text]
qualified table scope = \case
  "crate" : xs -> packageRoot table scope ++ xs
  "super" : xs -> qualified table (parent scope) xs
  "self" : xs -> scope ++ xs
  "starknet" : xs -> ["core", "starknet"] ++ xs
  xs@(x : rest)
    | x == "core" -> xs
    | Just dep <- Map.lookup (packageOf scope, x) (packageAliases table) -> dep : rest
  xs -> scope ++ xs

-- Resolve each path segment in its owner. Imported targets are evaluated in
-- the module that declared the import, irrespective of the caller. The visited
-- set tracks alias and glob edges, so diamonds collapse without hiding cycles.
resolvePath :: Index -> [Text] -> Span -> [Text] -> Either FrontError [Text]
resolvePath table scope sp = start Set.empty scope
  where
    -- Compiler helper definitions are installed in the user index under
    -- core::native. Their sibling calls must remain local with HC_CORELIB.
    indexAt ["core", "native"] = table
    indexAt ns = case corelib table of
      Just library | packageOf ns == "core" -> library
      _ -> table
    availableCore = isJust (corelib table) || root table == ["core"]
    start _ _ [] = semError sp "empty path"
    start seen user names@(first : rest)
      | Just defsite <- Map.lookup first (macroScopes table) = start seen defsite rest
      | first == "crate" = descend seen user (packageRoot table user) rest
      | first == "self" = descend seen user user rest
      | first == "super" = do
          let (supers, remaining) = span (== "super") names
              up = length supers
          when (length user - up < length (packageRoot table user)) (semError sp "super escapes the crate")
          descend seen user (take (length user - up) user) remaining
      | first == "core" = descend seen user ["core"] rest
      | otherwise = do
          direct <- member seen user user first False
          case direct of
            Just here -> descend seen user here rest
            Nothing | Just dep <- Map.lookup (packageOf user, first) (packageAliases table) ->
              descend seen user [dep] rest
            Nothing | first == "starknet" -> descend seen user ["core", "starknet"] rest
            Nothing | not (null rest) && Map.member first (packageRoots table) ->
              semError sp ("undeclared crate dependency " <> first)
            Nothing -> do
              inherited <- prelude seen user first
              case inherited of
                Just here -> descend seen user here rest
                -- Unqualified expression names may be locals, type parameters
                -- or builtin calls. Their final check requires the typing scope.
                Nothing -> pure names

    descend _ _ owner [] = pure owner
    descend seen user owner suffix@(name : rest)
      | not availableCore
      , ["core","ops","range"] `isPrefixOf` (owner ++ suffix)
      , not (visibleFrom table user ["core","ops"] VisDefault) =
          semError sp "E2099: private module core::ops::range"
      | packageOf owner == "core" && not availableCore = pure (owner ++ suffix)
      | otherwise = do
          result <- member seen user owner name False
          case result of
            Just here -> descend seen user here rest
            Nothing -> case lookupSignature table (QualName owner) of
              Just (Definition ns (ItemImplAlias _ _ _ _ _ target) _) -> do
                let key = QualName owner
                guardCycle seen key
                start (Set.insert key seen) ns (pathIdents target ++ suffix)
              Just (Definition _ ItemModule {} _) -> absent owner name
              Just (Definition _ ItemTrait {} _) -> absent owner name
              Just (Definition _ ItemEnum {} _) -> absent owner name
              Nothing | owner == packageRoot table owner -> absent owner name
              _ -> pure (owner ++ suffix)

    absent owner name = semError sp ("unknown item " <> T.intercalate "::" (owner ++ [name]))
    guardCycle seen q = when (Set.member q seen) (semError sp ("cyclic import " <> nameText q))

    member seen user owner name glob = do
      let key = QualName (owner ++ [name])
          current = indexAt owner
          access vis onSuccess
            | visibleFrom table user owner vis = onSuccess
            | glob = pure Nothing
            | otherwise = semError sp ("private item " <> nameText key)
      case (Map.lookup key (items current), Map.lookup key (aliases current)) of
        (Just def, _) -> access (defVisibility def) (pure (Just (owner ++ [name])))
        (_, Just target) -> do
          let vis = maybe VisDefault snd (Map.lookup key (importSites current))
          access vis $ do
            guardCycle seen key
            Just <$> start (Set.insert key seen) owner target
        _ | associated table owner name -> pure (Just (owner ++ [name]))
          | otherwise -> do
              candidates <- forM (Map.findWithDefault [] owner (wildcards current)) $ \target -> do
                let edge = QualName (owner ++ ["*"] ++ target)
                    vis = maybe VisDefault snd (Map.lookup (owner, target) (wildcardSites current))
                if Set.member edge seen || not (visibleFrom table user owner vis)
                  then pure Nothing
                  else do
                    let visited = Set.insert edge seen
                    imported <- start visited owner target
                    member visited user imported name True
              case nub (catMaybes candidates) of
                [] -> pure Nothing
                [one] -> pure (Just one)
                _ -> semError sp ("ambiguous wildcard import " <> name)

    prelude seen user name
      | not availableCore || take 2 user == ["core", "prelude"] = pure Nothing
      | otherwise = do
          let version = case moduleEdition table user of
                "2023_01" -> "v2023_01"
                "2023_10" -> "v2023_10"
                "2023_11" -> "v2023_10"
                _ -> "v2024_07"
              ns = ["core", "prelude", version]
          member seen ns ns name False

associated :: Index -> [Text] -> Text -> Bool
associated table owner name = case lookupSignature table (QualName owner) of
  Just (Definition _ (ItemEnum _ _ _ _ _ vs) _) -> any (\(Variant _ _ n _) -> identText n == name) vs
  Just (Definition _ (ItemTrait _ _ _ _ _ body) _) -> any ((== name) . traitItemName) (fromMaybe [] body)
  _ -> False

resolve :: Index -> [Text] -> Span -> [Text] -> Either FrontError QualName
resolve table scope sp names = QualName <$> resolvePath table scope sp names

-- A method's trait may be imported under an alias. With no corelib index
-- a direct glob over its public module still brings the trait into scope.
traitInScope :: Index -> [Text] -> Span -> [[Text]] -> Text -> Bool
traitInScope table ns sp owners target =
  let matches candidate = case resolve table ns sp [candidate] of
        Right name -> lastName name == target && itemScope name `elem` owners
        _ -> False
      imports = [lastName key | key <- Map.keys (aliases table), itemScope key == ns]
      glob = any (`elem` owners) (Map.findWithDefault [] ns (wildcards table))
  in glob || any matches (target:imports)

validateImports :: Index -> Either FrontError ()
validateImports table = do
  forM_ (Map.toList (importSites table)) $ \(name, (sp, _)) -> withinSource table (itemScope name) $ do
    let scope = itemScope name
    target <- resolvePath table scope sp [lastName name]
    let known = isJust (lookupSignature table (QualName target)) ||
                associated table (parent target) (lastName (QualName target))
    unless (known || external target) (semError sp ("unresolved import " <> nameText name))
  forM_ (Map.toList (wildcardSites table)) $ \((scope, path), (sp, _)) -> withinSource table scope $ do
    target <- resolvePath table scope sp path
    case lookupSignature table (QualName target) of
      Just (Definition _ ItemModule {} _) -> pure ()
      _ | external target -> pure ()
      _ -> semError sp ("wildcard target is not a module " <> T.intercalate "::" target)
  where
    external target = packageOf target == "core" && not (isJust (corelib table))

-- | Attributes on enclosing modules, including declarations whose bodies
-- are in separate files.
inheritedAttributes :: Index -> [Text] -> [Attribute Span]
inheritedAttributes table scope =
  [a | prefix <- inits scope
     , Just (Definition _ (ItemModule _ as _ _ _) _) <- [Map.lookup (QualName prefix) (items table)]
     , a <- as]

enabledFeatures :: Index -> [Text] -> [Attribute Span] -> Set Text
enabledFeatures table scope attrs = Set.fromList
  [feature | Attribute _ key (Just [Arg _ [] (ArgUnnamed (EString _ raw))]) <- attrs <> inheritedAttributes table scope,
             pathIdents key == ["feature"], Right feature <- [decodeString raw]]

-- | Impl items live under the impl's name. A default body keeps the trait's
-- lexical scope and is instantiated with the impl's concrete trait arguments
-- during type checking. Do this after collecting all declarations so forward
-- references and imported trait aliases work just like local names.
installDefaults :: Index -> Either FrontError Index
installDefaults table = foldM install table (impls table)
  where
    install acc (owner@(QualName ns), Definition scope (ItemImpl sp attrs _ _ _ path body) _) = withinSource table scope $ do
      target <- resolve table scope sp (pathIdents path)
      when (isJust (Function.mode target) && take 1 scope /= ["core"])
        (semError sp ("E2181: cannot implement " <> nameText target <> " outside of corelib"))
      forM_ (Operator.legacy target) $ \(feature, _) ->
        unless (Set.member feature (enabledFeatures table scope attrs))
          (semError sp ("deprecated trait requires feature " <> feature))
      case lookupTrait table target of
        Nothing -> do
          forM_ (Iterator.protocol target) $ \protocol ->
            Iterator.verify sp protocol (fromMaybe [] body)
          pure acc
        Just (Definition traitScope (ItemTrait _ _ _ _ _ members) _) -> do
          let required = fromMaybe [] members
              allowed = Set.fromList (map traitItemName required)
              qualifiedName child = QualName (ns ++ [child])
          forM_ (fromMaybe [] body) $ \member -> case itemName member of
            Just (name, _) | Set.notMember name allowed ->
              semError (itemAnn member) (name <> " is not a member of " <> nameText target)
            _ -> pure ()
          foldM (add owner traitScope qualifiedName) acc required
        Just _ -> semError sp ("expected a trait, found " <> nameText target)
    install acc _ = pure acc
    add owner traitScope qualify acc member = do
      let q = qualify (traitItemName member)
      case (member, Map.lookup q (items acc)) of
        (TraitFunction a attrs fn (Just body), Nothing) ->
          let def = Definition traitScope (ItemFunction a attrs VisDefault fn body) VisPub
           in pure acc {items = Map.insert q def (items acc)}
        (_, Nothing) -> semError (location member) ("missing " <> traitItemName member <> " in " <> nameText owner)
        (TraitFunction _ _ signature _, Just (Definition _ (ItemFunction sp _ _ fn _) _)) -> do
          let params = map (\(Param _ mods name _) -> (ModRef `elem` mods, identText name)) . fnParams
              genericNames = map genericName . fromMaybe [] . fnGenerics
              genericName = \case
                GPType _ n -> Just (identText n)
                GPConst _ n _ -> Just (identText n)
                GPImplNamed _ n _ _ -> Just (identText n)
                _ -> Nothing
          unless (params signature == params fn && genericNames signature == genericNames fn
                  && (not (fnNoPanic signature) || fnNoPanic fn))
            (semError sp ("method does not match trait signature " <> nameText q))
          pure acc
        (TraitType {}, Just (Definition _ ItemTypeAlias {} _)) -> pure acc
        (TraitConst {}, Just (Definition _ ItemConst {} _)) -> pure acc
        (TraitImpl {}, Just (Definition _ ItemImplAlias {} _)) -> pure acc
        _ -> semError (location member) ("incorrect trait member kind " <> nameText q)
    location = \case
      TraitFunction sp _ _ _ -> sp
      TraitType sp _ _ _ -> sp
      TraitConst sp _ _ _ -> sp
      TraitImpl sp _ _ _ -> sp

-- Experimental features belong to one crate. A local dependency enabling
-- negative impls does not implicitly enable them in its parent project.
checkFeatures :: Set Text -> Item Span -> Either FrontError ()
checkFeatures flags = \case
  ItemFunction _ _ _ fn _ -> check (fnGenerics fn)
  ItemExternFunction _ _ _ fn -> check (fnGenerics fn)
  ItemExternType _ _ _ _ ps -> check ps
  ItemTrait _ _ _ _ ps body -> check ps >> mapM_ trait (fromMaybe [] body)
  ItemImpl _ _ _ _ ps _ body -> checkAt True ps >> mapM_ (checkFeatures flags) (fromMaybe [] body)
  ItemImplAlias _ _ _ _ ps _ -> check ps
  ItemStruct _ _ _ _ ps _ -> check ps
  ItemEnum _ _ _ _ ps _ -> check ps
  ItemTypeAlias _ _ _ _ ps _ -> check ps
  ItemMacroDeclaration sp _ _ _ _ -> require sp "user_defined_inline_macros"
  _ -> pure ()
  where
    trait (TraitFunction _ _ fn _) = check (fnGenerics fn)
    trait (TraitType _ _ _ ps) = check ps
    trait _ = pure ()
    check = checkAt False
    checkAt isImpl ps = forM_ (fromMaybe [] ps) $ \case
      GPImplNamed sp _ _ (Just _) -> require sp "associated_item_constraints"
      GPImplAnonymous sp _ (Just _) -> require sp "associated_item_constraints"
      GPNegativeImpl sp _ -> do
        require sp "negative_impls"
        unless isImpl (semError sp "negative impl constraints require an impl definition")
      _ -> pure ()
    require sp feature = unless (Set.member feature flags) $
      semError sp ("experimental feature " <> feature <> " is disabled for this crate")
