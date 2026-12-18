-- | Starknet's item macros run in their enclosing module. A component
-- binding depends on declarations which can follow it, and on aliases in
-- other files of the same Scarb dependency graph. Resolve the entire group
-- before emitting any of its state projections.
module HairyCairo.Front.Expand.Starknet
  ( inspect, contract, componentMacro, storageSelector, Unit (..), Binding (..), Entry (..)
  , Interface (..), Report (..)
  ) where

import Control.Monad (forM, forM_, unless, when)
import Data.Bifunctor (first)
import Data.List (find, nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (QualName (..))
import HairyCairo.Front.Diagnostic (FrontError (..))
import HairyCairo.Front.Expand.Attributes (itemAttributes)
import HairyCairo.Front.Expand.Construct (Expansion, invalid, unsupported)
import HairyCairo.Front.Expand.Starknet.Event qualified as Event
import HairyCairo.Front.Expand.Starknet.Generate qualified as Generate
import HairyCairo.Front.Parser (SyntaxError (..), parseArgTokensFor, treeTokens)
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate
import HairyCairo.Front.Syntax.Literal (decodeString)
import HairyCairo.Front.Types (lastName, nameText)
import HairyCairo.Sierra.Assembly (userTypeId)
import HairyCairo.Sierra.Program (UserTypeId (..))

data Binding = Binding
  { bindingSite :: Span
  , bindingPath :: [Text]
  , bindingTarget :: QualName
  , bindingSlot :: Text
  , bindingEvent :: Text
  , bindingImpl :: Text
  } deriving stock (Eq,Show)

data Entry = Entry
  { entryName :: Text
  , entryKind :: Text
  , entryOrigin :: QualName
  , entryWrapper :: Maybe QualName
  , entrySelector :: Integer
  , entryReadOnly :: Bool
  , entryInputs :: [Text]
  } deriving stock (Eq,Show)

data Unit = Unit
  { unitName :: QualName
  , unitContract :: Bool
  , unitDependency :: Bool
  , unitStorage :: [Text]
  , unitEvents :: [Text]
  , unitBindings :: [Binding]
  , unitEntries :: [Entry]
  } deriving stock (Eq,Show)

data Interface = Interface
  { interfaceName :: QualName
  , interfaceEntries :: [Entry]
  } deriving stock (Eq,Show)

data Report = Report
  { units :: [Unit]
  , interfaces :: [Interface]
  } deriving stock (Eq,Show)

instance Semigroup Report where
  Report xs is <> Report ys js = Report (xs <> ys) (is <> js)

instance Monoid Report where
  mempty = Report [] []

has :: [Text] -> [Attribute a] -> Bool
has key = any ((== key) . pathIdents . attrPath)

contract, component :: [Attribute a] -> Bool
contract = has ["starknet","contract"]
component = has ["starknet","component"]

componentMacro :: Item a -> Bool
componentMacro (ItemInlineMacro _ _ path _) = pathIdents path == ["component"]
componentMacro _ = False

plugin :: Span -> Text -> Expansion a
plugin sp msg = invalid sp ("E2200: Starknet plugin: " <> msg)

identifier :: [Attribute Span] -> Text -> Maybe Text
identifier attrs name = do
  Attribute _ _ (Just [Arg _ [] (ArgUnnamed (EPath p))]) <-
    find ((== [name]) . pathIdents . attrPath) attrs
  case pathIdents p of
    [key] -> Just key
    _ -> Nothing

resolveHere :: Index -> [Text] -> Span -> [Text] -> Expansion QualName
resolveHere table ns sp = first syntax . resolve table ns sp
  where
    syntax (FrontError code site msg) = SyntaxError code site msg

-- Only parenthesized, positional named arguments are recognized by this
-- plugin. Keep the path as written for generated references, and its
-- resolved identity for checking event payloads through imported aliases.
parseBinding :: Index -> [Text] -> Span -> TokenTree Span -> Expansion Binding
parseBinding table ns sp tree = do
  args <- case tree of
    TTNode _ DParen children -> case parseArgTokensFor (indexTarget table) (concatMap treeTokens children) of
      Right [a,b,c] -> pure [(a,"path"),(b,"storage"),(c,"event")]
      _ -> malformed
    _ -> malformed
  values <- forM args $ \(Arg at mods arg,label) -> do
    expr <- case arg of
      ArgNamed _ name value | null mods, identText name == label -> pure value
      _ -> plugin at ("expected " <> label <> ": <value> in component!")
    case expr of
      EPath path -> pure path
      _ -> plugin (exprAnn expr) ("component! argument " <> label <> " must be a path")
  case values of
    [p,slot,event] -> do
      let names = pathIdents p
      when (any (isJust . segGenerics) (pathSegments p)) $
        invalid (pathAnn p) "E2017: a component module takes no generic arguments"
      storage <- simple "storage" slot
      variant <- simple "event" event
      target <- resolveHere table ns (pathAnn p) names
      case Map.lookup target (items table) of
        Just (Definition _ (ItemModule _ attrs _ _ _) _) | component attrs -> pure ()
        _ -> invalid (pathAnn p) ("E0006: expected a #[starknet::component] module at " <> nameText target)
      let generated = "HasComponentImpl_" <> lastName (QualName names)
      pure (Binding sp names target storage variant generated)
    _ -> malformed
  where
    malformed = plugin sp "expected component!(path: module, storage: member, event: variant)"
    simple label path = case pathSegments path of
      [Segment _ name Nothing] | not (pathDollar path) -> pure (identText name)
      _ -> plugin (pathAnn path) ("component! argument " <> label <> " must be a simple identifier")

data Layout = Layout
  { storageFields :: [Member Span]
  , substates :: [(Text,[Text])]
  , eventTags :: [Variant Span]
  , defaultEvent :: Bool
  }

-- Flat members inherit the enclosing path. Validate annotations on every
-- declaration even if none of its projections is used by a function.
storageSelector :: Member Span -> Expansion (Maybe Text)
storageSelector (Member sp attrs _ key _) =
  case [a | a <- attrs, pathIdents (attrPath a) `elem` [["flat"],["substorage"],["rename"]]] of
    [] -> pure (Just (identText key))
    [attr] -> case (pathIdents (attrPath attr),fromMaybe [] (attrArgs attr)) of
      (["flat"],[]) -> pure Nothing
      (["substorage"],_) | identifier attrs "substorage" == Just "v0" -> pure Nothing
      (["rename"],[Arg _ [] (ArgUnnamed (EString _ literal))]) ->
        Just <$> either (plugin sp) pure (decodeString literal)
      _ -> plugin sp "invalid storage member attribute"
    _ -> plugin sp "multiple storage member attributes"

layout :: Bool -> Span -> [Item Span] -> Expansion Layout
layout isContract sp body = do
  let structs = [(a,attrs,fields) | ItemStruct a attrs _ key _ fields <- body, identText key == "Storage"]
      label = if isContract then "contract" else "component"
  fields <- case structs of
    [(a,attrs,fields)] -> do
      unless (has ["storage"] attrs) (plugin a "Storage must be annotated with #[storage]")
      pure fields
    _ -> plugin sp ("a " <> label <> " must define a Storage struct")
  mapM_ storageSelector fields
  slots <- fmap catMaybes $ forM fields $ \(Member a attrs _ name ty) ->
    if not (has ["substorage"] attrs) then pure Nothing else do
      unless (identifier attrs "substorage" == Just "v0") (plugin a "only #[substorage(v0)] is supported")
      case ty of
        EPath p | "Storage" : owner <- reverse (pathIdents p) ->
          pure (Just (identText name,reverse owner))
        _ -> plugin a "#[substorage] requires a type ending in ::Storage"
  forM_ body $ \item -> case itemName item of
    Just (name,_) | name /= "Event", has ["event"] (itemAttributes item) ->
      plugin (itemAnn item) "a type annotated with #[event] must be named Event"
    _ -> pure ()
  let events = [(a,attrs,vs) | ItemEnum a attrs _ name _ vs <- body, identText name == "Event"] <>
               [(a,attrs,[]) | ItemStruct a attrs _ name _ _ <- body, identText name == "Event"]
  tags <- case events of
    [] -> pure []
    [(a,attrs,vs)] -> do
      unless (has ["event"] attrs) (plugin a "Event must be annotated with #[event]")
      unless (Event.derivesEvent attrs || any eventImpl body)
        (invalid a "E2311: missing starknet::Event implementation for Event")
      pure vs
    _ -> invalid sp "E2118: duplicate Event declaration"
  pure (Layout fields slots tags (null events))
  where
    eventImpl (ItemImpl _ _ _ _ _ path _) = lastName (QualName (pathIdents path)) == "Event"
    eventImpl _ = False

bindings :: Index -> [Text] -> Layout -> [Item Span] -> Expansion [Binding]
bindings table ns storage body = do
  links <- sequence [parseBinding table ns sp tree | item@(ItemInlineMacro sp _ _ tree) <- body, componentMacro item]
  forM_ links $ \binding -> do
    let slot = bindingSlot binding
        event = bindingEvent binding
        sp = bindingSite binding
    unless (isJust (lookup slot (substates storage))) $
      plugin sp (slot <> " is not a #[substorage(v0)] member of Storage")
    case [ty | Variant _ _ name ty <- eventTags storage, identText name == event] of
      [Just (EPath path)] -> do
        actual <- resolveEvent path
        let QualName target = bindingTarget binding
        unless (actual == QualName (target <> ["Event"]))
          (invalid (pathAnn path) ("E2041: event payload must be " <> nameText (bindingTarget binding) <> "::Event"))
      [] -> plugin sp (event <> " is not a nested variant of the contract Event enum")
      _ -> invalid sp "E2041: expected the component event as payload"
  forM_ (zip links (scanl (flip Set.insert) Set.empty (map bindingImpl links))) $ \(link,seen) ->
    when (Set.member (bindingImpl link) seen)
      (invalid (bindingSite link) ("E2118: duplicate component implementation " <> bindingImpl link))
  pure links
  where
    -- The component plugin synthesizes an empty Event when none is
    -- declared. Resolve its module first so the generated name is legal.
    resolveEvent path = case reverse (pathIdents path) of
      "Event" : rest@(_ : _) -> do
        QualName owner <- resolveHere table ns (pathAnn path) (reverse rest)
        pure (QualName (owner <> ["Event"]))
      names -> resolveHere table ns (pathAnn path) (reverse names)

-- Interface function selectors are hashes of the entry point name alone.
-- Their owner and the originating implementation remain separate metadata.
entry :: QualName -> Text -> FunctionDecl Span -> Entry
entry origin kind fn =
  let name = identText (fnName fn)
      UserTypeId hash = userTypeId (T.unpack name)
      selector = if name `elem` ["__default__","__l1_default__"] then 0 else hash
      view = case fnParams fn of
        Param _ _ _ (Just (EUnary _ UAt _)) : _ -> True
        _ -> False
      inputs = [identText key | Param _ _ key _ <- drop 1 (fnParams fn)]
  in Entry name kind origin Nothing selector view inputs

-- Plugin diagnostics precede type checking, even for unused methods.
-- Type aliases and the exact state identity are checked on the call
-- that a wrapper makes to its body.
validateEntry :: [Attribute Span] -> FunctionDecl Span -> Expansion ()
validateEntry attrs fn = do
  let sp = fnAnn fn
      raw = has ["raw_output"] attrs
      felt path = pathIdents path `elem` [["felt252"],["core","felt252"]]
      isSpan (EPath p) = case reverse (pathSegments p) of
        Segment _ name (Just (GenericArgs _ [GenericArgUnnamed _ (EPath item)])) : _ ->
          identText name == "Span" && felt item
        _ -> False
      isSpan _ = False
  when (has ["constructor"] attrs && identText (fnName fn) /= "constructor")
    (plugin sp "the constructor function must be named constructor")
  when (isJust (fnGenerics fn)) (plugin sp "entry points cannot have generic parameters")
  args <- case fnParams fn of
    Param _ _ self _ : rest | identText self == "self" -> pure rest
    _ -> plugin sp "the first entry point parameter must be self"
  when (has ["l1_handler"] attrs) $ case args of
    Param _ _ name (Just (EPath t)) : _
      | identText name `elem` ["from_address","_from_address"], felt t -> pure ()
    _ -> plugin sp "an L1 handler needs from_address: felt252 after self"
  when raw $ do
    forM_ args $ \(Param site mods _ _) -> when (ModRef `elem` mods)
      (plugin site "raw_output does not permit reference parameters")
    unless (maybe False isSpan (fnReturn fn)) (plugin sp "raw_output requires Span<felt252>")

entries :: Index -> [Text] -> [Binding] -> [Item Span] -> Expansion [(Entry,[Item Span])]
entries table ns links body = concat <$> traverse scan body
  where
    scan = \case
      ItemFunction _ attrs _ fn _ -> method (QualName ns) "" "" Nothing False attrs fn
      ItemImpl _ attrs _ name _ _ methods ->
        implementation (QualName (ns <> [identText name])) (identText name) Nothing attrs (fromMaybe [] methods)
      ItemImplAlias a attrs _ alias _ path | identifier attrs "abi" == Just "embed_v0" -> do
        -- #[embeddable_as] introduces a new name beside the generic
        -- component implementation. It may be imported under a local alias.
        q <- resolveHere table ns a (pathIdents path)
        let possible = [(actual,methods)
              | (actual,Definition _ (ItemImpl _ as _ _ _ _ (Just methods)) _) <- impls table
              , actual == q || (itemScope actual == itemScope q && identifier as "embeddable_as" == Just (lastName q))]
        case possible of
          [(real,methods)] -> do
            -- The ABI plugin derives its generated trait path from the
            -- component module. Importing just the adapter still works for
            -- ordinary impl aliases, but loses this path for embed_v0.
            when (real /= q && length (pathIdents path) == 1)
              (invalid a "E0006: embedded component trait needs a module-qualified adapter")
            let link = if real == q then find ((== QualName (itemScope real)) . bindingTarget) links else Nothing
            implementation real (identText alias) link attrs methods
          [] -> unsupported a ("unresolved embedded Starknet implementation " <> nameText q)
          _ -> invalid a ("E2118: ambiguous embedded implementation " <> nameText q)
      _ -> pure []
    implementation owner local link attrs methods =
      let embedded = identifier attrs "abi" == Just "embed_v0"
          exposed = embedded || identifier attrs "abi" == Just "per_item"
          path = case link of
            Nothing -> local
            Just binding -> T.intercalate "::" (bindingPath binding <> [lastName owner])
      in concat <$> sequence [method owner (local <> "__") (path <> "::") (bindingSlot <$> link) embedded as fn
                              | exposed, ItemFunction _ as _ fn _ <- methods]
    method owner prefix path slot embedded attrs fn
      | has ["constructor"] attrs = expose "constructor"
      | has ["l1_handler"] attrs = expose "l1_handler"
      | embedded || has ["external"] attrs = expose "external"
      | otherwise = pure []
      where
        expose kind = do
          validateEntry attrs fn
          code <- Generate.wrapper prefix path slot (has ["raw_output"] attrs) fn
          let info = entry owner kind fn
              wrapper = QualName (ns <> ["__wrapper__" <> prefix <> entryName info])
          pure [(info {entryWrapper = Just wrapper},code)]

-- Consume component! after the ordinary declaration macros have settled.
-- The report is a source-level inventory. It does not assert that the body
-- of any entry point has been compiled or that a class was produced.
inspect :: Index -> Crate Span -> Expansion (Report,Crate Span)
inspect table = inspectWith table {items = Map.union (items table) adapters}
  where
    -- Predeclare the public names so a contract can import and rename an
    -- adapter before the component's body is expanded. Its source method
    -- signatures supply the ABI, while Generate.embedded changes the
    -- receiver and emits the actual implementation for type checking.
    adapters = Map.fromList
      [(QualName (ns <> [name]),def {defVisibility = VisPub})
      | (_,def@(Definition ns (ItemImpl _ attrs _ _ _ _ _) _)) <- impls table
      , Just name <- [identifier attrs "embeddable_as"]
      , Just (Definition _ (ItemModule _ as _ _ _) _) <- [Map.lookup (QualName ns) (items table)]
      , component as]

inspectWith :: Index -> Crate Span -> Expansion (Report,Crate Span)
inspectWith table crate = do
  (top,rootFile) <- file [] (crateFile crate)
  nested <- Map.traverseWithKey (\key (name,contents) -> fmap (name,) <$> file key contents) (crateModules crate)
  deps <- traverse (inspectWith table) (crateDependencies crate)
  let report = top <> foldMap fst nested <> foldMap fst deps
  pure (report,crate {crateFile = rootFile, crateModules = Map.map snd nested, crateDependencies = Map.map snd deps})
  where
    file key (SyntaxFile sp body) = inSourceFile crate key $ do
      (report,expanded) <- declarations (cratePrefix crate <> key) body
      pure (report,SyntaxFile sp expanded)
    declarations ns body = do
      changes <- traverse (declaration ns) body
      pure (foldMap fst changes,concatMap snd changes)
    declaration ns item = do
      case [attr | attr <- itemAttributes item, pathIdents (attrPath attr) == ["starknet","storage_node"]] of
        [] -> pure ()
        [_] -> case item of
          ItemStruct site annotations _ _ _ fields -> do
            when (Set.member "Store" (attributeNames annotations))
              (plugin site "a storage node cannot derive Store")
            mapM_ storageSelector fields
          _ -> plugin (itemAnn item) "a storage node must be a struct"
        _ -> plugin (itemAnn item) "duplicate storage node annotation"
      expandItem ns item
    expandItem ns item = case item of
      ItemModule sp attrs vis key children | contract attrs || component attrs -> do
        when (contract attrs && component attrs)
          (plugin sp "a module cannot be both a contract and a component")
        let name = ns <> [identText key]
        body <- maybe (plugin sp "a Starknet module requires an inline body") pure children
        storage <- layout (contract attrs) sp body
        links <- bindings table name storage body
        compiled <- if contract attrs then entries table name links body else pure []
        let exposed = map fst compiled
            wrappers = concatMap snd compiled
        let record = Unit (QualName name) (contract attrs)
              (maybe False packageDependency (cratePackage crate))
              [identText field | Member _ _ _ field _ <- storageFields storage]
              [identText tag | Variant _ _ tag _ <- eventTags storage] links exposed
        let labels = map entrySelector exposed
        when (length (nub labels) /= length labels) (plugin sp "duplicate Starknet entry point selector")
        (inner,decls) <- declarations name (filter (not . componentMacro) body)
        generated <- Generate.state sp (contract attrs) (defaultEvent storage) (substates storage)
        adapters <- if component attrs then fmap catMaybes $ forM decls $ \case
          itemImpl@(ItemImpl site annotations _ _ _ _ _) | has ["embeddable_as"] annotations ->
            case identifier annotations "embeddable_as" of
              Nothing -> plugin site "embeddable_as expects a single identifier"
              Just alias -> Just <$> Generate.embedded alias itemImpl
          _ -> pure Nothing
          else pure []
        events <- concat <$> traverse Event.derive generated
        emitter <- if contract attrs then Event.emitter sp else pure []
        attached <- concat <$> traverse (\link -> Generate.binding (bindingSite link)
          (bindingPath link) (bindingImpl link) (bindingEvent link)) links
        pure (Report [record] [] <> inner,
              [ItemModule sp attrs vis key (Just (decls <> generated <> adapters <> events <> emitter <> attached <> wrappers))])
      ItemModule sp attrs vis key (Just body) -> do
        (inner,decls) <- declarations (ns <> [identText key]) body
        pure (inner,[ItemModule sp attrs vis key (Just decls)])
      ItemTrait sp attrs vis key params methods | has ["starknet","interface"] attrs -> do
        let name = QualName (ns <> [identText key])
            actions = [fn | TraitFunction _ _ fn _ <- fromMaybe [] methods]
            iface = Interface name (map (entry name "external") actions)
        generated <- Generate.interface sp vis key params actions
        pure (Report [] [iface],item:generated)
      _ -> (mempty,) . (item:) <$> Event.derive item
