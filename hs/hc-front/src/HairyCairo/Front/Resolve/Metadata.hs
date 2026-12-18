-- | An opt-in, offline Scarb v1 compilation graph. The JSON is a trusted
-- build input just like a path manifest. It may name sources outside the
-- workspace. Verify the selected package, edges and source targets before
-- loading them. No plugin executable or command from the metadata is run.
module HairyCairo.Front.Resolve.Metadata (loadMetadata) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, forM, unless, when)
import Control.Monad.Except (ExceptT (..))
import Data.Aeson (FromJSON (..), Value (..), eitherDecodeStrict', withObject, (.:), (.:?), (.!=))
import Data.Aeson.Types (Parser)
import Data.ByteString qualified as BS
import Data.Foldable (toList)
import Data.List (nub)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isNothing)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Attributes (enabledWith)
import HairyCairo.Front.Resolve.Manifest (Load, fileIO, problem, unavailable)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax.Crate
import HairyCairo.Sierra.Target (CairoTarget)
import System.Directory (canonicalizePath, doesFileExist)
import System.FilePath
  (isAbsolute, makeRelative, splitDirectories, takeDirectory, takeExtension, takeFileName)

type Flags = Set (Text,Maybe Text)

data Metadata = Metadata FilePath (Set Text) [Source] [Unit]

data Source = Source
  { sourceId :: Text
  , sourceName :: Text
  , sourceEdition :: Text
  , sourceRoot :: FilePath
  , sourceManifest :: FilePath
  , sourceEntries :: [FilePath]
  , sourceDependencies :: Set Text
  , sourceFeatures :: Set Text
  }

data Unit = Unit
  { unitPackage :: Text
  , unitKind :: Text
  , unitEntry :: FilePath
  , unitComponents :: [Component]
  , unitPlugins :: Set Text
  , unitConfig :: Flags
  }

data Component = Component
  { componentId :: Text
  , componentPackage :: Text
  , componentName :: Text
  , componentEntry :: FilePath
  , componentConfig :: Maybe Flags
  , componentEdges :: Maybe [Text]
  }

flags :: [Value] -> Parser Flags
flags = fmap Set.fromList . traverse parse
  where
    parse (String name) = pure (name,Nothing)
    parse (Array pair) | [String k,String v] <- toList pair = pure (k,Just v)
    parse _ = fail "expected a cfg name or string pair"

instance FromJSON Metadata where
  parseJSON = withObject "Scarb metadata" $ \o -> do
    version <- o .: "version"
    unless (version == (1 :: Int)) (fail "expected Scarb metadata --format-version 1")
    workspace <- o .: "workspace"
    Metadata <$> workspace .: "manifest_path" <*> workspace .: "members"
      <*> o .: "packages" <*> o .: "compilation_units"

instance FromJSON Source where
  parseJSON = withObject "Scarb package" $ \o -> do
    targets <- o .: "targets"
    entries <- traverse (.: "source_path") targets
    deps <- o .: "dependencies"
    names <- forM deps $ \dep -> do
      kind <- dep .:? "kind"
      name <- dep .: "name"
      pure (if kind == Just ("dev" :: Text) then Nothing else Just name)
    Source <$> o .: "id" <*> o .: "name" <*> o .:? "edition" .!= "2023_01"
      <*> o .: "root" <*> o .: "manifest_path" <*> pure entries
      <*> pure (Set.fromList (catMaybes names)) <*> o .:? "experimental_features" .!= Set.empty

instance FromJSON Unit where
  parseJSON = withObject "Scarb compilation unit" $ \o -> do
    target <- o .: "target"
    plugins <- o .:? "cairo_plugins" .!= []
    pluginIds <- traverse (\p -> p .: "component_dependency_id" <|> p .: "package") plugins
    Unit <$> o .: "package" <*> target .: "kind" <*> target .: "source_path"
      <*> o .: "components_data" <*> pure (Set.fromList pluginIds) <*> (o .: "cfg" >>= flags)

instance FromJSON Component where
  parseJSON = withObject "Scarb compilation unit component" $ \o -> do
    pkg <- o .: "package"
    deps <- o .:? "dependencies"
    Component <$> o .:? "id" .!= pkg <*> pure pkg <*> o .: "name" <*> o .: "source_path"
      <*> (o .:? "cfg" >>= traverse flags) <*> traverse (traverse (.: "id")) deps

loadMetadata :: CairoTarget -> Bool -> FilePath -> FilePath -> Load (Crate Span)
loadMetadata version metered supplied file = do
  metadata <- fileIO (canonicalizePath file)
  bytes <- fileIO (BS.readFile metadata)
  Metadata workspace members sources units <- either (problem . ("invalid Scarb metadata: " <>) . T.pack)
                                                    pure (eitherDecodeStrict' bytes)
  packages <- unique "package" [(sourceId pkg,pkg) | pkg <- sources]
  workspaceFile <- manifestPath workspace
  -- The package selected on the command line must be a workspace member.
  -- For a virtual root, only a single buildable member is unambiguous.
  membersByPath <- forM (Set.toList members) $ \ident -> do
    pkg <- required "workspace member" ident packages
    path <- manifestPath (sourceManifest pkg)
    pure (path,ident)
  let buildable = [u | u <- units, unitKind u `elem` ["lib","starknet-contract"]]
      ids = case [ident | (path,ident) <- membersByPath, path == supplied] of
        [] | supplied == workspaceFile -> [ident | (_,ident) <- membersByPath, any ((== ident) . unitPackage) buildable]
        names -> names
  selected <- case nub ids of
    [ident] -> pure ident
    [] -> problem "Scarb metadata does not describe this package"
    _ -> unavailable "select one Scarb workspace member by its manifest path"
  let candidates = filter ((== selected) . unitPackage) buildable
      contracts = filter ((== "starknet-contract") . unitKind) candidates
  unit <- case if null contracts then candidates else contracts of
    [one] -> pure one
    [] -> unavailable "no lib or starknet-contract compilation unit in Scarb metadata"
    _ -> unavailable "ambiguous Scarb compilation unit"
  components <- unique "component" [(componentId c,c) | c <- unitComponents unit]
  mainId <- case [componentId c | c <- unitComponents unit, componentPackage c == selected] of
    [ident] -> pure ident
    _ -> problem "expected a unique main component in Scarb metadata"
  let ordered = Map.toAscList components
      -- Distinct versions of a transitive package need distinct internal
      -- identities. Its public spelling is recovered per importing crate.
      key i c | length (filter ((== componentName c) . componentName) (unitComponents unit)) == 1 =
                  componentName c
              | otherwise = componentName c <> "$" <> T.pack (show i)
      keys = Map.fromList [(ident,key i c) | (i,(ident,c)) <- zip [0 :: Int ..] ordered]
  graph <- forM components $ \c -> do
    pkg <- required "component package" (componentPackage c) packages
    unless (componentName c == sourceName pkg && not (T.null (sourceName pkg)))
      (problem "inconsistent Scarb component name")
    dependencies unit components keys pkg c
  let readComponent ident = do
        c <- required "component" ident components
        pkg <- required "source package" (componentPackage c) packages
        imports <- required "import graph" ident graph
        name <- required "component identity" ident keys
        path <- manifestPath (sourceManifest pkg)
        base <- absolute (sourceRoot pkg)
        entry <- absolute (componentEntry c)
        entries <- traverse absolute (sourceEntries pkg)
        unless (takeDirectory path == base && inside base entry && takeExtension entry == ".cairo"
                && entry `elem` entries) (problem ("undeclared Scarb source target for " <> name))
        when (ident == mainId) $ do
          target <- absolute (unitEntry unit)
          unless (entry == target) (problem "Scarb component does not match the selected target")
        let edition = sourceEdition pkg
            cfg = InheritConfig (fromMaybe (unitConfig unit) (componentConfig c))
        unless (edition `elem` ["2023_01", "2023_10", "2023_11", "2024_07", "2025_12"])
          (unavailable ("unsupported Cairo edition " <> edition))
        crate <- ExceptT (loadCrateFor version (either (const True) id . enabledWith metered cfg) entry)
        pure crate {cratePackage = Just (Package name edition (ident /= mainId)), crateImports = Just imports,
                    crateFeatures = sourceFeatures pkg, crateConfig = cfg, crateManifests = [path]}
  -- Load each reachable dependency once. In particular, Scarb 2.6 supplied
  -- only package-level dependency names. Their conservative transitive
  -- closure can contain cycles even for a successful compilation unit.
  byName <- unique "component identity" [(name,ident) | (ident,name) <- Map.toList keys]
  let legacy = all (isNothing . componentEdges) components
  reachable <- visit legacy graph byName Set.empty Set.empty mainId
  main <- readComponent mainId
  libraries <- forM (Set.toList (Set.delete mainId reachable)) $ \ident -> do
    name <- required "component identity" ident keys
    (name,) <$> readComponent ident
  pure main {crateDependencies = Map.fromList libraries,
             crateManifests = nub (metadata:workspaceFile:supplied:crateManifests main)}

dependencies :: Unit -> Map Text Component -> Map Text Text -> Source -> Component -> Load (Map Text Text)
dependencies unit components keys pkg c = do
  let names = sourceDependencies pkg
      -- Early v1 Scarb producers supplied the selected component list but
      -- no per-component edges. A dependency name must resolve uniquely.
      byName = [componentId other | other <- unitComponents unit, Set.member (componentName other) names]
      edges = nub (fromMaybe (componentId c : byName) (componentEdges c))
  -- Scarb includes the component itself in the namespace. This permits
  -- package-qualified paths, including paths in plugin-generated code. A
  -- project may also list itself explicitly, hence the repeated identifier.
  bindings <- forM (filter (`Set.notMember` unitPlugins unit) edges) $ \ident -> do
    other <- required "dependency component" ident components
    let name = componentName other
    unless (ident == componentId c || name == "core" || Set.member name names)
      (problem ("undeclared Scarb dependency " <> name <> " in " <> sourceName pkg))
    key <- required "dependency identity" ident keys
    pure (name,key)
  unique "dependency name" (filter ((/= "core") . fst) bindings)

visit :: Bool -> Map Text (Map Text Text) -> Map Text Text -> Set Text -> Set Text -> Text -> Load (Set Text)
visit legacy graph names active seen ident
  | not legacy && Set.member ident active = problem "cyclic dependency in Scarb metadata"
  | Set.member ident seen = pure seen
  | otherwise = do
      imports <- required "import graph" ident graph
      let next ready key = do
            child <- required "component" key names
            if child == ident then pure ready else visit legacy graph names (Set.insert ident active) ready child
      foldM next (Set.insert ident seen) (Map.elems imports)

required :: Text -> Text -> Map Text a -> Load a
required label key = maybe (problem ("missing Scarb " <> label <> " " <> key)) pure . Map.lookup key

unique :: Text -> [(Text,a)] -> Load (Map Text a)
unique label entries = do
  let result = Map.fromList entries
  unless (Map.size result == length entries) (problem ("duplicate Scarb " <> label))
  pure result

absolute :: FilePath -> Load FilePath
absolute path = do
  unless (isAbsolute path) (problem "Scarb metadata paths must be absolute")
  fileIO (canonicalizePath path)

manifestPath :: FilePath -> Load FilePath
manifestPath file = do
  path <- absolute file
  present <- fileIO (doesFileExist path)
  unless (takeFileName path == "Scarb.toml" && present) (problem ("invalid Scarb manifest " <> T.pack file))
  pure path

inside :: FilePath -> FilePath -> Bool
inside base entry =
  let rel = makeRelative base entry
  in not (isAbsolute rel) && ".." `notElem` splitDirectories rel
