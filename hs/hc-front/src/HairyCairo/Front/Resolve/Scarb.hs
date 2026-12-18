-- | Resolve local Scarb packages and workspace-inherited fields. An explicit
-- member path selects a package. A virtual workspace can select its sole
-- member automatically. Dependency paths are relative to their declaration.
module HairyCairo.Front.Resolve.Scarb
  ( ScarbPlan (..)
  , resolveScarb
  ) where

import Control.Monad (filterM, forM, forM_, unless, when)
import Data.Char (isAsciiLower, isDigit)
import Data.List (foldl', nub, sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Resolve.Features
import HairyCairo.Front.Resolve.Manifest
import HairyCairo.Front.Resolve.Version (Version, parseVersion, parseRequirement)
import HairyCairo.Front.Syntax.Token (keywordKind)
import System.Directory (canonicalizePath, doesDirectoryExist, doesFileExist, listDirectory)
import System.FilePath
  ( isAbsolute, makeRelative, normalise, splitDirectories, takeDirectory, (</>) )

type Requirement = (Text, Version -> Bool)

data ScarbPlan = ScarbPlan
  { scarbManifest :: FilePath
  , scarbName :: Text
  , scarbVersion :: (Text, Version)
  , scarbEdition :: Text
  , scarbEntry :: FilePath
  , scarbFeatures :: Set Text
  , scarbEnabled :: Set Text
  , scarbDependencies :: Map Text (FilePath, Request)
  , scarbRequirements :: Map Text Requirement
  , scarbInputs :: [FilePath]
  }

data Workspace = Workspace FilePath Manifest

-- Compute a fixed point before reading any Cairo modules. If a second
-- parent enables a new feature, revisit that dependency and any children
-- reached through a newly active feature. Repeated edges with no new
-- requests stop immediately, even for a malformed cyclic package graph.
resolveScarb :: FilePath -> Load (Map FilePath ScarbPlan)
resolveScarb root = visit Map.empty [(root, defaults)]
  where
    visit seen [] = do
      let plans = Map.map snd seen
      mapM_ (validateEdges plans) plans
      pure plans
    visit plans ((file, requested) : rest) = do
      let previous = fst <$> Map.lookup file plans
          combined = maybe requested (<> requested) previous
      if previous == Just combined then visit plans rest else do
        plan <- readScarb combined file
        visit (Map.insert file (combined, plan) plans) (Map.elems (scarbDependencies plan) ++ rest)

-- Check each edge, not only the edge that first caused a package to be
-- loaded. The same dependency can be requested by independent parents.
validateEdges :: Map FilePath ScarbPlan -> ScarbPlan -> Load ()
validateEdges plans plan =
  forM_ (Map.toList (scarbDependencies plan)) $ \(name, (path, _)) -> do
    dep <- required ("dependency " <> name) (Map.lookup path plans)
    unless (scarbName dep == name)
      (problem ("dependency " <> name <> " resolves to package " <> scarbName dep <> " at " <> T.pack path))
    forM_ (Map.lookup name (scarbRequirements plan)) $ \(requirement, accepts) -> do
      let (actual, version) = scarbVersion dep
      unless (accepts version)
        (problem ("dependency " <> name <> " version " <> actual <> " does not satisfy " <> requirement))

readScarb :: Request -> FilePath -> Load ScarbPlan
readScarb request file = do
  fields <- manifest file
  let workspace = entries "workspace" fields
      own = Workspace file workspace
  case stringAt ["name"] (entries "package" fields) of
    Just _ -> do
      (context, inputs) <-
        if not (null workspace) then pure (Just own, [])
        else if needsWorkspace fields then findWorkspace file
        else pure (Nothing, [])
      package request file fields context inputs
    Nothing | null workspace -> problem "expected [package].name or [workspace].members in Scarb.toml"
    Nothing -> do
      patterns <- memberPatterns workspace
      members <- expandMembers (takeDirectory file) patterns
      case filter (/= file) members of
        [] -> problem "Scarb workspace has no member packages"
        [one] -> do
          member <- manifest one
          package request one member (Just own) [file]
        several -> unavailable ("select a workspace member by its directory or manifest path: "
                        <> T.intercalate ", " (map (T.pack . makeRelative (takeDirectory file)) several))

package :: Request -> FilePath -> Manifest -> Maybe Workspace -> [FilePath] -> Load ScarbPlan
package request file fields context inputs = do
  let base = takeDirectory file
      options = entries "package" fields
      deps = entries "dependencies" fields
      names = nub [n | (n : _, _) <- deps]
  name <- required "package.name" (stringAt ["name"] options)
  packageName name
  when (name == "core") (problem "package name core conflicts with the standard library")
  edition <- inheritedString "edition" options context
  raw <- inheritedString "version" options context >>= required "package.version"
  version <- required ("package.version " <> raw) (parseVersion raw)
  features <- case lookup ["experimental-features"] options of
    Nothing | null (entries "experimental-features" options) -> pure []
    Just (Array flags) -> traverse (quoted "experimental feature") flags
    _ -> problem "expected an array of experimental features"
  paths <- catMaybes <$> traverse (dependencyPath base context deps) names
  let requirements = Map.fromList [(n, v) | (n, _, Just v) <- paths]
      sources = Map.fromList [(n, p) | (n, p, _) <- paths]
  (selected, dependencies) <- selectFeatures request fields sources
  when (isJust (lookup ["source-path"] (entries "lib" fields)))
    (problem "lib target cannot specify a custom source-path")
  pure (ScarbPlan file name (raw, version) (fromMaybe "2023_01" edition) (base </> "src/lib.cairo")
          (Set.fromList features) selected dependencies requirements (file : inputs))

packageName :: Text -> Load ()
packageName name =
  let starts c = isAsciiLower c || c == '_'
      valid c = starts c || isDigit c
      reserved = ["self", "super", "assert", "yield", "in", "dyn", "where"]
   in case T.uncons name of
        Just (first, rest) | starts first && T.all valid rest && not (isJust (keywordKind name))
                          && name `notElem` reserved -> pure ()
        _ -> problem ("invalid Scarb package name " <> name)

required :: Text -> Maybe a -> Load a
required label = maybe (problem ("missing or invalid Scarb " <> label)) pure

quoted :: Text -> Value -> Load Text
quoted _ (Quoted value) = pure value
quoted name _ = problem ("expected a quoted " <> name)

relativeTo :: FilePath -> Text -> FilePath
relativeTo base name = let path = T.unpack name in if isAbsolute path then path else base </> path

-- A member can inherit via both dotted keys and inline tables. A direct
-- edition does not inherit a workspace edition unless explicitly requested.
needsWorkspace :: Manifest -> Bool
needsWorkspace fields = any requests fieldsToCheck
  where
    fieldsToCheck = entries "package" fields ++ entries "dependencies" fields
    requests ([_, "workspace"], _) = True
    requests ([_], Record inner) = isJust (lookup ["workspace"] inner)
    requests _ = False

inheritedString :: Text -> Manifest -> Maybe Workspace -> Load (Maybe Text)
inheritedString name options context = case (lookup [name] options, entries name options) of
  (Nothing, []) -> pure Nothing
  (Just (Quoted val), []) -> pure (Just val)
  (value, [(["workspace"], Scalar "true")]) -> do
    case value of
      Nothing -> pure ()
      Just (Record _) -> pure ()
      _ -> problem ("conflicting direct and inherited values for package." <> name)
    Workspace _ workspace <- workspaceFor ("package." <> name) context
    Just <$> required ("workspace.package." <> name) (stringAt [name] (entries "package" workspace))
  _ -> problem ("expected a string or workspace inheritance for package." <> name)

workspaceFor :: Text -> Maybe Workspace -> Load Workspace
workspaceFor name = maybe (problem ("cannot inherit " <> name <> " outside a Scarb workspace")) pure

dependencyPath :: FilePath -> Maybe Workspace -> Manifest -> Text
               -> Load (Maybe (Text, (FilePath, Request), Maybe Requirement))
dependencyPath base context deps name = do
  packageName name
  local <- dependencyFields deps
  (origin, options, inherited) <- case lookup ["workspace"] local of
    Nothing -> pure (base, local, [])
    Just (Scalar "true") -> do
      let conflicts = [key | (key : _, _) <- local, key `notElem` ["workspace", "features", "default-features"]]
      unless (null conflicts) (problem ("cannot override inherited dependency source for " <> name))
      Workspace source workspace <- workspaceFor ("dependencies." <> name) context
      let shared = entries "dependencies" workspace
      unless (any ((== [name]) . take 1 . fst) shared) (problem ("missing workspace dependency " <> name))
      spec <- dependencyFields shared
      when (isJust (lookup ["workspace"] spec)) (problem ("recursive workspace dependency " <> name))
      pure (takeDirectory source, spec, spec)
    _ -> problem ("expected workspace = true for " <> name)
  request <- dependencyRequest local inherited
  let given key = isJust (lookup [key] options)
      selectors = filter given ["rev", "branch", "tag"]
  when (given "git" && given "path")
    (problem ("cannot specify both git and path for " <> name))
  when (length selectors > 1 || (not (null selectors) && not (given "git")))
    (problem ("invalid git selector for " <> name))
  requirement <- forM (stringAt ["version"] options) $ \raw ->
    (raw,) <$> maybe (problem ("invalid version requirement for " <> name <> ": " <> raw)) pure
                       (parseRequirement raw)
  case stringAt ["path"] options of
    Just path -> do
      let localManifest = relativeTo origin path </> "Scarb.toml"
      present <- fileIO (doesFileExist localManifest)
      unless present (problem ("missing Scarb.toml for dependency " <> name <> " at " <> T.pack localManifest))
      target <- fileIO (canonicalizePath localManifest)
      pure (Just (name, (target, request), requirement))
    Nothing | not (given "version" || given "git") -> problem ("missing source for dependency " <> name)
            | name `elem` ["core", "starknet"] && not (given "git" || given "registry") -> pure Nothing
            | otherwise -> unavailable ("expected local path dependency for " <> name)
  where
    dependencyFields fields = do
      options <- case lookup [name] fields of
        Just value@(Quoted _) -> pure [(["version"], value)]
        Just (Record pairs) -> pure pairs
        Nothing -> pure (entries name fields)
        _ -> problem ("expected a version string or table for dependency " <> name)
      forM_ options $ \case
        ([key], _) | key `elem` ["features", "default-features", "workspace"] -> pure ()
        ([key], value) | key `elem` ["path", "version", "git", "registry", "branch", "tag", "rev"] ->
          quoted ("dependency " <> name <> "." <> key) value >> pure ()
        (fieldsPath, _) -> problem ("unknown dependency field " <> name <> "." <> T.intercalate "." fieldsPath)
      pure options

-- Only search ancestor manifests when a member requests inheritance. Record
-- every manifest opened so the CLI can reject an output colliding with one.
findWorkspace :: FilePath -> Load (Maybe Workspace, [FilePath])
findWorkspace member = search [] (takeDirectory dir)
  where
    dir = takeDirectory member
    search inputs parent = do
      let source = parent </> "Scarb.toml"
          up = takeDirectory parent
          continue previous
            | parent == up = pure (Nothing, reverse previous)
            | otherwise = search previous up
      present <- fileIO (doesFileExist source)
      if not present then continue inputs else do
        workspace <- entries "workspace" <$> manifest source
        patterns <- memberPatterns workspace
        let next = source : inputs
            relative = components (makeRelative parent dir)
        if any (\patternPath -> matches "**" segment patternPath relative) patterns
          then pure (Just (Workspace source workspace), reverse next)
          else continue next

components :: FilePath -> [FilePath]
components = filter (/= ".") . splitDirectories . normalise

memberPatterns :: Manifest -> Load [[FilePath]]
memberPatterns workspace = case lookup ["members"] workspace of
  Nothing -> pure []
  Just (Array values) -> forM values $ \value -> do
    raw <- T.unpack <$> quoted "workspace member" value
    when (null raw) (problem "empty Scarb workspace member")
    when (isAbsolute raw || any (`elem` ("[]" :: String)) raw)
      (unavailable ("unsupported workspace member pattern " <> T.pack raw))
    pure (components raw)
  _ -> problem "expected an array of workspace member paths"

-- Dynamic programming for '*' inside a directory component and '**' over
-- components. Each row says which prefixes of the input match so far.
matches :: Eq a => a -> (a -> b -> Bool) -> [a] -> [b] -> Bool
matches star accepts patternParts input = case reverse (foldl' step initial patternParts) of
  ok : _ -> ok
  [] -> False
  where
    initial = True : map (const False) input
    step previous token
      | token == star = scanl1 (||) previous
      | otherwise = False : zipWith (\before value -> before && accepts token value) previous input

segment :: FilePath -> FilePath -> Bool
segment = matches '*' (\c value -> c == '?' || c == value)

-- Root selection expands only directory components. Canonical ancestor paths
-- bound recursive glob traversal even in the presence of symlink cycles.
expandMembers :: FilePath -> [[FilePath]] -> Load [FilePath]
expandMembers base patterns = do
  paths <- concat <$> traverse (expand Set.empty base) patterns
  pure (Set.toAscList (Set.fromList paths))
  where
    expand _ dir [] = do
      let candidate = dir </> "Scarb.toml"
      present <- fileIO (doesFileExist candidate)
      if present then (: []) <$> fileIO (canonicalizePath candidate) else pure []
    expand seen dir tokens@(component : rest)
      | component == "**" = do
          actual <- fileIO (canonicalizePath dir)
          if Set.member actual seen then pure [] else do
            here <- expand seen dir rest
            dirs <- children dir "*"
            nested <- traverse (\child -> expand (Set.insert actual seen) child tokens) dirs
            pure (here <> concat nested)
      | any (`elem` ("*?" :: String)) component = do
          dirs <- children dir component
          concat <$> traverse (\child -> expand seen child rest) dirs
      | otherwise = expand seen (dir </> component) rest
    children dir pat = do
      present <- fileIO (doesDirectoryExist dir)
      if not present then pure [] else do
        names <- sort <$> fileIO (listDirectory dir)
        filterM (fileIO . doesDirectoryExist) [dir </> name | name <- names, segment pat name]
