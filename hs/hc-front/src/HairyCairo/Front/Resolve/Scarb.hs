-- | Resolve local Scarb packages and workspace-inherited fields. An explicit
-- member path selects a package. A virtual workspace can select its sole
-- member automatically. Dependency paths are relative to their declaration.
module HairyCairo.Front.Resolve.Scarb
  ( ScarbPlan (..)
  , resolveScarb
  ) where

import Control.Monad (filterM, forM, unless, when)
import Data.List (foldl', nub, sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Resolve.Features
import HairyCairo.Front.Resolve.Manifest
import System.Directory (canonicalizePath, doesDirectoryExist, doesFileExist, listDirectory)
import System.FilePath
  ( isAbsolute, makeRelative, normalise, splitDirectories, takeDirectory, takeFileName, (</>) )

data ScarbPlan = ScarbPlan
  { scarbManifest :: FilePath
  , scarbName :: Text
  , scarbEdition :: Text
  , scarbEntry :: FilePath
  , scarbFeatures :: Set Text
  , scarbEnabled :: Set Text
  , scarbDependencies :: Map Text (FilePath, Request)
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
    visit plans [] = pure (Map.map snd plans)
    visit plans ((file, requested) : rest) = do
      let previous = fst <$> Map.lookup file plans
          combined = maybe requested (<> requested) previous
      if previous == Just combined then visit plans rest else do
        plan <- readScarb combined file
        let children = [edge | edge@(path, _) <- Map.elems (scarbDependencies plan),
                               takeFileName path == "Scarb.toml"]
        visit (Map.insert file (combined, plan) plans) (children ++ rest)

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
      names = nub [n | (n : _, _) <- deps, n `notElem` ["core", "starknet"]]
  name <- required "package.name" (stringAt ["name"] options)
  edition <- inheritedString "edition" options context
  -- Version has no lowering effect, but an unresolved inheritance request
  -- would otherwise silently select a package outside of its workspace.
  _ <- inheritedString "version" options context
  features <- case lookup ["experimental-features"] options of
    Nothing | null (entries "experimental-features" options) -> pure []
    Just (Array flags) -> traverse (quoted "experimental feature") flags
    _ -> problem "expected an array of experimental features"
  paths <- forM names $ \n -> (n,) <$> dependencyPath base context deps n
  (selected, dependencies) <- selectFeatures request fields (Map.fromList paths)
  let entry = fromMaybe "src/lib.cairo" (stringAt ["path"] (entries "lib" fields))
  pure (ScarbPlan file name (fromMaybe "2023_01" edition) (relativeTo base entry)
          (Set.fromList features) selected dependencies (file : inputs))

required :: Text -> Maybe Text -> Load Text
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

dependencyPath :: FilePath -> Maybe Workspace -> Manifest -> Text -> Load (FilePath, Request)
dependencyPath base context deps name = do
  let local = entries name deps
  (origin, options, inherited) <- case lookup ["workspace"] local of
    Nothing -> pure (base, local, [])
    Just (Scalar "true") -> do
      let conflicts = [key | (key : _, _) <- local, key `elem` ["path", "git", "version", "branch", "tag", "rev"]]
      unless (null conflicts) (problem ("cannot override inherited dependency source for " <> name))
      Workspace source workspace <- workspaceFor ("dependencies." <> name) context
      let shared = entries "dependencies" workspace
      unless (any ((== [name]) . take 1 . fst) shared) (problem ("missing workspace dependency " <> name))
      let spec = entries name shared
      pure (takeDirectory source, spec, spec)
    _ -> problem ("expected workspace = true for " <> name)
  path <- maybe (unavailable ("expected local path dependency for " <> name)) pure (stringAt ["path"] options)
  let dir = relativeTo origin path
      localManifest = dir </> "Scarb.toml"
  -- Prefer the Scarb descriptor even if a directory also carries a
  -- cairo_project.toml used by a different build tool.
  present <- fileIO (doesFileExist localManifest)
  request <- dependencyRequest local inherited
  when (not present && request /= defaults)
    (problem ("feature selection requires a Scarb manifest for " <> name))
  target <- fileIO (canonicalizePath (if present then localManifest else dir))
  pure (target, request)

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
