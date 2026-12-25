-- | Discover project roots and load local package dependencies. See
-- cairo-lang-compiler/src/project.rs and cairo-lang-project/src/lib.rs.
-- Filesystem access is confined to the loader. Resolution itself stays pure.
module HairyCairo.Front.Resolve.Project
  ( loadProject
  , loadProjectWith
  , loadProjectFor
  , loadProjectWithMetadataFor
  , withEdition
  , sourceRoots
  , projectSources
  ) where

import Control.Monad (forM, unless, when)
import Control.Monad.Except (ExceptT (..), runExceptT)
import Data.List (nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Expand.Attributes (enabledWith)
import HairyCairo.Front.Parser (SyntaxError (..))
import HairyCairo.Front.Resolve.Manifest
import HairyCairo.Front.Resolve.Metadata (loadMetadata)
import HairyCairo.Front.Resolve.Scarb
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Syntax.Crate
import HairyCairo.Sierra.Target (CairoTarget, defaultCairoTarget)
import System.Directory (canonicalizePath, doesDirectoryExist, doesFileExist)
import System.Environment (lookupEnv)
import System.FilePath (takeDirectory, takeExtension, takeFileName, (</>))

loadProject :: FilePath -> IO (Either SyntaxError (Crate Span))
loadProject = loadProjectWith True

-- | A direct Cairo file, a directory with lib.cairo or src/lib.cairo, a Cairo
-- project manifest, or a Scarb package or workspace with local dependencies.
loadProjectWith :: Bool -> FilePath -> IO (Either SyntaxError (Crate Span))
loadProjectWith = loadProjectFor defaultCairoTarget

loadProjectFor :: CairoTarget -> Bool -> FilePath -> IO (Either SyntaxError (Crate Span))
loadProjectFor version metered path = do
  metadata <- lookupEnv "HC_SCARB_METADATA"
  loadProjectWithMetadataFor version metered metadata path

-- | Explicit metadata selects a trusted, already-resolved Scarb graph for
-- package inputs. Direct .cairo files and cairo_project.toml are unchanged.
loadProjectWithMetadataFor :: CairoTarget -> Bool -> Maybe FilePath -> FilePath -> IO (Either SyntaxError (Crate Span))
loadProjectWithMetadataFor version metered metadata path = runExceptT (load Map.empty Set.empty False path)
  where
    load known ancestors dependency input = do
      target <- fileIO (canonicalizePath input)
      isDirectory <- fileIO (doesDirectoryExist target)
      root <- if isDirectory then discover target else pure target
      when (Set.member root ancestors) (problem ("cyclic project dependency " <> T.pack root))
      let active = Set.insert root ancestors
          base = takeDirectory root
          source cfg file = do
            crate <- ExceptT (loadCrateFor version (either (const True) id . enabledWith metered cfg) file)
            pure crate {crateConfig = cfg}
          library name edition cfg file = do
            unless (edition `elem` editions)
              (unavailable ("unsupported Cairo edition " <> edition))
            when (T.null name) (problem "empty package name")
            crate <- source cfg file
            pure crate {cratePackage = Just (Package name edition dependency)}
      case takeFileName root of
        "cairo_project.toml" -> do
          fields <- manifest root
          let roots = entries "crate_roots" fields
              settings ident = case entries ident (entries "override" (entries "config" fields)) of
                [] -> entries "global" (entries "config" fields)
                local -> local
              package ident = fromMaybe ident (stringAt ["name"] (settings ident))
              identifiers = [ident | ([ident], _) <- roots]
              -- Parallel versions of the same dependency have the same public
              -- name and distinct discriminators in upstream's crate table.
              key ident | length (filter ((== package ident) . package) identifiers) > 1 = ident
                        | otherwise = package ident
              features options = Set.fromList
                [flag | ([flag], Scalar "true") <- entries "experimental_features" options]
              imports options = do
                let dependencies = entries "dependencies" options
                    names = nub [n | (n : _, _) <- dependencies, n /= "core"]
                fmap Map.fromList $ forM names $ \n -> do
                  let dependencyOptions = entries n dependencies
                  depId <- maybe (problem ("missing crate discriminator for " <> n)) pure
                    (stringAt ["discriminator"] dependencyOptions)
                  unless (depId `elem` identifiers && package depId == n)
                    (problem ("unknown crate dependency " <> n <> " with discriminator " <> depId))
                  pure (n, key depId)
          crates <- forM roots $ \case
            ([ident], Quoted dir) -> do
              let options = settings ident
                  edition = fromMaybe "2023_01" (stringAt ["edition"] options)
              bindings <- imports options
              cfg <- configuration options
              crate <- library (key ident) edition cfg (base </> T.unpack dir </> "lib.cairo")
              pure (ident, crate {crateFeatures = features options, crateImports = Just bindings})
            _ -> problem "expected a named Cairo crate root directory"
          case crates of
            [] -> problem "missing [crate_roots] in cairo_project.toml"
            (_, main) : rest -> pure main {crateDependencies = Map.fromList rest, crateManifests = [root]}
        "Scarb.toml" | Just file <- metadata -> loadMetadata version metered root file
        "Scarb.toml" -> do
          plans <- if Map.member root known then pure known else resolveScarb root
          plan <- maybe (problem ("missing Scarb package " <> T.pack root)) pure (Map.lookup root plans)
          let selected = scarbManifest plan
          when (Set.member selected ancestors) (problem ("cyclic project dependency " <> T.pack selected))
          let flags = Set.map (\flag -> ("feature", Just flag)) (scarbEnabled plan)
              cfg = InheritConfig (Set.insert ("target", Just "lib") flags)
          main <- library (scarbName plan) (scarbEdition plan) cfg (scarbEntry plan)
          libraries <- traverse (load plans (Set.insert selected active) True . fst) (scarbDependencies plan)
          pure main {crateDependencies = libraries, crateFeatures = scarbFeatures plan,
                     crateManifests = scarbInputs plan}
        "lib.cairo" -> do
          let stem = takeFileName (if isDirectory then target else base)
          library (T.pack stem) defaultEdition compilerConfig root
        _ | takeExtension root == ".cairo" -> source compilerConfig root
          | otherwise -> problem ("expected a Cairo source or package at " <> T.pack root)

    discover base = do
      let project = case metadata of
            Just _ -> ["Scarb.toml", "cairo_project.toml"]
            Nothing -> ["cairo_project.toml", "Scarb.toml"]
          choices = project <> ["lib.cairo", "src" </> "lib.cairo"]
          first [] = problem ("no Cairo project at " <> T.pack base)
          first (candidate : rest) = do
            present <- fileIO (doesFileExist (base </> candidate))
            if present then pure (base </> candidate) else first rest
      first choices

-- | Choose the edition of a file without a manifest. A manifest names its own.
withEdition :: Text -> Crate a -> Either SyntaxError (Crate a)
withEdition edition crate
  | edition `notElem` editions = refuse ("unknown Cairo edition " <> edition)
  | not (null (crateManifests crate)) = refuse "the manifest of the project names the edition"
  | otherwise = pure crate {crateEdition = edition, cratePackage = change <$> cratePackage crate}
  where
    refuse = Left . SyntaxError "FE-SYN-6" (Span 0 0)
    change package = package {packageEdition = edition}

-- | A cfg_set may contain bare names or pairs of a key and a value.
-- Even an explicit empty set overrides the compiler defaults.
configuration :: Manifest -> Load Configuration
configuration options = case lookup ["cfg_set"] options of
  Nothing -> pure compilerConfig
  Just (Array values) -> ExplicitConfig . Set.fromList <$> traverse entry values
  _ -> problem "expected cfg_set to be an array"
  where
    entry (Quoted name) = pure (name, Nothing)
    entry (Array [Quoted name, Quoted value]) = pure (name, Just value)
    entry _ = problem "expected a cfg name or a pair of strings"

-- | All package roots in deterministic dependency order.
sourceRoots :: Crate a -> [FilePath]
sourceRoots crate = concatMap sourceRoots (Map.elems (crateDependencies crate)) ++ [crateRoot crate]

-- | Every manifest and source file read by this compilation, including
-- dependencies. This allows the CLI to reject colliding output paths.
projectSources :: Crate a -> [FilePath]
projectSources = Set.toAscList . paths
  where
    paths crate = Set.fromList (crateRoot crate : crateManifests crate <> map fst (Map.elems (crateModules crate)))
                  <> foldMap paths (crateDependencies crate)
