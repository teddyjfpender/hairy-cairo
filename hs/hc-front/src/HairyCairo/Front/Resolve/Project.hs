-- | Discover project roots and load local package dependencies. See
-- cairo-lang-compiler/src/project.rs and cairo-lang-project/src/lib.rs.
-- Filesystem access is confined to the loader. Resolution itself stays pure.
module HairyCairo.Front.Resolve.Project
  ( loadProject
  , loadProjectWith
  , sourceRoots
  ) where

import Control.Monad (forM, unless, when)
import Control.Monad.Except (ExceptT (..), runExceptT, throwError)
import Data.ByteString qualified as BS
import Data.List (nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8')
import HairyCairo.Front.Expand.Attributes (enabled)
import HairyCairo.Front.Parser (SyntaxError (..))
import HairyCairo.Front.Resolve.Manifest
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Syntax.Crate
import System.Directory (canonicalizePath, doesDirectoryExist, doesFileExist)
import System.FilePath (takeDirectory, takeExtension, takeFileName, (</>))
import System.IO.Error (tryIOError)

type Load = ExceptT SyntaxError IO

problem :: Text -> Load a
problem = throwError . SyntaxError "FE-SYN-6" (Span 0 0)

unavailable :: Text -> Load a
unavailable = throwError . SyntaxError "FE-SEM-0" (Span 0 0)

fileIO :: IO a -> Load a
fileIO action = ExceptT $ do
  result <- tryIOError action
  pure $ case result of
    Left ex -> Left (SyntaxError "FE-SYN-6" (Span 0 0) (T.pack (show ex)))
    Right a -> Right a

loadProject :: FilePath -> IO (Either SyntaxError (Crate Span))
loadProject = loadProjectWith True

-- | A direct Cairo file, a directory with lib.cairo or src/lib.cairo, a Cairo
-- project manifest, or a Scarb package with local path dependencies.
loadProjectWith :: Bool -> FilePath -> IO (Either SyntaxError (Crate Span))
loadProjectWith metered path = runExceptT (load Set.empty False path)
  where
    load ancestors dependency input = do
      target <- fileIO (canonicalizePath input)
      isDirectory <- fileIO (doesDirectoryExist target)
      root <- if isDirectory then discover target else pure target
      when (Set.member root ancestors) (problem ("cyclic project dependency " <> T.pack root))
      let active = Set.insert root ancestors
          base = takeDirectory root
          source file = ExceptT (loadCrateWith (either (const True) id . enabled metered) file)
          library name edition file = do
            unless (edition `elem` ["2023_01", "2023_10", "2023_11", "2024_07", "2025_12"])
              (unavailable ("unsupported Cairo edition " <> edition))
            when (T.null name) (problem "empty package name")
            crate <- source file
            pure crate {cratePackage = Just (Package name edition dependency)}
      case takeFileName root of
        "cairo_project.toml" -> do
          fields <- manifest root
          let roots = entries "crate_roots" fields
              settings name = fromMaybe "2023_01" $
                case stringAt ["config", "override", name, "edition"] fields of
                  Nothing -> stringAt ["config", "global", "edition"] fields
                  present -> present
              features name =
                let flags prefix = Map.fromList [(flag, value) | (key, Scalar value) <- fields,
                      [flag] <- [drop (length prefix) key], take (length prefix) key == prefix]
                    global = flags ["config", "global", "experimental_features"]
                    local = flags ["config", "override", name, "experimental_features"]
                 in Map.keysSet (Map.filter (== "true") (local <> global))
          crates <- forM roots $ \case
            ([name], Quoted dir) -> do
              crate <- library name (settings name) (base </> T.unpack dir </> "lib.cairo")
              pure (name, crate {crateFeatures = features name})
            _ -> problem "expected a named Cairo crate root directory"
          case crates of
            [] -> problem "missing [crate_roots] in cairo_project.toml"
            (_, main) : rest -> pure main {crateDependencies = Map.fromList rest}
        "Scarb.toml" -> do
          fields <- manifest root
          name <- maybe (unavailable "expected a Scarb package with [package].name") pure
            (stringAt ["package", "name"] fields)
          let edition = fromMaybe "2023_01" (stringAt ["package", "edition"] fields)
              entry = fromMaybe "src/lib.cairo" (stringAt ["lib", "path"] fields)
          main <- library name edition (base </> T.unpack entry)
          features <- case lookup ["package", "experimental-features"] fields of
            Nothing -> pure Set.empty
            Just (Array flags) -> Set.fromList <$> forM flags (\case
              Quoted flag -> pure flag
              _ -> problem "expected a quoted experimental feature")
            _ -> problem "expected an array of experimental features"
          let deps = entries "dependencies" fields
              names = nub [n | (n : _, _) <- deps, n `notElem` ["core", "starknet"]]
              localPath n = case lookup [n] deps of
                Just (Record options) -> stringAt ["path"] options
                _ -> stringAt [n, "path"] deps
          libraries <- forM names $ \n -> case localPath n of
            Just dir -> (n,) <$> load active True (base </> T.unpack dir)
            Nothing -> unavailable ("expected local path dependency for " <> n)
          pure main {crateDependencies = Map.fromList libraries, crateFeatures = features}
        "lib.cairo" -> do
          let stem = takeFileName (if isDirectory then target else base)
          library (T.pack stem) "2023_01" root
        _ | takeExtension root == ".cairo" -> source root
          | otherwise -> problem ("expected a Cairo source or package at " <> T.pack root)

    discover base = do
      let choices = ["cairo_project.toml", "Scarb.toml", "lib.cairo", "src" </> "lib.cairo"]
          first [] = problem ("no Cairo project at " <> T.pack base)
          first (candidate : rest) = do
            present <- fileIO (doesFileExist (base </> candidate))
            if present then pure (base </> candidate) else first rest
      first choices

manifest :: FilePath -> Load Manifest
manifest file = do
  bytes <- fileIO (BS.readFile file)
  text <- either (const (problem ("invalid UTF-8 in " <> T.pack file))) pure (decodeUtf8' bytes)
  either problem pure (readManifest file text)

-- | All package roots in deterministic dependency order.
sourceRoots :: Crate a -> [FilePath]
sourceRoots crate = concatMap sourceRoots (Map.elems (crateDependencies crate)) ++ [crateRoot crate]
