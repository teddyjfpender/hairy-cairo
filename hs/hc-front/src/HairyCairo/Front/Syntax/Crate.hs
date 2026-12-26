-- | File modules for a Cairo crate (cairo-lang-defs/src/db.rs, module_dir
-- and submodule_path_override). Each file keeps its own byte coordinate system.
module HairyCairo.Front.Syntax.Crate
  ( Crate (..)
  , Package (..)
  , Configuration (..)
  , compilerConfig
  , defaultEdition
  , editions
  , singleFileCrate
  , sourceCrate
  , loadCrate
  , loadCrateWith
  , loadCrateFor
  , parseFile
  , sourcePosition
  , sourcePath
  , inSourceFile
  ) where

import Control.Monad (foldM, when)
import Control.Monad.Except (ExceptT (..), liftEither, runExceptT, throwError)
import Data.ByteString qualified as BS
import Data.List (find, foldl')
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8', encodeUtf8)
import HairyCairo.Front.Parser (SyntaxError (..), parseCairoFor)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Literal (decodeString)
import HairyCairo.Sierra.Target (CairoTarget, defaultCairoTarget)
import System.Directory (canonicalizePath, doesDirectoryExist)
import System.FilePath (isAbsolute, splitDirectories, splitDrive, takeDirectory, (</>), (<.>))
import System.IO.Error (tryIOError)

-- | The module map excludes the root and inline modules. Its keys are logical
-- paths from the root, e.g. ["outer","child"] even if outer is inline.
data Crate a = Crate
  { crateRoot :: FilePath
  , crateFile :: SyntaxFile a
  , crateModules :: Map [Text] (FilePath, SyntaxFile a)
    -- | Exact text for source-sensitive macros such as assert!. Root key [].
  , crateSources :: Map [Text] Text
  , cratePackage :: Maybe Package
    -- | The edition of a file that belongs to no package.
  , crateEdition :: Text
  , crateDependencies :: Map Text (Crate a)
  , crateFeatures :: Set.Set Text
  , crateConfig :: Configuration
    -- | Explicit import graph for a multi-root Cairo manifest. Scarb uses the
    -- keys of its immediate path dependencies instead.
  , crateImports :: Maybe (Map Text Text)
    -- | Generated aliases for $defsite paths. The keys are fresh with respect
    -- to the entire project, including dependencies.
  , crateMacroScopes :: Map Text [Text]
  , crateManifests :: [FilePath]
    -- | Automatic gas withdrawal can add a panic exit on recursive paths.
  , crateMetered :: Bool
    -- | Also applies to generated tokens, file modules and local dependencies.
  , crateTarget :: CairoTarget
  }
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

-- | A package root is named by its manifest. A standalone .cairo file instead
-- receives the synthetic enclosing module used by the compiler driver.
data Package = Package
  { packageName :: Text
  , packageEdition :: Text
  , packageDependency :: Bool
  }
  deriving stock (Eq, Show)

-- | A Cairo cfg_set replaces the compiler defaults. Scarb targets add keys
-- to those defaults. Experimental compiler flags stay in crateFeatures.
data Configuration
  = InheritConfig (Set.Set (Text, Maybe Text))
  | ExplicitConfig (Set.Set (Text, Maybe Text))
  deriving stock (Eq, Show)

-- | What the official compiler takes for a file without a manifest.
defaultEdition :: Text
defaultEdition = "2023_01"

editions :: [Text]
editions = ["2023_01", "2023_10", "2023_11", "2024_07", "2025_12"]

compilerConfig :: Configuration
compilerConfig = InheritConfig Set.empty

singleFileCrate :: FilePath -> SyntaxFile a -> Crate a
singleFileCrate path root =
  Crate path root Map.empty Map.empty Nothing defaultEdition Map.empty Set.empty compilerConfig Nothing Map.empty [] True defaultCairoTarget

sourceCrate :: FilePath -> Text -> SyntaxFile a -> Crate a
sourceCrate path text root = (singleFileCrate path root) {crateSources = Map.singleton [] text}

-- | Spans remain byte ranges. The displayed location is one-based and
-- counts Unicode scalar values from the beginning of the source line.
-- A generated location outside the original file has only a path.
sourcePosition :: FilePath -> Text -> Span -> Text
sourcePosition path source (Span start _)
  | start >= 0, start <= BS.length bytes
  , Right before <- decodeUtf8' (BS.take start bytes) =
      T.pack path <> coordinate (T.count "\n" before) <> coordinate (T.length (snd (T.breakOnEnd "\n" before)))
  | otherwise = T.pack path
  where
    bytes = encodeUtf8 source
    coordinate offset = ":" <> T.pack (show (offset + 1))

sourcePath :: Crate a -> [Text] -> FilePath
sourcePath crate key = maybe (crateRoot crate) fst (Map.lookup key (crateModules crate))

-- | Attach a location at the file boundary, before processing siblings
-- or dependencies with independent byte offsets.
inSourceFile :: Crate a -> [Text] -> Either SyntaxError b -> Either SyntaxError b
inSourceFile crate key (Left err) | Just text <- Map.lookup key (crateSources crate) =
  Left (located (sourcePath crate key) text err)
inSourceFile _ _ value = value

located :: FilePath -> Text -> SyntaxError -> SyntaxError
located path text err = err {errMessage = sourcePosition path text (errSpan err) <> ": " <> errMessage err}

-- | Read bytes directly to preserve CRLFs and byte-exact source offsets.
parseFile :: FilePath -> IO (Either SyntaxError (SyntaxFile Span))
parseFile path = runExceptT (snd <$> readSource defaultCairoTarget (Span 0 0) path)

type Load = ExceptT SyntaxError IO

fileIO :: Span -> IO a -> Load a
fileIO location action = ExceptT $ do
  result <- tryIOError action
  pure $ case result of
    Left ex -> Left (SyntaxError "FE-SYN-6" location (T.pack (show ex)))
    Right value -> Right value

readSource :: CairoTarget -> Span -> FilePath -> Load (Text, SyntaxFile Span)
readSource target location path = do
  bytes <- fileIO location (BS.readFile path)
  source <- case decodeUtf8' bytes of
    Left _ -> throwError (SyntaxError "FE-SYN-6" location (T.pack path <> ": invalid UTF-8"))
    Right text -> pure text
  case parseCairoFor target source of
    Left err -> throwError (located path source err)
    Right file -> pure (source, file)

-- | Load every declared file, including test modules. A caller doing conditional
-- compilation can filter module declarations via 'loadCrateWith'.
loadCrate :: FilePath -> IO (Either SyntaxError (Crate Span))
loadCrate = loadCrateWith (const True)

loadCrateWith :: ([Attribute Span] -> Bool) -> FilePath -> IO (Either SyntaxError (Crate Span))
loadCrateWith = loadCrateFor defaultCairoTarget

loadCrateFor :: CairoTarget -> ([Attribute Span] -> Bool) -> FilePath -> IO (Either SyntaxError (Crate Span))
loadCrateFor target enabled source = runExceptT $ do
  let origin = Span 0 0
  directory <- fileIO origin (doesDirectoryExist source)
  let path = if directory then source </> "lib.cairo" else source
  canonical <- fileIO origin (canonicalizePath path)
  (text, root) <- readSource target origin path
  let base = takeDirectory canonical
  (modules, sources) <- gather base base [] (Set.singleton canonical) (Map.empty, Map.singleton [] text) (fileItems root)
  pure (singleFileCrate path root) {crateModules = modules, crateSources = sources, crateTarget = target}
  where
    -- Default module names use the logical module directory. A #[path(...)]
    -- override is relative to the directory defining the parent module, even
    -- when the parent is inline or its source was itself redirected.
    gather base dir prefix ancestors = foldM $ \state@(files, sources) -> \case
      ItemModule a attrs _ name inline | enabled attrs -> do
        let child = T.unpack (identText name)
            key = prefix ++ [identText name]
            nested = gather dir (dir </> child) key
        case inline of
          Just body -> nested ancestors state body
          Nothing -> do
            override <- liftEither (pathOverride attrs)
            let path = case override of
                  Nothing -> dir </> child <.> "cairo"
                  Just p -> resolveOverride base p
            canonical <- fileIO a (canonicalizePath path)
            when (Set.member canonical ancestors) $
              throwError (SyntaxError "FE-SYN-6" a ("cyclic file module " <> T.pack path))
            when (Map.member key files) $
              throwError (SyntaxError "FE-SYN-6" a ("duplicate file module " <> T.intercalate "::" key))
            (text, file) <- readSource target a canonical
            let updated = (Map.insert key (canonical, file) files, Map.insert key text sources)
            nested (Set.insert canonical ancestors) updated (fileItems file)
      _ -> pure state

-- Paths are relative to logical module directories which need not exist.
-- Resolve ".." before asking the OS to traverse a redirected directory.
resolveOverride :: FilePath -> FilePath -> FilePath
resolveOverride base p = foldl' segment root (splitDirectories relative)
  where
    (root, relative) = if isAbsolute p then splitDrive p else (base, p)
    segment dir "." = dir
    segment dir ".." = takeDirectory dir
    segment dir child = dir </> child

pathOverride :: [Attribute Span] -> Either SyntaxError (Maybe FilePath)
pathOverride attrs = case find ((== ["path"]) . pathIdents . attrPath) attrs of
  Nothing -> Right Nothing
  Just (Attribute a _ args) -> case args of
    Just [Arg _ [] (ArgUnnamed (EString _ literal))] -> case decodeString literal of
      Right path | not (T.null path || T.any (== '\0') path) -> Right (Just (T.unpack path))
      _ -> Left (SyntaxError "FE-SYN-6" a "invalid module path")
    _ -> Left (SyntaxError "FE-SYN-6" a "expected #[path(\"file.cairo\")]")
