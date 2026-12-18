-- | Explicit upstream front end for projects outside the native subset.
-- Only Sierra crosses the process boundary. The backend remains independent.
module HairyCairo.Cli.Upstream (compileUpstream) where

import Control.Exception (IOException, displayException, try)
import qualified Data.ByteString as BS
import qualified Data.Text as Text
import qualified Data.Text.Encoding as Text
import HairyCairo.Sierra.Target (CairoTarget (..), targetVersion)
import System.Directory (doesFileExist, findExecutable, makeAbsolute)
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.Process (readProcessWithExitCode)

findOracle :: CairoTarget -> IO FilePath
findOracle target = lookupEnv "HC_ORACLE" >>= \case
  Just exe -> pure exe
  Nothing -> discover names
  where
    names = [("hc-oracle-219", "rs/oracle-219/target/release/hc-oracle-219") | target == Cairo219]
            <> [("hc-oracle", "rs/target/release/hc-oracle")]
    discover [] = pure "hc-oracle"
    discover ((name, local) : rest) = findExecutable name >>= \case
      Just exe -> pure exe
      Nothing -> doesFileExist local >>= \found -> if found then pure local else discover rest

-- | Compile one file or a cairo_project.toml directory. An explicit source
-- argument following -- is data even if the path begins with a hyphen.
compileUpstream :: CairoTarget -> FilePath -> Bool -> IO (Either String BS.ByteString)
compileUpstream target path gas = do
  result <- try invoke
  pure $ case result of
    Left (e :: IOException) -> Left ("cannot run hc-oracle (set HC_ORACLE): " <> displayException e)
    Right r -> r
  where
    invoke = do
      exe <- findOracle target
      let expected = "cairo-lang " <> targetVersion target
      source <- makeAbsolute path
      (status, version, err) <- readProcessWithExitCode exe ["version"] ""
      case status of
        ExitFailure _ -> pure (Left ("hc-oracle version failed: " <> err))
        ExitSuccess | lines version /= [expected] ->
          pure (Left ("expected " <> expected <> " from hc-oracle, got " <> take 100 version))
        ExitSuccess -> do
          let args = ["compile", "-o", "-"] <> ["--no-gas" | not gas] <> ["--", source]
          (code, out, diag) <- readProcessWithExitCode exe args ""
          pure $ case code of
            ExitSuccess -> Right (Text.encodeUtf8 (Text.pack out))
            ExitFailure _ -> Left ("upstream compilation failed: " <> diag)
