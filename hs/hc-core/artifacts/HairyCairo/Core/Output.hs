{-# LANGUAGE CPP #-}

-- | Validate destinations together and stage complete artifacts in their
-- destination directories. No file is opened for replacement until all
-- renderers and all temporary writes have succeeded.
module HairyCairo.Core.Output (ArtifactFile, writeArtifacts) where

import Control.Exception (bracket, mask, onException)
import Control.Monad (unless, when)
import qualified Data.ByteString.Lazy as LBS
import System.Directory
  ( canonicalizePath, copyFileWithMetadata, copyPermissions, doesFileExist
  , doesDirectoryExist, getPermissions, removeFile, renameFile, writable
  )
import System.FilePath (equalFilePath, takeDirectory)
import System.IO (Handle, hClose, openBinaryTempFileWithDefaultPermissions)
import System.IO.Error (isDoesNotExistError, tryIOError)
#ifndef mingw32_HOST_OS
import System.Posix.Files (deviceID, fileID, getFileStatus, isRegularFile)
#endif

type ArtifactFile = (FilePath, LBS.ByteString)

data Identity = Identity FilePath (Maybe (Integer,Integer))

identity :: Bool -> FilePath -> IO Identity
identity output path = do
  absolute <- canonicalizePath path
  when output $ do
    directory <- doesDirectoryExist absolute
    when directory (ioError (userError ("output is a directory: " <> path)))
    existing <- doesFileExist absolute
    when existing $ do
      permissions <- getPermissions absolute
      unless (writable permissions) (ioError (userError ("output is read-only: " <> path)))
#ifdef mingw32_HOST_OS
  pure (Identity absolute Nothing)
#else
  -- canonicalizePath handles symlinks. Different names for one hard link
  -- require comparing the file identity on the same device as well.
  status <- tryIOError (getFileStatus absolute)
  case status of
    Right st -> do
      when (output && not (isRegularFile st))
        (ioError (userError ("output is not a regular file: " <> path)))
      pure (Identity absolute (Just (toInteger (deviceID st), toInteger (fileID st))))
    Left err | isDoesNotExistError err -> pure (Identity absolute Nothing)
             | otherwise -> ioError err
#endif

distinct :: [Identity] -> [Identity] -> Bool
distinct _ [] = True
distinct known (current : rest) =
  not (any (same current) known) && distinct (current : known) rest
  where
    same (Identity x i) (Identity y j) =
      equalFilePath x y || maybe False (\inode -> Just inode == j) i

-- Each temporary name is reserved by an exclusive open. A later failure
-- cleans up the staging files without truncating an earlier destination.
scratch :: FilePath -> (FilePath -> Handle -> IO a) -> IO a
scratch target action = bracket
  (openBinaryTempFileWithDefaultPermissions (takeDirectory target) ".hc-hs.tmp")
  (\(path,h) -> do
    _ <- tryIOError (hClose h)
    _ <- tryIOError (removeFile path)
    pure ())
  (uncurry action)

writeArtifacts :: [FilePath] -> [ArtifactFile] -> IO ()
writeArtifacts sources files = do
  inputs <- traverse (identity False) sources
  outputs <- traverse (identity True . fst) files
  unless (distinct inputs outputs)
    (ioError (userError "input and output paths must be distinct"))
  stage [] [(path,contents) | (Identity path _, (_,contents)) <- zip outputs files]
  where
    stage prepared [] = install (reverse prepared)
    stage prepared ((path,contents) : rest) = scratch path $ \tmp h -> do
      LBS.hPut h contents
      hClose h
      exists <- doesFileExist path
      when exists (copyPermissions path tmp)
      stage ((tmp,path) : prepared) rest

    -- A rename commits each individual file atomically. Retain a backup
    -- while committing later outputs so an I/O failure can roll back.
    install [] = pure ()
    install ((tmp,path) : rest) = do
      let commit rollback = mask $ \restore -> do
            renameFile tmp path
            restore (install rest) `onException` rollback
      exists <- doesFileExist path
      if exists
        then scratch path $ \backup h -> do
          hClose h
          copyFileWithMetadata path backup
          commit (renameFile backup path)
        else commit (removeFile path)
