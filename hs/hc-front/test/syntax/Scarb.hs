-- | Exercise the public file loader. Every valid case has a local package
-- graph, so neither an installed Scarb nor a registry is required.
module Scarb (manifestFields, packageVersions, developmentGraph) where

import Data.Either (isLeft, isRight)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import HairyCairo.Front.Resolve.Project (loadProject, projectSources)
import HairyCairo.Front.Syntax.Crate (crateDependencies)
import System.Directory (canonicalizePath, createDirectoryIfMissing)
import System.FilePath ((</>))

library :: FilePath -> IO ()
library dir = do
  createDirectoryIfMissing True (dir </> "src")
  writeFile (dir </> "src/lib.cairo") "pub fn number()->u32 { 7 }"

package :: String -> String -> String
package name version = "[package]\nname='" <> name <> "'\nversion='" <> version <> "'\nedition='2024_07'\n"

manifestFields :: FilePath -> IO Bool
manifestFields dir = do
  library dir
  library (dir </> "helper")
  library (dir </> "plain")
  writeFile (dir </> "helper/Scarb.toml") (package "helper" "1.0.0")
  let main = package "app" "0.1.0"
      dep = main <> "[dependencies]\n"
      valid =
        [ main
        , package "_app1" "1.0.0"
        , dep <> "helper.path='helper'\nhelper.version='^1'\n"
        , main <> "[dependencies.helper]\npath='helper'\n[dependencies]\n"
        , main <> "[package.metadata]\nnotes={info = {count=3}, tags=['a','b']}\n"
        , main <> "[[test]]\nname='a'\n[test.extra]\nvalue=3\n[[test]]\nname='b'\n[test.extra]\nvalue=4\n"
        ]
      invalid =
        [ "[package]\nname='trial'\n"
        , main <> "[package]\nauthors=[]\n"
        , main <> "name='other'\n"
        , main <> "[[package]]\nname='other'\n"
        , main <> "[package.metadata]\ntags=[{x=1,x=2}]\n"
        , dep <> "helper = {path='helper',path='plain'}\n"
        , dep <> "helper = {path='helper'}\nhelper.version='1'\n"
        , dep <> "helper = '1'\n[dependencies.helper]\npath='helper'\n"
        , dep <> "helper.path='helper'\nhelper='1'\n"
        , dep <> "helper.path='helper'\n[dependencies.helper]\nversion='1'\n"
        , dep <> "helper={path='helper',git='example'}\n"
        , dep <> "helper={path='helper',branch='main'}\n"
        , dep <> "helper={path='helper',registry='relative'}\n"
        , dep <> "helper={path='helper',unknown=true}\n"
        , dep <> "helper={path='helper',version=1}\n"
        , dep <> "helper={path=3}\n"
        , dep <> "other={path='helper'}\n"
        , dep <> "plain.path='plain'\n"
        , dep <> "helper=false\n"
        ] ++ [package name "0.1.0" | name <- ["", "_", "a-b", "a.b", "App", "3bad", "mod", "self", "core"]]
      check fields = writeFile (dir </> "Scarb.toml") fields >> loadProject dir
  accepted <- traverse check valid
  rejected <- traverse check invalid
  pure (all isRight accepted && all isLeft rejected)

packageVersions :: FilePath -> IO Bool
packageVersions dir = do
  let dep = dir </> "helper"
      compareEdge (version, requirement) = do
        writeFile (dir </> "Scarb.toml") $
          package "app" "0.1.0" <> "[dependencies]\nhelper={path='helper',version='" <> requirement <> "'}\n"
        writeFile (dep </> "Scarb.toml") (package "helper" version)
        loadProject dir
      valid =
        [ ("0.1.9", "0.1.0"), ("0.0.1", "^0.0.1"), ("0.2.5", "^0"), ("0.0.5", "0.0")
        , ("1.2.3", "1"), ("1.2.3", "1.x"), ("1.2.3", "1.2.*"), ("1.7.0", "^1.2.3")
        , ("1.2.6", "~1.2.3"), ("2.1.5", ">= 2, < 2.2"), ("3.1.7", ">3.0, <=3.1")
        , ("1.2.3-rc.10", ">=1.2.3-rc.2, <1.2.3"), ("1.2.3+build.01", "=1.2.3+other")
        , ("1.2.3", ">=1.2.3-alpha"), ("18446744073709551615.0.0", "*")
        ]
      invalid =
        [ ("0.2.0", "0.1"), ("0.0.2", "^0.0.1"), ("1.3.0", "~1.2.3")
        , ("2.0.0", "1"), ("2.1.0", "1.*"), ("1.2.3", ">1.2"), ("0.9.0", ">=1.0")
        , ("1.2.3-rc.1", "*"), ("1.2.3-rc.1", ">=1.2.2-alpha"), ("1.2.3-rc.1", ">1.2.3-rc.2")
        ] ++ [(bad, "*") | bad <- ["", "1.2", "01.2.3", "1.2.3-04", "1.2.3+", "18446744073709551616.0.0"]]
          ++ [("1.2.3", bad) | bad <- ["", "v1", ">=1 <2", "=1.*.3", "*.*", "1.2.03", "1.2.3-"]]
  mapM_ library [dir, dep]
  accepted <- traverse compareEdge valid
  rejected <- traverse compareEdge invalid
  pure (all isRight accepted && all isLeft rejected)

developmentGraph :: FilePath -> IO Bool
developmentGraph base = do
  dir <- canonicalizePath base
  let member = dir </> "app"
      dev = dir </> "helper"
      path folder = folder </> "Scarb.toml"
      root members = writeFile (path dir) $
        "[workspace]\nmembers=" <> members <> "\n[workspace.dependencies]\n"
        <> "helper={path='helper',version='1'}\n"
      child = writeFile (path dev)
      load = loadProject member
  library member
  library dev
  -- Library builds consult the dev manifest without compiling its sources
  -- or exposing its declarations as regular package dependencies.
  writeFile (dev </> "src/lib.cairo") "fn broken("
  writeFile (path member) $
    package "app" "0.1.0" <> "[dev-dependencies]\nhelper.workspace=true\ncairo_test='*'\n"
  child (package "helper" "1.0.0")
  root "['app','helper']"
  valid <- load
  let expected = Set.fromList [path dir, path member, path dev, member </> "src/lib.cairo"]
      checked crate = Map.null (crateDependencies crate) && Set.fromList (projectSources crate) == expected
  child (package "helper" "2.0.0")
  mismatch <- load
  child (package "app" "1.0.0")
  conflict <- load
  child (package "helper" "1.0.0")
  root "['app','*']"
  repeated <- load
  pure (either (const False) checked valid && all isLeft [mismatch, conflict, repeated])
