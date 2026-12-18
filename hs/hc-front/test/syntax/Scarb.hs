-- | Exercise the public file loader. Every valid case has a local package
-- graph, so neither an installed Scarb nor a registry is required.
module Scarb (manifestFields, packageVersions, developmentGraph, metadataGraph) where

import Data.Aeson (Value (String), encodeFile, object, (.=))
import Data.Either (isLeft, isRight)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front (CairoTarget (Cairo222), compileCrate)
import HairyCairo.Front.Resolve.Project (loadProject, loadProjectWithMetadataFor, projectSources)
import HairyCairo.Front.Syntax.Crate (crateDependencies)
import System.Directory (canonicalizePath, createDirectoryIfMissing)
import System.FilePath ((</>))

library :: FilePath -> IO ()
library dir = do
  createDirectoryIfMissing True (dir </> "src")
  writeFile (dir </> "src/lib.cairo") "pub fn number()->u32 { 7 }"

-- One application, a registry dependency and an unrelated unit. No registry
-- is accessed. The graph determines which dependency and features are active.
metadataGraph :: FilePath -> IO Bool
metadataGraph base = do
  dir <- canonicalizePath base
  let app = dir </> "app"
      dep = dir </> "cache/helper"
      extra = dir </> "other"
      manifest folder = folder </> "Scarb.toml"
      src folder = folder </> "src/lib.cairo"
      file = dir </> "metadata.json"
      target kind path = object ["kind" .= String kind, "source_path" .= path]
      pkg :: Text -> FilePath -> FilePath -> [Text] -> Value
      pkg name folder entry deps = object
        [ "id" .= (name <> "-id"), "name" .= name, "root" .= folder, "manifest_path" .= manifest folder
        , "targets" .= [target "lib" entry, target "starknet-contract" entry]
        , "dependencies" .= [object ["name" .= d] | d <- deps]
        ]
      component :: Text -> FilePath -> [Text] -> Value
      component name path deps = object
        [ "package" .= (name <> "-id"), "name" .= name, "id" .= name, "source_path" .= path
        , "dependencies" .= [object ["id" .= d] | d <- name : deps]
        , "cfg" .= if name == "helper" then Just [[String "feature", String "math"]] else Nothing
        ]
      unit entry components = object
        [ "package" .= String "app-id", "target" .= target "starknet-contract" entry
        , "cfg" .= [[String "target", String "starknet-contract"]], "components_data" .= components
        ]
      root = pkg "app" app (src app) ["helper"]
      helper = pkg "helper" dep (src dep) []
      mainComponent = component "app" (src app) ["app","helper"]
      linked = component "helper" (src dep) []
      other = component "other" (src extra) []
      packages = [root,helper,pkg "other" extra (src extra) []]
      selected = unit (src app) [mainComponent,linked,other]
      load = loadProjectWithMetadataFor Cairo222 True
      check version entries units = do
        encodeFile file $ object
          [ "version" .= (version :: Int), "packages" .= entries, "compilation_units" .= units
          , "workspace" .= object ["manifest_path" .= manifest app, "members" .= [String "app-id"]]
          ]
        load (Just file) app
  mapM_ library [app,dep,extra]
  writeFile (manifest app) (package "app" "0.1.0" <> "[dependencies]\nhelper='1'\n")
  writeFile (manifest dep) (package "helper" "1.0.0")
  writeFile (manifest extra) (package "other" "1.0.0")
  writeFile (src app) $
    "#[cfg(target: \"starknet-contract\")] fn active() -> u32 { helper::number() }\n" <>
    "fn main() -> u32 { active() }"
  writeFile (src dep) "#[cfg(feature: \"math\")] pub fn number()->u32 { helper::answer() } fn answer()->u32 { 7 }"
  writeFile (src extra) "invalid, unreachable syntax"
  local <- load Nothing app
  valid <- check 1 packages [selected]
  mismatch <- load (Just file) dep
  direct <- load (Just (dir </> "missing.json")) (src app)
  rejected <- sequence
    [ check 2 packages [selected]
    , check 1 packages [selected,selected]
    , check 1 (helper : packages) [selected]
    , check 1 packages [unit (src dep) [mainComponent,linked]]
    , check 1 packages [unit (src app) [mainComponent,linked,linked]]
    , check 1 packages [unit (src app) [mainComponent]]
    , check 1 [pkg "app" app (src app) [],helper] [unit (src app) [mainComponent,linked]]
    , check 1 [root,pkg "helper" dep (src dep) ["app"]]
        [unit (src app) [mainComponent,component "helper" (src dep) ["app"]]]
    , check 1 [root,pkg "helper" dep (src app) []]
        [unit (src app) [mainComponent,component "helper" (src app) []]]
    ]
  let compiled crate = isRight (compileCrate crate True) && Map.keys (crateDependencies crate) == ["helper"]
        && Set.fromList (projectSources crate) == Set.fromList [manifest app,src app,manifest dep,src dep,file]
  pure (isLeft local && isLeft mismatch && isRight direct && all isLeft rejected && either (const False) compiled valid)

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
