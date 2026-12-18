-- | Resolution tests use synthetic packages, with no installed compiler or
-- corelib required. The differential suite separately checks the pinned tree.
module Resolution (resolution, project) where

import Data.Bifunctor (first)
import Data.Either (isLeft, isRight)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Text (Text)
import HairyCairo.Front.Core (QualName (..))
import HairyCairo.Front.Expand (expand, expandWith)
import HairyCairo.Front.Parser (parseCairo)
import HairyCairo.Front.Resolve
import HairyCairo.Front.Resolve.Corelib (loadCorelibAt)
import HairyCairo.Front.Resolve.Project
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Syntax.Crate
import System.Directory (createDirectory)
import System.FilePath ((</>))

collected :: Text -> Bool -> Text -> Either String Index
collected edition metered input = do
  syntax <- first show (parseCairo input)
  let crate = (sourceCrate "lib.cairo" input syntax) {cratePackage = Just (Package "test" edition False)}
  source <- first show (expandWith metered crate)
  first show (collect source)

resolution :: Bool
resolution = and
  [ path reexports ["f"] == Right ["test", "alpha", "one"]
  , path reexports ["ns", "one"] == Right ["test", "alpha", "one"]
  , path "mod a { pub mod b { pub fn f() {} } } use a::b::*;" ["f"] == Right ["test", "a", "b", "f"]
  , path "enum E { A, B } use E::{A as f};" ["f"] == Right ["test", "E", "A"]
  , path "mod a { pub(crate) fn f() {} } use a::f;" ["f"] == Right ["test", "a", "f"]
  , path "mod a { pub fn f() {} } mod b { pub use super::a::*; } use b::*;" ["f"] == Right ["test", "a", "f"]
  , isLeft (path "mod a { pub fn f() {} } mod b { pub fn f() {} } use a::*; use b::*;" ["f"])
  , isLeft (path "mod a { fn f() {} }" ["a", "f"])
  , isLeft (path "mod a { fn f() {} }" ["test", "a", "f"])
  , isLeft (path "" ["super", "f"])
  , isRight (collected "2023_10" True "mod a { fn f() {} } use a::f; fn main() {}")
  , isLeft (collected "2023_10" True "mod a {} use a::*; fn main() {}")
  , isLeft (collected "2023_11" True "mod a { fn f() {} } use a::f; fn main() {}")
  , isLeft (path "use a as b; use b as a;" ["a"])
  , isLeft (path "fn f() {} use f as f;" ["f"])
  , isLeft (path "use absent::function;" ["function"])
  , isLeft (path "trait Tr { type A; type A; }" ["Tr"])
  , isLeft (path "fn f() {} use f::*;" ["f"])
  , isRight (path "#[generate_trait] impl Id of Tr { fn id(self: u32) -> u32 { self } }" ["Tr", "id"])
  , isLeft (path "#[generate_trait] fn f() {}" ["f"])
  , fmap rootFns (collected "2024_07" False flags) == Right [QualName ["test", "fast"]]
  , fmap rootFns (collected "2024_07" True flags) == Right [QualName ["test", "gas"]]
  ]
  where
    path source names = do
      table <- collected "2024_07" True (source <> " fn main() {}")
      first show (resolvePath table (root table) (Span 0 0) names)
    flags = "#[cfg(test)] fn t() {} #[cfg(gas: \"disabled\")] fn fast() {} #[cfg(not(gas: \"disabled\"))] fn gas() {}"
    reexports = "pub mod alpha { pub fn one() {} } mod b { pub use super::alpha::{self as ns, one as f}; } use b::{ns, f};"

project :: FilePath -> IO Bool
project dir = do
  let src = dir </> "src"
      dep = dir </> "dep"
      core = dir </> "core"
      rootManifest = dir </> "Scarb.toml"
      depManifest = dep </> "Scarb.toml"
      package name = "[package]\nname = '" <> name <> "'\nedition = '2024_07'\n"
      program = "use util::exported as plus; #[cfg(test)] mod missing; mod child; fn main() {}"
      readProject = fmap (>>= expand) (loadProject dir)
  mapM_ createDirectory [src, dep, dep </> "src", core]
  writeFile rootManifest (package "app" <> "[dependencies]\nutil = { path = 'dep' } # local\n")
  writeFile depManifest (package "math")
  writeFile (src </> "lib.cairo") program
  writeFile (src </> "child.cairo") "use super::plus; fn f() {}"
  writeFile (dep </> "src" </> "lib.cairo") "pub use private::f as exported; mod private { pub fn f() {} }"
  writeFile (core </> "lib.cairo") "pub mod prelude { pub mod v2024_07 { pub use crate::Hidden; } } pub struct Hidden {} fn unused() {}"
  library <- loadCorelibAt True core
  sources <- readProject
  let good = do
        lib <- first show library
        crate <- first show sources
        table <- first show (collectWithCorelib lib crate)
        plus <- first show (resolvePath table ["app", "child"] (Span 0 0) ["plus"])
        viaPrelude <- first show (resolvePath table ["app"] (Span 0 0) ["Hidden"])
        pure (length (sourceRoots crate) == 2 && plus == ["math", "private", "f"]
              && rootFns table == map QualName [["app", "main"], ["app", "child", "f"]]
              && viaPrelude == ["core", "Hidden"] && isJust (lookupSignature table (QualName viaPrelude))
              && Map.notMember (QualName viaPrelude) (items table))
  writeFile (dep </> "src" </> "lib.cairo") "pub(crate) fn exported() {}"
  private <- readProject
  writeFile depManifest (package "math" <> "[dependencies]\napp.path = '..'\n")
  cyclic <- readProject
  writeFile rootManifest (package "app" <> "[dependencies]\nmath = '1.0.0'\n")
  remote <- readProject
  writeFile (dir </> "cairo_project.toml") "[crate_roots]\napp = 'src'\n[config.global]\nedition = '2023_11'\n"
  writeFile (src </> "lib.cairo") "fn main() {}"
  legacy <- readProject
  pure (good == Right True && either (const False) (isLeft . collect) private && isLeft cyclic
        && isLeft remote && fmap cratePackage legacy == Right (Just (Package "app" "2023_11" False)))
