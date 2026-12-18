-- | Resolution tests use synthetic packages, with no installed compiler or
-- corelib required. The differential suite separately checks the pinned tree.
module Resolution (resolution, project, traits) where

import Data.Bifunctor (first)
import Data.Either (isLeft, isRight)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Set qualified as Set
import HairyCairo.Front.Core (Program (..), QualName (..))
import HairyCairo.Front.Mono (monomorphise)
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
  writeFile rootManifest (package "app" <> "experimental-features = ['negative_impls']\n[dependencies]\nutil = { path = 'dep' } # local\n")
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
        pure (crateFeatures crate == Set.singleton "negative_impls" && length (sourceRoots crate) == 2
              && length (projectSources crate) == 5 && plus == ["math", "private", "f"]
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

-- The base cases here are independently compilable in cairo-lang 2.19.6.
-- The gated cases additionally set the corresponding project feature.
traits :: Bool
traits = and
  [ accepts (generic <> "fn main() -> u32 { 7_u32.id() }")
  , accepts (generic <> "fn main() -> u32 { Identity::<u32>::id(7) }")
  , accepts (generic <> named <> "fn main() -> u32 { invoke::<T: u32>(7) }")
  , accepts (single <> "fn invoke<T, +Identity<T>>(x:T) -> T { x.id() }" <> entry)
  , accepts ("trait Id<T> { fn id(self:T) -> T { self } } impl Impl<A> of Id<A> {} fn main() -> u32 { 7_u32.id() }")
  , accepts ("trait Read<T> { fn read(self:@T) -> T; } impl Impl<A, +Copy<A>> of Read<A> { fn read(self:@A) -> A { *self } } fn main() -> u32 { 7_u32.read() }")
  , accepts (convert <> "fn invoke<T, impl I: Convert<T>>(x:T) -> I::Out { I::convert(x) }" <> entry)
  , accepts (convert <> "fn invoke<T, impl I: Convert<T>, +Drop<T>>(x:T, y:I::Out) -> I::Out { y } fn main() -> u32 { invoke(1_u32, 2) }")
  , check [] (ambiguous <> named <> "fn main() -> u32 { invoke::<u32, U32>(1) + invoke::<u32, Inc>(1) }") == Right 5
  , accepts (single <> "impl Alias = U32; fn main() -> u32 { Alias::id(9) }")
  , rejects (generic <> "impl Alias = Generic<u32>; fn main() -> u64 { Alias::id(7_u64) }")
  , rejects (ambiguous <> "fn main() -> u32 { 7_u32.id() }")
  , rejects (identity <> "impl Bad of Identity<u32> {} fn main() {}")
  , rejects (identity <> "impl Bad of Identity<u32> { fn id(self: u64) -> u64 { self } } fn main() -> u64 { 7_u64.id() }")
  , rejects (identity <> "impl Loop<T, +Identity<T>> of Identity<T> { fn id(self:T) -> T { self } } fn main() -> u32 { 1_u32.id() }")
  , rejects (generic <> "fn main() -> u32 { Identity::<u64>::id(7_u32) }")
  , rejects (convert <> constrained "T")
  , isRight (check ["associated_item_constraints"] (convert <> constrained "T"))
  , isLeft (check ["associated_item_constraints"] (convert <> constrained "u64"))
  , rejects (identity <> negative)
  , isLeft (check ["negative_impls"] (identity <> "fn invoke<T, -Identity<T>>(x:T) -> T { x } " <> entry))
  , isRight (check ["negative_impls"] (identity <> negative))
  , isLeft (check ["negative_impls"] (single <> negative))
  ]
  where
    identity = "trait Identity<T> { fn id(self: T) -> T; } "
    generic = identity <> "impl Generic<T> of Identity<T> { fn id(self:T) -> T { self } } "
    single = identity <> "impl U32 of Identity<u32> { fn id(self:u32) -> u32 { self } } "
    ambiguous = single <> "impl Inc of Identity<u32> { fn id(self:u32) -> u32 { self + 1 } } "
    named = "fn invoke<T, impl I:Identity<T>>(x:T) -> T { I::id(x) } "
    convert = "trait Convert<T> { type Out; fn convert(self:T) -> Self::Out; } impl Id<A> of Convert<A> { type Out = A; fn convert(self:A) -> A { self } } "
    entry = "fn main() -> u32 { invoke(7_u32) }"
    constrained out = "fn invoke<T, impl I:Convert<T>[Out: " <> out <> "]>(x:T) -> T { I::convert(x) } " <> entry
    negative = "trait Marker<T> { fn read(self:T) -> T; } impl None<T,-Identity<T>> of Marker<T> { fn read(self:T) -> T { self } } fn main() -> u32 { 7_u32.read() }"
    accepts = isRight . check []
    rejects = isLeft . check []
    check flags source = do
      syntax <- first show (parseCairo source)
      let crate = (sourceCrate "program.cairo" source syntax) {crateFeatures = Set.fromList flags}
      expanded <- first show (expand crate)
      program <- first show (collect expanded >>= monomorphise)
      pure (length (progFns program))
