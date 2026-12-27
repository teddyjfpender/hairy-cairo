-- | Resolution tests use synthetic packages, with no installed compiler or
-- corelib required. The differential suite separately checks the pinned tree.
module Resolution (resolution, project, workspace, featureSelection, traits, sourceDiagnostics, patterns, operators, constantEquality, ownership, closures, iterators) where

import Data.Bifunctor (first)
import Data.Either (isLeft, isRight)
import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Set qualified as Set
import HairyCairo.Front qualified as Front
import HairyCairo.Front.Core (Program (..), QualName (..))
import HairyCairo.Front.Mono (monomorphise, monomorphiseWarned)
import HairyCairo.Front.Expand (expand, expandWith)
import HairyCairo.Front.Parser (parseCairo)
import HairyCairo.Front.Resolve
import HairyCairo.Front.Resolve.Corelib (loadCorelibAt)
import HairyCairo.Front.Resolve.Project
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Syntax.Crate
import System.Directory (canonicalizePath, createDirectory, createDirectoryIfMissing)
import System.FilePath ((</>))
import Test.QuickCheck (Property, conjoin, counterexample, property)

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
      package name = "[package]\nname = '" <> name <> "'\nedition = '2024_07'\nversion='0.1.0'\n"
      program = "use math::exported as plus; #[cfg(test)] mod missing; mod child; fn main() {}"
      readProject = fmap (>>= expand) (loadProject dir)
  mapM_ createDirectory [src, dep, dep </> "src", core]
  writeFile rootManifest (package "app" <> "experimental-features = ['negative_impls']\n[dependencies]\nmath = { path = 'dep' } # local\n")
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
  let cairo = dir </> "cairo_project.toml"
      conf values = "[crate_roots]\napp = 'src'\n[config.global]\nedition = '2024_07'\ncfg_set = " <> values
      withCfg values = do
        writeFile cairo (conf values)
        result <- loadProjectWith False dir
        pure $ do
          tree <- first show (result >>= expandWith False)
          table <- first show (collect tree)
          pure (rootFns table)
  writeFile (src </> "lib.cairo") $
    "#[cfg(and(enabled, feature:\"fast\"))] fn fast() {} #[cfg(gas:\"disabled\")] fn gas() {} "
    <> "#[cfg(not(enabled))] fn fallback() {} #[cfg(feature:\"missing\")] mod absent;"
  selected <- withCfg "['enabled', ['feature','fast']]"
  overridden <- withCfg "[]"
  malformed <- withCfg "[['key']]"
  pure (selected == Right [QualName ["app","fast"]] && overridden == Right [QualName ["app","fallback"]]
        && isLeft malformed && good == Right True && either (const False) (isLeft . collect) private && isLeft cyclic
        && isLeft remote && fmap cratePackage legacy == Right (Just (Package "app" "2023_11" False)))

-- The base cases here are independently compilable in cairo-lang 2.22.0.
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

-- Compare against the independently compiled project tests for these cases.
-- Check the diagnostic itself to distinguish a rejected program from a gap in
-- expression support that happens to produce the same exit code.
sourceDiagnostics :: Bool
sourceDiagnostics = and
  [ accepts "fn main(x:u32) -> u32 { let _unused = 3; 2 }"
  , accepts "fn main() -> u32 { let n=3_u32; let n=n+1; n }"
  , accepts "#[allow(unused_variables)] fn main() -> u32 { let x=2; 1 }"
  , accepts "fn f<T, impl D:Drop<T>>(x:T) {} fn main() { f(3_u32); }"
  , accepts "fn main()->u32 nopanic { let b=BoxTrait::new(3_u32); *b.as_snapshot().unbox() }"
  , accepts "fn id<T>(x:T)->T nopanic { x } fn main()->u32 nopanic { id(3) }"
  , accepts "fn main()->bool nopanic { true && false || true }"
  , rejects "nopanic" "fn add(ref x:felt252) nopanic { x+=1; } fn main() {}"
  , rejects "nopanic" "fn f<T,+Add<T>>(x:T,y:T)->T nopanic { x+y } fn main() {}"
  , rejects "nopanic" "fn f()->u32 { 3 } fn main()->u32 nopanic { f() }"
  , rejects "nopanic" "extern fn f()->u32; fn main()->u32 { 1 }"
  , isLeft (check "extern fn felt252_add(x:u32,y:u32)->u32 nopanic; fn main()->u32 { felt252_add(1,2) }")
  , isLeft (check "extern fn felt252_mul(x:felt252,y:felt252)->u32 nopanic; fn main()->u32 { felt252_mul(1,2) }")
  , isLeft (check "extern fn felt252_sub(ref x:felt252,y:felt252)->felt252 nopanic; fn main()->felt252 { let mut x=2; felt252_sub(ref x,1) }")
  , rejects "nopanic" "fn main()->u32 nopanic { let a=array![3_u32]; a.len() }"
  , accepts (pair <> "fn main()->u32 { let p = Pair { x:1, y:3 }; Pair { y:2, ..p }.x }")
  , accepts (private <> "fn main()->u32 { let owner::Pair { x, .. } = owner::new(); x }")
  , rejects "unused variable x" "fn main()->u32 { let x=2; let x=1; x }"
  , rejects "unused variable x" "fn f<T>(n:T) -> T { let x=2; n } fn main() {}"
  , rejects "unused variable b" "fn main()->u32 { let (a,b)=(1,2); a }"
  , rejects "unused variable x" "fn main()->u32 { let f=|x:u32| 2_u32; f(3) }"
  , rejects "unused constant C" "fn main()->u32 { const C:u32=7; 2 }"
  , rejects "unused import f" "mod a { pub fn f() {} } use a::f; fn main() {}"
  , rejects "private struct member y" (private <> "fn main()->u32 { owner::new().y }")
  , rejects "private struct member y" (private <> "fn main()->u32 { let owner::Pair { y, .. } = owner::new(); y }")
  , rejects "private struct member y" (private <> "fn main()->u32 { owner::Pair { x:1, ..owner::new() }.x }")
  , isLeft (check (pair <> "fn main()->u32 { let p = Pair { x:1, y:3 }; Pair { ..p, y:2 }.x }"))
  -- An unused variable is often the shadow of an error, so the error comes first.
  , rejects "lib.cairo:1:31: unresolved identifier cont" "fn main()->u32 { let count=2; cont }"
  , rejects "lib.cairo:1:70: unresolved identifier z" "mod a { pub fn f() {} } use a::f; fn main()->u32 { let y=2; let x=1; z }"
  , rejects "accepted with --allow-warnings" "fn main()->u32 { let x=2; 1 }"
  , warnings "fn main()->u32 { 1 }" == Right []
  , warnings "fn main()->u32 { let _x=2; #[allow(unused_variables)] let y=3; 1 }" == Right []
  , warnings "const C:u32=7; mod a { pub fn f() {} } use a::f; fn main(p:u32)->u32 { let x=2; let b=3; b }"
      == Right ["lib.cairo:1:40: unused import f","lib.cairo:1:76: unused variable x"]
  , warnings "fn g<T,+Drop<T>>(n:T) {} fn main(b:bool)->u32 { if b { return 1; } else { return 2; } 7 }"
      == Right ["lib.cairo:1:87: unreachable code"]
  , warnings "#[must_use] fn f()->u32 { 2 } fn main()->u32 { f(); 1 }" == Right ["lib.cairo:1:48: E2069: unhandled #[must_use] function"]
  , isLeft (warnings "fn main()->u32 { let x=2; return 1; 'a' + true }")
  ]
  where
    warnings source = map (\(Front.FrontError _ _ text) -> text) . snd
      <$> (collected "2024_07" True source >>= first show . monomorphiseWarned)
    pair = "#[derive(Copy,Drop)] struct Pair { x:u32, y:u32 } "
    private = "mod owner { #[derive(Copy,Drop)] pub struct Pair { pub x:u32, y:u32 } pub fn new()->Pair { Pair { x:1, y:3 } } } "
    check source = collected "2024_07" True source >>= first show . monomorphise
    accepts = isRight . check
    rejects diagnostic = either (diagnostic `isInfixOf`) (const False) . check

patterns :: Bool
patterns = and
  [ accepts "match (x,y) { (Some(1),Some(z))=>z, (Some(a),_)|(_,Some(a))=>a, _=>0 }"
  , accepts "match (x,y) { (Some(a),Some(b))=>a+b, (Some(a),None)=>a, (None,_)=>0 }"
  , accepts "match @(x,y) { (Some(a),Some(b))=>*a+*b, _=>0 }"
  , accepts "if let Some(a)=x && a>0 && let Some(b)=y {a+b} else {0}"
  , accepts "if let a=x && let Some(b)=a {b} else {0}"
  , accepts "let (Some(a),Some(b))=(x,y) else {return 2;}; a+b"
  , accepts "match x {Some(2)|Some(2)=>1, Some(_)=>0,None=>3}"
  , rejects "non-exhaustive" "match (x,y) { (Some(_),_)=>1, (_,Some(_))=>2 }"
  , rejects "unreachable pattern arm" "match x { Some(_)=>1, Some(2)=>2, None=>0 }"
  , rejects "unreachable else" "if let Some(_)|None=x {1} else {0}"
  , rejects "unreachable else" "if let a=x && let b=a {b.unwrap()} else {0}"
  , rejects "unreachable code" "if let a=x {return a.unwrap();} 7"
  , rejects "unreachable code" "loop {continue; break 2;}"
  , rejects "inconsistent names" "match x {Some(_v) | None=>1}"
  , rejects "inconsistent mutability" "match (x,y) {(Some(a),_) | (_,Some(mut a))=>a,_=>0}"
  , rejects "duplicate pattern binding" "match (x,y) {(Some(a),Some(a))=>a,_=>0}"
  , rejects "cannot match a snapshot" "match @x {Some(2)=>1,_=>0}"
  , rejects "refutable let" "let Some(v)=x; v"
  , rejects "unsupported local import" "use core::option::Option::Some; Some(2).unwrap()"
  ]
  where
    check body = collected "2024_07" True ("fn main(x:Option<u32>,y:Option<u32>)->u32 {" <> body <> "}")
      >>= first show . monomorphise
    accepts = isRight . check
    rejects diagnostic = either (diagnostic `isInfixOf`) (const False) . check

operators :: Bool
operators = and
  [ accepts (plus <> direct)
  , accepts (plus <> "fn f<T,+Add<T>>(x:T,y:T)->T{x+y} fn main()->u32{f(V{x:2},V{x:3}).x}")
  , accepts "fn main()->u32 {Add::<u32>::add(3,4)}"
  , accepts (indexed <> "fn main()->u32 {let v=V{x:3};v[2]}")
  , accepts (ord <> "fn main()->bool {let a=V{x:2};let b=V{x:1}; a>=b && b<=a}")
  , accepts (eq <> "fn main()->bool{ Some(V{x:1})==Some(V{x:2}) }")
  , accepts (eq <> "fn main()->bool{ array![V{x:1}]==array![V{x:2}] }")
  , accepts (eq <> "fn f<T,+PartialEq<T>,+Drop<T>>(x:T,y:T)->bool{Some(x)==Some(y)} fn main()->bool{f(V{x:1},V{x:2})}")
  , rejects "no implementation" "fn f<T,+Drop<T>>(x:T,y:T)->bool{Some(x)==Some(y)} fn main(){}"
  , rejects "no implementation" "fn main()->bool{BoxTrait::new(1_u32)==BoxTrait::new(2_u32)}"
  , rejects "no implementation" direct
  , rejects "ambiguous implementation" (plus <> "impl Other of Add<V>{fn add(lhs:V,rhs:V)->V{lhs}}" <> direct)
  , rejects "no implementation" (plus <> "fn bad<T>(x:T,y:T)->T{x+y} fn main(){}")
  , rejects "no implementation" (plus <> "fn bad<T>(x:T,y:T)->T{x+y} fn main()->u32{bad(V{x:1},V{x:2}).x}")
  , rejects "no implementation" "fn main()->u32 {let x=7_u32; -x}"
  , rejects "no implementation" "fn main()->felt252 { 12_felt252 / 2_felt252 }"
  , rejects "bytes31" "fn main()->bytes31 {7_bytes31}"
  , rejects "no indexing implementation" (indexed <> "fn main()->u32 {let v=V{x:2};v[1_u8]}")
  , rejects "method does not match" "impl A of Add<V>{fn add(a:V,b:V)->V{a}} fn main(){}"
  , rejects "expected" "impl A of Add<V>{fn add(lhs:V,rhs:u32)->V{lhs}} fn main(){}"
  ]
  where
    plus = "impl A of Add<V>{fn add(lhs:V,rhs:V)->V{V{x:lhs.x+rhs.x}}}"
    eq = "impl E of PartialEq<V>{fn eq(lhs:@V,rhs:@V)->bool{*lhs.x+1==*rhs.x}}"
    ord = "impl Less of PartialOrd<V>{fn lt(lhs:V,rhs:V)->bool{lhs.x<rhs.x}}"
    indexed = "impl R of core::ops::IndexView<V,u32>{type Target=u32;fn index(self:@V,index:u32)->u32{*self.x+index}}"
    direct = "fn main()->u32 {(V{x:1}+V{x:2}).x}"
    check body = collected "2024_07" True ("#[derive(Copy,Drop)] struct V{x:u32}" <> body)
      >>= first show . monomorphise
    accepts = isRight . check
    rejects diagnostic = either (diagnostic `isInfixOf`) (const False) . check

-- The static check must see through aggregate forwarding, including methods
-- that would never run for the particular operands in the initializer.
constantEquality :: Property
constantEquality = conjoin
  [ accepts (definition <> "fn main()->bool{" <> comparison <> "}")
  , accepts (declaredConst <> constant "V{x:1} == V{x:2}")
  , expectError (definition <> constant "V{x:1} == V{x:2}")
  , expectError (declaredConst <> constant "V{x:1} != V{x:2}")
  , expectError (definition <> constant "E::eq(@V{x:1}, @V{x:2})")
  , expectError (definition <> constant "PartialEq::eq(@V{x:1}, @V{x:2})")
  , accepts (constant "7 == 7")
  , accepts (constant "(7,5) == (7,4)")
  , accepts (constant "@(1_u8, Some(2_u16)) == @(1_u8, Some(2_u16))")
  , accepts ("const " <> call <> constant "same(7,7)")
  , accepts (declaredConst <> constant "E::eq(@V{x:1}, @V{x:2})")
  , accepts (declaredConst <> constant "PartialEq::eq(@V{x:1}, @V{x:2})")
  , expectError (declaredConst <> constant comparison)
  , expectError (call <> constant "same(7,7)")
  , expectError (call <> "const fn outer()->bool{same(7,7)}" <> constant "outer()")
  , refuses ("const fn compare()->bool{" <> comparison <> "} fn main()->bool{compare()}")
  , refuses ("fn main()->bool{const C:bool=" <> comparison <> "; C}")
  , refuses ("const UNUSED:bool=" <> comparison <> "; fn main()->u8{3}")
  , conjoin [refuses (constant expr) | expr <-
      [ comparison, "PartialEq::eq(@V{x:1}, @V{x:2})", "E::eq(@V{x:1}, @V{x:2})"
      , "(V{x:1},) == (V{x:2},)", "Some(V{x:1}) != Some(V{x:2})"
      , "@(Some(V{x:1}), 1_u8) == @(Some(V{x:2}), 1_u8)"
      , "(0_u8,V{x:1}) == (1_u8,V{x:2})"
      , "Option::<V>::None == Option::<V>::None" ]]
  ]
  where
    header = "#[derive(Copy,Drop)] struct V{x:u8} impl E of PartialEq<V>{"
    method = "fn eq(lhs:@V,rhs:@V)->bool{lhs.x==rhs.x}}"
    definition = header <> method
    declaredConst = header <> "const " <> method
    call = "fn same(x:u8,y:u8)->bool{x==y}"
    comparison = "@V{x:1} == @V{x:2}"
    constant expr = "const C:bool=" <> expr <> "; fn main()->bool{C}"
    accepts input = counterexample (show input) $
      case Front.compileSourceFor Front.Cairo222 input True of
        Right _ -> property True
        Left err -> counterexample (Front.renderFrontError err) False
    refuses body = expectError (definition <> body)
    expectError input = counterexample (show input) $
      case Front.compileSourceFor Front.Cairo222 input True of
        Left err@(Front.FrontError code _ _) ->
          counterexample (show err) (code == "FE-SEM-1" && "E2127:" `isInfixOf` Front.renderFrontError err)
        Right _ -> counterexample "accepted an ineligible constant" False

ownership :: Bool
ownership = and
  [ accepts True "fn f<T>(x:T)->(@T,T){(@x,x)}"
  , accepts True "fn f<T,+Copy<T>>(x:T)->(T,T){(x,x)}"
  , accepts True "fn f<T>(ref x:T,y:T)->T{let old=x;x=y;old}"
  , accepts True "fn f<T>(x:Option<T>)->Option<T>{match x{Some(y)=>Some(y),_=>None}}"
  , accepts True "fn f<T>(x:T,b:bool)->T{if b{return x;}x}"
  , accepts True "fn f<T,+PanicDestruct<T>>(x:T)->T{panic!(\"stop\")}"
  , accepts True (pair <> "fn f<T>(ref p:P<T>){let a=p.a;p.a=p.b;p.b=a;}")
  , accepts True (pair <> "fn f<T>(p:P<T>)->(T,@T,T){(p.a,@p.b,p.b)}")
  , accepts False looping
  , rejects "missing Drop" looping
  , rejects "missing Drop" "fn f<T>(ref x:T,y:T){x=y;}"
  , rejects "missing Drop" "fn f<T>(x:T)->@T{@x}"
  , rejects "missing Copy" "fn f<T>(ref x:T)->T{x}"
  , rejects "missing Copy" "fn f<T,+Drop<T>>(x:T)->(T,T){(x,x)}"
  , rejects "missing Drop" "fn f<T>(x:T,y:T,b:bool)->T{if b{x}else{y}}"
  , rejects "missing Drop" "fn f<T,+PanicDestruct<T>>(x:T){}"
  , rejects "missing Copy" (pair <> "fn f<T,+Drop<T>>(p:P<T>)->(T,T){(p.a,p.a)}")
  , rejects "missing Drop" (pair <> "fn f<T,+Copy<T>>(p:P<T>)->T{p.a}")
  -- The place of the error is the later use, and the text has the name and the move.
  , rejects "lib.cairo:1:56: E3001: use after move of `a`, moved at 1:32:" "fn g(a:Array<u32>)->u32{ let b=a; let c=b.len(); let d=a.len()+a.len(); c+d}"
  , rejects "in the next round of the loop" "fn g(a:Array<u32>,k:Array<Array<u32>>){let mut k=k;loop{k.append(a);}}"
  , accepts True (list <> "fn g(x:List)->u32{match x{List::Nil=>0,List::Cons((n,_))=>n}}")
  , rejects "missing Drop" "enum List{Nil,Cons:(u32,Box<List>)} fn g(_x:List){}"
  ]
  where
    list = "#[derive(Drop)] enum List{Nil,Cons:(u32,Box<List>)} "
    pair = "#[derive(Copy,Drop)] struct P<T>{a:T,b:T} "
    looping = "fn f<T>(x:T,b:bool)->T{loop{if b{continue;}break x;}}"
    check metered body = collected "2024_07" metered (body <> " fn main()->u32{3}")
      >>= first show . monomorphise
    accepts metered = isRight . check metered
    rejects diagnostic = either (diagnostic `isInfixOf`) (const False) . check True

closures :: Bool
closures = and
  [ accepts "let f=|a:u32|->u32{if a==2{return 5;}a};f(2)+f(5)"
  , accepts "let a=array![1_u32,2];let n=||a.len();let b=a;n()+n()+b.len()"
  , accepts "let f=|x|x+1;let g=f;g(3)+f(2)"
  , accepts "Some(7_u32).map(|x|x+2).and_then(|v|Some(v*2)).unwrap_or_else(||10)"
  , accepts "Result::<u32,u32>::Err(1).map_err(|e|e*2).map_or_else(|e|e+1,|x|x)"
  , rejects "E2188" "let mut x=5;let f=||x;f()"
  , rejects "E2186" "let f=|ref x:u32|x;f(4)"
  , rejects "E2185" "let mut x=2;let g=|a|a;g(ref x)"
  , rejects "E0006" "let _f=||unknown();3"
  , rejects "cannot infer" "let _f=|a|a;3"
  , rejects "missing Copy" "let a=array![1_u32,2];let f=||a;f().len()+f().len()"
  , rejects "expected" "let f=|x|x;let _:u8=f(3_u8);f(4_u32)"
  ]
  where
    check body = collected "2024_07" True ("fn main()->u32{" <> body <> "}")
      >>= first show . monomorphise
    accepts = isRight . check
    rejects diagnostic = either (diagnostic `isInfixOf`) (const False) . check

iterators :: Bool
iterators = and
  [ accepts "(1_u32..=4).into_iter().filter(|x|*x!=2).map(|x|x+1).take(2).sum()"
  , accepts "let mut it=Some(3_u32).into_iter();it.next().unwrap()+it.next().unwrap_or(1)"
  , accepts "let a=array![1_u32,2]; let b=(@a).into_iter().collect(); let c:Array<@u32> = b;c.len()+a.len()"
  , accepts "let mut n=0; for (i,x) in array![4_u32,5].into_iter().enumerate() {n+=i*x;}n"
  , accepts "let k=2_u32; let f=|x:u32|x+k; (1_u32..5).into_iter().map(f).fold(0,|a,x|a+x)"
  , rejects "E2314" "let _=Some(2_u32).into_iter().collect();1"
  , rejects "E2046" "let a=Some(2_u32).into_iter().collect();a.len()"
  , rejects "E2064" "let mut a=Some(2_u32).into_iter();a.next();1"
  , rejects "mutable" "let a=Some(2_u32).into_iter();a.next().unwrap()"
  , rejects "missing Copy" "let a=Some(2_u32).into_iter();a.sum()+a.sum()"
  , rejects "E0002" "(1_u32..4).into_iter().peekable().peek().unwrap()"
  ]
  where
    check body = collected "2024_07" True ("fn main()->u32{" <> body <> "}")
      >>= first show . monomorphise
    accepts = isRight . check
    rejects diagnostic = either (diagnostic `isInfixOf`) (const False) . check

-- An explicit member of a virtual workspace inherits edition and paths
-- from the root. A local dependency resolves relative to its own manifest.
workspace :: FilePath -> IO Bool
workspace path0 = do
  dir <- canonicalizePath path0
  let app = dir </> "members" </> "app"
      dep = dir </> "members" </> "lib" </> "math"
      config path = path </> "Scarb.toml"
      source path = path </> "src" </> "lib.cairo"
      rootConfig patternText fields =
        "[workspace]\nmembers = ['" <> patternText <> "']\n[workspace.package]\n"
        <> "version = '1.0.0'\nedition = '2024_07'\n[workspace.dependencies]\n" <> fields
      location = "arith = { path = 'members/lib/math' }\n"
      member fields = "[package]\nname = 'app'\nversion.workspace = true\nedition.workspace = true\n"
        <> "[dependencies]\n" <> fields
      inherit = member "arith.workspace = true\n"
      lib = "[package]\nname = 'arith'\n"
      rootWith patternText = writeFile (config dir) (rootConfig patternText location)
      installMember = writeFile (config app)
      installDep = writeFile (config dep)
      check result = case result of
        Left _ -> False
        Right crate ->
          let paths = projectSources crate
              expected = [config dir, config app, source app, config dep, source dep]
           in cratePackage crate == Just (Package "app" "2024_07" False)
              && Map.keys (crateDependencies crate) == ["arith"]
              && length paths == length expected && all (`elem` paths) expected
              && isRight (first show (expand crate) >>= first show . collect >>= first show . monomorphise)
  mapM_ (createDirectoryIfMissing True . (</> "src")) [app, dep]
  writeFile (source app) "use arith::inc; fn main()->u32 { inc(2) }"
  writeFile (source dep) "pub fn inc(x:u32)->u32 { x+1 }"
  installMember inherit
  installDep (lib <> "edition = { workspace = true }\nversion.workspace = true\n")
  rootWith "members/**"
  explicit <- loadProject app
  many <- loadProject dir
  installDep (lib <> "edition = '2024_07'\nversion='1.0.0'\n")
  rootWith "members/?pp"
  single <- loadProject dir
  installMember (member "arith = {workspace=true, path='../lib/math'}\n")
  conflict <- loadProject app
  installMember (member "arith = {workspace=true}\n")
  writeFile (config dir) (rootConfig "members/a*" "")
  missing <- loadProject app
  rootWith "members/lib/*"
  excluded <- loadProject app
  rootWith "members/a*"
  installDep (lib <> "edition = '2024_07'\nversion='1.0.0'\n[dependencies]\napp.path='../../app'\n")
  cyclic <- loadProject dir
  pure (check explicit && check single && all isLeft [many, conflict, missing, excluded, cyclic])

featureSelection :: FilePath -> IO Bool
featureSelection dir = do
  let math = dir </> "math"
      package name = "[package]\nname='" <> name <> "'\nversion='1.0.0'\nedition='2024_07'\n"
      readFeatures options flags = do
        writeFile (dir </> "Scarb.toml")
          (package "app" <> "[dependencies]\nmath={ path='math'" <> options <> " }\n[features]\n" <> flags)
        loadProject dir
      config names = InheritConfig (Set.fromList (("target",Just "lib") : map (("feature",) . Just) names))
      dependency crate = crateConfig <$> Map.lookup "math" (crateDependencies crate)
      test result app dep = case result of
        Right crate -> crateConfig crate == config app && dependency crate == Just (config dep)
        Left _ -> False
  mapM_ (createDirectoryIfMissing True . (</> "src")) [dir, math]
  writeFile (dir </> "src" </> "lib.cairo") "fn main()->u32 { math::number() }"
  writeFile (math </> "Scarb.toml") (package "math" <> "[features]\ndefault=['normal']\nnormal=[]\nfast=[]\n")
  writeFile (math </> "src" </> "lib.cairo") "pub fn number()->u32 { 1 }"
  plain <- readFeatures "" ""
  fast <- readFeatures ",default-features=false" "default=['one']\none=['two']\ntwo=['one','math/fast']\n"
  both <- readFeatures ",features=['fast']" ""
  self <- readFeatures "" "default=['default']"
  unknown <- readFeatures "" "unused=['absent']"
  missing <- readFeatures "" "default=['absent/fast']"
  forwarded <- readFeatures "" "default=['math/absent']"
  malformed <- readFeatures ",default-features='no'" ""
  pure (test plain [] ["default", "normal"] && test fast ["default", "one", "two"] ["fast"]
        && test both [] ["default", "normal", "fast"]
        && all isLeft [self, unknown, missing, forwarded, malformed])
