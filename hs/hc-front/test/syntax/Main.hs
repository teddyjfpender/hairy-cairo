-- | Syntax invariants independent of any local upstream installation.
-- tools/check_syntax.py adds the differential oracle, corpus and pinned corelib.
module Main (main) where

import Control.Exception (bracket)
import Data.Either (isLeft, isRight)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Foreign (lengthWord8)
import HairyCairo.Front.Expand (expand)
import HairyCairo.Front.Lexer (lexCairo)
import HairyCairo.Front.Parser
import HairyCairo.Front.Pretty
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate
import HairyCairo.Front.Syntax.Dump
import HairyCairo.Front.Syntax.Literal
import HairyCairo.Front.Syntax.Token
import Resolution (closures, constantEquality, featureSelection, iterators, operators, ownership, patterns, project, resolution, sourceDiagnostics, traits, workspace)
import Scarb (developmentGraph, manifestFields, metadataGraph, packageVersions)
import System.Directory (createDirectory, getTemporaryDirectory, removeDirectoryRecursive, removeFile)
import System.FilePath ((</>))
import System.IO (hClose, openTempFile)
import Test.QuickCheck (Gen, Property, conjoin, counterexample, elements, forAll, ioProperty, oneof, sized, (===))
import TestKit (runTests, test, unit)

main :: IO ()
main = runTests
  [ unit "UTF-8 offsets include comments, CRLF and trailing trivia" byteOffsets
  , unit "file positions retain byte spans and count Unicode columns" positions
  , unit "all keyword and operator spellings survive lexing" spellings
  , unit "grouped numbers and suffixes follow the maximal valid radix prefix" numbers
  , unit "quote styles, escaped bytes and ASCII limits" escapes
  , unit "complete input required, including explicit EOF in macro slices" trailing
  , unit "operator precedence is visible in the canonical tree" precedence
  , unit "syntax cases roundtrip with all spans checked" (conjoin (map roundtrip positive))
  , unit "malformed Cairo is rejected" (conjoin (map refuses negative))
  , unit "malformed parent/child spans are detected" brokenSpans
  , unit "crate loader follows inline, external and redirected modules and catches cycles" (ioProperty loader)
  , unit "local packages, external modules, cfg and separated corelib declarations" (ioProperty (bracket temporary removeDirectoryRecursive project))
  , unit "Scarb workspace selection, inheritance and tracked manifests" (ioProperty (bracket temporary removeDirectoryRecursive workspace))
  , unit "Scarb features close transitively and validate inactive dependencies" (ioProperty (bracket temporary removeDirectoryRecursive featureSelection))
  , unit "Scarb manifests validate names, tables and dependency sources" (ioProperty (bracket temporary removeDirectoryRecursive manifestFields))
  , unit "Scarb dependency SemVer checks include partial bounds and prereleases" (ioProperty (bracket temporary removeDirectoryRecursive packageVersions))
  , unit "development manifests are protected without loading test code" (ioProperty (bracket temporary removeDirectoryRecursive developmentGraph))
  , unit "offline Scarb metadata selects source targets, dependency edges and features" (ioProperty (bracket temporary removeDirectoryRecursive metadataGraph))
  , unit "name resolution follows re-exports and checks editions, visibility and cycles" resolution
  , unit "generic impl candidates, associated types, defaults and explicit witnesses" traits
  , unit "lexical bindings, private fields and struct updates" sourceDiagnostics
  , unit "nested patterns, exhaustiveness and control flow" patterns
  , unit "operator signatures, generic obligations and indexing" operators
  , unit "constant equality checks the resolved method under the target profile" constantEquality
  , unit "generic ownership, implicit ref returns and metered loops" ownership
  , unit "closure captures, local control flow and lazy methods" closures
  , unit "iterator ownership, lazy adapters, aggregation and inference" iterators
  , unit "macro expansion checks arguments and preserves evaluation order" expansion
  , unit "declarative macro repetition, lexical scope and expansion limits" declarative
  , test "generated Cairo reparses to the same tree" (forAll expressions (roundtrip . function))
  , test "numeric decoding is exact for arbitrarily large decimal literals" decimalLiteral
  ]

byteOffsets :: Bool
byteOffsets = case lexCairo "// π🦀\r\nfn x() {}  " of
  Right (Token TFunction "fn" (Span 11 13) : rest) ->
    Token TEndOfFile "" (Span 22 22) `elem` rest
  _ -> False

positions :: Bool
positions = and
  [ position 6 == "child.cairo:1:3"
  , position 12 == "child.cairo:2:2"
  , position 13 == "child.cairo:2:3"
  , position 4 == "child.cairo"
  , position 14 == "child.cairo"
  ]
  where
    position n = sourcePosition "child.cairo" "α🦀X\r\n漢!" (Span n n)

spellings :: Bool
spellings = all emits [TAs .. TDollar]
  where
    emits k = case lexCairo (tokenKindText k) of
      Right [t, eof] -> tokKind t == k && tokKind eof == TEndOfFile
      _ -> False

numbers :: Bool
numbers = and
  [ decodeNumber "1_000_000_u64" == Right (1000000, Just "u64")
  , decodeNumber "0xff_ff" == Right (65535, Nothing)
  , decodeNumber "0x1_f32" == Right (7986, Nothing)
  , decodeNumber "0o17_7_u8" == Right (127, Just "u8")
  , decodeNumber "0b1000_0001_u8" == Right (129, Just "u8")
  , decodeNumber "1_u8_alias" == Right (1, Just "u8_alias")
  , all (isLeft . decodeNumber) ["0x", "0o", "0b2", "1_", "_u8"]
  ]

decimalLiteral :: Integer -> Bool
decimalLiteral n = decodeNumber (T.pack (show (abs n))) == Right (abs n, Nothing)

escapes :: Bool
escapes = and
  [ decodeString "'abc\\x21'_felt252" == Right "abc!"
  , decodeString "\"\\u{41}\\u0042\\103\\n\"" == Right "ABC\n"
  , all (isLeft . decodeString) ["'bad", "\"\\q\"", "'\\x80'", "'é'", "'\\u{100}'"]
  ]

trailing :: Bool
trailing = isLeft (parseExpression "a b") && isLeft (parseTokens [eof, eof])
  where eof = Token TEndOfFile "" (Span 0 0)

precedence :: Bool
precedence = fmap dump (parseCairo "fn f() { a + b * c.d? }") == Right
  "(SyntaxFile (FunctionWithBody (FunctionDeclaration f) (ExprBlock (StatementExpr (ExprBinary (ExprPath a) + (ExprBinary (ExprPath b) * (ExprErrorPropagate (ExprBinary (ExprPath c) . (ExprPath d)))))))))"

brokenSpans :: Bool
brokenSpans = isLeft (validateSpans 10 malformed)
  where malformed = SyntaxFile (Span 0 10) [ItemModule (Span 0 6) [] VisDefault (Ident (Span 5 7) "abc") Nothing]

roundtrip :: Text -> Property
roundtrip source = counterexample (T.unpack source) $ case parseCairo source of
  Left e -> counterexample (show e) False
  Right syntax -> conjoin
    [ validateSpans (lengthWord8 source) syntax === Right ()
    , fmap (() <$) (parseCairo (pretty syntax)) === Right (() <$ syntax)
    ]

refuses :: Text -> Property
refuses source = counterexample (T.unpack source) $ case parseCairo source of
  Left (SyntaxError code (Span start end) message) ->
    "FE-SYN-" `T.isPrefixOf` code && not (T.null message) && 0 <= start && start <= end && end <= lengthWord8 source
  Right _ -> False

function :: Text -> Text
function e = "fn f() { " <> e <> " }"

positive :: [Text]
positive =
  [ "//! file docs\n#[derive(Copy, Drop)] pub(crate) struct Pair<T> { pub x: T, y: T, }"
  , "extern const fn read<T>(ref a: Array<T>) -> @T implicits(RangeCheck) nopanic;"
  , "trait Tr<T> { type Assoc; impl I: Copy<T>; const N: usize; fn f(self: @T); }"
  , "impl Name<T, impl I: Tr<T>[Assoc: felt252], +Drop<T>, -Copy<T>> of Tr<T> { type Assoc = T; }"
  , "macro sum { ($($v:expr),*) => { array![$($v),*] }; }"
  , "use $crate::path::{A as B, sub::*, C}; mod x { pub mod y; }"
  , "fn f() { let y: Foo<u8>=make::<T: u8>(); let z = || -> () nopanic {}; }"
  , "fn f(x: &&T) { if pred(x) && let Some(y) = x && y > 4 { y } else if z { 1 } else { 0 } }"
  , "fn f() { for x in 1..=42 { continue; } while let A | B = next() { break 1; } }"
  , "fn f() { let Foo { x, mut y: Some(z), .. } = value else { return; }; Foo { x, y: z, ..base } }"
  , function "match x { X::A | X::B => (), X::C((a,b)) => (a,b), _ => [] }"
  , function "foo!{(x => < =, [0x123, 4_], {a + b}), / /}"
  , function "call(ref x, y: 1, :z, [|n| n + 1; 3])"
  , function "\"multi\nline\\n\\\\\""
  , ""
  ]

negative :: [Text]
negative =
  [ "fn f(x: u32 { x }", "fn fn() {}", "fn _() {}", "fn f(x) {}", "fn f(_: u32) {}"
  , "fn f() -> (felt252) {}", "fn f(x: [u32]) {}", "fn f() { let x = 1 }"
  , "fn f() { return 4 }", "fn f() { break }", "fn f() { continue }"
  , "fn f() { let = x; }", "fn f() { let x = 1 else 2; }"
  , "fn f() { match x { A | => 0 } }", "fn f() { if x || y && let A = z {} }"
  , "fn f() { if let A = v || x {} }", "fn f() { for i of xs {} }"
  , "fn f() { let x: Foo<u8 = 0; }", "fn f() { let x = a::<T; }"
  , "fn f() { || -> u32 0 }", "fn f() { _ }", "fn f() { * }"
  , "fn f() { foo![(x]) }", "fn f() { bad! }", "fn f() { return 0; #[attr] }"
  , "trait T { pub fn f(); }", "impl I of T { pub fn f() {} }"
  , "macro m { ($x:ty) => { $x }; }", "macro m { ($x) => { $x }; }"
  , "macro m { ($x:ident) => { $x:expr }; }", "macro m { ($($x:expr)) => { 0 }; }"
  , "const X = 1;", "extern type T", "type T = ;", "#[attr]", "mod ;", "use a::;"
  , "struct Bad { x u8 }", "enum Bad { A: }", "fn f() { a < b == c }", "§", "/* comment */"
  ] ++ map function ["0x", "0b", "1_", "'é'", "'\\q'", "\"unterminated", "'\\x80'", "1 + ", "x ? +", "x[ ]"]

expressions :: Gen Text
expressions = sized (generate . min 10)
  where
    generate 0 = elements ["0xff_u32", "x", "true", "'ab'", "\"str\"", "()", "p::x::<_, T>"]
    generate n = do
      x <- generate (n `div` 2)
      y <- generate (n `div` 2)
      op <- elements ["+", "-", "*", "/", "%", "&&", "||", "==", "..=", "^", "+=", "<="]
      prefix <- elements ["@", "&", "*", "-", "!", "~"]
      oneof (map pure
        [ "(" <> x <> ") " <> op <> " (" <> y <> ")"
        , prefix <> "(" <> x <> ")"
        , "call(" <> x <> ", " <> y <> ")"
        , "(" <> x <> ",)"
        , "if (" <> x <> ") { " <> y <> " }"
        , "[(" <> x <> "); 3]"
        , "array![" <> x <> ", " <> y <> "]"
        ])

loader :: IO Bool
loader = bracket temporary removeDirectoryRecursive $ \dir -> do
  let root = dir </> "lib.cairo"
  createDirectory (dir </> "inner")
  writeFile root "mod inner { mod child; } #[path(\"alt.cairo\")] mod renamed;"
  writeFile (dir </> "inner" </> "child.cairo") "fn child() {}"
  writeFile (dir </> "alt.cairo") "fn renamed() {}"
  good <- loadCrate dir
  writeFile root "mod absent;"
  missing <- loadCrate root
  ignored <- loadCrateWith (const False) root
  writeFile root "#[path(\"lib.cairo\")] mod recursive;"
  cycleResult <- loadCrate root
  pure (fmap (Map.keys . crateModules) good == Right [["inner", "child"], ["renamed"]]
        && isLeft missing && isRight ignored && isLeft cycleResult)

temporary :: IO FilePath
temporary = do
  parent <- getTemporaryDirectory
  (path, handle) <- openTempFile parent "hc-syntax-test"
  hClose handle
  removeFile path
  createDirectory path
  pure path

expanded :: Text -> Either SyntaxError Text
expanded source = do
  file <- parseCairo source
  result <- expand (sourceCrate "input.cairo" source file)
  let output = pretty (crateFile result)
  _ <- parseCairo output
  pure output

expansion :: Bool
expansion = and
  [ contains "array![one(), two()]" "append(one());"
  , contains "array![array![1], array![2]]" "append(2);"
  , consteval "consteval_int!(-7 / 3)" "-2"
  , consteval "consteval_int!((7 & 3) ^ 5)" "6"
  , isLeft (expanded (function "consteval_int!(2 + 3)"))
  , all (isLeft . expanded . gated) ["consteval_int!(1 / 0)", "consteval_int!(1_u8)"]
  , contains "selector!(\"Transfer\")" "0x99cd8bde557814842a3121e8ddfd433a539b8c9f14bf31ebf108d12e6196e9"
  , contains "assert!(1  == 2)" "core::panics::panic("
  , contains "panic!(\"{}: {:x}\", x, y)" "core::fmt::LowerHex::fmt"
  , contains "format!(\"{{{0:?}}} {name}\", x)" "core::fmt::Debug::fmt"
  , all (isLeft . expanded . function)
      ["array!(1)", "panic!(1)", "selector!(1)",
       "format!(\"{}\")", "format!(\"a\", 1)", "write!(f, \"{:q}\", x)", "unknown!()"]
  ]
  where
    gated input = "#[feature(\"deprecated-consteval-int-macro\")] " <> function input
    consteval input needle = either (const False) (T.isInfixOf needle) (expanded (gated input))
    contains input needle = either (const False) (T.isInfixOf needle) (expanded (function input))

declarative :: Bool
declarative = and
  [ accepts "macro add { ($x:expr, $y:expr) => { $x + $y }; } fn main() -> u32 { add!(2,3) }"
  , accepts "macro sum { ($($v:expr),*) => { 0 $(+ $v)* }; } fn main() -> u32 { sum!(1,2,3,) }"
  , accepts "macro f { ($x:ident) => { let $x = 4_u32; $x }; } fn main() -> u32 { f!(v) }"
  , accepts "macro f { ($x:ident) => { expose! { fn $x() {} } }; } f!(generated); fn main() { generated(); }"
  , accepts "macro f { () => { 0 }; ($x:expr $(, $xs:expr)*) => { 1 + $defsite::f!($($xs),*) }; } fn main() -> u32 { f!(1,2,3) }"
  , rejects "macro f { ($x:ident) => { $x }; } fn main() { f!(1); }"
  , rejects "macro f { ($x:expr) => { $unknown }; } fn main() {}"
  , rejects "macro f { ($($x:expr),*) => { $x }; } fn main() {}"
  , rejects "macro f { ($($x:expr),+) => { 0 $(+ $x)+ }; } fn main() { f!(); }"
  , rejects "macro f { ($()*) => { 1 }; } fn main() { f!(); }"
  , rejects "macro f { () => { $defsite::f!() }; } fn main() { f!(); }"
  , rejects "macro f { () => { $defsite::g!() }; } macro g { () => { $defsite::f!() }; } fn main() { f!(); }"
  ]
  where
    accepts = isRight . check
    rejects = isLeft . check
    check input = do
      syntax <- parseCairo input
      let crate = (sourceCrate "macro.cairo" input syntax) {crateFeatures = Set.singleton "user_defined_inline_macros"}
      output <- expand crate
      parseCairo (pretty (crateFile output))
