-- D-GEN. No Cairo frontend, backend or oracle is used to generate these
-- well-typed programs. Run with runghc hs/GenerateSierra.hs VERSION SEED COUNT.
-- COUNT controls additional, variable-depth field programs. The mandatory
-- matrix is always present, including both outcomes of every tested split.
module Main (main) where

import Data.Bits ((.&.), (.|.), xor)
import Data.List (intercalate, nub)
import Data.Word (Word64)
import System.Environment (getArgs)
import Text.Read (readMaybe)

data Row = Invoke String String | Raw String
data Trial = Trial [Integer] String [Integer] [Int]
data Case = Case String String [Trial]

-- All generated text is ASCII. Haskell's escapes below are JSON escapes.
renderTrial :: Trial -> String
renderTrial (Trial xs status ys path) =
  "{\"args\":" ++ show (map show xs) ++ ",\"status\":" ++ show status
  ++ ",\"expected\":" ++ show (map show ys) ++ ",\"path\":" ++ show path ++ "}"

render :: Case -> String
render (Case name src trials) =
  "{\"case\":" ++ show name ++ ",\"source\":" ++ show src
  ++ ",\"samples\":[" ++ intercalate "," (map renderTrial trials) ++ "]}"

ok :: [Integer] -> Integer -> [Int] -> Trial
ok xs y = Trial xs "success" [y]

bundle :: [Integer] -> [Integer] -> [Int] -> Trial
bundle xs = Trial xs "success"

-- Fixed-width arithmetic for reproducibility on all supported hosts.
draw :: Word64 -> [Integer]
draw seed = map toInteger (tail (iterate step seed))
  where step x = x * 6364136223846793005 + 1442695040888963407

prime :: Integer
prime = 2 ^ (251 :: Int) + 17 * 2 ^ (192 :: Int) + 1

field, rc, token :: String
field = "felt252"
rc = "RangeCheck"
token = "U128MulGuarantee"

uint :: Int -> String
uint n = "u" ++ show n

decl :: String -> String -> Bool -> Bool -> Bool -> Bool -> String
decl name rhs storable droppable copy zero =
  "type " ++ name ++ " = " ++ rhs ++ " [storable: " ++ flag storable
  ++ ", drop: " ++ flag droppable ++ ", dup: " ++ flag copy
  ++ ", zero_sized: " ++ flag zero ++ "];"
  where flag True = "true"
        flag False = "false"

scalar, linear :: String -> String
scalar t = decl t t True True True False
linear t = decl t t True False False False

apply :: String -> String -> String -> Row
apply name xs ys = Invoke name ("(" ++ xs ++ ") -> (" ++ ys ++ ");")

literal :: Integer -> String -> Row
literal k = apply ("felt252_const<" ++ show k ++ ">") ""

store :: String -> String -> String -> Row
store ty = apply ("store_temp<" ++ ty ++ ">")

dropVar :: String -> String -> Row
dropVar ty x = apply ("drop<" ++ ty ++ ">") x ""

align :: Row
align = apply "branch_align" "" ""

-- A shared concrete libfunc is always declared exactly once. The generated
-- invocation aliases deliberately differ from the generic IDs.
program :: [String] -> [Row] -> [String] -> String
program types rows signatures = unlines (nub types ++ declarations ++ ["Start:"] ++ map row rows ++ signatures)
  where
    ops = zip (nub [op | Invoke op _ <- rows]) (map (("op" ++) . show) [0 :: Int ..])
    declarations = ["libfunc " ++ alias ++ " = " ++ op ++ ";" | (op, alias) <- ops]
    row (Raw text) = text
    row (Invoke op call) = maybe (error "missing declaration") (++ call) (lookup op ops)

signature :: String -> String -> String
signature args res = "demo::main@Start(" ++ args ++ ") -> (" ++ res ++ ");"

single :: String -> [String] -> String -> String -> [Row] -> [Trial] -> Case
single name types args res body = Case name (program types body [signature args res])

end :: String -> [Row]
end x = [store field x "answer", Raw "return(answer);"]

endRc :: String -> String -> [Row]
endRc r x = [store rc r "next", store field x "answer", Raw "return(next, answer);"]

inputs :: String -> String
inputs t = "a: " ++ t ++ ", b: " ++ t

boundary :: Int -> Integer -> [Integer]
boundary n seed = nub [0, 1, 2, top - 1, top, 2 ^ (n-1), seed `mod` (top + 1)]
  where top = 2 ^ n - 1

pairs :: Int -> Integer -> [(Integer, Integer)]
pairs n seed = nub [(0,0), (0,1), (1,0), (top,0), (top,1), (top,top),
                    (half,half), (seed `mod` (top + 1), (seed `div` 257) `mod` (top + 1))]
  where top = 2 ^ n - 1
        half = 2 ^ (n-1)

overflow :: Int -> Integer -> Bool -> Case
overflow n seed sub = single name [linear rc, scalar ty, scalar field]
  ("p: RangeCheck, " ++ inputs ty) "RangeCheck, felt252" rows samples
  where
    ty = uint n
    name = ty ++ if sub then "_overflowing_sub" else "_overflowing_add"
    limit = 2 ^ n
    rows = Invoke name "(p, a, b) { fallthrough(r, x) Other(r, x) };" :
      arm False ++ [Raw "Other:"] ++ arm True
    -- The extra bit makes the edge observable in the returned felt.
    arm flag = [align, store ty "x" "u", apply (ty ++ "_to_felt252") "u" "v"] ++
      if flag then apply ("felt252_add_const<" ++ show limit ++ ">") "v" "tag" : endRc "r" "tag"
      else endRc "r" "v"
    samples = [let z = if sub then x-y else x+y
                   bad = z < 0 || z >= limit
                   value = z `mod` limit + if bad then limit else 0
               in ok [x,y] value [fromEnum bad] | (x,y) <- pairs n seed]

equal :: Int -> Integer -> Case
equal n seed = single name [scalar ty, scalar field] (inputs ty) field rows samples
  where
    ty = uint n
    name = ty ++ "_eq"
    rows = [Invoke name "(a, b) { fallthrough() Same() };", align, literal 0 "zero"]
           ++ end "zero" ++ [Raw "Same:", align, literal 1 "one"] ++ end "one"
    samples = [ok [a,b] (if a == b then 1 else 0) [fromEnum (a == b)] | (a,b) <- pairs n seed]

root :: Int -> Integer -> Case
root n seed = single name [linear rc, scalar ty, scalar out] ("p: RangeCheck, x: " ++ ty)
  ("RangeCheck, " ++ out) rows [ok [a] (isqrt a) [] | a <- nub (boundary n seed ++ [8,9,10])]
  where
    ty = uint n
    out = uint (max 8 (n `div` 2))
    name = ty ++ "_sqrt"
    rows = [apply name "p, x" "r, y", store rc "r" "s", store out "y" "v", Raw "return(s, v);"]

isqrt :: Integer -> Integer
isqrt x = search 0 (x+1)
  where search lo hi
          | hi - lo == 1 = lo
          | mid * mid <= x = search mid hi
          | otherwise = search lo mid
          where mid = (lo + hi) `div` 2

wide :: Int -> Integer -> Case
wide n seed = single name [scalar ty, scalar out] (inputs ty) out
    [apply name "a, b" "x", store out "x" "v", Raw "return(v);"]
    [ok [x,y] (x*y) [] | (x,y) <- pairs n seed]
  where ty = uint n
        out = uint (2*n)
        name = ty ++ "_wide_mul"

narrow :: Int -> Integer -> Case
narrow n seed = single name [linear rc, scalar field, scalar ty] "p: RangeCheck, x: felt252"
    "RangeCheck, felt252" rows samples
  where
    ty = uint n
    name = ty ++ "_try_from_felt252"
    limit = 2 ^ n
    rows = [Invoke name "(p, x) { fallthrough(r, u) Outside(r) };", align,
            apply (ty ++ "_to_felt252") "u" "v"] ++ endRc "r" "v"
           ++ [Raw "Outside:", align, literal limit "max"] ++ endRc "r" "max"
    samples = [ok [x] (min x limit) [fromEnum (x >= limit)]
              | x <- boundary n seed ++ [limit, limit + 1, prime - 1]]

split128 :: Bool -> Case
split128 high = single ("split_" ++ part) [linear rc, scalar field, scalar "u128"]
    "p: RangeCheck, x: felt252" "RangeCheck, felt252" rows samples
  where
    part = if high then "high" else "low"
    limit = 2 ^ (128 :: Int)
    rows = [Invoke "u128s_from_felt252" "(p, x) { fallthrough(r, u) Large(r, hi, lo) };",
            align, apply "u128_to_felt252" "u" "v"] ++ endRc "r" "v"
           ++ [Raw "Large:", align, dropVar "u128" (if high then "lo" else "hi"),
               apply "u128_to_felt252" (if high then "hi" else "lo") "v",
               apply ("felt252_add_const<" ++ show limit ++ ">") "v" "tag"] ++ endRc "r" "tag"
    output x | x < limit = x
             | high = limit + x `div` limit
             | otherwise = limit + x `mod` limit
    samples = [ok [x] (output x) [fromEnum (x >= limit)]
              | x <- [0,1,limit-1,limit,limit+1,3*limit+7,prime-1]]

product128 :: Bool -> Integer -> Case
product128 high seed = single ("product_" ++ chosen) [linear rc, linear token, scalar "u128"]
    "p: RangeCheck, a: u128, b: u128" "RangeCheck, u128" rows samples
  where
    chosen = if high then "hi" else "lo"
    rows = [apply "u128_guarantee_mul" "a, b" "hi, lo, proof",
            apply "u128_mul_guarantee_verify" "p, proof" "r",
            dropVar "u128" (if high then "lo" else "hi"), store rc "r" "s",
            store "u128" chosen "v", Raw "return(s, v);"]
    limb = if high then div else mod
    samples = [ok [x,y] (limb (x*y) (2 ^ (128 :: Int))) [] | (x,y) <- pairs 128 seed]

divide128 :: Bool -> Integer -> Case
divide128 quotient seed = single ("divmod_" ++ chosen)
    [linear rc, scalar "u128", scalar "NonZero<u128>", scalar field]
    "p: RangeCheck, a: u128, b: u128" "RangeCheck, felt252" rows samples
  where
    chosen = if quotient then "q" else "rem"
    limit = 2 ^ (128 :: Int)
    rows = [Invoke "u128_is_zero" "(b) { fallthrough() Divide(nz) };", align,
            dropVar "u128" "a", literal limit "bad"] ++ endRc "p" "bad"
           ++ [Raw "Divide:", align, apply "u128_safe_divmod" "p, a, nz" "r, q, rem",
               dropVar "u128" (if quotient then "rem" else "q"),
               apply "u128_to_felt252" chosen "v"] ++ endRc "r" "v"
    calc = if quotient then div else mod
    samples = [ok [x,y] (if y == 0 then limit else calc x y) [fromEnum (y /= 0)]
              | (x,y) <- pairs 128 seed ++ [(limit-1,7), (limit-2,limit-3)]]

-- Cross the local guarantee boundary in four different ways. The first
-- consumes a token inside the checked caller/callee pattern on each arm.
-- The other three must explicitly withhold the unproved producer claim.
products :: Integer -> [Case]
products seed = [checked, nested, acrossReturn, acrossJoin]
  where
    limit = 2 ^ (128 :: Int)
    types = [linear rc, linear token, scalar "u128"]
    ty = "p: RangeCheck, a: u128, b: u128"
    result = "RangeCheck, u128"
    pointed = ty ++ ", s: u128"
    branchTypes = types ++ [scalar "NonZero<u128>"]
    pairs' = pairs 128 seed ++ [(limit-1,limit-7)]
    base = [ok [a,b] ((a*b) `mod` limit) [] | (a,b) <- pairs']
    make = apply "u128_guarantee_mul" "a, b" "hi, lo, witness"
    discard = dropVar "u128" "hi"
    verify = apply "u128_mul_guarantee_verify" "p, witness" "next"
    finish = [verify, store rc "next" "r", store "u128" "lo" "out", Raw "return(r, out);"]
    split = [Invoke "u128_is_zero" "(s) { fallthrough() Upper(nz) };", align]
    second = [Raw "Upper:", align, dropVar "NonZero<u128>" "nz"]
    jump = Invoke "jump" "() { Join() };"
    verifyArm high =
      [ make, dropVar "u128" (if high then "lo" else "hi")
      , store rc "p" "p", store token "witness" "witness"
      , apply "function_call<user@demo::check>" "p, witness" "next"
      , apply "u128_to_felt252" (if high then "hi" else "lo") "plain" ]
      ++ [apply ("felt252_add_const<" ++ show limit ++ ">") "plain" "tag" | high]
      ++ [store rc "next" "r", store field (if high then "tag" else "plain") "out"]
    checked = Case "product_join"
      (program (branchTypes ++ [scalar field])
        (split ++ verifyArm False ++ [jump] ++ second ++ verifyArm True ++
          [Raw "Join:", Raw "return(r, out);", Raw "Check:", verify,
           store rc "next" "r", Raw "return(r);"])
        [signature pointed "RangeCheck, felt252",
         "demo::check@Check(p: RangeCheck, witness: U128MulGuarantee) -> (RangeCheck);"])
      [ok [a,b,s] (if s == 0 then a*b `mod` limit else limit + a*b `div` limit)
         [fromEnum (s /= 0)] | (a,b) <- pairs', s <- [0,1]]
    nested = single "token_nested"
      (types ++ [decl "Inner" "Struct<ut@demo::Inner, U128MulGuarantee>" True False False False,
                 decl "Outer" "Struct<ut@demo::Outer, Inner>" True False False False])
      ty result
      ([make, discard, apply "struct_construct<Inner>" "witness" "inner",
        apply "struct_construct<Outer>" "inner" "outer",
        apply "struct_deconstruct<Outer>" "outer" "inner",
        apply "struct_deconstruct<Inner>" "inner" "witness"] ++ finish) base
    acrossReturn = Case "token_return"
      (program types
        ([store "u128" "a" "a", store "u128" "b" "b",
          apply "function_call<user@demo::product>" "a, b" "lo, witness"] ++ finish ++
         [Raw "Produce:", make, discard, store "u128" "lo" "lo",
          store token "witness" "witness", Raw "return(lo, witness);"])
        [signature ty result,
         "demo::product@Produce(a: u128, b: u128) -> (u128, U128MulGuarantee);"]) base
    acrossJoin = single "token_join" branchTypes pointed result
      ([make, discard] ++ split ++ [jump] ++ second ++ [Raw "Join:"] ++ finish)
      [ok [a,b,s] ((a*b) `mod` limit) [fromEnum (s /= 0)] | (a,b) <- pairs', s <- [0,1]]

-- The numeric model for this generated subset is deliberately small and
-- independent of Cairo. It catches agreement on a common incorrect result.
data Step = Plus Integer | Minus Integer | Times Integer | Square | Double | Copy

choose :: Integer -> Step
choose x = case x `mod` 6 of
  0 -> Plus k
  1 -> Minus k
  2 -> Times k
  3 -> Square
  4 -> Double
  _ -> Copy
  where k = 1 + x `mod` 65535

evaluate :: Integer -> Step -> Integer
evaluate x op = value `mod` prime
  where value = case op of
          Plus k -> x+k
          Minus k -> x-k
          Times k -> x*k
          Square -> x*x
          Double -> x+x
          Copy -> x

fieldRow :: Step -> [Row]
fieldRow op = core ++ [store field "res" "x"]
  where
    core = case op of
      Plus k -> constant "add" k
      Minus k -> constant "sub" k
      Times k -> constant "mul" k
      Square -> repeated "mul"
      Double -> repeated "add"
      Copy -> [apply "rename<felt252>" "x" "res"]
    constant name k = [apply ("felt252_" ++ name ++ "_const<" ++ show k ++ ">") "x" "res"]
    repeated name = [apply "dup<felt252>" "x" "l, r", apply ("felt252_" ++ name) "l, r" "res"]

chain :: String -> [Step] -> Case
chain name ops = single name [scalar field] "x: felt252" field
  (concatMap fieldRow ops ++ [Raw "return(x);"])
  [ok [x] (foldl evaluate x ops) [] | x <- [0, 1, 17, 2 ^ (128 :: Int), prime-1]]

randomChain :: Int -> Integer -> Case
randomChain i seed = chain ("field_generated_" ++ show i) ops
  where ops = take (2 + fromInteger (seed `mod` 23)) (map choose (draw (fromInteger seed)))

branchJoin :: Case
branchJoin = Case "helper_join" (program types rows signatures) samples
  where
    types = [scalar field, scalar "NonZero<felt252>"]
    rows =
      [ store field "x" "z", apply "function_call<user@demo::test>" "z" "out", Raw "return(out);"
      , Raw "Test:", Invoke "felt252_is_zero" "(a) { fallthrough() Nonzero(nz) };", align
      , literal 0 "zero", store field "zero" "b", Invoke "jump" "() { Done() };"
      , Raw "Nonzero:", align, apply "unwrap_non_zero<felt252>" "nz" "raw"
      , store field "raw" "b", Raw "Done:", apply "dup<felt252>" "b" "l, r"
      , apply "felt252_add" "l, r" "c"] ++ end "c"
    signatures = [signature "x: felt252" field, "demo::test@Test(a: felt252) -> (felt252);"]
    samples = [ok [x] ((x+x) `mod` prime) [fromEnum (x /= 0)] | x <- [0,1,2,prime-1]]

localPair :: Case
localPair = single "local_pair" types (inputs field) field body samples
  where
    types = [scalar field, decl "Pair" "Struct<ut@Tuple, felt252, felt252>" True True True False,
             decl "Slot" "Uninitialized<Pair>" False True False False]
    body = [apply "alloc_local<Pair>" "" "slot", apply "finalize_locals" "" "",
            apply "struct_construct<Pair>" "a, b" "pair",
            apply "store_local<Pair>" "slot, pair" "saved",
            apply "struct_deconstruct<Pair>" "saved" "x, y",
            apply "felt252_sub" "x, y" "res"] ++ end "res"
    samples = [ok [a,b] ((a-b) `mod` prime) [] | (a,b) <- [(0,0),(0,1),(3,7),(prime-1,5)]]

fieldDivision :: Case
fieldDivision = single "field_division" [scalar field,scalar "NonZero<felt252>"]
    (inputs field) field rows samples
  where
    rows = [Invoke "felt252_is_zero" "(b) { fallthrough() Divide(nz) };", align, dropVar field "a",
            literal 0 "zero"] ++ end "zero" ++ [Raw "Divide:", align, apply "felt252_div" "a, nz" "q"]
           ++ end "q"
    -- Exact division examples of a = q*b (mod p). No division on the zero edge.
    samples = ok [3,0] 0 [0] : [ok [(q*b) `mod` prime,b] q [1]
                              | (q,b) <- [(7,1),(4,5),(prime-1,3),(17,prime-1)]]

boolean :: String -> Case
boolean target = single caseName types "x: felt252" field rows samples
  where
    caseName = case target of
      "snapshot" -> "enum_snapshot"
      "legacy" -> "legacy_match"
      _ -> "boolean_match"
    types = [scalar field, scalar "NonZero<felt252>",
             decl "Unit" "Struct<ut@Tuple>" True True True True,
             decl "core::bool" "Enum<ut@core::bool, Unit, Unit>" True True True False]
    match = case target of
      "snapshot" -> "enum_snapshot_match"
      "2.22.0" -> "enum_match_v2"
      _ -> "enum_match"
    takeSnapshot = if target == "snapshot" then
      [apply "snapshot_take<core::bool>" "tag" "original, tag", dropVar "core::bool" "original"]
      else []
    arm bit = [apply "struct_construct<Unit>" "" "empty",
               apply ("enum_init<core::bool, " ++ show (bit :: Int) ++ ">") "empty" "y",
               store "core::bool" "y" "b"]
    rows = [Invoke "felt252_is_zero" "(x) { fallthrough() Nonzero(nz) };", align] ++ arm 0
           ++ [Invoke "jump" "() { Negate() };", Raw "Nonzero:", align, dropVar "NonZero<felt252>" "nz"]
           ++ arm 1 ++ [Raw "Negate:", apply "bool_not_impl" "b" "neg",
               store "core::bool" "neg" "tag"] ++ takeSnapshot ++
              [Invoke (match ++ "<core::bool>") "(tag) { fallthrough(f) TrueCase(t) };",
               align, dropVar "Unit" "f", literal 0 "zero"] ++ end "zero"
           ++ [Raw "TrueCase:", align, dropVar "Unit" "t", literal 1 "one"] ++ end "one"
    samples = [ok [x] (if x == 0 then 1 else 0) [fromEnum (x /= 0), fromEnum (x == 0)]
              | x <- [0,1,2,prime-1]]

panicResult :: Integer -> Case
panicResult seed = single "panic_result" types "x: felt252" "Result" rows samples
  where
    k = seed `mod` 65535 + 1
    types =
      [ scalar field, scalar "NonZero<felt252>"
      , decl "Panic" "Struct<ut@core::panics::Panic>" True True True True
      , decl "Data" "Array<felt252>" True True False False
      , decl "Ok" "Struct<ut@Tuple, felt252>" True True True False
      , decl "Err" "Struct<ut@Tuple, Panic, Data>" True True False False
      , decl "Result" "Enum<ut@core::panics::PanicResult::<(core::felt252,)>, Ok, Err>" True True False False]
    rows =
      [ Invoke "felt252_is_zero" "(x) { fallthrough() Nonzero(nz) };", align
      , apply "array_new<felt252>" "" "empty", literal k "code", store field "code" "arg"
      , apply "array_append<felt252>" "empty, arg" "data", apply "struct_construct<Panic>" "" "panic"
      , apply "struct_construct<Err>" "panic, data" "message", apply "enum_init<Result, 1>" "message" "bad"
      , store "Result" "bad" "out", Raw "return(out);", Raw "Nonzero:", align
      , apply "unwrap_non_zero<felt252>" "nz" "value", apply "struct_construct<Ok>" "value" "tuple"
      , apply "enum_init<Result, 0>" "tuple" "good", store "Result" "good" "out", Raw "return(out);" ]
    samples = Trial [0] "panic" [k] [0] : [ok [x] x [1] | x <- [1,9,prime-1]]

-- A copied pair, an empty field and two nested pairs. Return all four
-- cells in a non-palindromic order so width and ordering both matter.
snapshotPair :: Case
snapshotPair = single "snapshot_pair" types (inputs field) "Nested" rows samples
  where
    types = [scalar field, decl "Unit" "Struct<ut@Tuple>" True True True True,
             decl "Pair" "Struct<ut@Tuple, felt252, felt252>" True True True False,
             decl "Nested" "Struct<ut@Tuple, Pair, Unit, Pair>" True True True False]
    rows = [apply "struct_construct<Pair>" "a, b" "input",
            store "Pair" "input" "pair", apply "snapshot_take<Pair>" "pair" "first, second",
            apply "struct_snapshot_deconstruct<Pair>" "second" "x, y",
            apply "struct_deconstruct<Pair>" "first" "u, v",
            apply "struct_construct<Pair>" "x, u" "left", apply "struct_construct<Unit>" "" "empty",
            apply "struct_construct<Pair>" "y, v" "right",
            apply "struct_construct<Nested>" "left, empty, right" "record",
            store "Nested" "record" "out", Raw "return(out);"]
    samples = [bundle [a,b] [a,a,b,b] [] | (a,b) <- [(0,1),(17,3),(prime-1,0),(1,prime-1)]]

truthTable :: Case
truthTable = single "truth_table" types (inputs field) "Triple" rows samples
  where
    types = [scalar field, scalar "NonZero<felt252>",
             decl "Unit" "Struct<ut@Tuple>" True True True True,
             decl "core::bool" "Enum<ut@core::bool, Unit, Unit>" True True True False,
             decl "Triple" "Struct<ut@Tuple, felt252, felt252, felt252>" True True True False]
    cast var target label =
      [Invoke "felt252_is_zero" ("(" ++ var ++ ") { fallthrough() Non" ++ label ++ "(nz) };"), align]
      ++ bit "0" ++ [Invoke "jump" ("() { Done" ++ label ++ "() };"),
                     Raw ("Non" ++ label ++ ":"), align, dropVar "NonZero<felt252>" "nz"]
      ++ bit "1" ++ [Raw ("Done" ++ label ++ ":")]
      where bit value = [apply "struct_construct<Unit>" "" "unit",
                         apply ("enum_init<core::bool, " ++ value ++ ">") "unit" "tmp",
                         store "core::bool" "tmp" target]
    binary op dest =
      [apply "dup<core::bool>" "left" "left, x", apply "dup<core::bool>" "right" "right, y",
       apply ("bool_" ++ op ++ "_impl") "x, y" "res",
       apply "bool_to_felt252" "res" "number", store field "number" dest]
    rows = cast "a" "left" "A" ++ cast "b" "right" "B"
           ++ binary "and" "conj" ++ binary "or" "disj" ++ binary "xor" "diff"
           ++ [dropVar "core::bool" "left", dropVar "core::bool" "right",
               apply "struct_construct<Triple>" "conj, disj, diff" "v",
               store "Triple" "v" "out", Raw "return(out);"]
    samples = [let x = a /= 0
                   y = b /= 0
               in bundle [a,b] (map (toInteger . fromEnum) [x && y, x || y, x /= y])
                      [fromEnum x, fromEnum y] | a <- [0,1,prime-1], b <- [0,1,prime-1]]

constantEdges :: Case
constantEdges = single "constant_edges" types "" "Edges" rows [bundle [] numbers []]
  where
    widths = [8,16,32,64,128]
    values = concat [[(uint width,0),(uint width,2 ^ width - 1)] | width <- widths]
    numbers = map snd values
    ids = ["out" ++ show i | i <- [1 :: Int .. length values]]
    types = scalar field : map (scalar . uint) widths ++
      [decl "Edges" ("Struct<ut@Tuple" ++ concat (replicate (length ids) ", felt252") ++ ">")
             True True True False]
    constant (ty, number) name =
      [apply (ty ++ "_const<" ++ show number ++ ">") "" "temp",
       apply (ty ++ "_to_felt252") "temp" "word", store field "word" name]
    rows = concat (zipWith constant values ids)
           ++ [apply "struct_construct<Edges>" (intercalate ", " ids) "record",
               store "Edges" "record" "result", Raw "return(result);"]

apState :: Case
apState = single "ap_state" [scalar field] (inputs field) field rows
    [ok [a,b] ((a*b+a) `mod` prime) [] | (a,b) <- [(0,1),(37,12),(prime-1,5)]]
  where
    rows = [apply "disable_ap_tracking" "" "", apply "enable_ap_tracking" "" "",
            apply "revoke_ap_tracking" "" "", apply "dup<felt252>" "a" "a, other",
            apply "felt252_mul" "other, b" "product", store field "product" "p",
            apply "felt252_add" "p, a" "sum"] ++ end "sum"

-- These supplemental programs exercise operations the two pinned upstream
-- simulation libraries mark unimplemented. The driver separately reports
-- the missing participant and requires the VM and Lean to match this model.
sint :: Int -> String
sint n = "i" ++ show n

residue :: Integer -> Integer
residue x = x `mod` prime

signedPairs :: Int -> Integer -> [(Integer, Integer)]
signedPairs n seed = nub
  [(-h,-h),(-h,-1),(-h,1),(-h,h-1),(-1,1),(0,0),(0,-h),(1,0),
   (h-1,1),(h-1,-1),(h-1,-h),(h-1,h-1),(shift seed, shift (seed `div` 257))]
  where h = 2 ^ (n-1)
        shift x = x `mod` (2*h) - h

-- Shift the signed result into [0,2^n) and use the upper bits to identify
-- the exact branch. This compares the branch even if the wrapped values agree.
signedOverflow :: Int -> Integer -> Bool -> Case
signedOverflow n seed sub = single name [linear rc, scalar ty, scalar field]
    ("p: RangeCheck, " ++ inputs ty) "RangeCheck, felt252" rows samples
  where
    ty = sint n
    name = ty ++ if sub then "_overflowing_sub_impl" else "_overflowing_add_impl"
    half = 2 ^ (n-1)
    limit = 2*half
    rows = Invoke name "(p, a, b) { fallthrough(r, x) Low(r, x) High(r, x) };" :
           arm 0 ++ [Raw "Low:"] ++ arm 1 ++ [Raw "High:"] ++ arm 2
    arm i = [align, store ty "x" "u", apply (ty ++ "_to_felt252") "u" "v",
             apply ("felt252_add_const<" ++ show (half + i*limit) ++ ">") "v" "tag"]
            ++ endRc "r" "tag"
    branch z | z < -half = 1
             | z >= half = 2
             | otherwise = 0
    samples = [let z = if sub then x-y else x+y
                   b = branch z
                   answer = (z + half) `mod` limit + toInteger b * limit
               in ok [residue x,residue y] answer [b] | (x,y) <- signedPairs n seed]

signedDiff :: Int -> Integer -> Case
signedDiff n seed = single name [linear rc, scalar ty, scalar out, scalar field]
    ("p: RangeCheck, " ++ inputs ty) "RangeCheck, felt252" rows samples
  where
    ty = sint n
    out = uint n
    name = ty ++ "_diff"
    limit = 2 ^ n
    arm = [align, store out "x" "u", apply (out ++ "_to_felt252") "u" "v"]
    rows = Invoke name "(p, a, b) { fallthrough(r, x) Negative(r, x) };" :
           arm ++ endRc "r" "v" ++ [Raw "Negative:"] ++ arm ++
           [apply ("felt252_add_const<" ++ show limit ++ ">") "v" "tag"] ++ endRc "r" "tag"
    samples = [ok [residue x,residue y] ((x-y) `mod` (2*limit)) [fromEnum (x < y)]
              | (x,y) <- signedPairs n seed]

signedEq :: Int -> Integer -> Case
signedEq n seed = single name [scalar ty, scalar field] (inputs ty) field rows samples
  where
    ty = sint n
    name = ty ++ "_eq"
    rows = [Invoke name "(a, b) { fallthrough() Same() };", align, literal 0 "zero"]
           ++ end "zero" ++ [Raw "Same:", align, literal 1 "one"] ++ end "one"
    samples = [ok [residue x,residue y] (if x == y then 1 else 0) [fromEnum (x == y)]
              | (x,y) <- signedPairs n seed]

signedWide :: Int -> Integer -> Case
signedWide n seed = single name [scalar ty, scalar out, scalar field] (inputs ty) field
    ([apply name "a, b" "x", store out "x" "v", apply (out ++ "_to_felt252") "v" "f"] ++ end "f")
    [ok [residue x,residue y] (residue (x*y)) [] | (x,y) <- signedPairs n seed]
  where ty = sint n
        out = sint (2*n)
        name = ty ++ "_wide_mul"

-- Both operands of the division are probed at their boundaries. Use an
-- out-of-range pair on division by zero to expose that path in the VM.
smallDivision :: Int -> Integer -> Case
smallDivision n seed = single (ty ++ "_division")
    [linear rc, scalar ty, scalar ("NonZero<" ++ ty ++ ">"), scalar field,
     decl "Pair" "Struct<ut@Tuple, felt252, felt252>" True True True False]
    ("p: RangeCheck, " ++ inputs ty) "RangeCheck, Pair" rows samples
  where
    ty = uint n
    limit = 2 ^ n
    finish r = [apply "struct_construct<Pair>" "q, rem" "pair", store rc r "s",
                store "Pair" "pair" "out", Raw "return(s, out);"]
    asFelt x v = apply (ty ++ "_to_felt252") x v
    rows = [Invoke (ty ++ "_is_zero") "(b) { fallthrough() Divide(nz) };", align,
            dropVar ty "a", literal limit "q", literal limit "rem"] ++ finish "p"
           ++ [Raw "Divide:", align, apply (ty ++ "_safe_divmod") "p, a, nz" "r, x, y",
               asFelt "x" "q", asFelt "y" "rem"] ++ finish "r"
    samples = [bundle [x,y] (if y == 0 then [limit,limit] else [x `div` y,x `mod` y])
               [fromEnum (y /= 0)] | (x,y) <- pairs n seed ++ [(limit-1,7), (limit-2,limit-3)]]

-- Cast witnesses use inclusive Sierra bounds. Compute the expected result
-- on ordinary integers first, and only then encode negative arguments.
conversion :: String -> String -> String -> String -> String -> String ->
              Integer -> Integer -> [Integer] -> Case
conversion name src target defn down up lo hi tests =
    single name [linear rc, scalar field, scalar src, decl target defn True True True False]
      ("p: RangeCheck, x: " ++ src) "RangeCheck, felt252" rows samples
  where
    sentinel = 2 ^ (249 :: Int) + 1
    rows = [Invoke down "(p, x) { fallthrough(r, y) Outside(r) };", align,
            apply up "y" "v"] ++ endRc "r" "v"
           ++ [Raw "Outside:", align, literal sentinel "bad"] ++ endRc "r" "bad"
    samples = [let inside = lo <= x && x <= hi
               in ok [residue x] (if inside then residue x else sentinel) [fromEnum (not inside)]
              | x <- nub tests]

fieldCast :: String -> Integer -> Integer -> Case
fieldCast ty lo hi = conversion name field ty ty name (ty ++ "_to_felt252") lo hi
    [lo-1, lo, lo+1, -1, 0, 1, hi-1, hi, hi+1, prime `div` 2]
  where name = ty ++ "_try_from_felt252"

boundedCast :: String -> Integer -> Integer -> Case
boundedCast name lo hi = conversion name field "B" rhs "downcast<felt252, B>" "upcast<B, felt252>"
    lo hi [lo-1, lo, hi, hi+1, -1, 0, 1, prime `div` 2]
  where rhs = "BoundedInt<" ++ show lo ++ ", " ++ show hi ++ ">"

machineCast :: String -> String -> Integer -> Integer -> [Integer] -> Case
machineCast src ty = conversion ("cast_" ++ src ++ "_" ++ ty) src ty ty
    ("downcast<" ++ src ++ ", " ++ ty ++ ">") (ty ++ "_to_felt252")

supplements :: Word64 -> [Case]
supplements seed =
    concat [[signedEq n k, signedDiff n k, signedOverflow n k False, signedOverflow n k True,
             fieldCast (sint n) (negate h) (h-1)]
            | (n,k) <- zip [8,16,32,64,128] entropy, let h = 2 ^ (n-1)]
    ++ concat [[signedWide n k, smallDivision n k] | (n,k) <- zip [8,16,32,64] entropy]
    ++ [ fieldCast "bytes31" 0 (2 ^ (248 :: Int)-1)
       , machineCast "u128" "u8" 0 255 [0,1,254,255,256,257,2*half-1]
       , machineCast "i128" "i8" (-128) 127 [-half,-129,-128,-1,0,1,127,128,half-1]
       , machineCast "i8" "u8" 0 255 [-128,-1,0,1,126,127]
       , boundedCast "cast_zero" 0 12
       , boundedCast "cast_negative" (-23) (-1)
       , boundedCast "cast_cross" (-19) 33
       , boundedCast "cast_high" (2*half-13) (2*half-1)
       , boundedCast "cast_limit" 0 (prime `mod` (2*half-1)-2) ]
  where entropy = draw seed
        half = 2 ^ (127 :: Int)

-- Logical memory operations exercise several separately allocated segments.
-- Returning a field element observes the payload, never an address chosen
-- independently by a simulator or by the VM.
arr, snap, boxed :: String
arr = "Array<felt252>"
snap = "Snapshot<Array<felt252>>"
boxed = "Box<felt252>"

arrayTypes :: [String]
arrayTypes = [scalar field, decl arr arr True True False False, scalar snap, scalar boxed]

pairType :: String
pairType = decl "Pair" "Struct<ut@Tuple, felt252, felt252>" True True True False

appendTwo :: [Row]
appendTwo = [apply "array_new<felt252>" "" "empty",
             apply "array_append<felt252>" "empty, a" "once", store arr "once" "first",
             apply "array_append<felt252>" "first, b" "twice", store arr "twice" "both"]

pairSnapshot :: [Row]
pairSnapshot = appendTwo ++ [apply "snapshot_take<Array<felt252>>" "both" "own, view",
                            dropVar arr "own"]

indexArray :: String -> [String] -> [Row] -> Case
indexArray name more initRows = single name (arrayTypes ++ [linear rc, scalar "u32"] ++ more)
    "p: RangeCheck, a: felt252, b: felt252, i: u32" "RangeCheck, felt252" rows samples
  where
    rows = initRows ++ [store snap "view" "s",
           Invoke "array_get<felt252>" "(p, s, i) { fallthrough(r, x) Missing(r) };",
           align, store boxed "x" "c", apply "unbox<felt252>" "c" "z"]
           ++ endRc "r" "z" ++ [Raw "Missing:", align, literal 99 "bad"] ++ endRc "r" "bad"
    samples = [ok [a,b,i] (if i == 0 then a else if i == 1 then b else 99)
               [fromEnum (i >= 2)] | (a,b) <- [(0,3),(prime-1,0)], i <- [0,1,2,4294967295]]

sliceArray :: Case
sliceArray = single "array_slice" (arrayTypes ++ [linear rc, scalar "u32"])
    "p: RangeCheck, a: felt252, b: felt252, i: u32, n: u32" "RangeCheck, felt252" rows samples
  where
    rows = pairSnapshot ++ [
           Invoke "array_slice<felt252>" "(p, view, i, n) { fallthrough(r, sub) Missing(r) };",
           align, store snap "sub" "s", apply "array_len<felt252>" "s" "length",
           store "u32" "length" "j", apply "u32_to_felt252" "j" "z"]
           ++ endRc "r" "z" ++ [Raw "Missing:", align, literal 99 "bad"] ++ endRc "r" "bad"
    samples = [ok [33,44,i,n] (if i+n <= 2 then n else 99) [fromEnum (i+n > 2)]
              | (i,n) <- [(0,0),(0,1),(1,1),(0,2),(2,0),(2,1),(3,0),(0,4294967295),(4294967295,0)]]

popArray :: Bool -> Case
popArray consume = single name (arrayTypes ++ [scalar "NonZero<felt252>"])
    "flag: felt252, a: felt252" field rows samples
  where
    name = if consume then "array_pop_front_consume" else "array_pop_front"
    failure = if consume then "" else "old"
    rows = [Invoke "felt252_is_zero" "(flag) { fallthrough() Fill(nz) };", align, dropVar field "a",
            apply "array_new<felt252>" "" "empty", store arr "empty" "input",
            Invoke "jump" "() { Pop() };", Raw "Fill:", align, dropVar "NonZero<felt252>" "nz",
            apply "array_new<felt252>" "" "empty", apply "array_append<felt252>" "empty, a" "once",
            store arr "once" "input", Raw "Pop:",
            Invoke (name ++ "<felt252>") ("(input) { fallthrough(rest, x) Missing(" ++ failure ++ ") };"),
            align, dropVar arr "rest", store boxed "x" "box", apply "unbox<felt252>" "box" "z"]
           ++ end "z" ++ [Raw "Missing:", align] ++ [dropVar arr "old" | not consume]
           ++ [literal 99 "bad"] ++ end "bad"
    samples = [ok [flag,x] (if flag == 0 then 99 else x) [fromEnum (flag /= 0),fromEnum (flag == 0)]
              | flag <- [0,1,prime-1], x <- [0,7,prime-1]]

simpleBox :: String -> Case
simpleBox op = single op [scalar field, scalar boxed] "a: felt252" field rows samples
  where
    rows = [apply (op ++ "<felt252>") "a" "x", store boxed "x" "b",
            apply "unbox<felt252>" "b" "y"] ++ end "y"
    samples = [ok [a] a [] | a <- [0,1,42,prime-1]]

pairBox :: [Row]
pairBox = [apply "struct_construct<Pair>" "a, b" "pair", store "Pair" "pair" "t",
           apply "into_box<Pair>" "t" "x", store "Box<Pair>" "x" "ptr"]

boxParts :: Case
boxParts = single "struct_boxed_deconstruct" [scalar field, scalar boxed, pairType, scalar "Box<Pair>"]
    (inputs field) field rows samples
  where
    rows = pairBox ++ [apply "struct_boxed_deconstruct<Pair>" "ptr" "fst, snd",
           store boxed "fst" "p", store boxed "snd" "q", apply "unbox<felt252>" "p" "u",
           apply "unbox<felt252>" "q" "v", store field "u" "first", store field "v" "last",
           apply "felt252_sub" "first, last" "res"] ++ end "res"
    samples = [ok [a,b] ((a-b) `mod` prime) [] | (a,b) <- [(0,1),(21,7),(1,prime-1)]]

boxedChoice :: Bool -> Case
boxedChoice v2 = single name types (inputs field) field rows samples
  where
    name = if v2 then "enum_match_v2_boxed" else "enum_boxed_match"
    op = if v2 then "enum_match_v2<Box<Choice>>" else "enum_boxed_match<Choice>"
    types = [scalar field, scalar "NonZero<felt252>", scalar boxed,
             decl "Choice" "Enum<ut@Choice, felt252, felt252>" True True True False,
             scalar "Box<Choice>"]
    rows = [Invoke "felt252_is_zero" "(a) { fallthrough() Nonzero(nz) };", align,
            apply "enum_init<Choice, 0>" "b" "first", store "Choice" "first" "choice",
            Invoke "jump" "() { Match() };", Raw "Nonzero:", align, dropVar "NonZero<felt252>" "nz",
            apply "enum_init<Choice, 1>" "b" "last", store "Choice" "last" "choice", Raw "Match:",
            apply "into_box<Choice>" "choice" "box", store "Box<Choice>" "box" "ptr",
            Invoke op "(ptr) { fallthrough(x) Other(y) };", align, store boxed "x" "p",
            apply "unbox<felt252>" "p" "fst"] ++ end "fst" ++
           [Raw "Other:", align, store boxed "y" "q", apply "unbox<felt252>" "q" "snd",
            store field "snd" "u", apply "felt252_add_const<1>" "u" "tag"] ++ end "tag"
    samples = [ok [a,b] ((b + if a == 0 then 0 else 1) `mod` prime) (replicate 2 (fromEnum (a /= 0)))
              | a <- [0,1], b <- [0,31,prime-1]]

point :: Case
point = single "ec_point_try_new_nz" [scalar field, scalar "EcPoint", scalar "NonZero<EcPoint>"]
    (inputs field) field rows samples
  where
    rows = [Invoke "ec_point_try_new_nz" "(a, b) { fallthrough(p) Invalid() };", align,
            store "NonZero<EcPoint>" "p" "nz", apply "ec_point_unwrap" "nz" "x, y",
            apply "felt252_add" "x, y" "z"]
           ++ end "z" ++ [Raw "Invalid:", align, literal 99 "bad"] ++ end "bad"
    -- Public test point from conformance/corpus/ec_ops.
    x = 874739451078007766457464989774322083649278607533249481151382481072868806602
    y = 152666792071518830868575557812948353041420400780739481342941381225525861407
    samples = [ok [x,t] ((x+t) `mod` prime) [0] | t <- [y,prime-y]]
           ++ [ok [a,b] 99 [1] | (a,b) <- [(0,0),(1,1),(x,0)]]

bitwiseAt :: Int -> Integer -> Case
bitwiseAt n seed = single op types ("p: Bitwise, " ++ inputs ty) "Bitwise, Triple" rows samples
  where
    op = if n == 128 then "bitwise" else ty ++ "_bitwise"
    ty = uint n
    triple = "Struct<ut@Tuple, " ++ intercalate ", " (replicate 3 ty) ++ ">"
    types = [linear "Bitwise", scalar ty, decl "Triple" triple True True True False]
    rows = [apply op "p, a, b" "next, z, x, y",
            store ty "z" "lhs", store ty "x" "center", store ty "y" "rhs",
            apply "struct_construct<Triple>" "lhs, center, rhs" "triple",
            store "Bitwise" "next" "tokenOut", store "Triple" "triple" "out",
            Raw "return(tokenOut, out);"]
    samples = [bundle [x,y] [x .&. y, x `xor` y, x .|. y] [] | (x,y) <- pairs n seed]

memoryCases :: String -> Integer -> [Case]
memoryCases target seed =
  [ indexArray "array_get" [] pairSnapshot, sliceArray, popArray False, popArray True
  , simpleBox "into_box", simpleBox "local_into_box", boxParts, boxedChoice False
  , indexArray "span_from_tuple" [pairType, scalar "Box<Pair>"]
      (pairBox ++ [apply "span_from_tuple<Pair>" "ptr" "view"])
  , indexArray "box_forward_snapshot" [decl box box True True False False,
        scalar "Snapshot<Box<Array<felt252>>>", scalar "Box<Snapshot<Array<felt252>>>"]
      (appendTwo ++ [apply "into_box<Array<felt252>>" "both" "ptr",
        store box "ptr" "pbox", apply "snapshot_take<Box<Array<felt252>>>" "pbox" "own, frozen",
        dropVar box "own", apply "box_forward_snapshot<Array<felt252>>" "frozen" "forward",
        apply "unbox<Snapshot<Array<felt252>>>" "forward" "view"])
  , single "felt252_div_const" [scalar field] "a: felt252" field
      (apply "felt252_div_const<7>" "a" "q" : end "q")
      [ok [(q*7) `mod` prime] q [] | q <- [0,1,9,prime-1]]
  , point, bitwiseAt 128 seed ]
  ++ [boxedChoice True | target == "2.22.0"]
  where box = "Box<Array<felt252>>"

-- Additional differential tests target a specific absent participant per
-- source. No replacement of an upstream operation is performed in Sierra.
constantRange :: String -> String -> Integer -> Integer -> Case
constantRange op ty low high = single (op ++ "_const") types "" "Pair" rows
    [bundle [] [residue low,residue high] []]
  where
    types = [scalar field, scalar ty, pairType]
    saved x name = [apply (op ++ "_const<" ++ show x ++ ">") "" "t",
                    apply (op ++ "_to_felt252") "t" "v", store field "v" name]
    rows = saved low "u" ++ saved high "w" ++ [apply "struct_construct<Pair>" "u, w" "pair",
           store "Pair" "pair" "res", Raw "return(res);"]

constantBox :: Case
constantBox = single "constant_box" types "" field rows [ok [] 2 []]
  where
    types = [scalar field, scalar boxed, decl "X" "Const<felt252, 5>" False False False False,
             decl "Y" "Const<felt252, 7>" False False False False]
    rows = [apply "const_as_immediate<X>" "" "a", store field "a" "u",
            apply "const_as_box<Y, 0>" "" "ptr", store boxed "ptr" "box",
            apply "unbox<felt252>" "box" "b", store field "b" "v",
            apply "felt252_sub" "v, u" "d"] ++ end "d"

snapshotCase :: String -> Case
snapshotCase name = single name types args output rows samples
  where
    multi = name `elem` ["array_snapshot_multi_pop_front","array_snapshot_multi_pop_back"]
    tuple = name == "tuple_from_span"
    back = name `elem` ["array_snapshot_pop_back","array_snapshot_multi_pop_back"]
    types = arrayTypes ++ [scalar "NonZero<felt252>"] ++ [linear rc | multi]
            ++ (if multi || tuple then [pairType, scalar "Box<Pair>"] else [])
    args = (if multi then "p: RangeCheck, " else "") ++ "flag: felt252, " ++ inputs field
           ++ (if multi then ", c: felt252" else "")
    output = if multi then "RangeCheck, felt252" else field
    exit = if multi then endRc "r" else end
    build = [Invoke "felt252_is_zero" "(flag) { fallthrough() Fill(nz) };", align,
             dropVar field "a", dropVar field "b"] ++ [dropVar field "c" | multi] ++
            [apply "array_new<felt252>" "" "empty", store arr "empty" "input",
             Invoke "jump" "() { Read() };", Raw "Fill:", align, dropVar "NonZero<felt252>" "nz"]
            ++ appendTwo ++ (if multi then [apply "array_append<felt252>" "both, c" "triple",
                                            store arr "triple" "input"] else [store arr "both" "input"])
            ++ [Raw "Read:", apply "snapshot_take<Array<felt252>>" "input" "own, view", dropVar arr "own"]
    inspect
      | multi = Invoke (name ++ "<Pair>") "(p, view) { fallthrough(r, rest, x) Missing(r, old) };"
      | tuple = Invoke (name ++ "<Pair>") "(view) { fallthrough(x) Missing() };"
      | otherwise = Invoke (name ++ "<felt252>") "(view) { fallthrough(rest, x) Missing(old) };"
    success = if multi || tuple then
      [store "Box<Pair>" "x" "ptr", apply "unbox<Pair>" "ptr" "pair", store "Pair" "pair" "t",
       apply "struct_deconstruct<Pair>" "t" "u, v", apply "felt252_sub" "u, v" "z"]
      else [store boxed "x" "ptr", apply "unbox<felt252>" "ptr" "z"]
    rows = build ++ [inspect,align] ++ [dropVar snap "rest" | not tuple] ++ success ++ exit "z" ++
           [Raw "Missing:", align] ++ [dropVar snap "old" | not tuple] ++ [literal 99 "bad"] ++ exit "bad"
    samples = [let (u,v) = if multi && back then (b,c) else (a,b)
                   result = if multi || tuple then residue (u-v) else if back then b else a
               in ok ([flag,a,b] ++ [c | multi]) (if flag == 0 then 99 else result)
                     [fromEnum (flag /= 0), fromEnum (flag == 0)]
              | flag <- [0,1], (a,b,c) <- [(3,5,8),(prime-1,0,1)]]

nullableCase :: Case
nullableCase = single "nullable_snapshot" types "flag: felt252, a: felt252" field rows samples
  where
    ty = "Nullable<Array<felt252>>"
    box = "Box<Array<felt252>>"
    types = arrayTypes ++ [scalar "NonZero<felt252>", scalar "u32",
            decl ty ty True True False False, decl box box True True False False,
            scalar "Snapshot<Nullable<Array<felt252>>>", scalar "Nullable<Snapshot<Array<felt252>>>",
            scalar "Box<Snapshot<Array<felt252>>>"]
    rows = [Invoke "felt252_is_zero" "(flag) { fallthrough() Fill(nz) };", align, dropVar field "a",
            apply "null<Array<felt252>>" "" "nil", store ty "nil" "ptr",
            Invoke "jump" "() { Read() };", Raw "Fill:", align, dropVar "NonZero<felt252>" "nz",
            apply "array_new<felt252>" "" "empty", apply "array_append<felt252>" "empty, a" "once",
            store arr "once" "list", apply "into_box<Array<felt252>>" "list" "owned",
            store box "owned" "dataBox", apply "nullable_from_box<Array<felt252>>" "dataBox" "node",
            store ty "node" "ptr", Raw "Read:",
            apply "snapshot_take<Nullable<Array<felt252>>>" "ptr" "original, alias",
            dropVar ty "original", apply "nullable_forward_snapshot<Array<felt252>>" "alias" "forward",
            Invoke "match_nullable<Snapshot<Array<felt252>>>" "(forward) { fallthrough() Present(x) };",
            align, literal 0 "absent"] ++ end "absent" ++
           [Raw "Present:", align, apply "unbox<Snapshot<Array<felt252>>>" "x" "view",
            store snap "view" "s", apply "array_len<felt252>" "s" "size", store "u32" "size" "n",
            apply "u32_to_felt252" "n" "z"] ++ end "z"
    samples = [ok [flag,42] (min flag 1) (replicate 2 (fromEnum (flag /= 0))) | flag <- [0,1,99]]

addressCast :: String -> String -> Case
addressCast op ty = conversion name field ty ty name (op ++ "_to_felt252") 0 (limit-1)
    [0,1,limit-1,limit,limit+1,prime-1]
  where name = op ++ "_try_from_felt252"
        limit = 2 ^ (251 :: Int)

storageCases :: [Case]
storageCases = [base, offset]
  where
    limit = 2 ^ (251 :: Int)-256
    types = [scalar field, scalar "StorageAddress", scalar "StorageBaseAddress"]
    base = single "storage_base" (linear rc : types) "p: RangeCheck, a: felt252" "RangeCheck, felt252"
      ([apply "storage_base_address_from_felt252" "p, a" "r, b",
        apply "storage_address_from_base" "b" "addr", apply "storage_address_to_felt252" "addr" "z"]
        ++ endRc "r" "z")
      [ok [x] (x `mod` limit) [] | x <- [0,1,limit-1,limit,limit+1,prime-1]]
    offset = single "storage_offset" (scalar "u8" : types) "a: u8" field
      ([apply ("storage_base_address_const<" ++ show (limit-1) ++ ">") "" "b",
        store "StorageBaseAddress" "b" "v", apply "storage_address_from_base_and_offset" "v, a" "addr",
        store "StorageAddress" "addr" "u", apply "storage_address_to_felt252" "u" "z"] ++ end "z")
      [ok [x] (limit-1+x) [] | x <- [0,1,255]]

pointSigns :: Case
pointSigns = single "ec_orientation" [scalar field, scalar "EcPoint", scalar "NonZero<EcPoint>"]
    (inputs field) field rows samples
  where
    rows = [Invoke "ec_point_try_new_nz" "(a, b) { fallthrough(p) Invalid() };", align,
            apply "unwrap_non_zero<EcPoint>" "p" "base", store "EcPoint" "base" "pt",
            Invoke "jump" "() { Inspect() };", Raw "Invalid:", align,
            apply "ec_point_zero" "" "zero", store "EcPoint" "zero" "pt", Raw "Inspect:",
            apply "ec_neg" "pt" "opp", store "EcPoint" "opp" "s",
            Invoke "ec_point_is_zero" "(s) { fallthrough() Finite(nonzero) };", align, literal 0 "bad"]
           ++ end "bad" ++ [Raw "Finite:",align, apply "ec_neg_nz" "nonzero" "neg",
             store "NonZero<EcPoint>" "neg" "nz", apply "ec_point_unwrap" "nz" "x, y",
             dropVar field "x"] ++ end "y"
    x = 874739451078007766457464989774322083649278607533249481151382481072868806602
    y = 152666792071518830868575557812948353041420400780739481342941381225525861407
    samples = [ok [x,t] t [0,1] | t <- [y,prime-y]] ++ [ok [0,0] 0 [1,0],ok [1,1] 0 [1,0]]

additional :: Integer -> [Case]
additional seed =
    [bitwiseAt n seed | n <- [8,16,32,64]]
    ++ [constantRange (sint n) (sint n) (negate h) (h-1) | n <- [8,16,32,64,128], let h = 2 ^ (n-1)]
    ++ [constantRange "bytes31" "bytes31" 0 (2 ^ (248 :: Int)-1),
        constantRange "class_hash" "ClassHash" 0 2748,
        constantRange "contract_address" "ContractAddress" 0 2748,
        addressCast "contract_address" "ContractAddress", addressCast "class_hash" "ClassHash",
        addressCast "storage_address" "StorageAddress", constantBox, nullableCase, pointSigns]
    ++ storageCases
    ++ map snapshotCase ["array_snapshot_pop_front","array_snapshot_pop_back",
                         "array_snapshot_multi_pop_front","array_snapshot_multi_pop_back","tuple_from_span"]

-- Every variant has a different payload width. All alternatives meet at
-- the same match, with and without a pointer or snapshot in between.
shapeEnum :: String -> Case
shapeEnum kind = single ("shape_" ++ kind) types "k: felt252, a: felt252, b: felt252" field
    rows samples
  where
    ptr = kind `elem` ["boxed", "boxed_v2"]
    v2 = kind `elem` ["plain_v2", "boxed_v2"]
    types = [scalar field, scalar "NonZero<felt252>", pairType,
             decl "Unit" "Struct<ut@Tuple>" True True True True,
             decl "Choice" "Enum<ut@Choice, Unit, felt252, Pair>" True True True False]
            ++ [scalar ("Box<" ++ t ++ ">") | ptr, t <- ["Unit", field, "Pair", "Choice"]]
    create n = [apply ("enum_init<Choice, " ++ show (n :: Int) ++ ">") "item" "tag",
                store "Choice" "tag" "choice"]
    meet = Invoke "jump" "() { Match() };"
    (setup, match, from)
      | ptr = ([apply "into_box<Choice>" "choice" "box", store "Box<Choice>" "box" "input"],
               if v2 then "enum_match_v2<Box<Choice>>" else "enum_boxed_match<Choice>", "input")
      | kind == "view" =
          ([apply "snapshot_take<Choice>" "choice" "own, view", dropVar "Choice" "own"],
           "enum_snapshot_match<Choice>", "view")
      | otherwise = ([], if v2 then "enum_match_v2<Choice>" else "enum_match<Choice>", "choice")
    extract t
      | ptr = [store ("Box<" ++ t ++ ">") "raw" "ref", apply ("unbox<" ++ t ++ ">") "ref" "cells",
               store t "cells" "value"]
      | otherwise = [store t "raw" "value"]
    rows = [Invoke "felt252_is_zero" "(k) { fallthrough() More(nz) };", align,
            dropVar field "a", dropVar field "b", apply "struct_construct<Unit>" "" "item"] ++
           create 0 ++ [meet, Raw "More:", align, apply "unwrap_non_zero<felt252>" "nz" "key",
            apply "felt252_sub_const<1>" "key" "m", store field "m" "index",
            Invoke "felt252_is_zero" "(index) { fallthrough() Two(nb) };", align,
            dropVar field "b", apply "rename<felt252>" "a" "item"] ++
           create 1 ++ [meet, Raw "Two:", align, dropVar "NonZero<felt252>" "nb",
            apply "struct_construct<Pair>" "a, b" "item"] ++
           create 2 ++ [Raw "Match:"] ++ setup ++
           [Invoke match ("(" ++ from ++ ") { fallthrough(raw) One(raw) Both(raw) };"), align]
           ++ extract "Unit" ++ [dropVar "Unit" "value", literal 42 "v"] ++ end "v"
           ++ [Raw "One:", align] ++ extract field ++ end "value"
           ++ [Raw "Both:", align] ++ extract "Pair"
           ++ [apply "struct_deconstruct<Pair>" "value" "x, y", apply "felt252_sub" "x, y" "z"] ++ end "z"
    samples = [case k of
                 0 -> ok [k,a,b] 42 [0,0]
                 1 -> ok [k,a,b] a [1,0,1]
                 _ -> ok [k,a,b] (residue (a-b)) [1,1,2]
              | k <- [0,1,2,prime-1], (a,b) <- [(0,3),(1,0),(prime-1,1)]]

-- A two-cell element exercises scaled indexing and address arithmetic.
shapeArray :: Case
shapeArray = single "shape_array" types "p: RangeCheck, a: felt252, b: felt252, i: u32"
    "RangeCheck, Pair" rows samples
  where
    array = "Array<Pair>"
    types = [linear rc, scalar field, scalar "u32", pairType, decl array array True True False False,
             scalar "Snapshot<Array<Pair>>", scalar "Box<Pair>"]
    finish = [store rc "r" "s", store "Pair" "pair" "out", Raw "return(s, out);"]
    rows = [apply "dup<felt252>" "a" "x, xb", apply "dup<felt252>" "b" "y, yb",
            apply "struct_construct<Pair>" "x, y" "left", apply "struct_construct<Pair>" "yb, xb" "right",
            apply "array_new<Pair>" "" "empty", apply "array_append<Pair>" "empty, left" "once",
            store array "once" "first", apply "array_append<Pair>" "first, right" "twice",
            store array "twice" "both", apply "snapshot_take<Array<Pair>>" "both" "own, view",
            dropVar array "own", Invoke "array_get<Pair>" "(p, view, i) { fallthrough(r, ptr) Missing(r) };",
            align, store "Box<Pair>" "ptr" "ref", apply "unbox<Pair>" "ref" "pair"] ++ finish
           ++ [Raw "Missing:", align, literal 7 "u", literal 11 "v",
               apply "struct_construct<Pair>" "u, v" "pair"] ++ finish
    samples = [bundle [a,b,i] (if i == 0 then [a,b] else if i == 1 then [b,a] else [7,11])
               [fromEnum (i >= 2)] | (a,b) <- [(0,3),(prime-1,0)], i <- [0,1,2,4294967295]]

-- The same leaf is reached by two nested calls. The second caller lies
-- after the leaf in memory, so one call's relative PC is negative.
shapeCalls :: Case
shapeCalls = Case "shape_calls" (program [scalar field] rows signatures)
    [ok [x] ((4*x + 5) `mod` prime) [] | x <- [0,1,2,prime-1,prime `div` 2]]
  where
    call target = apply ("function_call<user@demo::" ++ target ++ ">")
    rows = [store field "x" "arg", call "left" "arg" "mid", call "right" "mid" "answer",
            Raw "return(answer);", Raw "Left:", store field "a" "t", call "leaf" "t" "l",
            apply "felt252_add_const<1>" "l" "u"] ++ end "u"
           ++ [Raw "Leaf:", apply "felt252_mul_const<2>" "b" "v"] ++ end "v"
           ++ [Raw "Right:", store field "c" "q", call "leaf" "q" "r",
               apply "felt252_add_const<3>" "r" "w"] ++ end "w"
    signatures = [signature "x: felt252" field, "demo::left@Left(a: felt252) -> (felt252);",
      "demo::leaf@Leaf(b: felt252) -> (felt252);", "demo::right@Right(c: felt252) -> (felt252);"]

shapes :: String -> [Case]
shapes target = [shapeArray, shapeCalls] ++ map shapeEnum
    (["plain", "view", "boxed"] ++ [name | target == "2.22.0", name <- ["plain_v2", "boxed_v2"]])

-- Bounded integers use inclusive limits. The model evaluates the operation
-- on ordinary integers before converting a signed result back to a felt.
boundType :: String -> Integer -> Integer -> String
boundType name lo hi = decl name ("BoundedInt<" ++ show lo ++ ", " ++ show hi ++ ">")
    True True True False

boundCalculation :: Integer -> String -> Integer -> Integer -> (Integer -> Integer -> Integer) -> Case
boundCalculation seed suffix lo hi f =
    single name [scalar field, scalar "u8", boundType "B" lo hi] (inputs "u8") field
      ([apply (name ++ "<u8, u8>") "a, b" "deferred", store "B" "deferred" "x",
        apply "upcast<B, felt252>" "x" "v"] ++ end "v")
      [ok [a,b] (residue (f a b)) [] | (a,b) <- pairs 8 seed ++ [(0,255), (254,255)]]
  where name = "bounded_int_" ++ suffix

boundTrim :: Bool -> Case
boundTrim top = single name types "x: u8" field rows
    [ok [x] (if x == skip then 256 else x) [fromEnum (x /= skip)] | x <- [0,1,2,253,254,255]]
  where
    name = if top then "bounded_int_trim_max" else "bounded_int_trim_min"
    skip = if top then 255 else 0
    types = [scalar field, scalar "u8", if top then boundType "B" 0 254 else boundType "B" 1 255]
            ++ [scalar "NonZero<B>" | not top]
    positive = if top then [apply "upcast<B, felt252>" "x" "v"]
               else [apply "bounded_int_wrap_non_zero<B>" "x" "nz", apply "unwrap_non_zero<B>" "nz" "b",
                     apply "upcast<B, felt252>" "b" "v"]
    rows = [Invoke (name ++ "<u8>") "(x) { fallthrough() Other(x) };", align, literal 256 "v"]
           ++ end "v" ++ [Raw "Other:", align] ++ positive ++ end "v"

boundSplit :: Case
boundSplit = single "bounded_int_constrain"
    [linear rc, scalar field, scalar "u8", boundType "Small" 0 126, boundType "Large" 127 255]
    "p: RangeCheck, x: u8" "RangeCheck, felt252" rows
    [ok [x] (if x < 127 then x else 256+x) [fromEnum (x >= 127)] | x <- [0,1,126,127,128,255]]
  where
    rows = [Invoke "bounded_int_constrain<u8, 127>" "(p, x) { fallthrough(r, y) High(r, y) };",
            align, apply "upcast<Small, felt252>" "y" "v"] ++ endRc "r" "v" ++
           [Raw "High:", align, apply "upcast<Large, felt252>" "y" "v",
            apply "felt252_add_const<256>" "v" "w"] ++ endRc "r" "w"

boundDivision :: Integer -> Case
boundDivision seed = single "bounded_int_div_rem"
    [linear rc, scalar field, scalar "u8", scalar "NonZero<u8>", boundType "Q" 0 255,
     boundType "R" 0 254, pairType] ("p: RangeCheck, " ++ inputs "u8") "RangeCheck, Pair" rows
    [bundle [x,y] (if y == 0 then [256,256] else [x `div` y,x `mod` y]) [fromEnum (y /= 0)]
      | (x,y) <- pairs 8 seed ++ [(255,7), (254,255)]]
  where
    finish r = [apply "struct_construct<Pair>" "q, rem" "pair", store rc r "s",
                store "Pair" "pair" "out", Raw "return(s, out);"]
    rows = [Invoke "bounded_int_is_zero<u8>" "(b) { fallthrough() Divide(nz) };", align,
            dropVar "u8" "a", literal 256 "q", literal 256 "rem"] ++ finish "p"
           ++ [Raw "Divide:", align, apply "bounded_int_div_rem<u8, u8>" "p, a, nz" "r, x, y",
               apply "upcast<Q, felt252>" "x" "q", apply "upcast<R, felt252>" "y" "rem"] ++ finish "r"

rangeFront :: Case
rangeFront = single "int_range" [linear rc, scalar field, scalar "u8", scalar "IntRange<u8>"]
    ("p: RangeCheck, " ++ inputs "u8") "RangeCheck, felt252" rows
    [if a > b then ok [a,b] 257 [1]
     else if a == b then ok [a,b] 256 [0,0] else ok [a,b] a [0,1]
     | (a,b) <- [(0,0), (0,1), (0,255), (254,255), (255,255), (255,254), (255,0)]]
  where
    rows = [Invoke "int_range_try_new<u8>" "(p, a, b) { fallthrough(r, range) Descending(r, bad) };",
            align, Invoke "int_range_pop_front<u8>" "(range) { fallthrough() Head(tail, x) };",
            align, literal 256 "v"] ++ endRc "r" "v"
           ++ [Raw "Head:", align, dropVar "IntRange<u8>" "tail", apply "u8_to_felt252" "x" "v"]
           ++ endRc "r" "v" ++ [Raw "Descending:", align, dropVar "IntRange<u8>" "bad", literal 257 "v"]
           ++ endRc "r" "v"

boundEnum :: Int -> Case
boundEnum n = single ("index_enum_" ++ show n) types "p: RangeCheck, x: felt252" "RangeCheck, felt252" rows
    [if x < toInteger n then ok [x] (10+x) [0,fromInteger x] else ok [x] 0 [1]
       | x <- [0..toInteger n] ++ [prime-1]]
  where
    types = [linear rc, scalar field, boundType "B" 0 (toInteger n-1),
             decl "Unit" "Struct<ut@Tuple>" True True True True,
             decl "Choice" ("Enum<ut@Choice" ++ concat (replicate n ", Unit") ++ ">") True True True False]
    route i = "Route" ++ show i
    destinations = unwords ("fallthrough(u)" : [route i ++ "(u)" | i <- [1..n-1]])
    arm i = [Raw (route i ++ ":") | i /= 0] ++ [align, dropVar "Unit" "u", literal (10+toInteger i) "v"]
            ++ endRc "r" "v"
    rows = [Invoke "downcast<felt252, B>" "(p, x) { fallthrough(r, y) Out(r) };", align,
            apply "enum_from_bounded_int<Choice>" "y" "e", store "Choice" "e" "tag",
            Invoke "enum_match<Choice>" ("(tag) { " ++ destinations ++ " };")]
           ++ concatMap arm [0..n-1] ++ [Raw "Out:", align, literal 0 "v"] ++ endRc "r" "v"

wordCases :: Integer -> [Case]
wordCases seed =
  [boundCalculation seed "add" 0 510 (+), boundCalculation seed "sub" (-255) 255 (-),
   boundCalculation seed "mul" 0 65025 (*), boundTrim False, boundTrim True,
   boundSplit, boundDivision seed, rangeFront, boundEnum 2, boundEnum 5,
   verifyWords, reverseBytes, zero256, root256]
  where
    base = 2 ^ (128 :: Int)
    tests = boundary 128 seed ++ [2 ^ (32 :: Int)-1, 2 ^ (32 :: Int), 0x0102030405060708090a0b0c0d0e0f10]
    verifyWords = single "u128_to_u32_guarantees"
      [linear rc, scalar "u128", decl "Word" "BoundedIntGuarantee<0, 4294967295>" True False False False]
      "p: RangeCheck, x: u128" "RangeCheck, u128"
      [apply "dup<u128>" "x" "v, a", apply "u128_to_u32_guarantees" "a" "g0, g1, g2, g3",
       verify "p, g0" "r0", verify "r0, g1" "r1", verify "r1, g2" "r2", verify "r2, g3" "r3",
       store rc "r3" "s", store "u128" "v" "out", Raw "return(s, out);"]
      [ok [x] x [] | x <- tests]
    verify = apply "bounded_int_guarantee_verify<0, 4294967295>"
    reverseBytes = single "u128_byte_reverse" [linear "Bitwise", scalar "u128"]
      "p: Bitwise, x: u128" "Bitwise, u128"
      [apply "u128_byte_reverse" "p, x" "p1, a", store "Bitwise" "p1" "b",
       store "u128" "a" "out", Raw "return(b, out);"]
      [ok [x] (sum [((x `div` 256^i) `mod` 256) * 256^(15-i) | i <- [0..15 :: Int]]) []
       | x <- tests ++ [256^i | i <- [0..15 :: Int]]]
    wideTypes = [scalar "u128", decl "Wide" "Struct<ut@core::integer::u256, u128, u128>" True True True False]
    makeWide = [apply "struct_construct<Wide>" "a, b" "z", store "Wide" "z" "x"]
    zero256 = single "u256_is_zero" (wideTypes ++ [scalar "NonZero<Wide>", scalar field])
      (inputs "u128") field
      (makeWide ++ [Invoke "u256_is_zero" "(x) { fallthrough() Nonzero(nz) };", align,
        literal 0 "v"] ++ end "v" ++ [Raw "Nonzero:", align, dropVar "NonZero<Wide>" "nz",
        literal 1 "v"] ++ end "v")
      [let flag = fromEnum (a /= 0 || b /= 0) in ok [a,b] (toInteger flag) [flag] | (a,b) <- pairs 128 seed]
    root256 = single "u256_sqrt" (linear rc : wideTypes) ("p: RangeCheck, " ++ inputs "u128")
      "RangeCheck, u128" (makeWide ++ [apply "u256_sqrt" "p, x" "r, y",
        store rc "r" "s", store "u128" "y" "out", Raw "return(s, out);"])
      [ok [x `mod` base, x `div` base] (isqrt x) []
       | x <- [0,1,2,8,9,10,base-1,base,base+1,(base-1)*(base-1)-1,(base-1)*(base-1),base*base-1]]

-- A price is supplied independently after solving the immutable source.
-- For these two programs only, the first sample argument is the implicit
-- counter after the entry charge. The observable return duplicates the
-- final implicit counter so both values can be checked independently.
gasCases :: Integer -> [Case]
gasCases amount = [charge, refund]
  where
    gas = "GasBuiltin"
    ty = [linear gas, scalar field, scalar "u128"]
    counters = nub [0,1,amount-1,amount,amount+1,2 ^ (40 :: Int)]
    work = concat (replicate 8 [literal 17 "tmp", store field "tmp" "saved", dropVar field "saved"])
    observeGas useRc name =
      [store gas name "curr", apply "get_available_gas" "curr" "next, amount"]
      ++ [store rc "r" "check" | useRc] ++
      [store gas "next" "rest", store "u128" "amount" "value",
       Raw (if useRc then "return(check, rest, value);" else "return(rest, value);")]
    charge = single "gas_withdrawal" (linear rc : ty)
      "p: RangeCheck, wallet: GasBuiltin" "RangeCheck, GasBuiltin, u128"
      ([Invoke "withdraw_gas" "(p, wallet) { fallthrough(r, paid) Declined(r, unchanged) };", align]
        ++ work ++ observeGas True "paid" ++ [Raw "Declined:", align] ++ observeGas True "unchanged")
      [ok [g] (if g >= amount then g-amount else g) [fromEnum (g < amount)] | g <- counters]
    refund = single "gas_redeposit" (ty ++ [scalar "NonZero<felt252>"])
      "wallet: GasBuiltin, flag: felt252" "GasBuiltin, u128"
      ([Invoke "felt252_is_zero" "(flag) { fallthrough() Expensive(nz) };", align,
        apply "redeposit_gas" "wallet" "credited"]
       ++ observeGas False "credited" ++ [Raw "Expensive:", align, dropVar "NonZero<felt252>" "nz"]
       ++ work ++ observeGas False "wallet")
      [ok [g,x] (if x == 0 then g+amount else g) [fromEnum (x /= 0)] | g <- counters, x <- [0,1]]

suite :: String -> Word64 -> Int -> [Case]
suite target seed count =
  [ chain "field_basis" [Plus 13, Minus 17, Times 3, Copy, Square, Double]
  , branchJoin, localPair, fieldDivision, boolean target, panicResult sample
  , constantEdges, snapshotPair, truthTable, boolean "snapshot", apState ]
  ++ [boolean "legacy" | target == "2.22.0"]
  ++ concat [[equal n k, overflow n k False, overflow n k True, root n k] |
              (n,k) <- zip widths entropy]
  ++ concat [[wide n k, narrow n k] | (n,k) <- zip [8,16,32,64] entropy]
  ++ concat [[split128 hi, product128 hi sample, divide128 hi sample] | hi <- [False,True]]
  ++ zipWith randomChain [0..count-1] (drop 5 entropy)
  where
    widths = [8,16,32,64,128]
    entropy = draw seed
    sample = toInteger seed

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["shapes", version] | version `elem` ["2.22.0", "2.19.6"] ->
      putStrLn ("[" ++ intercalate "," (map render (shapes version)) ++ "]")
    ["words", seed] | Just s <- readMaybe seed, 0 <= s, s < 2 ^ (64 :: Int) ->
      putStrLn ("[" ++ intercalate "," (map render (wordCases s)) ++ "]")
    ["gas", amount] | Just n <- readMaybe amount, 0 < n, n < 2 ^ (63 :: Int) ->
      putStrLn ("[" ++ intercalate "," (map render (gasCases n)) ++ "]")
    ["additional", seed] | Just s <- readMaybe seed, 0 <= s, s < 2 ^ (64 :: Int) ->
      putStrLn ("[" ++ intercalate "," (map render (additional s)) ++ "]")
    ["memory", version, seed] | version `elem` ["2.22.0", "2.19.6"],
        Just s <- readMaybe seed, 0 <= s, s < 2 ^ (64 :: Int) ->
      putStrLn ("[" ++ intercalate "," (map render (memoryCases version s)) ++ "]")
    ["supplements", seed] | Just s <- readMaybe seed ->
      putStrLn ("[" ++ intercalate "," (map render (supplements s)) ++ "]")
    ["products", seed] | Just s <- readMaybe seed, 0 <= s, s < 2 ^ (64 :: Int) ->
      putStrLn ("[" ++ intercalate "," (map render (products s)) ++ "]")
    [version, seed, count]
      | version `elem` ["2.22.0", "2.19.6"]
      , Just s <- readMaybe seed
      , Just n <- readMaybe count
      , 0 <= n && n <= 1024 ->
          putStrLn ("[" ++ intercalate "," (map render (suite version s n)) ++ "]")
    _ -> fail "usage: runghc hs/GenerateSierra.hs 2.22.0|2.19.6 SEED EXTRA_COUNT"
