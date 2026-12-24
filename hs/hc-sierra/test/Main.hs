module Main (main) where

import Data.Either (isLeft)
import Data.List (isInfixOf)
import qualified Data.Aeson as Aeson
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import HairyCairo.Sierra.Assembly (parseText, userTypeId)
import HairyCairo.Sierra.Facts
import HairyCairo.Sierra.Json (decodeProgram, encodeProgram)
import HairyCairo.Sierra.Program (FunctionId (..), Program (..), UserTypeId (..), VarId (..), fnId)
import HairyCairo.Sierra.Render (renderProgram)
import HairyCairo.Sierra.Sections
import HairyCairo.Sierra.Text (parseSections)
import TestKit (runTests, unit)

sample :: String
sample =
  unlines
    [ "type felt252 = felt252 [storable: true, drop: true, dup: true, zero_sized: false];"
    , ""
    , "libfunc felt252_add = felt252_add;"
    , "libfunc store_temp<felt252> = store_temp<felt252>;"
    , "libfunc function_call<user@demo::id> = function_call<user@demo::id>;"
    , ""
    , "felt252_add([0], [1]) -> ([2]); // 0"
    , "store_temp<felt252>([2]) -> ([2]); // 1"
    , "function_call<user@demo::id>([2]) -> ([2]); // 2"
    , "return([2]); // 3"
    , ""
    , "demo::add@0([0]: felt252, [1]: felt252) -> (felt252);"
    , "demo::id<(u32, u32)>@4([0]: felt252) -> (felt252);"
    ]

labelled :: String
labelled =
  unlines
    [ "libfunc felt252_add = felt252_add;"
    , ""
    , "F0:"
    , "felt252_add([0], [1]) -> ([2]);"
    , "return([2]);"
    , "F1:"
    , "return([0]);"
    , ""
    , "demo::add@F0([0]: felt252, [1]: felt252) -> (felt252);"
    , "demo::id@F1([0]: felt252) -> (felt252);"
    ]

nested :: String
nested = unlines
  [ "type [40] = felt252; type [felt252; 2] = Struct<ut@Tuple, [40], [40]>;"
  , "libfunc [8] = felt252_const<-99999999999999999999999999999>;"
  , "libfunc again = jump;"
  , "start: [8]() -> (x); // source location"
  , "loop: again() { loop() later() }; later: return(x);"
  , "demo::f[123-242]{a, b, }@start() -> ([40]);"
  ]

invalid :: [String]
invalid =
  [ ""
  , "L: return(); L: return();"
  , "jump() { missing() };"
  , "f@bad() -> ();"
  , "return([1]); f@0() -> (); }"
  , "type bad = Array<felt252;"
  , "type [18446744073709551616] = felt252;"
  , "return(x,,y);"
  , "type rc = RangeCheck [storable: yes];"
  , "return()"
  ]

-- A countdown that starts at most at 100 and never passes below zero.
countdown :: String
countdown = unlines
  [ "type RangeCheck = RangeCheck [storable: true, drop: false, dup: false, zero_sized: false];"
  , "type u32 = u32 [storable: true, drop: true, dup: true, zero_sized: false];"
  , "type Limited = BoundedInt<0, 100> [storable: true, drop: true, dup: true, zero_sized: false];"
  , "type One = Const<u32, 1> [storable: false, drop: false, dup: false, zero_sized: false];"
  , "libfunc widen = upcast<Limited, u32>;"
  , "libfunc save = store_temp<u32>;"
  , "libfunc save_rc = store_temp<RangeCheck>;"
  , "libfunc again = function_call<user@demo::down>;"
  , "libfunc one = const_as_immediate<One>;"
  , "libfunc minus = u32_overflowing_sub;"
  , "libfunc align = branch_align;"
  , "libfunc gone = drop<u32>;"
  , "libfunc skip = jump;"
  , "widen([1]) -> ([2]);"                              -- 0
  , "save_rc([0]) -> ([0]);"
  , "save([2]) -> ([2]);"
  , "again([0], [2]) -> ([3], [4]);"
  , "return([3], [4]);"                                 -- 4
  , "one() -> ([2]);"                                   -- 5
  , "save([2]) -> ([2]);"
  , "save_rc([0]) -> ([0]);"
  , "minus([0], [1], [2]) { fallthrough([3], [4]) 14([5], [6]) };"
  , "align() -> ();"
  , "save_rc([3]) -> ([3]);"
  , "save([4]) -> ([4]);"
  , "again([3], [4]) -> ([7], [8]);"
  , "skip() { 18() };"                                  -- 13
  , "align() -> ();"
  , "save_rc([5]) -> ([7]);"
  , "one() -> ([8]);"
  , "gone([6]) -> ();"
  , "return([7], [8]);"                                 -- 18
  , "demo::main@0([0]: RangeCheck, [1]: Limited) -> (RangeCheck, u32);"
  , "demo::down@5([0]: RangeCheck, [1]: u32) -> (RangeCheck, u32);"
  ]

-- Edit the facts of the recursive function.
facts :: (FunctionFacts -> FunctionFacts) -> Either String (Either String ())
facts change = do
  program <- either (Left . show) Right (parseText countdown)
  let ids = map fnId (progFunctions program)
  found <- inferFacts (Set.fromList (take 1 ids)) program
  pure (checkFacts program found {factFunctions = Map.adjust change (last ids) (factFunctions found)})

claims :: (FunctionFacts -> Bool) -> Bool
claims test = either (const False) id $ do
  program <- either (Left . show) Right (parseText countdown)
  let ids = map fnId (progFunctions program)
  found <- inferFacts (Set.fromList (take 1 ids)) program
  pure (maybe False test (Map.lookup (last ids) (factFunctions found)))

refused :: (FunctionFacts -> FunctionFacts) -> Bool
refused = (\r -> case r of Right (Left _) -> True; _ -> False) . facts

upTo :: Integer -> Value
upTo n = Bounds 0 (Just n) Nothing

main :: IO ()
main =
  runTests
    [ unit "splits sections" $ case parseSections sample of
        Left _ -> False
        Right p ->
          length (sectionTypes p) == 1
            && map genericLibfuncId (sectionLibfuncs p) == ["felt252_add", "store_temp", "function_call"]
            && length (sectionStatements p) == 4
            && sectionFunctions p == [FunctionDecl "demo::add" 0, FunctionDecl "demo::id<(u32, u32)>" 4]
    , unit "textual user type matches pinned Tuple" $
        userTypeId "Tuple" == UserTypeId 1325343513152088812341467750635149026053683136611136091911357178651207272643
    , unit "round trip named and numbered IDs, nested groups, branches" $ case parseText nested of
        Left _ -> False
        Right p -> isInfixOf "F0_B0:\nagain() { F0_B0() F0_B1() };" (renderProgram p)
          && parseText (renderProgram p) == Right p
    , unit "Sierra v1 preserves labels, named variables, nested types and signed limbs" $
        all (\text -> case parseText text of
          Left _ -> False
          Right p -> decodeProgram (encodeProgram p) == Right p) [nested, sample, labelled]
    , unit "reject malformed text" (all (isLeft . parseText) invalid)
    , unit "resolves labels" $ case parseSections labelled of
        Left _ -> False
        Right p -> length (sectionStatements p) == 3 && map functionEntry (sectionFunctions p) == [0, 2]
    , unit "facts follow a range through a call and bound the recursion" $ claims $ \f ->
        factParams f == [Unknown,upTo 100] && factReturns f == Just [Unknown,Bounds 1 (Just 1) Nothing]
          && factLoop f == Just (Loop 1 [] (-1,-1) (Just 100))
    , unit "unchanged and weaker facts are accepted" $
        facts id == Right (Right ()) && facts (\f -> f {factLoop = Just (Loop 1 [] (-2,-1) Nothing)}) == Right (Right ())
    , unit "false facts are refused" $ all refused
        [ \f -> f {factParams = [Unknown,upTo 99]}
        , \f -> f {factParams = [Unknown]}
        , \f -> f {factReturns = Just [Unknown,upTo 0]}
        , \f -> f {factReturns = Nothing}
        , \f -> f {factJoins = Map.empty}
        , \f -> f {factJoins = Map.singleton 18 (Map.singleton (VarId 8) (upTo 0))}
        , \f -> f {factJoins = Map.singleton 18 (Map.singleton (VarId 6) (upTo 7))}
        , \f -> f {factLoop = Just (Loop 1 [] (-1,-1) (Just 99))}
        , \f -> f {factLoop = Just (Loop 1 [] (-3,-2) (Just 100))}
        , \f -> f {factLoop = Just (Loop 1 [] (-1,0) Nothing)}
        , \f -> f {factLoop = Just (Loop 0 [] (-1,-1) Nothing)}
        ]
    , unit "an entry function assumes nothing beyond its types" $ either (const False) id $ do
        program <- either (Left . show) Right (parseText countdown)
        let entries = map fnId (progFunctions program)
            ids = Set.fromList entries
        found <- inferFacts ids program
        let narrow f = f {factParams = [Unknown,upTo 100]}
            limited g = factParams <$> Map.lookup g (factFunctions found)
        pure (limited (last entries) == Just [Unknown,upTo (2^(32::Int)-1)] && all (\g -> isLeft (checkFacts program
          found {factFunctions = Map.adjust narrow g (factFunctions found)}) || limited g == Just [Unknown,upTo 100]) ids)
    , unit "facts survive their document, malformed ones do not" $ either (const False) id $ do
        program <- either (Left . show) Right (parseText countdown)
        found <- inferFacts (Set.fromList (take 1 (map fnId (progFunctions program)))) program
        let digest = Text.pack "abc"
        pure (readFacts (factsDocument digest found) == Right (digest,found) && isLeft (readFacts Aeson.Null)
              && isLeft (checkFacts program found {factEntries = Set.singleton (FunctionId 7)}))
    , unit "rejects a declaration without `=`" (either (const True) (const False) (parseSections "type felt252;"))
    ]
