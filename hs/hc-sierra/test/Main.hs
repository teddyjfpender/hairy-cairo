module Main (main) where

import Data.Either (isLeft)
import Data.List (isInfixOf)
import HairyCairo.Sierra.Assembly (parseText, userTypeId)
import HairyCairo.Sierra.Json (decodeProgram, encodeProgram)
import HairyCairo.Sierra.Program (UserTypeId (..))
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
    , unit "rejects a declaration without `=`" (either (const True) (const False) (parseSections "type felt252;"))
    ]
