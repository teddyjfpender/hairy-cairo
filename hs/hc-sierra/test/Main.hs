module Main (main) where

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
    , unit "resolves labels" $ case parseSections labelled of
        Left _ -> False
        Right p -> length (sectionStatements p) == 3 && map functionEntry (sectionFunctions p) == [0, 2]
    , unit "rejects a declaration without `=`" (either (const True) (const False) (parseSections "type felt252;"))
    ]
