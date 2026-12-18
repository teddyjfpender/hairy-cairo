-- | Direct post-linearisation fixtures. These exercise the final block IR
-- without source elaboration, allocation, placement or statement emission.
module LowerLint (tests) where

import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Lower
import HairyCairo.Front.Lower.Lint
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Types
import TestKit (Test)
import TestKit qualified as Test

site :: Span
site = Span 8 15

owner :: QualName
owner = QualName ["app","main"]

source :: Program
source = Program mempty mempty [] [owner] []

fun :: [Ty] -> [Ty] -> [Ty] -> [LBlock] -> LFunction
fun params outputs more blocks =
  let vars = Map.fromList (zip (map LVar [0..]) [LVarInfo t site | t <- params <> more])
  in LFunction owner (take (length params) (map LVar [0..])) outputs vars
       (Map.fromList (zip (map BlockId [0..]) blocks)) (BlockId 0)

check :: Program -> LFunction -> Either FrontError ()
check p fn = lintLowered p (LProgram mempty [fn])

fails :: String -> Text -> Either FrontError () -> Test
fails label rule outcome = Test.unit label $ case outcome of
  Left (FrontError code at message) ->
    code == "INV-LOW-" <> rule && at == site && "app::main block " `T.isInfixOf` message
  Right () -> False

tests :: [Test]
tests =
  let a = LVar 0
      b = LVar 1
      c = LVar 2
      d = LVar 3
      ret = LBlock [] . EndReturn
      jump j = EndGoto (BlockId j) []
      edge = LBlock [] . jump
      simple = fun [felt] [felt] [] [ret [a]]
      withCore f = check (source {progFns = [f]}) simple
      core = FnDecl owner [] [] [Param (VarId 0) felt False] [] mempty felt [] True InlineDefault
               (Expr felt site (EVar (VarId 0)))
      clean label fn = Test.unit label (check source fn == Right ())
      invalid label rule = fails label rule . check source
      exit xs = EndReturn xs
      arm i v = MatchArmL (BlockId i) [v]
      match arms = LBlock [] (EndMatch (typed "enum_match" bool) [a] arms)
      branch = match [arm 1 b, arm 2 c]
      choose yes no = fun [bool] [unit] [unit,unit,unit] [branch,yes,no,ret [d]]
      move x = LBlock [Invoke (typed "rename" unit) [x] [d]] (jump 3)
      clone t = fun [t] [t,t] [t] [LBlock [Invoke (typed "dup" t) [a] [a,b]] (exit [a,b])]
      snapshot snap = fun [felt] [felt,snap] [snap]
        [LBlock [Invoke (typed "snapshot_take" felt) [a] [a,b]] (exit [a,b])]
  in
  [ clean "Lowered identity" simple
  , clean "Lowered explicit dup with retained identifier" (clone felt)
  , clean "Lowered complete branch remap" (choose (move b) (move c))
  , clean "Lowered copy snapshot" (snapshot (TySnapshot felt))
  , invalid "Lowered use before definition" "1" (fun [felt] [felt] [felt] [ret [b]])
  , invalid "Lowered missing annotation" "1" (fun [felt] [felt] [] [ret [b]])
  , invalid "Lowered duplicate parameter" "1" simple {lfnParams = [a,a]}
  , invalid "Lowered unknown operation" "2"
      (fun [felt] [felt] [] [LBlock [Invoke (plain "invalid_op") [] []] (exit [a])])
  , invalid "Lowered incorrect primitive signature" "2"
      (fun [felt] [felt] [felt] [LBlock [Invoke (plain "felt252_add") [a] [b]] (exit [b])])
  , invalid "Lowered missing match arm" "2"
      (fun [bool] [unit] [unit] [match [arm 1 b],ret [b]])
  , invalid "Lowered incorrect branch payload" "2"
      (fun [bool] [unit] [felt,unit] [branch,ret [b],ret [c]])
  , invalid "Lowered missing explicit dup" "3" (fun [felt] [felt,felt] [] [ret [a,a]])
  , invalid "Lowered missing explicit drop" "3" (fun [felt] [] [] [ret []])
  , invalid "Lowered overwrites live variable" "3"
      (fun [felt,felt] [felt] [] [LBlock [Invoke (typed "rename" felt) [a] [b]] (exit [b])])
  , invalid "Lowered duplicate guarantee" "3" (clone (Named "U128MulGuarantee"))
  , invalid "Lowered discarded builtin" "3"
      (fun [gas] [] [] [LBlock [Invoke (typed "drop" gas) [a] []] (exit [])])
  , fails "Lowered missing implicit prefix" "4" (withCore core {fnImplicits = [rc]})
  , fails "Lowered missing panic wrapper" "5" (withCore core {fnNoPanic = False})
  , invalid "Lowered erased snapshot annotation" "6" (snapshot felt)
  , invalid "Lowered absent destination" "7" (fun [felt] [felt] [] [edge 99])
  , invalid "Lowered unreachable block" "7" (fun [felt] [felt] [] [ret [a],ret [a]])
  , invalid "Lowered residual loop" "7" (fun [felt] [felt] [] [edge 0])
  , invalid "Lowered stale join remap" "8"
      (fun [felt] [felt] [felt] [LBlock [] (EndGoto (BlockId 1) [(b,a)]),ret [b]])
  , invalid "Lowered paths disagree on live value" "8" (choose (move b) (edge 3))
  ]
