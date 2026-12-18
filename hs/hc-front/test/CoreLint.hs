-- | Malformed IR must fail at the Core boundary even when the source
-- checker and the Sierra emitter have never seen the program.
module CoreLint (tests) where

import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Lint
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Types hiding (unit)
import TestKit (Test, unit)

site :: Span
site = Span 17 23

node :: Ty -> ExprKind -> Expr
node t = Expr t site

value :: Expr
value = node felt (ELit 17)

entry, helper :: QualName
entry = QualName ["app","main"]
helper = QualName ["app","helper"]

function :: Expr -> FnDecl
function = FnDecl entry [] [] [] [] mempty felt [] True InlineDefault

program :: [FnDecl] -> Program
program fs = Program mempty mempty fs [entry] []

reject :: String -> Text -> Either FrontError () -> Test
reject label rule verdict = unit label $ case verdict of
  Left (FrontError code source reason) ->
    code == ("INV-CORE-" <> rule) && source == site && "app::main" `T.isInfixOf` reason
  Right () -> False

tests :: [Test]
tests =
  let invalid label rule = reject label rule . lintCore . program
      bad label rule e = invalid label rule [function e]
      checked = lintCore . program
      v = VarId 9
      local = node felt (EVar v)
      use e = node felt (ELet (PBind v) value e)
      takesRef = (function local) {fnName = helper, fnParams = [Param v felt True]}
      invoke q args = node felt (ECall q args)
      refCall e = use (invoke (CallFn helper []) [e])
      var = TyVarId 7
      unresolved = GImpl helper [GImplVar (ImplVarId 4)]
      primitive e = case exprKind e of
        EIntrinsic "pedersen" _ _ -> (Set.singleton pedersen,False)
        EPanic _ -> (Set.empty,True)
        _ -> (Set.empty,False)
      pedersen = Named "Pedersen"
      hashes = (function (node felt (EIntrinsic "pedersen" [] [value,value])))
               {fnName = helper, fnImplicits = [pedersen]}
      caller = function (invoke (CallFn helper []) [])
      implicit = lintEffects primitive . program
      loop = (function (invoke (CallFn entry []) [])) {fnImplicits = [rc]}
      panic = node never (EPanic (node (array felt) (EIntrinsic "array_init" [] [])))
  in
  [ unit "typed Core with scoped ref call" (checked [function (refCall (node felt (ERef v))),takesRef] == Right ())
  , unit "typed Core transitive builtin" (implicit [caller {fnImplicits = [pedersen]},hashes] == Right ())
  , unit "typed Core branch returning never"
      (checked [function (node felt (EIf (node bool (EEnumVariant (QualName ["bool"]) 1
                       (node (TyTuple []) (ETuple [])))) panic value))] == Right ())
  , invalid "Core generic function" "1" [(function value) {fnTyParams = [var]}]
  , invalid "Core nested type hole" "1" [(function value) {fnParams = [Param v (array (TySnapshot (TyVar var))) False]}]
  , reject "Core omitted phantom parameter" "1" $ lintCore
      (program [(function value) {fnParams = [Param v (TyCon helper []) False]}])
        {progTypes = Map.singleton helper (StructDecl helper [var] [])}
  , bad "Core nested impl hole" "1" (node felt (EIntrinsic "add" [unresolved] [value,value]))
  , bad "Core polymorphic call" "1" (invoke (CallFn entry [GType felt]) [])
  , invalid "Core duplicate function" "1" [function value,function value]
  , bad "Core free read" "2" local
  , bad "Core bare ref" "2" (use (node felt (ERef v)))
  , bad "Core forged never return" "2" (node never (ECall (CallFn entry []) []))
  , bad "Core stale annotation" "2" (use (node felt (ESeq (node usize (EVar v)) value)))
  , bad "Core duplicate binder" "2" (use (use value))
  , bad "Core swapped primitive type" "2" (node felt (EIntrinsic "add" [] [value,node usize (ELit 2)]))
  , bad "Core callee not found" "2" (invoke (CallFn helper []) [])
  , invalid "Core call reference mismatch" "2" [function (refCall local),takesRef]
  , bad "Core missed argument" "2" (invoke (CallFn entry []) [value])
  , bad "Core broken desnap" "2" (node felt (EDesnap value))
  , bad "Core invalid projection" "2" (node felt (EMember (node (TyTuple [felt]) (ETuple [value])) 1))
  , bad "Core invalid variant" "2" (node felt (ESeq (node (option felt) (EEnumVariant helper 3 value)) value))
  , bad "Core break outside loop" "2" (node never (EBreak Nothing))
  , reject "Core missing caller implicit" "4" (implicit [caller,hashes])
  , reject "Core unsupported builtin cycle" "4" (implicit [loop])
  , reject "Core duplicate builtin" "4" (implicit [caller {fnImplicits = [pedersen,pedersen]},hashes])
  , reject "Core nopanic contradiction" "4" (implicit [function panic])
  , bad "Core unknown extern" "6" (invoke (CallExtern (QualName ["not_a_libfunc"]) []) [])
  , bad "Core unresolved trait" "7" (invoke (CallImplVar (ImplVarId 0) "read" []) [])
  , bad "Core deferred intrinsic" "7" (node felt (EIntrinsic "overload_add" [] [value,value]))
  ]
