-- | The identities provided by core::num::traits are inferred from their
-- surrounding type. In particular Zero::zero() is not an untyped numeric
-- literal and must not default to felt252 on its own.
module HairyCairo.Front.Typecheck.Identity
  ( trait, canonical, imported, supported, dispatch, materialize, predicate
  ) where

import Control.Monad (forM_, unless, when)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Types

trait :: Text -> QualName
trait name = QualName ["core","num","traits",T.toLower name,name]

modules :: Text -> [[Text]]
modules name = [["core","num","traits"],["core","num","traits",T.toLower name]]

canonical :: QualName -> Maybe QualName
canonical q
  | n `elem` ["Zero","One"], itemScope q `elem` modules n = Just (trait n)
  | otherwise = Nothing
  where n = lastName q

supported :: Text -> Ty -> Bool
supported name t = t == felt || t == Named "u384" ||
  (name == "Zero" && t `elem` map Named ["ContractAddress","ClassHash","EthAddress","qm31"]) ||
  case integerWidth t of Just (_,w) -> w <= 256; _ -> False

imported :: Env -> Span -> Text -> Bool
imported env sp name = traitInScope (index env) (scope env) sp (modules name) name

-- Resolve unqualified predicates only if a trait was actually imported
-- or supplied by a generic bound. A nominal type's own impl stays in the
-- ordinary trait solver.
dispatch :: Env -> Span -> QualName -> Bool -> S.Path Span -> [S.Arg Span] -> [Expr] -> TC (Maybe Expr)
dispatch env sp q method path raw args
  | n `elem` ["zero","one","is_zero","is_non_zero","is_one","is_non_one"]
  , let name = if "zero" `T.isSuffixOf` n then "Zero" else "One"
        owner = QualName (itemScope q)
        explicit = canonical owner == Just (trait name)
        loaded = imported env sp name
        local = any (\xs -> (canonical <$> resolve (index env) (scope env) sp xs) == Right (Just (trait name)))
                 (Map.elems (opened env))
        wildcard = owner == QualName [name] && loaded
        visible = loaded || local || scope env == ["core","native"] || Set.member (trait name) (boundTraits env) ||
                  any ((== trait name) . fst) (assumptions env)
  , (method && n `notElem` ["zero","one"]) || explicit || wildcard = do
      let parts = reverse (S.pathSegments path)
          genericsOf part = maybe [] S.gaArgs (S.segGenerics part)
      when (any (not . null . genericsOf) (take 1 parts)) (semError sp "E2163: method takes no generic arguments")
      parameter <- case concatMap genericsOf (drop 1 parts) of
        [] -> pure Nothing
        [S.GenericArgUnnamed _ value] -> Just <$> parseType env value
        [S.GenericArgNamed _ key value] | S.identText key == "T" -> Just <$> parseType env value
        _ -> semError sp "E2163: expected one type parameter"
      case (n `elem` ["zero","one"],args) of
        (True,[]) | not method -> do
          t <- maybe freshType pure parameter
          require sp name [t]
          pure (Just (Expr t sp (EIntrinsic ("identity_" <> n) [] [])))
        (True,_) -> semError sp "E2030: numeric identity takes no arguments"
        (False,[x]) -> do
          t <- walk (exprTy x)
          let snapshot arg = case exprTy arg of
                TySnapshot inner@TySnapshot{} -> snapshot (Expr inner sp (EDesnap arg))
                TySnapshot _ -> arg
                inner -> Expr (TySnapshot inner) sp (ESnapshot arg)
              input = snapshot x {exprTy = t}
              ty = peel (exprTy input)
              abstract = case ty of TyCon (QualName ["$parameter",_]) _ -> True; TyVar{} -> True; _ -> False
          if not (supported name ty || abstract || explicit) then pure Nothing else do
            unless (not method || visible)
              (semError sp ("E0002: " <> n <> " requires " <> name <> " in scope"))
            unless (method || t == TySnapshot ty) (semError sp "E2041: expected a single snapshot")
            forM_ raw $ \(S.Arg at mods arg) -> do
              let label key = unless (S.identText key == "self") (semError at "E2124: expected self")
              unless (null mods) (semError at "expected a snapshot")
              case arg of
                S.ArgNamed _ key _ -> label key
                S.ArgFieldInitShorthand _ key -> label key
                _ -> pure ()
            forM_ parameter (unify sp ty)
            require sp name [ty]
            pure (Just (Expr bool sp (EIntrinsic ("identity_" <> n) [GType ty] [input])))
        _ -> semError sp "E2030: expected one receiver"
  | otherwise = pure Nothing
  where n = lastName q

-- Lower only after the obligation solver has selected a concrete instance.
-- A user implementation can have arbitrary behavior, including a panic.
materialize :: Span -> Ty -> Text -> GenericArgC -> TC ExprKind
materialize sp ty op witness = case witness of
  GImpl q args | q /= trait name -> do
    let QualName path = q
    pure (ECall (CallFn (QualName (path <> [T.toLower name])) args) [])
  _ | ty == Named "u384" -> pure (EConstruct (QualName ["u384"])
        [Expr u96 sp (ELit limb) | limb <- [n,0,0,0]])
    | ty == Named "qm31" -> pure (EIntrinsic "qm31_const" (replicate 4 (GConst (ConstInt 0))) [])
    | ty == Named "ContractAddress" -> constant "contract_address_const"
    | ty == Named "ClassHash" -> constant "class_hash_const"
    | ty == Named "EthAddress" -> pure (EConstruct (QualName ["EthAddress"]) [Expr felt sp (ELit 0)])
    | supported name ty -> pure (ELit n)
    | otherwise -> outside sp ("numeric identity for " <> tyName ty)
  where
    name = if op == "identity_zero" then "Zero" else "One"
    n = if name == "Zero" then 0 else 1
    constant method = pure (EIntrinsic method [GConst (ConstInt n)] [])

-- Keep the borrow through abstract ownership checking. Only a concrete
-- primitive implementation can turn the snapshot back into a value.
predicate :: Span -> Ty -> Text -> Expr -> GenericArgC -> TC ExprKind
predicate sp ty n x proof = case proof of
  GImpl (QualName path) args | QualName path /= trait name ->
    pure (ECall (CallFn (QualName (path <> [n])) args) [x])
  _ -> do
    identityValue <- materialize sp ty ("identity_" <> T.toLower name) proof
    let op = if "is_non_" `T.isPrefixOf` n then "ne" else "eq"
        value = case exprKind x of ESnapshot arg -> arg; _ -> Expr ty sp (EDesnap x)
    pure (EIntrinsic op [] [value,Expr ty sp identityValue])
  where name = if "zero" `T.isSuffixOf` n then "Zero" else "One"
