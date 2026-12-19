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

-- The 2023_01 prelude brings the older, by-value Zeroable methods into scope.
zeroableInScope :: Env -> Span -> Bool
zeroableInScope env sp =
  moduleEdition (index env) (scope env) == "2023_01" ||
  traitInScope (index env) (scope env) sp [["core","zeroable"]] "Zeroable"

-- Only these types have the alias of ZeroableImpl in the pinned corelibs.
-- In particular a signed integer implements Zero alone.
hasZeroable :: Ty -> Bool
hasZeroable t =
  t == felt || t `elem` map Named ["ContractAddress","ClassHash","EthAddress"] ||
  case integerWidth t of Just (False,w) -> w <= 256; _ -> False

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
              unresolved = case ty of TyVar{} -> True; _ -> False
              legacy = name == "Zero" && zeroableInScope env sp && (unresolved || hasZeroable ty)
              abstract = case ty of TyCon (QualName ["$parameter",_]) _ -> True; _ -> unresolved
          if not (supported name ty || abstract || explicit) then pure Nothing else do
            -- A snapshot already matches Zero's receiver. A value matches
            -- both methods since Cairo also considers an implicit borrow.
            -- Resolve ambiguity here, before any later type annotations.
            when (method && visible && legacy && t == ty)
              (semError sp ("E2046: ambiguous method " <> n <> " from Zeroable and Zero"))
            unless (not method || visible || legacy)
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
            -- If only Zeroable was in scope, its separate obligation must
            -- still hold once the receiver's inferred type is known.
            let op = if method && legacy && not visible then "identity_zeroable_" else "identity_"
            pure (Just (Expr bool sp (EIntrinsic (op <> n) [GType ty] [input])))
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
predicate sp ty n x proof | Just method <- T.stripPrefix "zeroable_" n =
  if hasZeroable ty then predicate sp ty method x proof
  else semError sp ("E2311: no implementation of Zeroable for " <> tyName ty)
predicate sp ty n x proof = case proof of
  GImpl (QualName path) args | QualName path /= trait name ->
    pure (ECall (CallFn (QualName (path <> [n])) args) [x])
  _ -> do
    identityValue <- materialize sp ty ("identity_" <> T.toLower name) proof
    let op = if "is_non_" `T.isPrefixOf` n then "ne" else "eq"
        value = case exprKind x of ESnapshot arg -> arg; _ -> Expr ty sp (EDesnap x)
    pure (EIntrinsic op [] [value,Expr ty sp identityValue])
  where name = if "zero" `T.isSuffixOf` n then "Zero" else "One"
