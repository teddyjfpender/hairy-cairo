-- | Declaration-level panic contracts, as checked by
-- cairo-lang-semantic/src/expr/compute.rs and items/extern_function.rs.
-- Lower.Effects separately infers the ABI of a concrete call graph.
module HairyCairo.Front.Typecheck.Nopanic
  ( source
  , invocation
  , closureCall
  , extern
  , mayPanic
  ) where

import Control.Applicative ((<|>))
import Control.Monad (unless, when)
import Data.List (find)
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (Callee (..), Expr (..), ExprKind (..), QualName (..))
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Infer (TC)
import HairyCairo.Front.Types (lastName, nameText)

extern :: Span -> S.FunctionDecl Span -> Either FrontError ()
extern sp fn = unless (S.fnNoPanic fn) (semError sp "extern function must be marked nopanic")

-- The source walk runs even for unused generic functions. Operator syntax
-- calls the corresponding core trait, whose signature is panicable. The
-- minus on a numeric literal is part of the literal. Short-circuit booleans
-- and ordinary assignment are control flow and do not invoke such a trait.
source :: Index -> [Text] -> S.FunctionDecl Span -> S.Expr Span -> Either FrontError ()
source table ns fn syntax = case syntax of
  S.EUnary _ S.UMinus S.ELiteral {} -> pure ()
  S.EUnary sp op _ | op `elem` [S.UMinus, S.UNot, S.UBitNot] -> violation sp "unary operator"
  S.EBinary sp _ op _ | op `notElem` [S.BDot, S.BEq, S.BAndAnd, S.BOrOr] -> violation sp "binary operator"
  S.EIndexed sp _ _ -> violation sp "index operator"
  S.EFor sp _ _ _ -> violation sp "iterator"
  S.EFunctionCall sp path _ -> do
    let parts = S.pathIdents path
        -- A named generic impl exposes the declaration of its trait.
        target = case parts of
          [name, method] | Just constraint <- lookup name named -> constraint <> [method]
          _ -> parts
        named = [(S.identText name, S.pathIdents trait)
                | S.GPImplNamed _ name trait _ <- fromMaybe [] (S.fnGenerics fn)]
    case resolve table ns sp target of
      Right q | Just False <- contract table q -> violation sp (nameText q)
      _ -> pure ()  -- Receiver, local import and closure calls need their typing environment.
  _ -> pure ()
  where
    violation sp what = semError sp (message what)

message :: Text -> Text
message what = "nopanic function calls a potentially panicking " <> what

-- | Check after dispatch but before projection rewriting erases the selected
-- callee. A stronger concrete implementation cannot weaken the trait's
-- contract, including for calls explicitly qualified by that implementation.
invocation :: Index -> Span -> QualName -> Expr -> TC ()
invocation table sp requested value = case exprKind value of
  ECall (CallFn selected _) _ -> check selected (contract table selected == Just True)
  ECall (CallCoupon selected _) _ -> check selected (contract table selected == Just True)
  ECall (CallExtern _ _) _ -> pure ()  -- All extern declarations were checked.
  EEnumVariant {} -> pure ()
  EIntrinsic op _ _ -> check requested (fromMaybe (builtin requested op) (contract table requested))
  _ -> check requested False
  where
    check q ok = unless ok (semError sp (message (nameText q)))

-- Even an explicitly nopanic closure is invoked via a panicable Fn trait.
closureCall :: Span -> Bool -> TC ()
closureCall sp restricted = when restricted (semError sp (message "closure"))

contract :: Index -> QualName -> Maybe Bool
contract table q = associatedMethod <|> direct
  where
    owner = QualName (itemScope q)
    direct = do
      Definition _ item _ <- lookupSignature table q
      case item of
        S.ItemFunction _ _ _ fn _ -> Just (S.fnNoPanic fn)
        S.ItemExternFunction _ _ _ fn -> Just (S.fnNoPanic fn)
        _ -> Nothing
    associatedMethod = do
      Definition ns parent _ <- lookupSignature table owner <|> lookupTrait table owner
      trait <- case parent of
        S.ItemTrait {} -> pure owner
        S.ItemImpl _ _ _ _ _ path _ ->
          either (const Nothing) Just (resolve table ns (S.pathAnn path) (S.pathIdents path))
        _ -> Nothing
      Definition _ (S.ItemTrait _ _ _ _ _ (Just members)) _ <- lookupSignature table trait <|> lookupTrait table trait
      S.TraitFunction _ _ fn _ <- find ((== lastName q) . traitItemName) members
      pure (S.fnNoPanic fn)

-- The abstract ownership pass has no monomorphic effect summary yet.
-- It may use only guarantees available at the declaration site.
mayPanic :: Index -> ExprKind -> Bool
mayPanic table = \case
  ECall (CallFn q _) _ -> contract table q /= Just True
  ECall (CallCoupon q _) _ -> contract table q /= Just True
  ECall CallExtern {} _ -> False
  ECall CallImplVar {} _ -> True
  EIntrinsic op _ _ -> not (builtin (QualName []) op)
  _ -> False

-- Fallback for intrinsic-only builds, or receiver calls with no qualified
-- source path. Keep this tied to the public declarations, e.g. Array::get
-- and len call nopanic externs but both public methods lack that guarantee.
builtin :: QualName -> Text -> Bool
builtin q op = op `elem`
    [ "array_new", "array_append", "array_pop_front", "array_pop_front_consume", "span_pop_front"
    , "Box", "unbox", "forward_snapshot", "match_nullable", "dict_entry", "dict_squash"
    , "ec_state_init", "ec_state_add", "ec_state_add_mul", "ec_state_try_finalize_nz"
    , "pedersen", "hades", "get_available_gas", "get_unspent_gas"
    , "gas_reserve_create", "gas_reserve_utilize", "unsafe_panic"
    , "get_builtin_costs", "disabled_builtin_costs", "try_withdraw_gas", "withdraw_gas_all"
    , "disabled_withdraw_gas", "redeposit_gas", "result_overflowing_add", "result_overflowing_sub"
    , "upcast", "is_zero_result", "storage_base_address_from_felt252"
    ] || "_syscall" `T.isSuffixOf` lastName q && lastName q /= "unwrap_syscall"
      || itemScope q == ["core","integer"] && ("_" <> op) `T.isSuffixOf` lastName q
         && any (`T.isPrefixOf` op) ["checked_", "wrapping_", "overflowing_"]
         && lastName q `notElem` ["u256_checked_mul","u256_overflowing_mul"]
