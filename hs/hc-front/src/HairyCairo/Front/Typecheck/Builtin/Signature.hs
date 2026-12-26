-- | Source signatures of corelib methods lowered directly as intrinsics.
-- Method lookup, imports, receiver adjustment and argument names are source
-- rules. Checking them here keeps the internal intrinsic API available to
-- lowering without admitting calls that merely have matching operand types.
module HairyCairo.Front.Typecheck.Builtin.Signature (arguments, traitMethods, checkArgs, bindParameters) where

import Control.Monad (forM_, unless, when, zipWithM_)
import Data.List (find)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve (Index(..), itemScope, moduleEdition, resolve, traitInScope)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Infer
  ( Env(..), TC, argExpr, freshType, genericArgs, parseType, require, unify, walk )
import HairyCairo.Front.Types

data Receiver = Static | Value | Ref | Borrow | Snapshot Text deriving stock Eq
data Signature = Signature Text Receiver [Text] [Text]
data Trait = Trait
  { namespace :: Text
  , trait :: Text
  , implementation :: Maybe Text
  , prelude :: Bool
  , parameters :: [Text]
  , signatures :: [Signature]
  }

-- The method's own generic arguments follow the ordinary argument names.
-- Trait and impl parameters are bound separately, even in a qualified call.
traits :: [Trait]
traits =
  [ Trait "traits" "Default" Nothing True ["T"] [static "default" []]
  , Trait "clone" "Clone" Nothing True ["T"] [view "clone" []]
  , Trait "ops" "Deref" Nothing True ["T"] [own "deref" []]
  , Trait "traits" "Felt252DictValue" Nothing True ["T"] [static "zero_default" []]
  , Trait "array" "ArrayTrait" (Just "ArrayImpl") True ["T"]
      [ static "new" [], mut "append" ["value"], mut "append_span" ["span"], mut "pop_front" []
      , own "pop_front_consume" [], view "get" ["index"], view "at" ["index"]
      , view "len" [], view "is_empty" [], Signature "span" (Snapshot "snapshot") [] [] ]
  , Trait "array" "SpanTrait" (Just "SpanImpl") True ["T"]
      [ mut "pop_front" [], mut "pop_back" [], Signature "multi_pop_front" Ref [] ["SIZE"]
      , Signature "multi_pop_back" Ref [] ["SIZE"], own "get" ["index"], own "at" ["index"]
      , own "slice" ["start","length"], own "len" [], own "is_empty" [] ]
  , Trait "array" "ToSpanTrait" Nothing True ["C","T"] [view "span" []]
  , Trait "box" "BoxTrait" (Just "BoxImpl") True ["T"]
      [static "new" ["value"], own "unbox" [], view "as_snapshot" []]
  , Trait "nullable" "NullableTrait" (Just "NullableImpl") True ["T"]
      [static "new" ["value"], static "deref" ["nullable"], view "as_snapshot" [], view "is_null" []
      , own "deref_or" ["default"], own "deref_or_else" ["f"]]
  , Trait "byte_array" "ByteArrayTrait" (Just "ByteArrayImpl") True []
      [ mut "append_word" ["word","len"], mut "append_word_rev" ["word","len"]
      , mut "append_byte" ["byte"], mut "append" ["other"]
      , static "concat" ["left","right"], view "len" [], view "at" ["index"], view "rev" [] ]
  , Trait "bytes_31" "Bytes31Trait" (Just "Bytes31Impl") True [] [view "at" ["index"]]
  , Trait "option" "OptionTrait" (Just "OptionTraitImpl") True ["T"]
      [own "unwrap" [], own "expect" ["err"], own "unwrap_or" ["default"], view "is_some" [], view "is_none" []]
  , Trait "result" "ResultTrait" (Just "ResultTraitImpl") True ["T","E"]
      [own "unwrap" [], own "unwrap_err" [], own "expect" ["err"], own "unwrap_or" ["default"]
      , view "is_ok" [], view "is_err" []]
  , Trait "dict" "Felt252DictTrait" Nothing True ["T"]
      [mut "insert" ["key","value"], mut "get" ["key"], own "entry" ["key"], own "squash" []]
  , Trait "dict" "Felt252DictEntryTrait" Nothing False ["T"] [own "finalize" ["new_value"]]
  , Trait "dict" "SquashedFelt252DictTrait" (Just "SquashedFelt252DictImpl") False ["T"] [own "into_entries" []]
  , Trait "qm31" "QM31Trait" Nothing False [] [static "new" ["w0","w1","w2","w3"], own "unpack" []]
  , Trait "ec" "EcPointTrait" (Just "EcPointImpl") False []
      [ static "new" ["x","y"], static "new_nz" ["x","y"]
      , static "new_from_x" ["x"], static "new_nz_from_x" ["x"]
      , own "coordinates" [], own "x" [], own "y" [], own "mul" ["scalar"] ]
  , Trait "ec" "EcStateTrait" (Just "EcStateImpl") False []
      [static "init" [], mut "add" ["p"], mut "sub" ["p"], mut "add_mul" ["scalar","p"], own "finalize" [], own "finalize_nz" []]
  , Trait "pedersen" "PedersenTrait" (Just "PedersenImpl") False [] [static "new" ["base"]]
  , Trait "poseidon" "PoseidonTrait" (Just "PoseidonImpl") False [] [static "new" []]
  , Trait "debug" "PrintTrait" Nothing False ["T"] [own "print" []]
  , Trait "hash" "HashStateTrait" Nothing False ["S"] [own "update" ["value"], own "finalize" []]
  , Trait "hash" "HashStateExTrait" Nothing False ["S","T"] [own "update_with" ["value"]]
  ]
  where
    static n xs = Signature n Static xs []
    own n xs = Signature n Value xs []
    mut n xs = Signature n Ref xs []
    view n xs = Signature n Borrow xs []

traitMethods :: QualName -> Maybe [Text]
traitMethods (QualName ["core",ns,n]) = do
  owner <- find (\t -> trait t == n && namespace t == ns) traits
  pure [key | Signature key mode _ _ <- signatures owner, mode `elem` [Value,Ref,Borrow]]
traitMethods _ = Nothing

signature :: Text -> Trait -> Maybe Signature
signature n = find (\(Signature key _ _ _) -> key == n) . signatures

unsnap :: Ty -> Ty
unsnap (TySnapshot t) = unsnap t
unsnap t = t

-- Nominal types with a user-defined module prefix are never core containers.
receiverTrait :: Text -> Ty -> Maybe Text
receiverTrait "clone" = const (Just "Clone")
receiverTrait "deref" = const (Just "Deref")
receiverTrait "print" = const (Just "PrintTrait")
receiverTrait n = \case
  App "Array" _ -> Just (if n == "span" then "ToSpanTrait" else "ArrayTrait")
  App "Span" _ | n == "span" -> Just "ToSpanTrait"
  App "Span" _ -> Just "SpanTrait"
  App "Box" (TySnapshot TyFixedArray {}) | n == "span" -> Just "ToSpanTrait"
  TyFixedArray {} -> Just "ToSpanTrait"
  App "Box" _ -> Just "BoxTrait"
  App "Nullable" _ -> Just "NullableTrait"
  App "Option" _ -> Just "OptionTrait"
  App2 "Result" _ _ -> Just "ResultTrait"
  App "Felt252Dict" _ -> Just "Felt252DictTrait"
  App "Felt252DictEntry" _ -> Just "Felt252DictEntryTrait"
  App "SquashedFelt252Dict" _ -> Just "SquashedFelt252DictTrait"
  Named "ByteArray" -> Just "ByteArrayTrait"
  Named "bytes31" -> Just "Bytes31Trait"
  Named "qm31" -> Just "QM31Trait"
  App "NonZero" (Named "EcPoint") -> Just "EcPointTrait"
  Named "EcPoint" -> Just "EcPointTrait"
  Named "EcState" -> Just "EcStateTrait"
  App "PedersenState" _ -> Just hashTrait
  Named "PoseidonState" -> Just hashTrait
  _ -> Nothing
  where hashTrait = if n == "update_with" then "HashStateExTrait" else "HashStateTrait"

-- A method can be in scope under any local alias. A path referring to
-- Trait::method itself still has to start with the actual visible name.
inScope :: Env -> Span -> [Text] -> Text -> Bool
inScope env sp ns name =
  let matches names = resolve (index env) (scope env) sp names == Right (QualName (ns <> [name]))
  in traitInScope (index env) (scope env) sp [ns] name || any matches (Map.elems (opened env))

arguments :: Env -> Span -> Bool -> QualName -> S.Path Span -> [S.Arg Span] -> [Expr]
          -> TC (QualName,[S.Expr Span],[Expr])
arguments env sp method q path raw actuals
  | n `elem` ["match_nullable","null"] = do
      let ns = ["core","nullable"]
          implicit = moduleEdition (index env) (scope env) == "2023_01" || glob ns
      unless (not method && (itemScope q == ns || null (itemScope q) && implicit)) missing
      checkArgs sp [("value",False) | n == "match_nullable"] raw
      ts <- bindParameters sp ["T"] methodArgs
      pure (q,ts,actuals)
  | n == "qm31_const" = do
      unless (not method && (itemScope q == ["core","qm31"] || null (itemScope q) && glob ["core","qm31"]))
        missing
      checkArgs sp [] raw
      ks <- bindParameters sp ["W0","W1","W2","W3"] methodArgs
      unless (length ks == 4) (semError sp "E2163: expected four qm31 constants")
      pure (q,ks,actuals)
  | method = do
      unless (length (S.pathSegments path) == 1) (semError sp "E2085: invalid method path")
      case actuals of
        [] -> missing
        self:_ -> do
          t <- walk (exprTy self)
          case receiverTrait n (unsnap t) of
            Just name | Just owner <- find ((== name) . trait) traits
                      , Just sig@(Signature _ mode _ _) <- signature n owner
                      , mode `elem` [Value,Ref,Borrow] -> do
                unless (prelude owner || inScope env sp ["core",namespace owner] name)
                  (semError sp ("E0002: method " <> n <> " requires " <> name <> " in scope"))
                checked owner sig
            -- A cast or generic result may still need its destination
            -- inferred. Only one visible trait may constrain it here.
            Nothing | TyVar {} <- unsnap t, strictMember ->
              case [(owner,sig) | owner <- traits, Just sig@(Signature _ mode _ _) <- [signature n owner]
                               , mode `elem` [Value,Ref,Borrow]
                               , prelude owner || inScope env sp ["core",namespace owner] (trait owner)] of
                [] -> missing
                [(owner,sig)] -> checked owner sig
                _ -> semError sp ("E2046: ambiguous method " <> n)
            _ | n == "deref" -> keep
              | strictMember || isJust (receiverTrait n (unsnap t)) && n `elem` ["add","sub","mul"] -> missing
              | otherwise -> keep
  | Just owner <- find matches traits = case signature n owner of
      Just sig -> do
        let ns = ["core",namespace owner]
            visible = case qualifier of
              [_] -> prefix == trait owner && prelude owner || glob ns
              _ -> qualifier == ns <> [prefix] || qualifier == ["core","ops","deref","Deref"]
        unless visible missing
        checked owner sig
      Nothing | strictMember -> missing
      _ -> keep
  | strictMember = case prefix of
      p | p `elem` ["Option","Result"] -> semError sp ("E2060: no variant " <> n <> " on " <> p)
        | p `elem` ["Array","Span","Box","Nullable","ByteArray"] || isJust (integerWidth (Named p)) ->
            semError sp ("E2086: invalid path through " <> p)
      _ -> missing
  | otherwise = keep
  where
    n = lastName q
    qualifier = itemScope q
    prefix = lastName (QualName qualifier)
    matches owner = prefix == trait owner || Just prefix == implementation owner
    glob ns = ns `elem` Map.findWithDefault [] (scope env) (wildcards (index env))
    -- Some intrinsics also implement free functions or unrelated traits.
    strictMember = n `notElem` ["add","sub","mul","deref","print"] && any (isJust . signature n) traits
    missing
      | method = semError sp ("E0002: method not found " <> n)
      | otherwise = semError sp ("E0006: function not found " <> nameText q)
    keep = pure (q,genericArgs path,actuals)
    params = maybe [] S.gaArgs . S.segGenerics
    (methodArgs,traitArgs) = case reverse (S.pathSegments path) of
      child:parent:_ -> (params child,params parent)
      [child] -> (params child,[])
      _ -> ([],[])
    checked owner (Signature _ mode labels explicitNames) = do
      parent <- bindParameters sp (parameters owner) traitArgs
      explicit <- bindParameters sp explicitNames methodArgs
      let selfLabel = case mode of
            Static -> []
            Snapshot label -> [(label,False)]
            _ -> [("self",mode == Ref)]
      checkArgs sp ((if method then [] else selfLabel) <> map (,False) labels) raw
      adjusted <- case (mode,actuals) of
        (Static,_) -> pure actuals
        (_,self:rest) -> do
          value <- if method && trait owner `notElem` ["Clone","Deref","PrintTrait"] then adjust sp mode self else pure self
          let required = if mode == Borrow && not method then Snapshot "self" else mode
          checkReceiver env sp owner n required parent value
          pure (value:rest)
        _ -> missing
      let canonical = QualName ["core",namespace owner,trait owner,n]
      pure (canonical,if mode == Static then parent else explicit,adjusted)

-- Dot calls may insert snapshots and remove snapshots of Copy values.
-- Qualified calls instead check the declared parameter type exactly.
adjust :: Span -> Receiver -> Expr -> TC Expr
adjust sp mode expr = do
  t <- walk (exprTy expr)
  case (mode,t) of
    (Ref,TySnapshot _) -> semError sp "E0002: cannot mutate a snapshot"
    (Borrow,TySnapshot inner) | unsnap inner == inner -> pure expr
    (_,TySnapshot inner) -> do
      require sp "Copy" [inner]
      adjust sp mode (Expr inner sp (EDesnap expr))
    _ -> pure expr

checkReceiver :: Env -> Span -> Trait -> Text -> Receiver -> [S.Expr Span] -> Expr -> TC ()
checkReceiver env sp owner method mode supplied expr = do
  actual <- walk (exprTy expr)
  let bySnap = case mode of
        Snapshot _ -> True
        _ -> mode == Borrow
      caller = if bySnap then peel actual else actual
      subject = trait owner
      mismatch = semError sp ("E2041: unexpected receiver " <> tyName actual <> " for " <> subject)
  when (bySnap && caller == actual && mode /= Borrow) mismatch
  -- For a Borrow receiver the intrinsic can insert the missing snapshot
  -- on a dot call. A static call has already checked it at its call site.
  parsed <- traverse (parseType env) supplied
  case subject of
    "Clone" -> mapM_ (unify sp caller) parsed
    "Deref" -> mapM_ (unify sp caller) parsed
    "ToSpanTrait" -> do
      item <- case caller of
        App "Array" x -> pure x
        App "Span" x -> pure x
        TyFixedArray x _ -> pure x
        App "Box" (TySnapshot (TyFixedArray x _)) -> pure x
        _ -> semError sp ("E2311: no ToSpanTrait implementation for " <> tyName caller)
      zipWithM_ (unify sp) parsed [caller,item]
    "HashStateTrait" -> mapM_ (unify sp caller) parsed
    "PrintTrait" -> mapM_ (unify sp caller) parsed
    "HashStateExTrait" -> zipWithM_ (unify sp) parsed [caller,felt]
    _ -> do
      expected <- nominal subject parsed
      case expected of
        Nothing -> pure ()
        Just shapeTy -> do
          unless (nameOf caller == nameOf shapeTy || isVariable caller) mismatch
          unify sp caller shapeTy
  where
    isVariable TyVar {} = True
    isVariable _ = False
    nominal name ts = case T.stripSuffix "Trait" name of
      Just key | key == "QM31" -> pure (Just (Named "qm31"))
      Just key | key == "Bytes31" -> pure (Just (Named "bytes31"))
      Just "EcPoint" | method == "mul" -> pure (Just (Named "EcPoint"))
      Just "EcPoint" -> pure (Just (nonzero (Named "EcPoint")))
      Just key -> do
        inferred <- sequence (replicate (length (parameters owner) - length ts) freshType)
        pure (Just (TyCon (QualName [key]) (map GType (ts <> inferred))))
      Nothing -> pure Nothing

checkArgs :: Span -> [(Text,Bool)] -> [S.Arg Span] -> TC ()
checkArgs sp formals args = do
  unless (length formals == length args)
    (semError sp ("E2030: expected " <> decimal (length formals) <> " arguments, found " <> decimal (length args)))
  go False (zip formals args)
  where
    go _ [] = pure ()
    go named (((label,byRef),S.Arg at modifiers clause):rest) = do
      let check name = unless (S.identText name == label) (semError at ("E2124: expected argument " <> label))
      case clause of
        S.ArgUnnamed _ -> when named (semError at "E2123: positional argument after named argument")
        S.ArgNamed _ name _ -> check name
        S.ArgFieldInitShorthand _ name -> check name
      unless (modifiers == [S.ModRef | byRef])
        (semError at (if byRef then "E2081: missing ref modifier" else "E2082: unexpected argument modifier"))
      go (case clause of S.ArgUnnamed _ -> False; _ -> True) rest

bindParameters :: Span -> [Text] -> [S.GenericArg Span] -> TC [S.Expr Span]
bindParameters sp labels args = do
  when (length args > length labels) (semError sp "E2163: too many generic arguments")
  forM_ (zip labels args) $ \(label,arg) -> case arg of
    S.GenericArgNamed at name _ | S.identText name /= label ->
      semError at ("E2160: expected generic parameter " <> label)
    _ -> pure ()
  pure (map argExpr args)
