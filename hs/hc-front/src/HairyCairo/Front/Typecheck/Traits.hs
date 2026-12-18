-- | Select concrete witnesses for generic constraints and method dispatch.
-- A candidate may allocate inference variables, constrain its caller and
-- recursively require other witnesses. Each candidate is checked against the
-- same state. Only a unique solution commits those changes.
module HairyCairo.Front.Typecheck.Traits
  ( bindCall, complete, dispatch, functionScope, instanceParams, selectImpl
  , programFor, parameterType, projectTypes, validateSignatures, operatorImpl, projection, abstractContext
  , protocol, deferredCast, deferredDefault, selectOverload, selectConcrete, selectOutput
  ) where

import Control.Monad (foldM, forM, forM_, unless, when, zipWithM_)
import Control.Monad.Except (catchError, liftEither, throwError)
import Control.Monad.State.Strict (get, put)
import Data.List (find, nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core hiding (Param)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve
import HairyCairo.Front.Resolve.Function qualified as Function
import HairyCairo.Front.Resolve.Iterator qualified as Iterator
import HairyCairo.Front.Resolve.Operator qualified as Operator
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Clone.Plan qualified as Clone
import HairyCairo.Front.Typecheck.DerivedEq qualified as DerivedEq
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Identity qualified as Identity
import HairyCairo.Front.Types hiding (members, result)

type Param = S.GenericParam Span
type Goal = (QualName, [GenericArgC])
type Bindings = [(Text, GenericArgC)]

-- | The caller has a type environment, without any function bodies.
programFor :: Env -> Program
programFor env = Program (declarations env) (Map.mapMaybe derives (items (index env))) [] [] (explicitMarkers (index env))
  where
    derives (Definition _ item _) = case item of
      S.ItemEnum _ as _ _ _ _ -> Just (attributeNames as)
      S.ItemStruct _ as _ _ _ _ -> Just (attributeNames as)
      _ -> Nothing

-- | A successful probe returns a suspended state update. The failed case is
-- also rolled back, including links, obligations and fresh-variable counters.
probe :: TC a -> TC (Either FrontError (TC a))
probe test = do
  initialState <- get
  result <- (do
    value <- test
    finalState <- get
    pure (Right (put finalState >> pure value))) `catchError` (pure . Left)
  put initialState
  pure result

-- Core aliases from the optional library index and the builtin fallback
-- share a single identity. A user-defined trait with that spelling does not.
canonical :: QualName -> QualName
canonical q@(QualName names)
  | Just tr <- Identity.canonical q = tr
  | [n] <- names, n `elem` ["Into","TryInto","Default"] = QualName ["core","traits",n]
  | Just mode <- Function.mode q = Function.owner mode
  | names `elem` [["Deref"],["core","ops","Deref"]] = QualName ["core","ops","deref","Deref"]
  | names == ["Clone"] = Clone.owner
  | names == ["Serde"] = QualName ["core","serde","Serde"]
  | names == ["core","starknet","Event"] = QualName ["core","starknet","event","Event"]
  | names == ["core","starknet","StorePacking"] = QualName ["core","starknet","storage_access","StorePacking"]
  | names == ["Felt252DictValue"] = QualName ["core","traits","Felt252DictValue"]
  | (length names == 1 || take 1 names == ["core"])
  , lastName q `elem` ["Copy", "Drop", "Destruct", "PanicDestruct"] = QualName ["core", lastName q]
  | otherwise = Iterator.canonical (Operator.canonical q)

goal :: Env -> S.Path Span -> TC Goal
goal env path = do
  resolved <- canonical <$> lookupName env path
  let args = genericArgs path
      sp = S.pathAnn path
      target | QualName [n] <- resolved, n `elem` ["Zero","One"]
             , Identity.imported env sp n = Identity.trait n
             | otherwise = resolved
  when (target `elem` map (QualName . pure) ["Zero","One"]) (semError sp ("E0006: trait not found " <> nameText target))
  when (Function.bare target /= Nothing) (semError sp ("E0006: trait not found " <> nameText target))
  types <- case lookupTrait (index env) target of
    Just (Definition _ trait@S.ItemTrait {} _) ->
      map snd <$> bindGenerics env sp (paramsOf trait) args
    Just _ -> semError sp ("expected trait " <> nameText target)
    Nothing -> traverse (fmap GType . parseType env) args
  (target,) <$> mapArgsM walk types

unifyArgs :: Span -> [GenericArgC] -> [GenericArgC] -> TC ()
unifyArgs sp xs ys = do
  unless (length xs == length ys) (semError sp "incorrect trait argument count")
  zipWithM_ same xs ys
  where
    same (GType t) (GType u) = unify sp t u
    same (GImpl n as) (GImpl m bs) | n == m = unifyArgs sp as bs
    same x y = unless (x == y) (semError sp "trait argument mismatch")

instanceParams :: Index -> QualName -> S.Item Span -> [Param]
instanceParams table q item = inherited <> paramsOf item
  where
    inherited = maybe [] (paramsOf . defItem . snd) (parentImpl table q)

valuesFor :: Span -> Env -> [Param] -> TC [GenericArgC]
valuesFor sp env params = forM (argumentNames params) $ \name ->
  maybe (semError sp ("unbound generic parameter " <> name)) pure (Map.lookup name (generics env))

selectImpl :: Program -> Env -> Span -> Text -> [Ty] -> TC GenericArgC
selectImpl program env sp name types =
  let trait | name `elem` ["Zero","One"] = Identity.trait name
            | otherwise = fromMaybe (canonical (QualName [name])) (Operator.byName name)
   in positive program env [] sp (trait, map GType types) Nothing []

-- Probe a protocol with a builtin fallback. Ambiguous instances still fail,
-- and a successful probe retains its type and witness constraints.
protocol :: Env -> Span -> Text -> Ty -> TC (Maybe GenericArgC)
protocol env sp name t =
  search (programFor env) env [] sp (canonical (QualName [name]), [GType t]) Nothing []

-- A numeric receiver has several builtin conversions. A user impl with
-- the same input cannot select the destination before the enclosing
-- expression (e.g. a wide multiplication) has constrained the result.
-- Keep unrelated traits that happen to name their method "into" in the
-- ordinary method resolver.
deferredCast :: Env -> Span -> Text -> Ty -> Bool
deferredCast env sp op src =
  op `elem` ["into","try_into"] && (integerWidth src /= Nothing || src == felt || userType)
  && hasOverload env sp op
  where
    -- Nested event enums and custom conversions often live in the
    -- destination's module. Keep the destination open until it is known.
    userType = case src of
      TyCon q _ -> Map.member q (declarations env)
      _ -> False

deferredDefault :: Env -> Span -> QualName -> Bool
deferredDefault env sp q = lastName q == "default"
  && canonical (QualName (itemScope q)) == overloadTrait "default"
  && hasOverload env sp "default"

hasOverload :: Env -> Span -> Text -> Bool
hasOverload env sp op =
  not (null candidates) && all (== Right (overloadTrait op)) candidates
  where
    table = index env
    candidates = [canonical <$> resolve table ns sp (S.pathIdents path)
      | (QualName owner, Definition ns (S.ItemImpl _ _ _ _ _ path _) _) <- impls table
      , Map.member (QualName (owner <> [op])) (items table)]

overloadTrait :: Text -> QualName
overloadTrait op = QualName ["core","traits",case op of
  "into" -> "Into"
  "try_into" -> "TryInto"
  _ -> "Default"]

selectOverload :: Program -> Env -> Span -> Text -> [Expr] -> Ty -> TC ExprKind
selectOverload program env sp op inputs output = do
  let target = case (op,output) of
        ("try_into",App "Option" item) -> item
        _ -> output
      args = map (GType . exprTy) inputs <> [GType target]
  search program env [] sp (overloadTrait op,args) Nothing [] >>= \case
    Nothing -> pure (EIntrinsic op [] inputs)
    Just (GImpl selected []) | selected == overloadTrait "into" -> pure (EIntrinsic op [] inputs)
    Just (GImpl (QualName owner) actual) -> do
      closed <- mapArgsM (close sp) actual
      pure (ECall (CallFn (QualName (owner <> [op])) closed) inputs)
    _ -> semError sp "unresolved overload witness"

-- Indexing has two possible protocols. Probe both from the same inference
-- state so that resolving a view cannot bias selection of a mutable index.
operatorImpl :: Env -> Span -> [Operator.Op] -> [Ty] -> TC (Maybe (Operator.Op, GenericArgC))
operatorImpl env sp candidates types = do
  let program = programFor env
      test op = do
        let target = (Operator.owner op, map GType types)
        original <- get
        -- A named impl parameter is evidence in the lexical generic scope.
        -- Try it before searching visible module impls, including when the
        -- caller explicitly disambiguated two implementations of one trait.
        let given = nub [w | (n, w@GImpl {}) <- Map.toList (generics env), n /= "Self"]
        probes <- traverse (\w -> probe (positive program env [] sp target (Just w) [])) given
        found <- case [commit | Right commit <- probes] of
          [] -> search program env [] sp target Nothing []
          [commit] -> Just <$> commit
          _ -> semError sp "multiple generic witnesses satisfy this operator"
        selected <- get
        put original
        pure (fmap (\impl -> put selected >> pure (op, impl)) found)
  attempts <- catMaybes <$> traverse test candidates
  case attempts of
    [commit] -> Just <$> commit
    [] -> pure Nothing
    _ -> semError sp "type implements both Index and IndexView"

-- Resolve an intrinsic's helper trait through normal witness selection.
-- The standard library expresses some constrained libfunc result types as
-- associated type members on an application-defined impl.
projectTypes :: Env -> Span -> QualName -> [Ty] -> [Text] -> TC [Ty]
projectTypes env sp trait inputs fields = do
  selected <- positive (programFor env) env [] sp (canonical trait,map GType inputs) Nothing []
  traverse (projection env sp selected) fields

-- | Look up a concrete library protocol, keeping its generic instantiation
-- for dispatch. An ambiguous implementation is an error, not a fallback.
selectConcrete :: Env -> Span -> QualName -> [Ty] -> TC (Maybe (QualName,[GenericArgC]))
selectConcrete env sp trait inputs = do
  let target = (canonical trait, map GType inputs)
  search (programFor env) env [] sp target Nothing [] >>= \case
    Nothing -> pure Nothing
    Just (GImpl q args) -> do
      closed <- mapArgsM (close sp) args
      pure (Just (q,closed))
    _ -> outside sp ("unresolved implementation of " <> nameText trait)

-- | Infer the second argument of a binary trait from the first.
selectOutput :: Env -> Span -> QualName -> Ty -> TC (Maybe (QualName,[GenericArgC],Ty))
selectOutput env sp trait input = do
  output <- freshType
  selected <- selectConcrete env sp trait [input,output]
  traverse (\(q,args) -> (q,args,) <$> close sp output) selected

projection :: Env -> Span -> GenericArgC -> Text -> TC Ty
projection env sp selected field = do
  let checked = env {generics = Map.insert "Self" selected (generics env)}
      segment name = S.Segment sp (S.Ident sp name) Nothing
      projected name = S.EPath (S.Path sp False [segment "Self", segment name])
  case selected of
    GImpl q values | field == "Target"
      , Just (Definition ns item@(S.ItemImpl _ _ _ _ _ path _) _) <- Map.lookup q (items (index env)) -> do
        let bindings = Map.fromList (zip (argumentNames (paramsOf item)) values)
            local = (initial (index env)) {scope = ns, declarations = declarations env, generics = bindings}
        (owner, args) <- goal local path
        case (Operator.legacy owner, args) of
          (Just _, [_,_,GType output]) -> pure output
          _ -> parseType checked (projected field)
    _ -> parseType checked (projected field)

type Constraint = S.AssocConstraint Span

rememberFunction :: Env -> GenericArgC -> Env
rememberFunction env selected = case Function.project selected of
  Nothing -> env
  Just proof -> env {functionBounds = nub (proof : functionBounds env)}

-- Fn and FnOnce have exactly one associated type. Reject duplicate and
-- unknown selectors before inference can silently identify the two types.
functionResult :: Env -> [Constraint] -> TC (Maybe Ty)
functionResult _ [] = pure Nothing
functionResult env [S.AssocConstraint sp name expected]
  | S.identText name == "Output" = Just <$> parseType env expected
  | otherwise = semError sp "expected a constraint on Output"
functionResult _ (S.AssocConstraint sp _ _:_) = semError sp "duplicate constraint on Output"

witness :: Program -> [Goal] -> Env -> Param -> TC Env
witness program stack env = \case
  S.GPImplNamed sp name path constraints -> do
    let key = S.identText name
    target <- goal env path
    selected <- positive program env stack sp target (Map.lookup key (generics env)) (fromMaybe [] constraints)
    pure (rememberFunction env selected) {generics = Map.insert key selected (generics env),
                                          boundTraits = Set.insert (fst target) (boundTraits env)}
  S.GPImplAnonymous sp path constraints -> do
    target <- goal env path
    -- A generic decoder can return T without taking any T argument.
    -- Anonymous evidence has no associated items to project here. Delay
    -- Serde until the return context has fixed T, then require the very
    -- same concrete implementation as for a typed call.
    selected <- case target of
      (trait,[GType t]) | trait == QualName ["core","serde","Serde"], null stack
        , Nothing <- constraints, not (Set.null (freeTypes t)) ->
          require sp "Serde" [t] >> pure (GImpl trait [])
      _ -> positive program env stack sp target Nothing (fromMaybe [] constraints)
    pure (rememberFunction env selected) {boundTraits = Set.insert (fst target) (boundTraits env)}
  S.GPNegativeImpl sp path -> do
    target@(trait, args) <- goal env path
    when (any (not . Set.null . freeTypes) (typedArgs args)) (outside sp "unresolved negative constraint")
    unless (Map.member trait (items (index env)) || builtinTrait trait) (outside sp "unknown negative trait")
    result <- search program env stack sp target Nothing []
    case result of
      Nothing -> pure env
      Just _ -> semError sp ("negative constraint violated for " <> nameText trait)
  _ -> pure env

builtinTrait :: QualName -> Bool
builtinTrait (QualName ["core", name]) = name `elem` ["Copy", "Drop", "Destruct", "PanicDestruct"]
builtinTrait (QualName ["core","traits","Felt252DictValue"]) = True
builtinTrait (QualName ["core","traits","Into"]) = True
builtinTrait (QualName ["core","hash","HashStateTrait"]) = True
builtinTrait (QualName ["core","serde","Serde"]) = True
builtinTrait q | Just _ <- Identity.canonical q = True
builtinTrait q | Just _ <- Function.mode q = True
builtinTrait q | q == Clone.owner = True
builtinTrait q = Operator.standard q

-- Primitive implementations are selected by the same obligation solver as
-- user impls. An overlapping local impl must therefore be diagnosed.
builtinWitness :: Program -> QualName -> [GenericArgC] -> Bool
builtinWitness program q args = case (lastName q, args) of
  (_, [GType (TyCon (QualName ["$parameter", _]) _)]) -> False
  (tr, [GType ty]) | tr `elem` ["Copy", "Drop"] -> derivedTrait program tr ty
  (tr, [GType ty]) | tr `elem` ["Destruct", "PanicDestruct"] -> destructible program ty
  ("Felt252DictValue", [GType TyVar{}]) -> True
  ("Felt252DictValue", [GType ty]) -> dictValue ty
  ("Into", [GType (TyCon family [GType _]), GType (TyCon other [GType _])])
    | family == other && family == QualName ["core","starknet","storage","StoragePath"] -> True
  ("Into", [GType input, GType output]) -> input == output && Set.null (freeTypes input)
  ("HashStateTrait", [GType state]) -> state `elem` [App "PedersenState" felt, Named "PoseidonState"]
  (tr, [GType ty]) | Just _ <- Identity.canonical q -> Identity.supported tr ty
  (tr, [GType ty]) -> primitive tr ty
  (tr, [GType lhs, GType rhs]) | Just base <- lookup tr assignments ->
    primitive base lhs && primitive base rhs && compatible lhs rhs
  _ -> False
  where
    assignments = [(n <> "Assign", n) | n <- ["Add", "Sub", "Mul", "Div", "Rem"]]
    compatible TyVar {} _ = True
    compatible _ TyVar {} = True
    compatible x y = x == y
    primitive _ TyVar {} = True -- Numeric declarations are checked again after inference.
    primitive tr ty = case integerWidth ty of
      Just (signed, width) | width <= 256 -> tr `elem` ["Add", "Sub", "Mul", "Div", "Rem", "PartialOrd"] ||
        if signed then tr == "Neg" else tr `elem` ["BitAnd", "BitOr", "BitXor", "BitNot"]
      _ -> case ty of
        Named "felt252" -> tr `elem` ["Add", "Sub", "Mul", "Neg"]
        Named "bool" -> tr `elem` ["Not", "BitAnd", "BitOr", "BitXor"]
        Named "EcPoint" -> tr `elem` ["Add", "Sub", "Neg"]
        Named "ContractAddress" -> tr == "PartialOrd"
        Named "ByteArray" -> tr == "Add"
        Named "qm31" -> tr `elem` ["Add", "Sub", "Mul", "Div", "Neg"]
        TySnapshot t -> tr == "PartialOrd" && copyable program t && primitive tr t
        _ -> False

-- Impl lookup starts at the use site and also consults the defining
-- modules of the trait and argument types. An unrelated sibling module
-- cannot insert an implementation just because it belongs to the crate.
operatorVisible :: Env -> Span -> QualName -> [GenericArgC] -> QualName -> Bool
operatorVisible env sp trait args candidate =
  itemScope candidate `elem` scopes || any imported names
  where
    table = index env
    names = lastName candidate : [lastName q | q <- Map.keys (aliases table), itemScope q == scope env]
    imported name = resolve table (scope env) sp [name] == Right candidate
    scopes = scope env : itemScope trait : [itemScope q | TyCon q _ <- map peel (typedArgs args)]

positive :: Program -> Env -> [Goal] -> Span -> Goal -> Maybe GenericArgC -> [Constraint] -> TC GenericArgC
positive program env stack sp target@(name, args) fixed constraints = do
  result <- search program env stack sp target fixed constraints
  case result of
    Just selected -> pure selected
    Nothing | Map.member name (items (index env)) || builtinTrait name ->
      semError sp ("no implementation of " <> nameText name <> genericName args)
    Nothing -> outside sp ("unresolved trait " <> nameText name <> genericName args)

search :: Program -> Env -> [Goal] -> Span -> Goal -> Maybe GenericArgC -> [Constraint] -> TC (Maybe GenericArgC)
search program env stack sp target@(trait, args) fixed constraints = do
  when (target `elem` stack || length stack >= 64) (outside sp ("cyclic trait obligation " <> nameText trait))
  let facts = [unifyArgs sp args ts >> pure (GImplVar (ImplVarId i))
              | (i, (name, ts)) <- zip [0..] (assumptions env), name == trait, null constraints]
  checked <- traverse probe facts
  case [proof | Right proof <- checked] of
    [proof] -> Just <$> proof
    [] -> searchImpls program env stack sp target fixed constraints
    _ -> semError sp ("ambiguous generic bound for " <> nameText trait)

searchImpls :: Program -> Env -> [Goal] -> Span -> Goal -> Maybe GenericArgC -> [Constraint] -> TC (Maybe GenericArgC)
searchImpls program env stack sp target@(trait, args) fixed constraints = do
  let table = index env
      given q = case fixed of
        Nothing -> True
        Just (GImpl n _) -> n == q
        _ -> False
      primitive = do
        let ts = typedArgs args
        case ts of
          [x,y] | trait /= overloadTrait "into" -> unify sp x y
          _ -> pure ()
        when ((Operator.standard trait || lastName trait `elem` ["Felt252DictValue","Clone"]) && any isHole ts)
          (require sp (lastName trait) ts)
        pure (GImpl trait [])
      isHole TyVar {} = True
      isHole _ = False
      -- A derived implementation is viable only when each field's
      -- requirements are satisfied by a builtin, user impl or lexical bound.
      component name item = do
        t <- walk item
        positive program env (target : stack) sp (name, [GType t]) Nothing []
      -- A Serde bound in a generic helper must be satisfied even if it
      -- never invokes the codec. Match the implementations generated by
      -- Derive, recursively checking the members of an opted-in user type.
      serializable t = case t of
        TyTuple xs -> Just xs
        TyFixedArray x _ -> Just [x]
        App name x | name `elem` ["Option","Array","Span"] -> Just [x]
        App2 "Result" x y -> Just [x,y]
        Named "Call" -> Just []
        _ | t `elem` [infoType 1 "BlockInfo",infoType 2 "ResourceBounds"] ||
            any (\version -> t == infoType version "TxInfo") [1..3] -> Just []
        Named n | n `elem` ["felt252","bool","bytes31","ByteArray","ContractAddress","ClassHash","EthAddress","StorageAddress"]
                    || integerWidth t /= Nothing -> Just []
        TyCon q _ | Just derives <- Map.lookup q (progDerives program), Set.member "Serde" derives ->
          map snd . snd <$> shape (progTypes program) t
        _ -> Nothing
      builtin
        | Just mode <- Function.mode trait, given trait
        , [GType t,GType argsTy] <- args
        , Just bound@(Function.Bound _ _ inputs output) <- Function.shapeOf mode t =
          [do
            let inner (TySnapshot ty) = inner ty
                inner ty = ty
            -- A borrowed call unpacks a copy of the environment. A
            -- snapshot of a move-only closure is never callable.
            when (mode == Function.Shared || t /= inner t) $ do
              _ <- component (QualName ["core","Copy"]) (inner t)
              pure ()
            unify sp argsTy inputs
            functionResult env constraints >>= mapM_ (unify sp output)
            pure (Function.witness bound)]
        | not (builtinTrait trait && given trait && null constraints) = []
        | lastName trait == "Serde", [GType t] <- args =
            [mapM_ (component trait) (nub fields) >> primitive | Just fields <- [serializable t]]
        | lastName trait == "PartialEq", [GType t] <- args =
            [mapM_ (component trait) (nub fields) >> primitive | Just fields <- [DerivedEq.components program t]]
        | trait == Clone.owner, [GType t@(TyCon (QualName ["$parameter",_]) _)] <- args =
            [component (QualName ["core","Copy"]) t >> primitive]
        | trait == Clone.owner, [GType t] <- args =
            [mapM_ (\(name,item) -> component (canonical (QualName [name])) item) (Clone.requirements plan)
              >> primitive | plan <- Clone.candidates program t]
        | builtinWitness program trait args = [primitive]
        | otherwise = []
  possible <- fmap catMaybes $ forM (impls table) $ \case
    (q, Definition ns item@(S.ItemImpl _ _ _ _ _ path _) _)
      | given q, fixed /= Nothing || not (Operator.standard trait) || operatorVisible env sp trait args q -> do
      let local = (initial table) {scope = ns, declarations = declarations env, assumptions = assumptions env}
      actual <- canonical <$> lookupName local path
      let compatible = maybe False ((== trait) . Operator.owner . snd) (Operator.legacy actual)
      pure $ if actual == trait || compatible
        then Just (candidate local q item path)
        else Nothing
    _ -> pure Nothing
  -- An unsuffixed literal may acquire a concrete integer type later. A
  -- user-defined impl on an unrelated struct must not force that choice.
  delayed <- or <$> traverse numericHole (typedArgs args)
  probes <- traverse probe (if delayed && not (null builtin) then builtin else builtin <> possible)
  case [accept | Right accept <- probes] of
    [] | error' : _ <- [e | Left e <- probes, unsupported e] -> throwError error'
       | otherwise -> pure Nothing
    [accept] -> Just <$> accept
    _ -> semError sp ("ambiguous implementation of " <> nameText trait <> genericName args)
  where
    candidate local q item path = do
      let params = paramsOf item
          keys = argumentNames params
      bindings <- case fixed of
        Just (GImpl _ values) -> do
          unless (length keys == length values) (semError sp "incorrect impl arguments")
          pure (zip keys values)
        _ -> bindGenerics env sp params []
      let provisional = local {generics = Map.fromList bindings}
      (declared, offered) <- goal provisional path
      let bridged = case offered of
            [one] -> [one, one] -- AddEq<T> satisfies AddAssign<T,T> etc.
            [container, key, _] -> [container, key] -- Index target projects from V.
            _ -> offered
      unifyArgs sp (if declared == trait then offered else bridged) args
      checked <- foldM (witness program (target : stack)) provisional params
      values <- valuesFor sp checked params >>= mapArgsM walk
      let selected = GImpl q values
      forM_ constraints $ \(S.AssocConstraint s name expected) -> do
        let self = S.Segment s (S.Ident s "Self") Nothing
            projected = S.Path s False [self, S.Segment s name Nothing]
            atImpl = checked {generics = Map.insert "Self" selected (generics checked)}
        actual <- parseType atImpl (S.EPath projected)
        requested <- parseType env expected
        unify s actual requested
      pure selected

-- | Split generic arguments between an impl and its method. A static
-- Trait::<T>::method call fixes the *trait* arguments, while Impl::<T>::method
-- fixes the impl parameters. A receiver infers both from its argument types.
bindCall :: Env -> QualName -> S.Item Span -> S.Path Span -> TC Bindings
bindCall env q item path = do
  let sp = S.pathAnn path
      segments = reverse (S.pathSegments path)
      written = case segments of
        part : _ -> maybe [] S.gaArgs (S.segGenerics part)
        [] -> []
      params = paramsOf item
  inherited <- case parentImpl (index env) q of
    Nothing -> pure []
    Just (implName, Definition ns impl@(S.ItemImpl _ _ _ _ _ target _) _) -> do
      resolved <- lookupName env path
      let parent = canonical (QualName (itemScope resolved))
          viaTrait = case lookupTrait (index env) parent of
            Just (Definition _ S.ItemTrait {} _) -> True
            _ -> parent `elem` [QualName ["core","ops","deref","Deref"],
                                QualName ["core","starknet","event","Event"],
                                overloadTrait "into", overloadTrait "try_into", overloadTrait "default"]
      case (viaTrait, segments) of
        (True, _ : prev : _) -> do
          bindings <- bindGenerics env sp (paramsOf impl) []
          let local = (initial (index env)) {scope = ns, generics = Map.fromList bindings}
          (_, offered) <- goal local target
          case S.segGenerics prev of
            Nothing -> pure ()
            Just generic -> do
              let prefix = path {S.pathSegments = reverse (drop 1 segments)}
              (expected, demanded) <- goal env prefix
              unless (not (null (S.gaArgs generic)) && expected == parent) (semError sp "invalid trait qualifier")
              unifyArgs sp offered demanded
          pure bindings
        _ | _ : _ : _ <- segments -> do
              let prefix = path {S.pathSegments = reverse (drop 1 segments)}
              qualifier <- lookupName env prefix
              case Map.lookup qualifier (items (index env)) of
                Just (Definition _ S.ItemImplAlias {} _) -> explicitImpl env prefix >>= \case
                  GImpl selected values | selected == implName ->
                    pure (zip (argumentNames (paramsOf impl)) values)
                  _ -> semError sp "impl alias resolves to the wrong owner"
                _ -> fst <$> projectedBindings env q path
          | otherwise -> fst <$> projectedBindings env q path
    Just _ -> semError sp "invalid method owner"
  own <- callGenerics env sp params written
  let names = argumentNames (instanceParams (index env) q item)
  when (length names /= length (nub names)) (semError sp "duplicate generic parameter")
  pure (inherited <> own)

-- A placeholder or an omitted named witness triggers selection after the
-- argument constraints are known. Explicit impls disambiguate overlapping
-- candidates and are retained in the monomorphic call key.
callGenerics :: Env -> Span -> [Param] -> [S.GenericArg Span] -> TC Bindings
callGenerics env sp params raw = do
  let names = argumentNames params
  actual <- assign names False Map.empty raw
  fmap concat $ forM params $ \param -> case argumentNames [param] of
    [] -> pure []
    key : _ -> case (param, Map.lookup key actual) of
      (S.GPImplNamed {}, Nothing) -> pure []
      (S.GPImplNamed {}, Just S.EUnderscore {}) -> pure []
      (S.GPImplNamed {}, Just (S.EPath path)) -> do
        selected <- explicitImpl env path
        pure [(key, selected)]
      (S.GPImplNamed {}, _) -> semError sp "expected an impl argument"
      (_, argument) -> bindGenerics env sp [param] (maybe [] pure argument)
  where
    assign _ _ table [] = pure table
    assign names named table (arg : rest) = case arg of
      S.GenericArgUnnamed s value -> case names of
        _ | named -> semError s "positional argument after named generic argument"
        [] -> semError s "too many generic arguments"
        n : ns -> assign ns False (Map.insert n value table) rest
      S.GenericArgNamed s i value -> do
        let key = S.identText i
        unless (key `elem` names && Map.notMember key table) (semError s ("unexpected generic argument " <> key))
        assign names True (Map.insert key value table) rest

explicitImpl :: Env -> S.Path Span -> TC GenericArgC
explicitImpl env path = do
  q <- lookupName env path
  let sp = S.pathAnn path
      table = index env
  case (S.pathIdents path, Map.lookup q (items table)) of
    ([name], _) | Just value@GImpl {} <- Map.lookup name (generics env) -> pure value
    (_, Just (Definition ns item _)) -> do
      when (q `elem` expanding env) (semError sp "recursive impl alias")
      let params = paramsOf item
      bindings <- bindGenerics env sp params (genericArgs path)
      let local = (initial table) {scope = ns, generics = Map.fromList bindings, expanding = q : expanding env}
      case item of
        S.ItemImpl {} -> do
          checked <- foldM (witness (programFor env) []) local params
          GImpl q <$> valuesFor sp checked params
        S.ItemImplAlias _ _ _ _ _ target -> explicitImpl local target
        _ -> semError sp ("expected an impl, found " <> nameText q)
    _ -> outside sp ("unknown impl " <> nameText q)

-- | Resolve a local method's trait declaration in the impl's definition
-- scope. The inferred trait bindings also parameterise any default body.
methodTrait :: Env -> QualName -> TC (Maybe (Env, S.FunctionDecl Span, Bool))
methodTrait env q = case parentImpl (index env) q of
  Just (_, Definition ns (S.ItemImpl _ _ _ _ _ target body) _) -> do
    let owner = env {scope = ns, opened = mempty}
    (trait, args) <- goal owner target
    case lookupTrait (index env) trait of
      Just (Definition traitScope item@(S.ItemTrait _ _ _ _ _ members) _) -> do
        let keys = argumentNames (paramsOf item)
            values = Map.fromList (zip keys args)
            local = env {scope = traitScope, generics = values <> generics env}
            declared member = fmap fst (itemName member) == Just (lastName q)
            defaulted = not (any declared (fromMaybe [] body))
            name = lastName q
        case find ((== name) . traitItemName) (fromMaybe [] members) of
          Just (S.TraitFunction _ _ fn _) -> pure (Just (local, fn, defaulted))
          _ -> semError (S.pathAnn target) ("missing method " <> name)
      _ -> pure Nothing
  _ -> pure Nothing

functionScope :: Env -> QualName -> TC Env
functionScope env q = case parentImpl (index env) q of
  Nothing -> pure env
  Just (owner, Definition _ item _) -> do
    let names = argumentNames (paramsOf item)
        values = catMaybes (map (`Map.lookup` generics env) names)
        withSelf = env {generics = Map.insert "Self" (GImpl owner values) (generics env)}
    methodTrait withSelf q >>= \case
      Just (traitEnv, _, True) -> pure traitEnv
      _ -> pure withSelf

-- | Validate each selected method against the corresponding instantiated
-- trait signature. This catches different return types and ref parameters
-- even when the caller would accept the incorrect implementation's result.
signature :: Env -> QualName -> S.FunctionDecl Span -> TC ()
signature env q fn = methodTrait env q >>= \case
  Nothing -> iteratorSignature env q fn
  Just (_, _, True) -> pure ()
  Just (local, expected, False) -> do
    let sp = S.fnAnn fn
        params = fromMaybe [] (S.fnGenerics fn)
        names = argumentNames (fromMaybe [] (S.fnGenerics expected))
    values <- valuesFor sp env params
    unless (length names == length values) (semError sp "trait function generic parameter count mismatch")
    let traitEnv = local {generics = Map.fromList (zip names values) <> generics local}
        check (S.Param s _ _ (Just actual)) (S.Param _ _ _ (Just required)) = do
          t <- parseType env actual
          parseType traitEnv required >>= unify s t
        check _ _ = semError sp "missing parameter type in trait method"
    zipWithM_ check (S.fnParams fn) (S.fnParams expected)
    actual <- maybe (pure unit) (parseType env) (S.fnReturn fn)
    required <- maybe (pure unit) (parseType traitEnv) (S.fnReturn expected)
    unify sp actual required

iteratorSignature :: Env -> QualName -> S.FunctionDecl Span -> TC ()
iteratorSignature env q fn = case parentImpl (index env) q of
  Just (_, Definition ns (S.ItemImpl _ _ _ _ _ path _) _) -> do
    let owner = env {scope = ns, opened = mempty}
        sp = S.fnAnn fn
    trait <- lookupName owner path
    forM_ (Iterator.protocol trait) $ \family -> do
      (_,types) <- goal owner path
      case (types,S.fnParams fn,Map.lookup "Self" (generics env)) of
        ([GType t],S.Param at _ _ (Just ann):_,Just witnessSelf) -> do
          parseType env ann >>= unify at t
          actual <- maybe (pure unit) (parseType env) (S.fnReturn fn)
          let check field wrap = projection env sp witnessSelf field >>= unify sp actual . wrap
          case (family,lastName q) of
            (Iterator.IntoIterator,"into_iter") -> check "IntoIter" id
            (Iterator.Iterator,n) | n `elem` ["next","last","nth","find"] -> check "Item" option
            (Iterator.Iterator,n) | n `elem` ["sum","product"] -> check "Item" id
            (Iterator.Iterator,n) | n `elem` ["any","all"] -> unify sp actual bool
            (Iterator.Iterator,"count") -> unify sp actual usize
            _ -> pure ()
        _ -> semError sp "invalid iterator receiver"
  _ -> pure ()

-- A non-generic declaration must match its trait even if the program
-- never calls the method. Polymorphic methods are checked at instantiation.
validateSignatures :: Index -> Program -> Either FrontError ()
validateSignatures table program = runTC $
  forM_ (impls table) $ \case
    (QualName owner, Definition ns (S.ItemImpl _ _ _ _ Nothing _ body) _) ->
      forM_ (fromMaybe [] body) $ \case
        S.ItemFunction _ _ _ fn _ | Nothing <- S.fnGenerics fn -> withinSource table ns $ do
          let q = QualName (owner ++ [S.identText (S.fnName fn)])
              env = (initial table) {scope = ns, declarations = progTypes program}
          checked <- functionScope env q
          signature checked q fn
        _ -> pure ()
    _ -> pure ()

-- Rigid placeholders prevent the concrete caller from retroactively
-- supplying a missing bound, e.g. f<T>(x:T,y:T)->T { x+y }. This phase
-- covers type parameters and simple operator bounds. A signature using
-- projections or const parameters still needs the concrete-instance pass.
abstractContext :: Env -> [Param] -> TC Env
abstractContext env params = do
  let opaque key = GType (TyCon (QualName ["$parameter", key]) [])
      types = Map.fromList [(n, opaque n) | n <- typeParamNames params]
      base = env {generics = types}
      add local = \case
        S.GPType {} -> pure local
        S.GPImplAnonymous _ path cs -> assume local Nothing path cs
        S.GPImplNamed _ key path cs -> assume local (Just (S.identText key)) path cs
        _ -> outside unknownSpan "abstract associated, negative or constant bound"
      assume local key path constraints = do
        target <- canonical <$> lookupName local path
        when (Function.bare target /= Nothing) (semError (S.pathAnn path) ("E0006: trait not found " <> nameText target))
        unless (builtinTrait target && lastName target `notElem` ["Index", "IndexView", "HashStateTrait"])
          (outside (S.pathAnn path) "abstract trait signature")
        fact@(_,args) <- goal local path
        selected <- case Function.mode target of
          Just mode | [GType t, GType inputs] <- args -> do
            explicit <- functionResult local (fromMaybe [] constraints)
            let opaqueOutput = TyCon (QualName ["$parameter", fromMaybe (nameText target <> genericName args) key <> "::Output"]) []
            pure (Function.witness (Function.Bound mode t inputs (fromMaybe opaqueOutput explicit)))
          Just _ -> semError (S.pathAnn path) "a function trait requires a callable and its argument tuple"
          Nothing | Nothing <- constraints -> pure (GImpl target [])
          Nothing -> outside (S.pathAnn path) "abstract associated item constraint"
        let named = maybe (generics local) (\k -> Map.insert k selected (generics local)) key
        pure (rememberFunction local selected) {generics = named, assumptions = fact : assumptions local}
  foldM add base params

-- | Complete constraints after inference. The stored key contains the impl's
-- own arguments, followed by the method's, including named impl witnesses.
complete :: Program -> Env -> QualName -> S.Item Span -> TC (Env, [GenericArgC])
complete program env q item = do
  let sp = S.itemAnn item
      params = paramsOf item
  (local, inherited) <- case parentImpl (index env) q of
    Nothing -> pure (env, [])
    Just (_, Definition ns owner _) -> do
      let parentParams = paramsOf owner
      impl <- foldM (witness program []) env {scope = ns} parentParams
      values <- valuesFor sp impl parentParams
      function <- functionScope impl {scope = scope env} q
      pure (function, values)
  context <- foldM (witness program []) local params
  case item of
    S.ItemFunction _ _ _ fn _ -> signature context q fn
    _ -> pure ()
  own <- valuesFor sp context params
  pure (context, inherited <> own)

-- | Receiver syntax requires a trait in scope. Static calls instead name
-- the trait explicitly. Probe the whole signature, including all arguments,
-- so a mismatch cannot contaminate the next candidate.
dispatch :: Env -> Span -> QualName -> Bool -> (QualName -> Definition -> TC Expr) -> TC Expr -> TC Expr
dispatch env sp wanted method apply fallback = do
  let table = index env
      name = lastName wanted
      owner = QualName (itemScope wanted)
      candidate (QualName ns, Definition scope' (S.ItemImpl _ _ _ _ _ trait _) _)
        | let member = QualName (ns ++ [name])
        , Just def@(Definition _ (S.ItemFunction _ _ _ fn _) _) <- Map.lookup member (items table) = do
          target <- liftEither (resolve table scope' sp (S.pathIdents trait))
          let receiver = case S.fnParams fn of
                S.Param _ _ i _ : _ -> S.identText i == "self"
                _ -> False
              eligible = if method then receiver && visible target else canonical owner == canonical target
          -- Clone also has a blanket Copy impl and generated candidates.
          -- Select from all of them in the ordinary obligation solver.
          pure (if eligible && canonical target /= Clone.owner then Just (apply member def) else Nothing)
      candidate _ = pure Nothing
      visible target =
        let imports = [lastName key | key <- Map.keys (aliases table), itemScope key == scope env]
            names = lastName target : imports
            -- A visible impl (including an impl alias) opens its trait for
            -- method lookup. It does not pin a receiver call to a specific
            -- instantiation. Explicit Alias::method calls still bind it.
            opens seen name'
              | name' == target = True
              | Set.member name' seen = False
              | otherwise = case Map.lookup name' (items table) of
                  Just (Definition ns (S.ItemImpl _ _ _ _ _ trait _) _) ->
                    resolve table ns sp (S.pathIdents trait) == Right target
                  Just (Definition ns (S.ItemImplAlias _ _ _ _ _ path) _) ->
                    either (const False) (opens (Set.insert name' seen)) (resolve table ns sp (S.pathIdents path))
                  _ -> False
            openedTrait path = either (const False) (opens Set.empty) (resolve table (scope env) sp path)
            localImpl (key,Definition ns item _) = ns == scope env && case item of
              S.ItemImplAlias {} -> opens Set.empty key
              S.ItemImpl {} -> itemScope key == ns && opens Set.empty key
              _ -> False
         in Iterator.protocol target /= Nothing || any (openedTrait . pure) names ||
            any openedTrait (Map.elems (opened env)) || any localImpl (Map.toList (items table))
  attempts <- catMaybes <$> traverse candidate (impls table)
  results <- traverse probe attempts
  case [commit | Right commit <- results] of
    [commit] -> commit
    [] -> case [e | Left e <- results] of
      e : _ -> fallback `catchError` \failure -> throwError (if unsupported failure then e else failure)
      _ | method, any (\(QualName ns,_) -> Map.member (QualName (ns <> [name])) (items table)) (impls table) ->
            fallback `catchError` \issue -> case issue of
              FrontError "FE-SEM-0" site detail | "unresolved call " `T.isPrefixOf` detail ->
                semError site ("E0002: method " <> name <> " requires a visible trait")
              _ -> throwError issue
        | otherwise -> fallback
    _ -> semError sp ("ambiguous method " <> name)

-- A parameter type can project an associated type from an omitted impl
-- argument. Resolve that witness using constraints from earlier parameters.
parameterType :: Env -> Env -> QualName -> S.Item Span -> S.Expr Span -> TC Ty
parameterType local raw q item annotation =
  parseType local annotation `catchError` \err ->
    if unsupported err && any unresolved (instanceParams (index raw) q item)
      then do
        (resolved, _) <- complete (programFor raw) raw q item
        parseType resolved annotation
      else throwError err
  where
    unresolved (S.GPImplNamed _ n _ _) = Map.notMember (S.identText n) (generics raw)
    unresolved _ = False
