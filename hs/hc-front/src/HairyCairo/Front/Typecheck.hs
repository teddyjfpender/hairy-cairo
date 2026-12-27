-- | Resolve names and trait witnesses, infer types across each body, and
-- produce monomorphic Core for a requested function instance.
module HairyCairo.Front.Typecheck (checkFunction, checkInstance, validateGenericBodies) where

import Control.Applicative ((<|>))
import Control.Monad.Except (catchError, throwError)
import Control.Monad (foldM, forM, forM_, unless, void, when, zipWithM)
import Data.ByteString qualified as BS
import Data.Char (isLower)
import Data.List (findIndex, nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, listToMaybe)
import Data.Set qualified as Set
import Data.Text qualified as Text
import Data.Text.Encoding qualified as Utf8
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal (children, descendants)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Library (helpers, helperName)
import HairyCairo.Front.Parser qualified as Parser
import HairyCairo.Front.Resolve
import HairyCairo.Front.Resolve.Source (generatedLoopPaths)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Syntax.Literal (decodeString)
import HairyCairo.Front.Typecheck.Builtin
import HairyCairo.Front.Typecheck.Builtin.Signature qualified as Signature
import HairyCairo.Front.Typecheck.Callable qualified as Callable
import HairyCairo.Front.Typecheck.Clone qualified as Clone
import HairyCairo.Front.Typecheck.Closure qualified as Closure
import HairyCairo.Front.Typecheck.Combinator qualified as Combinator
import HairyCairo.Front.Typecheck.Deref qualified as Deref
import HairyCairo.Front.Typecheck.Fields qualified as Fields
import HairyCairo.Front.Typecheck.Ownership qualified as Ownership
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Identity qualified as Identity
import HairyCairo.Front.Typecheck.Iterator qualified as Iterator
import HairyCairo.Front.Typecheck.Lint (checkField, checkIgnored, checkLayout)
import HairyCairo.Front.Typecheck.Match qualified as Match
import HairyCairo.Front.Typecheck.Nopanic qualified as Nopanic
import HairyCairo.Front.Typecheck.Operator qualified as Operator
import HairyCairo.Front.Typecheck.Order qualified as Order
import HairyCairo.Front.Typecheck.Pattern
import HairyCairo.Front.Typecheck.Projection qualified as Projection
import HairyCairo.Front.Typecheck.Range qualified as Range
import HairyCairo.Front.Typecheck.Storage qualified as Storage
import HairyCairo.Front.Typecheck.Traits qualified as Traits
import HairyCairo.Front.Types

checkFunction :: Index -> Program -> QualName -> [GenericArgC] -> Either FrontError FnDecl
checkFunction table prog q args = fst . fst <$> checkInstance table prog q args

-- Include private closure functions, which share inference with their owner
-- and are closed only once the whole enclosing function has been checked.
-- The second part of the result has the warnings.
checkInstance :: Index -> Program -> QualName -> [GenericArgC] -> Either FrontError ((FnDecl,[FnDecl]),[FrontError])
checkInstance table prog q args = runTCWarned $ do
  setClosureOwner (instantiate q args)
  Definition ns item _ <- maybe (semError unknownSpan ("unknown function " <> nameText q)) pure (Map.lookup q (items table))
  case item of
    S.ItemFunction sp attrs _ fn body -> withinSource table ns $ do
      policy <- inlinePolicy attrs fn
      let names = argumentNames (Traits.instanceParams table q item)
          env = (initial table) {declarations = progTypes prog, scope = ns, generics = Map.fromList (zip names args),
                                 activeFeatures = enabledFeatures table ns attrs}
      unless (length args == length names) (semError sp ("incorrect generic arguments for " <> nameText q))
      (base, _) <- Traits.complete prog env q item
      (ps, ret, e) <- checkBody prog base fn body
      let outer = instantiate q args
          paths = Map.map (nameText outer <>) (generatedLoopPaths body)
      top <- checked paths base sp outer (S.fnNoPanic fn) policy ps ret e
      nested <- localFunctions >>= traverse (\cl ->
        checked paths base (closureSite cl) (closureName cl) False InlineDefault
          (Closure.arguments cl) (closureOutput cl) (closureBody cl))
      pure (top,nested)
    _ -> semError (S.itemAnn item) ("expected a user function " <> nameText q)
  where
    checked paths env sp name noPanic policy ps ret e = do
      let linear t = not (copyable prog t && droppable prog t)
      staged <- Clone.materialize env prog e
      closed <- Fields.separate prog linear ps staged >>= finish env prog
      Ownership.validateConcrete env prog ps closed
      ret' <- close sp ret
      ps' <- traverse (\(Param v t r) -> Param v <$> close sp t <*> pure r) ps
      checkLayout prog sp ret'
      forM_ ps' $ \(Param _ t _) -> checkLayout prog sp t
      let labels = Map.fromList [(s,path) | Expr _ s (ELoop _) <- descendants closed, Just path <- [Map.lookup s paths]]
      pure (FnDecl name [] [] ps' [] labels ret' [] noPanic policy closed)

-- Check what the declaration itself guarantees, independently of any
-- concrete invocation. Terms outside the abstract pass are deferred to
-- checkFunction, which must still check every reachable instance. The result
-- has the warnings of these bodies.
validateGenericBodies :: Index -> Program -> Either FrontError [FrontError]
validateGenericBodies table prog = fmap concat $ forM (Map.toList (items table)) $ \case
  (q, Definition ns item@(S.ItemFunction _ attrs _ fn body) _) | take 1 ns /= ["core"] -> withinSource table ns $ do
      _ <- runTC (inlinePolicy attrs fn)
      let params = Traits.instanceParams table q item
          check = runTCWarned $ do
            let env = (initial table) {declarations = progTypes prog, scope = ns}
            abstract <- Traits.abstractContext env {abstractBody = True} params
            local <- Traits.functionScope abstract q
            (ps,_,e) <- checkBody prog local fn body
            Ownership.validateAbstract local prog ps e
            nested <- localFunctions
            forM_ nested $ \cl -> Ownership.validateAbstract local prog (Closure.arguments cl) (closureBody cl)
      if null (typeParamNames params) then pure [] else case check of
        Left err | unsupported err -> pure []
        _ -> snd <$> check
  -- Module constants must satisfy the static rules even if no
  -- reachable function reads them. Impl members have a separate generic scope.
  (q, Definition ns (S.ItemConst sp attrs _ _ ann raw) _)
      | take 1 ns /= ["core"], itemScope q == ns ->
    withinSource table ns $ fmap snd $ runTCWarned $ do
      let env = (initial table) {scope = ns, declarations = progTypes prog, expanding = [q],
                                 activeFeatures = enabledFeatures table ns attrs}
      _ <- constantInitializer env sp ann raw
      resolveDeferred
      defaultNumbers
      checkObligations prog env
  (q, Definition ns item _) | take 1 ns /= ["core"], Map.member q (progTypes prog) ->
    withinSource table ns $ fmap snd $ runTCWarned $ do
      let env = (initial table) {declarations = progTypes prog, scope = ns}
      Clone.validateDerive env prog (S.itemAnn item) q
  _ -> pure []

checkBody :: Program -> Env -> S.FunctionDecl Span -> S.Block Span -> TC ([Param], Ty, Expr)
checkBody prog base fn body = do
  let sp = S.fnAnn fn
      ids = [S.identText i | S.Param _ _ i _ <- S.fnParams fn]
      S.Block blockSite statements = body
      resultSite = case reverse statements of
        S.SExpr _ _ value False : _ -> S.exprAnn value
        _ -> blockSite
  ret <- maybe (pure unit) (parseType base) (S.fnReturn fn)
  unless (length (nub ids) == length ids) (semError sp "duplicate parameter")
  let bodyEnv = base {returnType = ret, declaredNopanic = S.fnNoPanic fn, inConstant = S.fnConst fn}
  (env', ps) <- foldM addArg (bodyEnv, []) (S.fnParams fn)
  e <- block env' body
  unify resultSite (exprTy e) ret
  nested <- localFunctions
  let nodes = concatMap descendants (e : map closureBody nested)
      called = Set.fromList [q | Expr _ _ (ECall (CallFn q _) _) <- nodes]
  Clone.constrainViews nodes
  resolveDeferred
  defaultNumbers
  -- The corelib requires +Felt252DictValue<T> for Felt252DictDefault.
  -- The destination of Default::default() is usually inferred from its
  -- enclosing expression. Check the witness after unification, including
  -- in an unused generic body or a dictionary returned without cleanup.
  forM_ [(s,ty) | Expr ty s (EIntrinsic "default" [] []) <- nodes] $ \(s,ty) ->
    walk ty >>= \case
      App "Felt252Dict" value -> require s "Felt252DictValue" [value]
      _ -> pure ()
  mapM_ (Ownership.validateCaptures env' prog called) nested
  mapM_ (checkCopied prog env') (e : map closureBody nested)
  checkObligations prog env'
  pure (ps, ret, e)
  where
    addArg (env, ps) (S.Param s mods i ann) = do
      t <- maybe (semError s "missing parameter type") (parseType env) ann
      let ref = S.ModRef `elem` mods
      (env', v) <- bindFresh env (S.identText i) t (ref || S.ModMut `elem` mods)
      pure (env', ps <> [Param v t ref])

-- | A member behind a snapshot. Through edition 2024_07 it is a snapshot itself.
-- Since 2025_12 it has the type that the struct declares, so it has to be Copy
-- unless a snapshot of it is taken at once. 'checkCopied' looks at that.
member :: Env -> Expr -> Expr -> TC Expr
member env owner field
  | moduleEdition (index env) (scope env) == "2025_12" = walk (exprTy owner) >>= peelField field
  | otherwise = pure field
  where
    peelField x (TySnapshot inner) = walk (exprTy x) >>= \case
      TySnapshot t -> peelField (Expr t (exprSpan x) (EDesnap x)) inner
      _ -> pure x
    peelField x _ = pure x

-- | Refuse a member that is taken out of a snapshot and cannot be copied.
checkCopied :: Program -> Env -> Expr -> TC ()
checkCopied prog env = go
  where
    go e = case exprKind e of
      ESnapshot x -> below x
      EIntrinsic op _ xs | op `elem` ["eq","ne"] -> mapM_ below xs
      EDesnap x@(Expr _ _ (EMember _ _)) -> do
        t <- close (exprSpan e) (exprTy e)
        _ <- Traits.selectImpl prog env (exprSpan e) "Copy" [t] `catchError` \_ -> semError (exprSpan e)
          ("E3003: this member is behind a snapshot, and " <> tyName t
            <> " has no Copy. Write @ in front of it to read it, or clone it")
        go x
      _ -> mapM_ go (children e)
    below e = case exprKind e of
      EDesnap x -> below x
      _ -> go e

checkObligations :: Program -> Env -> TC ()
checkObligations prog env = obligations >>= mapM_ (\case
  Obligation s trait ts -> do
    _ <- Traits.selectImpl prog env s trait ts
    pure ()
  ConstEquality s args -> Operator.checkConstantEquality env s args)

constantInitializer :: Env -> Span -> S.Expr Span -> S.Expr Span -> TC (Ty, Expr)
constantInitializer env sp ann raw = do
  t <- parseType env ann
  value <- expression env {inConstant = True} raw
  unify sp (exprTy value) t
  pure (t, value)

inlinePolicy :: [S.Attribute Span] -> S.FunctionDecl Span -> TC InlinePolicy
inlinePolicy attrs fn = case [a | a <- attrs, S.pathIdents (S.attrPath a) == ["inline"]] of
  [] -> pure InlineDefault
  [a] -> case S.attrArgs a of
    Nothing -> pure InlineHint
    Just [] -> pure InlineHint
    Just [S.Arg _ [] (S.ArgUnnamed (S.EPath p))]
      | S.pathIdents p == ["always"] -> do
          let witness S.GPImplNamed {} = True
              witness S.GPImplAnonymous {} = True
              witness _ = False
          when (any (any witness) (S.fnGenerics fn))
            (semError (S.attrAnn a) "E2143: inline(always) cannot be used with impl generic parameters")
          pure InlineAlways
      | S.pathIdents p == ["never"] -> pure InlineNever
    _ -> semError (S.attrAnn a) "E2140: unsupported inline arguments"
  _ : duplicate : _ -> semError (S.attrAnn duplicate) "E2141: redundant inline attribute"

-- | Substitute solved inference variables everywhere, including the generic
-- arguments recorded at calls. No defaulting occurs during code generation.
finish :: Env -> Program -> Expr -> TC Expr
finish env prog (Expr ty s kind) = do
  t <- close s ty
  checkLayout prog s t
  let rec = finish env prog
      args = mapArgsM (close s)
  e <- case kind of
    ELet p a b -> ELet p <$> rec a <*> rec b
    ESeq a b -> ESeq <$> rec a <*> rec b
    ECall callee xs -> do
      dst <- case callee of
        CallFn n as -> CallFn n <$> args as
        CallCoupon n as -> CallCoupon n <$> args as
        CallExtern n as -> CallExtern n <$> args as
        CallImplVar {} -> semError s "unresolved impl"
      case dst of
        CallExtern n as | lastName n `elem` ["coupon_buy", "coupon_refund"] ->
          case as of
            [GType (Coupon _ _)] -> pure ()
            _ -> semError s ("E2041: " <> lastName n <> " requires a function coupon")
        _ -> pure ()
      ECall dst <$> traverse rec xs
    EIntrinsic op _ [] | op `elem` ["identity_zero","identity_one"] -> do
      proof <- Traits.selectImpl prog env s (if op == "identity_zero" then "Zero" else "One") [t]
      Identity.materialize s t op proof
    EIntrinsic op [GType a] [x] | Just n <- Text.stripPrefix "identity_" op -> do
      target <- close s a
      proof <- Traits.selectImpl prog env s (if "zero" `Text.isSuffixOf` n then "Zero" else "One") [target]
      input <- rec x
      Identity.predicate s target n input proof
    EIntrinsic op [] xs | Just method <- Text.stripPrefix "overload_" op -> do
      inputs <- traverse rec xs
      Traits.selectOverload prog env s method inputs t
    -- Resolve both operations on the same inferred FromIterator receiver.
    -- No adapter or collection conversion is left in the emitted loop.
    EIntrinsic "collect_new" [] [] -> case t of
      App "Array" _ -> pure (EIntrinsic "array_new" [] [])
      Named "ByteArray" -> pure (EIntrinsic "default" [] [])
      _ -> semError s ("unsupported collection " <> tyName t)
    EIntrinsic "collect_append" [] [buffer,item] -> do
      dest <- rec buffer
      input <- rec item
      case exprTy dest of
        App "Array" _ -> pure (EIntrinsic "array_append" [] [dest,input])
        Named "ByteArray" -> pure (ECall (CallFn (helperName "append_byte") []) [dest,input])
        _ -> semError s ("unsupported collection " <> tyName (exprTy dest))
    EIntrinsic op [GType value] xs | Just method <- Text.stripPrefix "starknet_store_" op -> do
      target <- close s value
      inputs <- traverse rec xs
      Storage.materialize env s method target inputs
    -- The method's length is a usize. A proven, nonzero in-range literal
    -- can enter the internal bounded implementation without a downcast.
    EIntrinsic "append_word" _ [dest,word,Expr _ at (ELit n)] | 1 <= n, n <= 31 -> do
      args' <- traverse rec [dest,word]
      pure (ECall (CallFn (helperName "append_word_ex") []) (args' <> [Expr (bounded 1 31) at (ELit n)]))
    EIntrinsic op _ xs | op `elem` helpers -> ECall (CallFn (helperName op) []) <$> traverse rec xs
    EIntrinsic op as xs -> EIntrinsic op <$> args as <*> traverse rec xs
    EConstruct n xs -> EConstruct n <$> traverse rec xs
    ETuple xs -> ETuple <$> traverse rec xs
    EEnumVariant n i a -> EEnumVariant n i <$> rec a
    EMember a i -> (\x -> EMember x i) <$> rec a
    EMatch a arms -> EMatch <$> rec a <*> traverse (\(MatchArmC p b) -> MatchArmC p <$> rec b) arms
    EIf c a b -> EIf <$> rec c <*> rec a <*> rec b
    ELoop b -> ELoop <$> rec b
    EBreak x -> EBreak <$> traverse rec x
    EReturn x -> EReturn <$> rec x
    EAssign v x -> EAssign v <$> rec x
    ESnapshot x -> exprKind . snapshotOf <$> rec x
    EDesnap x -> do
      a <- rec x
      pure (EDesnap a)
    EPanic x -> EPanic <$> rec x
    _ -> pure kind
  pure (Projection.readField prog (Expr t s e))

empty :: Span -> Expr
empty s = Expr unit s (ETuple [])

letExpr :: Span -> Pattern -> Expr -> Expr -> Expr
letExpr s p val body = Expr (exprTy body) s (ELet p val body)

seqExpr :: Span -> Expr -> Expr -> Expr
seqExpr s a b = Expr (if exprTy a == never then never else exprTy b) s (ESeq a b)

choose :: Span -> Expr -> Expr -> Expr -> TC Expr
choose sp cond yes no = do
  unify sp (exprTy cond) bool
  t <- common sp [yes, no]
  pure (Expr t sp (EIf cond yes no))

common :: Span -> [Expr] -> TC Ty
common s es = case filter (/= never) (map exprTy es) of
  [] -> pure never
  t : ts -> mapM_ (unify s t) ts >> pure t

-- Implicit else branches participate in type checking even if a let
-- pattern always matches. After pattern compilation such a branch is
-- absent from Core, so detect control flow separately from the type.
--
-- Return the expression without its dead parts if no path continues after
-- it. The caller still checks the types of the dead statements.
checkFollowing :: Env -> Expr -> [S.Statement Span] -> TC (Maybe Expr)
checkFollowing _ _ [] = pure Nothing
checkFollowing env val (next : _) = case leaves val of
  Nothing -> pure Nothing
  end -> end <$ warn env (foldr const unknownSpan next) "unreachable code"
  where
    leaves x | exprTy x == never = Just x
    leaves x = case exprKind x of
      ELet p a b -> leaves a <|> (stop x . ELet p a <$> leaves b)
      ESeq a b -> leaves a <|> (stop x . ESeq a <$> leaves b)
      EMatch a arms -> leaves a <|> (stop x . EMatch a <$> traverse arm arms)
      EIf c a b -> leaves c <|> (stop x <$> (EIf c <$> leaves a <*> leaves b))
      _ -> Nothing
    stop x kind = x {exprTy = never, exprKind = kind}
    arm (MatchArmC p b) = MatchArmC p <$> leaves b

block :: Env -> S.Block Span -> TC Expr
block e (S.Block sp statements) = go e statements
  where
    closureTarget s = \case
      S.PPath p | [name] <- S.pathIdents p -> pure (Just name)
      S.PIdentifier _ _ name -> pure (Just (S.identText name))
      S.PUnderscore _ -> pure Nothing
      _ -> semError s "invalid closure binding"
    -- Nothing after a jump runs, but its types must still be right.
    leaving env node rest = do
      end <- checkFollowing env node rest
      node <$ when (isJust end) (void (go env rest))
    go _ [] = pure (empty sp)
    go env (st : rest) = case st of
      S.SLet s _ pat Nothing (S.EClosure at ps ret _ body) Nothing -> do
        cl <- Closure.define expression env at ps ret body
        target <- closureTarget s pat
        Closure.bind env s target cl (\local -> go local rest)
      S.SLet s _ pat Nothing (S.EPath p) Nothing | Just cl <- Closure.resolve env p -> do
        copy <- Closure.alias s cl
        target <- closureTarget s pat
        Closure.bind env s target copy (\local -> go local rest)
      S.SLet s _ pat ann raw fallback -> do
        val <- expression env raw
        end <- checkFollowing env val rest
        t <- maybe (pure (exprTy val)) (parseType env) ann
        unify (S.exprAnn raw) (exprTy val) t
        (env', p) <- bindPattern env t pat
        body <- go env' rest
        case fallback of
          _ | Just gone <- end -> pure gone
          Nothing -> do
            unless (irrefutable p) (semError s "refutable let pattern")
            pure (letExpr s p val body)
          Just f -> do
            alt <- block env f
            unless (exprTy alt == never) (semError s "let-else must diverge")
            Match.compileMatch env s (exprTy body) val
              [Match.Arm (Just s) [MatchArmC p body], Match.Arm (Just s) [MatchArmC PWild alt]]
      S.SExpr s _ raw semi -> do
        val <- expression env raw
        end <- checkFollowing env val rest
        if null rest && not semi
          then pure val
          else do
            checkIgnored env raw val
            body <- go env rest
            pure (fromMaybe (seqExpr s val body) end)
      S.SContinue s _ -> do
        unless (isJust (loopType env)) (semError s "continue outside a loop")
        let node = Expr never s EContinue
        leaving env node rest
      S.SBreak s _ x -> do
        ty <- maybe (semError s "break outside a loop") pure (loopType env)
        val <- traverse (expression env) x
        unify (maybe s S.exprAnn x) (maybe unit exprTy val) ty
        let node = Expr never s (EBreak val)
        leaving env node rest
      S.SReturn s _ x -> do
        val <- maybe (pure (empty s)) (expression env) x
        unify (maybe s S.exprAnn x) (exprTy val) (returnType env)
        let node = Expr never s (EReturn val)
        leaving env node rest
      S.SItem s item -> case item of
        S.ItemUse _ _ _ _ path -> go env {opened = Map.fromList [(n,q) | (Just n,q) <- importPaths path] <> opened env} rest
        S.ItemConst _ _ _ i ann value -> do
          (t, val) <- constantInitializer env s ann value
          (env', v) <- bindFresh env (S.identText i) t False
          letExpr s (PBind v) val <$> go env' rest
        S.ItemTypeAlias _ _ _ i Nothing ty -> do
          t <- parseType env ty
          go env {generics = Map.insert (S.identText i) (GType t) (generics env)} rest
        _ -> outside s "local item"

expression :: Env -> S.Expr Span -> TC Expr
expression env raw = case raw of
  S.EPath path -> ident env path
  S.ELiteral _ text -> numeric False text 1
  S.EShortString _ text -> numeric True text 1
  S.EString _ text -> do
    str <- withSpan s (decodeString text)
    let bytes = Utf8.encodeUtf8 str
        words31 b | BS.length b < 31 = ([], b)
                  | otherwise = let (xs, end) = words31 (BS.drop 31 b) in (BS.take 31 b : xs, end)
        (ws, remBytes) = words31 bytes
        wordTy = Named "bytes31"
        -- These complete words are packed by the ByteArray syntax itself.
        -- They are not source literals of the otherwise opaque bytes31 type.
        full = [Expr wordTy s (ELit (shortStringBytes w)) | w <- ws]
    pending <- number s felt (shortStringBytes remBytes)
    size <- number s (bounded 0 30) (toInteger (BS.length remBytes))
    target <- stringLiteral s
    pure (Expr target s (EConstruct (QualName ["ByteArray"]) [intrinsic s "array_init" (array wordTy) full, pending, size]))
  S.EFalse _ -> pure (truth False)
  S.ETrue _ -> pure (truth True)
  S.EParenthesized _ x -> rec x
  S.EUnary _ S.UMinus (S.ELiteral _ text) -> numeric False text (-1)
  S.EUnary _ op x -> do
    a <- rec x
    case op of
      S.UAt -> pure (borrow a)
      S.UDesnap -> do
        t <- freshType
        unify s (exprTy a) (TySnapshot t)
        require s "Copy" [t]
        pure (Expr t s (EDesnap a))
      S.URef -> outside s "reference expression"
      _ -> Operator.unary env s op a
  S.EBinary _ lhs S.BDot (S.EFunctionCall _ path args) -> do
    receiver <- rec lhs
    let name = lastName (QualName (S.pathIdents path))
    Deref.implicit env s name receiver (\x -> call env s (Just x) path args)
  S.EBinary _ lhs S.BDot (S.EPath path) -> do
    receiver <- rec lhs
    let n = lastName (QualName (S.pathIdents path))
    Deref.implicit env s "field" receiver $ \x -> do
      fs <- productFields env s (exprTy x)
      case findIndex ((== n) . fst) fs of
        Nothing -> Storage.project env s x n
        Just i -> do
          checkField env s (exprTy x) n
          member env x (Expr (snd (fs !! i)) s (EMember x i))
  -- The members of a tuple have their positions as names, as in pair.0. The
  -- name is compared as text, so 00, 0x0 and 0_u8 name no member.
  S.EBinary _ lhs S.BDot (S.ELiteral _ n) -> do
    receiver <- rec lhs
    Deref.implicit env s "field" receiver $ \x -> do
      t <- walk (exprTy x)
      let isTuple = \case TyTuple _ -> True; TySnapshot inner -> isTuple inner; _ -> False
      unless (isTuple t) (semError s ("expected a tuple, found " <> tyName t))
      fs <- productFields env s t
      case findIndex ((== n) . fst) fs of
        Nothing -> semError s ("no member " <> n <> " in " <> tyName t)
        Just i -> member env x (Expr (snd (fs !! i)) s (EMember x i))
  S.EBinary _ lhs op rhs -> do
    a <- rec lhs
    b <- rec rhs
    case op of
      S.BEq -> Projection.assign env s a b Nothing
      S.BAndAnd -> choose s a b (truth False)
      S.BOrOr -> choose s a (truth True) b
      S.BDotDot -> Range.value s False a b
      S.BDotDotEq -> Range.value s True a b
      _ -> Operator.binary env s op a b
  S.ETuple _ xs -> do
    es <- traverse rec xs
    Order.product env s (TyTuple (map exprTy es)) xs es
  S.EFunctionCall _ path args -> call env s Nothing path args
  S.EStructCtor _ path args -> construct env s path args
  S.EBlock body -> block env body
  S.EMatch _ value arms -> do
    x <- rec value
    groups <- forM arms $ \(S.MatchArm at pats body) -> do
      alternatives <- bindAlternatives env (exprTy x) pats
      cases <- forM alternatives $ \(env', p) -> MatchArmC p <$> expression env' body
      pure (Match.Arm (Just at) cases)
    t <- common s [b | Match.Arm _ cases <- groups, MatchArmC _ b <- cases]
    Match.compileMatch env s t x groups
  S.EIf node -> ifExpr env node
  S.ELoop _ body -> do
    t <- freshType
    e <- block env {loopType = Just t} body
    unify s (exprTy e) unit
    pure (Expr t s (ELoop e))
  S.EWhile _ cs body -> do
    when (length cs > 1) (semError s "chained while conditions are unsupported in this Cairo edition")
    let env' = env {loopType = Just unit}
    (branch, _) <- conditions env' s cs (\e -> block e body) (Expr never s (EBreak Nothing))
    unify s (exprTy branch) unit
    pure (Expr unit s (ELoop branch))
  S.EFor _ pat iterable body -> forExpr env s pat iterable body
  S.EClosure at ps ret _ body -> Closure.valueOf at <$> Closure.define expression env at ps ret body
  S.EErrorPropagate _ x -> rec x >>= propagate env s
  S.EIndexed _ a k -> do
    xs <- rec a
    i <- rec k
    Deref.implicit env s "index" xs (\x -> Operator.indexValue env s x i)
  S.EInlineMacro _ path (S.TTNode _ _ ts) | S.pathIdents path == ["array"] -> do
    args <- syntax (Parser.parseArgTokensFor (indexTarget (index env)) (concatMap Parser.treeTokens ts))
    es <- traverse (arg env) args
    t <- freshType
    forM_ es (unify s t . exprTy)
    pure (intrinsic s "array_init" (array t) es)
  S.EInlineMacro _ path _ -> outside s ("macro " <> nameText (QualName (S.pathIdents path)))
  S.EFixedSizeArray _ xs count -> do
    es <- traverse rec xs
    case (es, count) of
      (_, Nothing) -> do
        t <- if null es then freshType else common s es
        Order.product env s (TyFixedArray t (toInteger (length es))) xs es
      ([one], Just size) -> do
        n <- constInteger env size
        when (n <= 0) (semError s "E3013: repeated element size must be greater than zero")
        when (n > 32767) (outside s "fixed array size")
        -- Cairo evaluates the initializer once. Repeating the expression
        -- itself would also repeat calls, ref writes and gas withdrawals.
        let t = exprTy one
            arr = TyFixedArray t n
        if n == 1 then pure (Expr arr s (ETuple [one])) else do
          require s "Copy" [t]
          v <- newVar
          let values = replicate (fromInteger n) (Expr t s (EVar v))
          pure (Expr arr s (ELet (PBind v) one (Expr arr s (ETuple values))))
      _ -> semError s "invalid fixed-size array"
  S.EUnderscore _ -> semError s "unexpected placeholder"
  where
    s = S.exprAnn raw
    rec = expression env
    numeric short text sign = do
      (n, suffix) <- literal s short text
      t <- maybe freshType (\name -> ctor s name []) suffix
      number s t (sign * n)
    truth b = variant bool (if b then 1 else 0) (empty s) s

ident :: Env -> S.Path Span -> TC Expr
ident env path = do
  let sp = S.pathAnn path
  q <- lookupName env path
  let n = lastName q
      local = case S.pathIdents path of [one] -> Map.lookup one (locals env); _ -> Nothing
  case local of
    Just (Binding v t _) -> pure (Expr t sp (EVar v))
    Nothing | Just cl <- Closure.resolve env path -> Closure.valueOf sp <$> Closure.alias sp cl
    Nothing -> case Map.lookup q (items (index env)) of
      Just (Definition ns (S.ItemConst _ _ _ _ ann raw) _) -> do
        when (q `elem` expanding env) (semError sp "recursive constant")
        let env' = env {scope = ns, expanding = q : expanding env, locals = mempty, generics = mempty}
        snd <$> constantInitializer env' sp ann raw
      _ | lastName (QualName (itemScope q)) == "stark_curve", n == "GEN_X" ->
            number sp felt 0x1ef15c18599971b7beced415a40f0c7deacfd9b0d1819e03d723d8bc943cfca
        | lastName (QualName (itemScope q)) == "stark_curve", n == "GEN_Y" ->
            number sp felt 0x5668060aa49730b7be4801df46ec62de53ecd11abe43a32873000c36e8dc1f
        | Just (GConst (ConstInt k)) <- Map.lookup n (generics env) -> freshType >>= \t -> number sp t k
        | n `elem` ["MAX", "MIN"], lastName (QualName (itemScope q)) == "Bounded" -> do
            t <- freshType
            pure (intrinsic sp n t [])
        | otherwise -> constructor env path >>= \case
            Just (ty, i, payload) -> unify sp payload unit >> pure (variant ty i (empty sp) sp)
            Nothing -> semError sp ("unresolved identifier " <> nameText q)

arg :: Env -> S.Arg Span -> TC Expr
arg env (S.Arg sp mods clause) = do
  val <- case clause of
    S.ArgUnnamed e -> expression env e
    S.ArgNamed _ _ e -> expression env e
    S.ArgFieldInitShorthand _ n -> ident env (S.Path sp False [S.Segment sp n Nothing])
  if S.ModRef `elem` mods then mutableRef env val else pure val

call :: Env -> Span -> Maybe Expr -> S.Path Span -> [S.Arg Span] -> TC Expr
call env sp receiver path supplied = do
  -- Only an immutable final named argument has the special role. In a
  -- crate without the feature, __coupon__ is an ordinary argument name.
  let namedTicket = \case
        S.ArgNamed _ i _ -> S.identText i == "__coupon__"
        S.ArgFieldInitShorthand _ i -> S.identText i == "__coupon__"
        _ -> False
  (raw,ticket) <- case reverse supplied of
    a@(S.Arg pos mods clause) : rest
      | namedTicket clause && couponsEnabled (index env) (scope env) -> do
          unless (null mods) (semError pos "E2166: The __coupon__ argument cannot have modifiers.")
          pure (reverse rest, Just a)
    _ -> pure (supplied, Nothing)
  -- A same-named free function does not shadow a method on a receiver.
  q <- case (receiver, S.pathIdents path) of
    (Just _, [method]) -> pure (QualName [method])
    _ -> lookupName env path
  let table = index env
  forM_ receiver $ \owner -> do
    t <- walk (exprTy owner)
    let name = lastName q
    reason <- deferredReason (peel t)
    forM_ reason $ \label -> case label of
      "string literal"
        | name `elem` ["append_byte","append_word","append_word_rev"] || name == "rev" && t /= peel t ->
            unify sp (peel t) (Named "ByteArray")
        | name == "clone" -> pure ()
        | name == "rev" -> semError sp "E2311: string literal cannot construct a snapshot"
        | name `elem` ["serialize","into","try_into"] -> semError sp "E2314: type annotations needed for string literal"
      _ -> semError sp ("E2046: ambiguous method on untyped " <> label)
  combined <- Combinator.dispatch expression env sp receiver q path raw >>= \case
    Just ready -> pure (Just ready)
    Nothing -> Iterator.dispatch expression env sp receiver q path raw
  invocation <- case combined of
    Just value -> pure value
    Nothing -> do
      es <- traverse (arg env) raw
      let n = lastName q
          args = maybe es (: es) receiver
          user q' = case Map.lookup q' (items table) of
            Just def@(Definition _ S.ItemFunction{} _) -> Just def
            Just def@(Definition _ S.ItemExternFunction{} _) -> Just def
            _ -> Nothing
      let variable = case S.pathIdents path of
            [key] -> Map.lookup key (locals env)
            _ -> Nothing
      case (receiver, Closure.resolve env path) of
        (Nothing, Just closure) -> Closure.apply env sp closure raw es
        (Nothing, _) | Just (Binding v t _) <- variable ->
          Callable.local env sp (Expr t sp (EVar v)) raw es
        _ | Nothing <- receiver, Just def <- user q -> apply env sp q def path raw False args
          | Nothing <- receiver, Just operator <- Operator.explicit env sp q path raw args -> operator
          | otherwise -> do
              variantCtor <- if isJust receiver then pure Nothing else constructor env path
              case variantCtor of
                Just (ty, i, payload) -> case es of
                  [x] -> unify sp (exprTy x) payload >> pure (variant ty i x sp)
                  _ -> semError sp "expected one enum payload"
                Nothing -> do
                  let fallback
                        | isJust receiver && n `elem` ["eq","ne","lt","le","gt","ge"] =
                            semError sp ("comparison function " <> n <> " has no self parameter")
                        | otherwise = Range.dispatch env sp q (isJust receiver) path raw args >>= maybe known pure
                      known = Storage.dispatch env sp q (isJust receiver) path raw args >>= maybe standard pure
                      standard = do
                        (target,explicit,adjusted) <- Signature.arguments env sp (isJust receiver) q path raw args
                        builtinCall (isJust receiver) env sp target explicit adjusted `catchError` \err -> case err of
                            FrontError "FE-SEM-0" _ detail
                              | Nothing <- receiver, null (itemScope q), "unresolved call " `Text.isPrefixOf` detail ->
                                  semError sp ("E0006: function not found " <> n)
                              -- A qualified unresolved call can also be a missing
                              -- module. Retain the unsupported verdict for a known
                              -- package, a generic receiver or a primitive type.
                              | Nothing <- receiver, prefix:_ <- itemScope q
                              , firstSeg:_ <- S.pathSegments path
                              , S.identText (S.segName firstSeg) == prefix
                              , Just (c,_) <- Text.uncons prefix, isLower c
                              , prefix `notElem` ["core","starknet","bool","felt252","bytes31","usize"]
                              , Nothing <- integerWidth (Named prefix)
                              , Map.notMember prefix (packageRoots table)
                              , Map.notMember prefix (generics env)
                              , Map.notMember (QualName [prefix]) (declarations env)
                              , "unresolved call " `Text.isPrefixOf` detail ->
                                  semError (S.segAnn firstSeg) ("E0006: identifier not found " <> prefix)
                              | Just _ <- receiver, n `elem` ["next","skip","into_iter","slice","pop_front","pop_back","replace","as_ref"],
                                "unresolved call " `Text.isPrefixOf` detail ->
                                  semError sp ("E0002: method not found " <> n)
                            _ -> throwError err
                  let invoke = Identity.dispatch env sp q (isJust receiver) path raw args >>= \case
                        Just x -> pure (Just x)
                        Nothing -> Callable.dispatch env sp q (isJust receiver) path raw args
                  defer <- case receiver of
                    Just x | null raw, null (genericArgs path), n `elem` ["into","try_into"] ->
                      Traits.deferredCast env sp n <$> walk (exprTy x)
                    Nothing | null raw, null (genericArgs path) -> pure (Traits.deferredDefault env sp q)
                    _ -> pure False
                  -- An untyped number is printed as a number. It must not match the generic
                  -- implementations of core::fmt, such as the one of Array<T>.
                  untyped <- case args of
                    x : _ | n == "fmt", itemScope q `elem` [["core","fmt","Display"],["core","fmt","Debug"],["core","fmt","LowerHex"]] ->
                      walk (exprTy x) >>= numericHole . peel
                    _ -> pure False
                  invoke >>= \case
                    Just value -> pure value
                    Nothing | defer -> do
                      target <- freshType
                      let output = if n == "try_into" then option target else target
                      pure (intrinsic sp ("overload_" <> n) output args)
                    Nothing | untyped -> fallback
                    Nothing -> Traits.dispatch env sp q (receiver >> listToMaybe args)
                      (\name def -> apply env sp name def path raw (isJust receiver) args) fallback
  paid <- case ticket of
    Nothing -> pure invocation
    Just argument -> case exprKind invocation of
      ECall (CallFn target gs) values -> do
        token <- arg env argument
        let atToken = exprSpan token
        unify atToken (exprTy token) (coupon target gs) `catchError` \(FrontError _ _ msg) ->
          semError atToken ("E2041: unexpected coupon argument type: " <> msg)
        pure invocation {exprKind = ECall (CallCoupon target gs) (values <> [token])}
      _ -> semError sp "E2165: Coupon cannot be used with extern functions."
  when (declaredNopanic env) (Nopanic.invocation table sp q paid)
  Projection.projectCall env paid

apply :: Env -> Span -> QualName -> Definition -> S.Path Span -> [S.Arg Span] -> Bool -> [Expr] -> TC Expr
apply env sp q (Definition ns item _) path raw method args = do
  let explicit = genericArgs path
  (fn, extern) <- case item of
    S.ItemFunction _ _ _ header _ -> pure (header, False)
    S.ItemExternFunction _ _ _ header -> pure (header, True)
    _ -> semError sp "expected function"
  let ps = S.fnParams fn
  unless (length ps == length args) (semError sp ("E2030: incorrect number of arguments to " <> nameText q))
  gs <- case (extern, lastName q, explicit, args) of
    (True, "bounded_int_guarantee_verify", [], [x]) -> do
      ty <- walk (exprTy x)
      case ty of
        TyCon (QualName ["BoundedIntGuarantee"]) bounds ->
          pure (zip [S.identText i | S.GPConst _ i _ <- paramsOf item] bounds)
        _ -> semError sp "expected a bounded integer guarantee"
    (True, _, _, _) -> bindGenerics env sp (paramsOf item) explicit
    _ -> Traits.bindCall env q item path
  let local = (initial (index env))
        {scope = ns, declarations = declarations env, generics = Map.fromList gs, assumptions = assumptions env}
  localEnv <- Traits.functionScope local q
  let input (S.Param s mods name ann) x = do
        t <- maybe (semError s "missing type") (Traits.parameterType localEnv local q item) ann
        actual <- walk (exprTy x)
        isSelf <- pure (method && S.identText name == "self")
        let byRef = S.ModRef `elem` mods
            hasRef = Projection.isReference x
        case () of
          _ | byRef && (hasRef || isSelf) -> unify sp actual t >> mutableRef env x
            | byRef || hasRef -> semError sp "incorrect ref modifier"
            | isSelf, lastName q /= "deref", TySnapshot inner <- t -> case actual of
                TySnapshot _ -> unify sp actual t >> pure x
                _ -> unify sp actual inner >> pure (borrow x)
            | otherwise -> unify sp actual t >> pure x
  forM_ (zip (drop (if method then 1 else 0) ps) raw) $ \(S.Param _ _ i _, S.Arg s _ clause) -> do
    let checkName n = when (S.identText i /= S.identText n) (semError s ("expected argument " <> S.identText i))
    case clause of
      S.ArgNamed _ n _ -> checkName n
      S.ArgFieldInitShorthand _ n -> checkName n
      _ -> pure ()
  values <- zipWithM input ps args
  (resolved, concrete) <- if extern then pure (localEnv, map snd gs)
    else Traits.complete (Traits.programFor env) local q item
  t <- maybe (pure unit) (parseType resolved) (S.fnReturn fn)
  -- Direct calls, including a method named through its impl, do not go
  -- through the operator dispatcher. Check the declaration at this edge.
  when (inConstant env && take 1 ns /= ["core"] && not (S.fnConst fn)) (nonConstant sp)
  let callee = if extern then CallExtern (QualName [lastName q]) else CallFn q
      feltOp = lookup (lastName q) [("felt252_add","add"), ("felt252_sub","sub"), ("felt252_mul","mul")]
      byValue (S.Param _ mods _ _) = S.ModRef `notElem` mods
  when (extern && lastName q `elem` ["coupon_buy","coupon_refund"]) $ do
    let buy = lastName q == "coupon_buy"
        invalid = semError sp ("invalid extern signature for " <> nameText q)
    unless (all byValue ps && all null (S.fnImplicits fn)) invalid
    case concrete of
      [GType token] -> do
        unifyList sp (map exprTy values) [token | not buy]
        unify sp t (if buy then token else unit)
      _ -> invalid
  case feltOp of
    Just op | extern -> do
      -- A user-declared extern can only use the primitive after its source
      -- signature has been checked, including implicits and ref parameters.
      unless (null concrete && all byValue ps && all null (S.fnImplicits fn))
        (semError sp ("invalid extern signature for " <> nameText q))
      unifyList sp (map exprTy values) [felt, felt]
      unify sp t felt
      pure (intrinsic sp op felt values)
    _ -> pure (Expr t sp (ECall (callee concrete) values))

construct :: Env -> Span -> S.Path Span -> [S.StructArg Span] -> TC Expr
construct env sp path args = do
  ty <- typeApplication env path
  fields <- productFields env sp ty
  let named (S.StructArgSingle _ i raw) = [(i, raw)]
      named S.StructArgTail {} = []
      explicit = concatMap named args
      names = map (S.identText . fst) explicit
      allNames = map fst fields
      omitted = filter (`notElem` names) allNames
      struct = QualName [tyName ty]
  unless (length names == length (nub names) && all (`elem` allNames) names)
    (semError sp "duplicate or unknown struct member")
  base <- case dropWhile (\case S.StructArgSingle {} -> True; _ -> False) args of
    [] -> do
      unless (null omitted) (semError sp "missing struct member")
      pure Nothing
    [S.StructArgTail s raw] -> do
      when (null omitted) (semError s "base struct has no remaining fields")
      mapM_ (checkField env s ty) omitted
      pure (Just (s, raw))
    _ -> semError sp "base struct must be the last argument"
  -- Named values are evaluated in source order, then the base expression.
  -- Move each inherited field once and let ownership check any overwritten
  -- field for Drop, even when the containing struct itself is not Copy.
  values <- forM explicit $ \(i, raw) -> do
    let n = S.identText i
        s = S.identAnn i
    checkField env s ty n
    t <- maybe (semError s "unknown field") pure (lookup n fields)
    value <- maybe (ident env (S.Path s False [S.Segment s i Nothing])) (expression env) raw
    unify s (exprTy value) t
    v <- newVar
    pure (n, v, value)
  inherited <- forM omitted $ \n -> (n,) <$> newVar
  let bindings = Map.fromList (inherited <> [(n,v) | (n,v,_) <- values])
      selected n = maybe PWild PBind (lookup n inherited)
  ordered <- forM fields $ \(n, t) -> case Map.lookup n bindings of
    Just v -> pure (Expr t sp (EVar v))
    Nothing -> semError sp ("missing struct member " <> n)
  let assembled = Expr ty sp (EConstruct struct ordered)
  resultBody <- case base of
    Nothing -> pure assembled
    Just (s, raw) -> do
      value <- expression env raw
      unify s (exprTy value) ty
      if null values then pure value
        else pure (letExpr s (PStruct struct (map selected allNames)) value assembled)
  pure (foldr (\(_,v,x) -> letExpr sp (PBind v) x) resultBody values)

ifExpr :: Env -> S.IfExpr Span -> TC Expr
ifExpr env (S.IfExpr sp cs yes alt) = do
  no <- case alt of
    Nothing -> pure (empty sp)
    Just (S.ElseBlock _ b) -> block env b
    Just (S.ElseIf _ e) -> ifExpr env e
  (branch, reachable) <- conditions env sp cs (\e -> block e yes) no
  when (isJust alt && not reachable) (warn env sp "unreachable else clause")
  pure branch

conditions :: Env -> Span -> [S.Condition Span] -> (Env -> TC Expr) -> Expr -> TC (Expr, Bool)
conditions env sp cs yes no = case cs of
  [] -> (,False) <$> yes env
  S.CondExpr _ raw : more -> do
    cond <- expression env raw
    (body, _) <- conditions env sp more yes no
    (,True) <$> choose sp cond body no
  S.CondLet at pats raw : more -> do
    value <- expression env raw
    alternatives <- bindAlternatives env (exprTy value) pats
    (cases, reachable) <- unzip <$> forM alternatives (\(env', pat) -> do
      (body, canFail) <- conditions env' sp more yes no
      pure (MatchArmC pat body, canFail))
    t <- common sp (no : [x | MatchArmC _ x <- cases])
    (branch, canFail) <- Match.compileCondition env at t value cases no
    pure (branch, canFail || or reachable)

propagate :: Env -> Span -> Expr -> TC Expr
propagate env sp x = do
  t <- walk (exprTy x)
  target <- walk (returnType env)
  (payload, errorType) <- case (t, target) of
    (App "Option" a, App "Option" _) -> pure (a, unit)
    (App2 "Result" a b, App2 "Result" _ c) -> unify sp b c >> pure (a,b)
    _ -> semError sp "incompatible ? operand and return type"
  a <- newVar
  b <- newVar
  let ok = MatchArmC (PVariant (QualName []) 0 (PBind a)) (Expr payload sp (EVar a))
      failure = variant target 1 (Expr errorType sp (EVar b)) sp
      err = MatchArmC (PVariant (QualName []) 1 (PBind b)) (Expr never sp (EReturn failure))
  pure (Expr payload sp (EMatch x [ok,err]))

forExpr :: Env -> Span -> S.Pattern Span -> S.Expr Span -> S.Block Span -> TC Expr
forExpr env sp pat iterable body = do
  iter <- newVar
  value <- expression env iterable
  Deref.implicit env sp "into_iter" value $ \input -> do
    (item, state, next) <- Iterator.forLoop env sp input iter
    (env', p) <- bindPattern env item pat
    unless (irrefutable p) (semError sp "refutable for pattern")
    b <- block env' {loopType = Just unit} body
    unify sp (exprTy b) unit
    let stop = Expr never sp (EBreak Nothing)
        match = Expr unit sp (EMatch next
          [ MatchArmC (PVariant (QualName ["Option"]) 0 p) b
          , MatchArmC (PVariant (QualName ["Option"]) 1 PWild) stop])
    pure (letExpr sp (PBind iter) state (Expr unit sp (ELoop match)))
