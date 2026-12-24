-- | Elaborate writable struct fields into destructuring, local references and
-- reconstruction. Core and Lower continue to pass individual variable ids by
-- reference. Field markers exist only while checking the immediate call.
module HairyCairo.Front.Typecheck.Projection
  ( mutableRef, isReference, asValue, assign, projectCall, updateRef, readField, isTemporary
  ) where

import Control.Monad (forM, when)
import Data.List (isPrefixOf)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, mapMaybe)
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Types

-- An EMember chain ending in ERef identifies a writable place. Normal
-- by-value field access ends in EVar and remains untouched.
data Place = Place VarId Ty [Int]

place :: Expr -> Maybe Place
place = go []
  where
    go path (Expr ty _ (ERef v)) = Just (Place v ty path)
    go path (Expr _ _ (EMember base i)) = go (i : path) base
    go _ _ = Nothing

isReference :: Expr -> Bool
isReference = isJust . place

-- Method syntax can create a mutable temporary for a computed receiver.
-- A field of an immutable variable remains a place and must be rejected.
isTemporary :: Expr -> Bool
isTemporary e = case exprKind e of
  EVar _ -> False
  ERef _ -> False
  EMember parent _ -> isTemporary parent
  _ -> True

asValue :: Expr -> Expr
asValue arg = case exprKind arg of
  ERef v -> arg {exprKind = EVar v}
  EMember parent i -> arg {exprKind = EMember (asValue parent) i}
  _ -> arg

mutableRef :: Env -> Expr -> TC Expr
mutableRef env e = case exprKind e of
  ERef _ -> pure e
  EVar v | any (\(Binding w _ mut) -> w == v && mut) (Map.elems (locals env)) ->
    pure e {exprKind = ERef v}
  EMember base i -> do
    walk (exprTy base) >>= \case
      TySnapshot _ -> semError (exprSpan e) "cannot modify a snapshot"
      _ -> pure ()
    parent <- mutableRef env base
    pure e {exprKind = EMember parent i}
  _ -> semError (exprSpan e) "expected a mutable variable or struct field"

bind :: (Pattern, Expr) -> Expr -> Expr
bind (pat, value) body = Expr (exprTy body) (exprSpan value) (ELet pat value body)

before :: Expr -> Expr -> Expr
before first body = Expr (exprTy body) (exprSpan first) (ESeq first body)

local :: Span -> Ty -> VarId -> Expr
local sp t v = Expr t sp (EVar v)

-- | Produce a single irrefutable pattern and a reconstructed value for each
-- modified root. Siblings that were not selected are moved across the call,
-- so no Copy implementation is needed for the containing structure.
split :: Env -> Span -> Ty -> Map [Int] (Pattern, Expr) -> TC (Pattern, Expr)
split env sp ty replacements
  | Map.null replacements = do
      name <- newVar
      pure (PBind name, local sp ty name)
  | Just entry <- Map.lookup [] replacements = do
      when (Map.size replacements /= 1) (semError sp "overlapping fields in one destructure")
      pure entry
  | otherwise = do
      t <- walk ty
      let rebuild = case t of
            TyCon name _ -> Just (PStruct name, EConstruct name)
            TyTuple _ -> Just (PTuple, ETuple)
            _ -> Nothing
      case (rebuild, members (declarations env) t) of
        (Just (pat, make), Just fields) -> do
          let at i = Map.fromList [(rest, value) | (j : rest, value) <- Map.toList replacements, i == j]
          when (any (\case i : _ -> i < 0 || i >= length fields; _ -> True) (Map.keys replacements)) $
            semError sp "invalid struct projection"
          pieces <- sequence [split env sp field (at i) | (i, field) <- zip [0 ..] fields]
          pure (pat (map fst pieces), Expr t sp (make (map snd pieces)))
        _ -> semError sp "expected a mutable struct or tuple"

-- | A compound assignment uses the selected field after evaluating the
-- right-hand side. In particular the RHS itself may update the same root.
assign :: Env -> Span -> Expr -> Expr -> Maybe (Expr -> Expr -> TC Expr) -> TC Expr
assign env sp target rhs operator = do
  ref <- mutableRef env target
  let update current value = do
        updated <- maybe (pure value) (\op -> op current value) operator
        unify sp (exprTy updated) (exprTy target)
        pure updated
  case place ref of
    Just (Place v _ []) | Just _ <- operator, updatesRoot v rhs -> do
      staged <- newVar
      value <- update target (local sp (exprTy rhs) staged)
      pure (bind (PBind staged, rhs) (Expr unit sp (EAssign v value)))
    Just (Place v _ []) -> do
      value <- update target rhs
      pure (Expr unit sp (EAssign v value))
    Just (Place root owner path) -> do
      staged <- newVar
      old <- newVar
      let pat = maybe PWild (const (PBind old)) operator
      replacement <- update (local sp (exprTy target) old) (local sp (exprTy rhs) staged)
      (pattern', rebuilt) <- split env sp owner (Map.singleton path (pat, replacement))
      pure $ bind (PBind staged, rhs) $ bind (pattern', local sp owner root) $
        Expr unit sp (EAssign root rebuilt)
    Nothing -> semError sp "invalid assignment"

-- Keep pure RHS expressions in place so that primitive selection can use
-- literals directly. An aliased write must instead finish before reading
-- the old value, as in n += tick(ref n).
updatesRoot :: VarId -> Expr -> Bool
updatesRoot v (Expr _ _ expr) = case expr of
  ERef w -> v == w
  EAssign w e -> v == w || rec e
  ELet _ a b -> rec a || rec b
  ESeq a b -> rec a || rec b
  ECall _ args -> any rec args
  EIntrinsic _ _ args -> any rec args
  EConstruct _ args -> any rec args
  EEnumVariant _ _ p -> rec p
  ETuple args -> any rec args
  EMember p _ -> rec p
  EMatch p arms -> rec p || any (\(MatchArmC _ e) -> rec e) arms
  EIf c a b -> rec c || rec a || rec b
  ELoop body -> rec body
  EBreak value -> any rec value
  EReturn e -> rec e
  ESnapshot e -> rec e
  EDesnap e -> rec e
  EPanic e -> rec e
  _ -> False
  where rec = updatesRoot v

-- | By-value operands are evaluated once, in source order, before references
-- are read. This mirrors Lower.arguments, including a nested call in an
-- argument that mutates the same structure as the outer call.
projectCall :: Env -> Expr -> TC Expr
projectCall env invocation = case exprKind invocation of
  ECall callee args -> stage (ECall callee) args
  EIntrinsic op gs args -> stage (EIntrinsic op gs) args
  _ -> pure invocation
  where
    sp = exprSpan invocation
    stage build args
      | not (any projected refs) = pure invocation
      | otherwise = do
          staged <- forM args $ \arg -> case place arg of
            Just _ -> pure ([], arg)
            -- Integer literals have no effects or mutable reads. Retaining
            -- their values lets the type checker discharge bounded arguments
            -- at projected calls just as at ordinary ref calls.
            Nothing | ELit _ <- exprKind arg -> pure ([], arg)
            Nothing -> do
              v <- newVar
              pure ([(PBind v, arg)], local sp (exprTy arg) v)
          let source = map snd staged
          (inputs, rewritten, writes) <- if overlaps refs
            then overlapping env sp source
            else disjoint env sp source
          output <- newVar
          let call = invocation {exprKind = build rewritten}
              value = local sp (exprTy invocation) output
              bindings = concatMap fst staged <> inputs
          pure (foldr bind (bind (PBind output, call) (foldr before value writes)) bindings)
      where
        refs = mapMaybe place args
        projected (Place _ _ path) = not (null path)

-- A repeated reference to exactly the same place can share the very same
-- local. A strict ancestor and descendant need independent call inputs.
overlaps :: [Place] -> Bool
overlaps refs = or
  [ a == b && xs /= ys && xs `isPrefixOf` ys
  | Place a _ xs <- refs, Place b _ ys <- refs
  ]

type StagedCall = ([(Pattern, Expr)], [Expr], [Expr])

-- A method expanded inline may have several branches that each rewrite
-- self. Bind the selected field once, then restore the surrounding struct
-- after the result has been computed, just like a normal reference call.
updateRef :: Env -> Span -> Expr -> (VarId -> TC Expr) -> TC Expr
updateRef env sp ref expand = case exprKind ref of
  ERef v -> expand v
  _ -> do
    (inputs, args, writes) <- disjoint env sp [ref]
    case args of
      [Expr _ _ (ERef v)] -> do
        call <- expand v
        resultId <- newVar
        let value = local sp (exprTy call) resultId
        pure (foldr bind (bind (PBind resultId, call) (foldr before value writes)) inputs)
      _ -> semError sp "expected a mutable variable or struct field"

disjoint :: Env -> Span -> [Expr] -> TC StagedCall
disjoint env sp args = do
  let fields = Map.fromList
        [ ((v, path), (owner, exprTy arg)) | arg <- args, Just (Place v owner path) <- [place arg], not (null path) ]
  variables <- traverse (\(owner, ty) -> (owner, ty,) <$> newVar) fields
  let roots = Map.fromList [(v, owner) | ((v, _), (owner, _, _)) <- Map.toList variables]
      rewrite arg = case place arg of
        Just (Place v _ path) | Just (_, _, field) <- Map.lookup (v, path) variables -> arg {exprKind = ERef field}
        _ -> arg
  parts <- forM (Map.toList roots) $ \(v, owner) -> do
    let replacements = Map.fromList
          [ (path, (PBind field, local sp ty field))
          | ((root, path), (_, ty, field)) <- Map.toList variables, root == v ]
    (pat, rebuilt) <- split env sp owner replacements
    pure ((pat, local sp owner v), Expr unit sp (EAssign v rebuilt))
  pure (map fst parts, map rewrite args, map snd parts)

-- | Calls such as f(ref pair, ref pair.x) duplicate a value. Read each input
-- independently and apply the returned assignments in parameter order. The
-- ordinary ownership checker verifies whether those duplications are legal.
overlapping :: Env -> Span -> [Expr] -> TC StagedCall
overlapping env sp args = do
  parts <- forM args $ \arg -> case place arg of
    Nothing -> pure ([], arg, [])
    Just _ -> do
      v <- newVar
      let input = asValue arg
      write <- assign env sp input (local sp (exprTy arg) v) Nothing
      pure ([(PBind v, input)], arg {exprKind = ERef v}, [write])
  pure (concat [xs | (xs, _, _) <- parts], [x | (_, x, _) <- parts], concat [ys | (_, _, ys) <- parts])

-- | Looking at a Copy field does not move the entire parent. Take a snapshot
-- before projecting through a non-Copy structure, then desnap just the field.
-- Likewise, a borrowed receiver such as bag.data.len() borrows the parent
-- before selecting data. This runs after inference when Copy is decidable.
readField :: Program -> Expr -> Expr
readField program value = case exprKind value of
  EMember {} | copyable program (exprTy value), Just borrowed <- project value ->
    value {exprKind = EDesnap borrowed}
  ESnapshot member@Expr {exprKind = EMember {}} | Just borrowed <- project member -> borrowed
  _ -> value
  where
    project x = case exprKind x of
      EMember parent i -> do
        root <- project parent
        pure (snapshot x (EMember root i))
      EVar _ | not (copyable program (exprTy x)) -> Just (snapshot x (ESnapshot x))
      _ -> Nothing
    snapshot x = Expr (TySnapshot (exprTy x)) (exprSpan x)
