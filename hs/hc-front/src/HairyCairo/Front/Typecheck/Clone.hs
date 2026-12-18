-- | Materialize Clone after inference, before ownership and loop lifting.
-- Snapshot inputs are bound once. Cloning an array or an iterator visits the
-- current contents in order, invoking each element's selected implementation.
module HairyCairo.Front.Typecheck.Clone (materialize, constrainViews, validateDerive) where

import Control.Monad (forM, forM_, unless, when)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal (mapChildren)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Typecheck.Builtin (borrow, intrinsic)
import HairyCairo.Front.Typecheck.Clone.Plan qualified as Plan
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Iterator.Core
import HairyCairo.Front.Typecheck.Traits qualified as Traits
import HairyCairo.Front.Types

-- The derive expands at the type's definition, even if no function ever
-- calls clone. A generic field is resolved with its instantiated witness.
validateDerive :: Env -> Program -> Span -> QualName -> TC ()
validateDerive env program sp q = when derived $ forM_ fields $ \(_,field) ->
  when (Set.null (freeTypes field)) $ do
    _ <- Traits.selectImpl program env sp "Clone" [field]
    pure ()
  where
    derived = Set.member "Clone" (Map.findWithDefault Set.empty q (progDerives program))
    fields = case Map.lookup q (progTypes program) of
      Just (StructDecl _ _ fs) -> fs
      Just (EnumDecl _ _ fs) -> fs
      _ -> []

-- Into<Span<T>, Array<T>> and Into<Span<T>, @Array<T>> share their
-- element type, although one clones the elements and one borrows them.
-- Relate T before integer defaulting, after the destination is known.
constrainViews :: [Expr] -> TC ()
constrainViews nodes = forM_ nodes $ \case
  Expr ty sp (EIntrinsic "into" _ [x]) -> do
    src <- walk (exprTy x)
    dst <- walk ty
    let unsupportedCast = semError sp ("E2311: cannot convert " <> tyName src <> " into " <> tyName dst)
    case (src,dst) of
      (App "Span" a,App "Array" b) -> do
        unify sp a b
        require sp "Drop" [a]
        require sp "Clone" [a]
      (App "Span" a,TySnapshot (App "Array" b)) -> unify sp a b
      (App "Array" a,App "Span" b) -> unify sp a b >> require sp "Drop" [a]
      (TySnapshot (App "Array" a),App "Span" b) -> unify sp a b
      (TySnapshot (TyFixedArray a _),App "Span" b) -> unify sp a b
      (TySnapshot (App "Box" (TySnapshot (TyFixedArray a _))),App "Span" b) -> unify sp a b
      (App "Array" _,TySnapshot (App "Array" _)) -> unsupportedCast
      (TySnapshot (App "Array" _),App "Array" _) -> unsupportedCast
      (TyFixedArray {},App "Span" _) -> unsupportedCast
      _ -> pure ()
  _ -> pure ()

materialize :: Env -> Program -> Expr -> TC Expr
materialize env program = visit
  where
    visit original = mapChildren visit original >>= \expr@(Expr ty sp kind) -> case kind of
      EIntrinsic "clone" _ [source] -> close sp ty >>= \t -> clone env program sp t source
      EIntrinsic "append_span" _ [Expr t _ (ERef destination),window] -> close sp t >>= \case
        App "Array" item -> append env program sp item destination window
        _ -> semError sp "append_span needs a mutable array"
      EIntrinsic "into" _ [window] -> do
        src <- walk (exprTy window)
        dst <- walk ty
        case (src,dst) of
          (App "Span" item,App "Array" _) -> collect env program sp item window
          (App "Span" _,TySnapshot (App "Array" _)) -> pure (Expr dst sp (EMember window 0))
          (App "Array" _,App "Span" _) -> do
            owner <- newVar
            let view = intrinsic sp "span" dst [borrow (value sp src owner)]
            pure (bind sp owner window view)
          (TySnapshot (App "Array" _),App "Span" _) -> pure (intrinsic sp "span" dst [window])
          (TySnapshot TyFixedArray {},App "Span" _) -> pure (intrinsic sp "fixed_span" dst [window])
          (TySnapshot (App "Box" (TySnapshot TyFixedArray {})),App "Span" _) ->
            pure (intrinsic sp "boxed_span" dst [window])
          _ -> pure expr
      _ -> pure expr

clone :: Env -> Program -> Span -> Ty -> Expr -> TC Expr
clone env program sp t source = do
  unify sp (exprTy source) (TySnapshot t)
  witness <- Traits.selectImpl program env sp "Clone" [t]
  case witness of
    GImpl q _ | q == Plan.owner -> case Plan.candidates program t of
      [Plan.Copy] -> pure (Expr t sp (EDesnap source))
      [Plan.ByteArray] -> pure (intrinsic sp "byte_array_clone" t [source])
      [Plan.Sequence item] -> collect env program sp item (intrinsic sp "span" (App "Span" item) [source])
      [Plan.Aggregate isEnum fields] -> rebuild isEnum fields
      _ -> semError sp ("ambiguous Clone implementation for " <> tyName t)
    GImpl (QualName ns) gs ->
      pure (Expr t sp (ECall (CallFn (QualName (ns <> ["clone"])) gs) [source]))
    _ -> semError sp ("unresolved Clone witness for " <> tyName t)
  where
    rebuild isEnum fields = do
      owner <- newVar
      let input = value sp (TySnapshot t) owner
          key = case t of TyCon q _ -> q; _ -> QualName [tyName t]
          child = clone env program sp
      body <- if isEnum then do
        arms <- forM (zip [0..] fields) $ \(i,field) -> do
          payload <- newVar
          x <- if field == unit then pure (empty sp)
               else child field (value sp (TySnapshot field) payload)
          let pat = if field == unit then PWild else PBind payload
          pure (MatchArmC (PVariant key i pat) (Expr t sp (EEnumVariant key i x)))
        pure (Expr t sp (EMatch input arms))
      else do
        fields' <- forM (zip [0..] fields) $ \(i,field) ->
          child field (Expr (TySnapshot field) sp (EMember input i))
        pure (Expr t sp (case t of
          TyTuple {} -> ETuple fields'
          TyFixedArray {} -> ETuple fields'
          _ -> EConstruct key fields'))
      pure (bind sp owner source body)

collect :: Env -> Program -> Span -> Ty -> Expr -> TC Expr
collect env program sp item window = do
  output <- newVar
  fill <- append env program sp item output window
  let fresh = intrinsic sp "array_new" (array item) []
  pure (bind sp output fresh (after sp fill (value sp (array item) output)))

append :: Env -> Program -> Span -> Ty -> VarId -> Expr -> TC Expr
append env program sp item destination window = do
  let windowTy = App "Span" item
      snap = TySnapshot item
      advance v = pure (intrinsic sp "span_pop_front" (option snap) [ref sp windowTy v])
  actual <- close sp (exprTy window)
  unless (actual == windowTy) (semError sp "append_span element type mismatch")
  source <- newVar
  loop <- consume sp (Driver snap advance) source (empty sp) $ \x -> do
    cloned <- clone env program sp item x
    pure (intrinsic sp "array_append" unit [ref sp (array item) destination,cloned])
  pure (bind sp source window loop)
