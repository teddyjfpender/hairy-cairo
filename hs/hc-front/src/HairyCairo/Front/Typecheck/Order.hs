-- | Evaluation order of tuples and fixed-size arrays. Cairo keeps a variable,
-- a field of a variable and a snapshot of either as a place until the whole
-- product is needed, so (x, { x = 7; x }) is (7, 7). All other members run at
-- once, in order. Lower reads each member at its position. This pass names
-- the members that run at once, which leaves only the places for the product.
-- A product without such a conflict is returned unchanged.
module HairyCairo.Front.Typecheck.Order (product) where

import Control.Monad (zipWithM)
import Data.List (tails)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal (captures, descendants, written)
import HairyCairo.Front.Diagnostic (outside)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Infer (Env, TC, newVar, walk)
import HairyCairo.Front.Typecheck.Traits qualified as Traits
import HairyCairo.Front.Types hiding (members)
import Prelude hiding (product)

-- | The work that runs at once, around the expression that is read later.
data Late = Late (Expr -> Expr) Expr

product :: Env -> Span -> Ty -> [S.Expr Span] -> [Expr] -> TC Expr
product env sp ty raw fields = conflict fields >>= \case
  -- This first test also sees variables that are read at once.
  False -> pure whole
  True -> do
    members' <- members Set.empty raw fields
    let Late run _ = sequenced members'
        rest = [x | Late _ x <- members']
    clash <- conflict rest
    pure (if clash then run whole {exprKind = ETuple rest} else whole)
  where
    whole = Expr ty sp (ETuple fields)
    conflict xs = or <$> zipWithM clashes xs (drop 1 (tails fields))
    clashes x later = do
      gone <- moved env (foldMap (Map.keysSet . captures) later) x
      pure (not (Set.null gone && Set.disjoint (Map.keysSet (captures x)) (foldMap written later))
        || any deferredCall (descendants x) && any (any effects . descendants) later)

-- A place that is moved when the product is needed can still be borrowed by
-- a later member, as in (list, list.len()). The set has the variables that
-- later members use.
moved :: Env -> Set VarId -> Expr -> TC (Set VarId)
moved env used e = case exprKind e of
  ETuple xs -> foldMap id <$> traverse (moved env used) xs
  ELet _ _ x -> moved env used x
  ESeq _ x -> moved env used x
  EVar v -> root v
  EMember owner _ | v : _ <- [v | Expr _ _ (EVar v) <- descendants owner] -> root v
  _ -> pure Set.empty
  where
    root v | Set.notMember v used = pure Set.empty
    root v = do
      t <- walk (exprTy e)
      pure (if copyable (Traits.programFor env) t then Set.empty else Set.singleton v)

sequenced :: [Late] -> Late
sequenced xs = Late (\e -> foldr (\(Late run _) -> run) e xs) (Expr unit unknownSpan (ETuple []))

-- A direct call of an extern function that returns an enum is performed
-- only when its result is needed. Its arguments are evaluated at once. The
-- order matters for the functions that use the gas counter or the system.
deferredCall :: Expr -> Bool
deferredCall e = case exprKind e of
  EIntrinsic op _ _ ->
    op `elem` ["try_withdraw_gas","withdraw_gas_all","gas_reserve_create"]
      || "_syscall" `T.isSuffixOf` op && op /= "unwrap_syscall"
  _ -> False

effects :: Expr -> Bool
effects e = case exprKind e of
  ECall {} -> True
  EIntrinsic {} -> True
  ELoop _ -> True
  _ -> False

members :: Set VarId -> [S.Expr Span] -> [Expr] -> TC [Late]
members changed raw fields = sequence
  [late (changed <> foldMap written later) 0 r x | (r,x : later) <- zip raw (tails fields)]

-- The set has the variables that a later member writes. The number counts the
-- snapshots around the expression: @*x is x itself.
late :: Set VarId -> Int -> S.Expr Span -> Expr -> TC Late
late changed snaps raw e = case (raw, exprKind e) of
  (S.EParenthesized _ x, _) -> late changed snaps x e
  (S.ELiteral {}, ELit _) -> pure (Late id e)
  (S.EShortString {}, ELit _) -> pure (Late id e)
  (S.EPath _, EVar _) -> pure (Late id e)
  (S.EBinary _ _ S.BDot name, _) | isName name -> do
    let (run,field) = opened e
    known <- place field
    if known then pure (Late run field) else atOnce
  (S.EUnary _ S.UAt x, ESnapshot inner) -> do
    Late run value <- late changed (snaps + 1) x inner
    pure (Late run e {exprKind = ESnapshot value})
  (S.EUnary _ S.UDesnap x, EDesnap inner) | snaps > 0 -> do
    Late run value <- late changed (snaps - 1) x inner
    pure (Late run e {exprKind = EDesnap value})
  (S.ETuple _ xs, _) -> several xs
  (S.EFixedSizeArray _ xs Nothing, _) -> several xs
  (S.EBlock (S.Block _ statements), _)
    | S.SExpr _ _ end False : earlier <- reverse statements ->
        if any fallible earlier && settles end
          then outside (exprSpan e) "let-else before a tuple member that a later member changes"
          else do
            let (run,value) = opened e
            Late more rest <- late changed 0 end value
            pure (Late (run . more) rest)
  (S.EFunctionCall _ path _, EIntrinsic op gs args)
    | deferredCall e, not (any ("secp256_ec_" `T.isPrefixOf`) (S.pathIdents path)) -> do
        inputs <- traverse named args
        pure (Late (\k -> foldr (\(Late run _) -> run) k inputs)
          e {exprKind = EIntrinsic op gs [x | Late _ x <- inputs]})
  _ -> atOnce
  where
    atOnce = named e
    -- A field of a struct or a member of a tuple, and not a method.
    isName = \case S.EPath _ -> True; S.ELiteral {} -> True; _ -> False
    several xs = case opened e of
      (run,x@(Expr _ _ (ETuple fields))) | length xs == length fields -> do
        parts <- members changed xs fields
        let Late each _ = sequenced parts
        pure (Late (run . each) x {exprKind = ETuple [v | Late _ v <- parts]})
      _ -> atOnce
    -- Compilation of let-else puts the end of the block into a match arm.
    settles = \case
      S.EParenthesized _ x -> settles x
      S.EPath _ -> overwritten
      S.EBinary _ _ S.BDot name | isName name -> overwritten
      S.EUnary _ S.UAt x -> settles x || overwritten
      S.ETuple _ xs -> any settles xs
      S.EFixedSizeArray _ xs Nothing -> any settles xs
      S.EBlock (S.Block _ statements) | S.SExpr _ _ x False : _ <- reverse statements -> settles x
      S.EFunctionCall {} -> any deferredCall (ends e)
      _ -> False
    overwritten = or [Set.member v changed | x <- ends e, Expr _ _ (EVar v) <- descendants x]
    fallible (S.SLet _ _ _ _ _ (Just _)) = True
    fallible _ = False

-- The value has a new name, so no later write can change it.
named :: Expr -> TC Late
named e = case exprKind e of
  ELit _ -> pure (Late id e)
  _ -> do
    v <- newVar
    pure (Late (around e (ELet (PBind v) e)) e {exprKind = EVar v})

around :: Expr -> (Expr -> ExprKind) -> Expr -> Expr
around at build body = Expr (exprTy body) (exprSpan at) (build body)

-- Leading statements of a block. Every local variable has its own number,
-- so a longer scope captures nothing.
opened :: Expr -> (Expr -> Expr, Expr)
opened e = case exprKind e of
  ELet p x body -> let (run,value) = opened body in (around e (ELet p x) . run,value)
  ESeq x body -> let (run,value) = opened body in (around e (ESeq x) . run,value)
  _ -> (id,e)

-- The values that a block with let-else can end with.
ends :: Expr -> [Expr]
ends e = case exprKind e of
  ELet _ _ x -> ends x
  ESeq _ x -> ends x
  EMatch _ arms -> concat [ends x | MatchArmC _ x <- arms]
  ETuple xs -> concatMap ends xs
  _ -> [e | exprTy e /= never]

-- A field behind a snapshot is not a place: upstream reads it at once.
place :: Expr -> TC Bool
place e = case exprKind e of
  EVar _ -> pure True
  EMember owner _ -> walk (exprTy owner) >>= \case
    TySnapshot _ -> pure False
    _ -> place owner
  _ -> pure False
