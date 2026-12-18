-- | Specialise the first invocation of a lifted loop when primitive initial
-- values are known. A specialised body calls the original loop on all back
-- edges. Neither source evaluation order nor the ABI of reference results
-- changes, and specialization never recursively produces more instances.
module HairyCairo.Front.Lower.Specialize (specializeLoops) where

import Control.Monad (forM)
import Data.Functor.Identity (Identity (..))
import Data.List (foldl')
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, isNothing)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Mono (descendants, mapChildren)
import HairyCairo.Front.Types

type Known = Map VarId Integer
type Choice = [Maybe Integer]
type Lowered = (LFunction, [Maybe Integer])

-- Drop a propagated fact as soon as the variable may have been mutated.
-- Retain both arms of every control-flow split. This is intentionally
-- conservative even when a condition becomes statically known.
invalidate :: Expr -> Known -> Known
invalidate e known = foldl' remove known (descendants e)
  where
    remove m (Expr _ _ (ERef v)) = Map.delete v m
    remove m (Expr _ _ (EAssign v _)) = Map.delete v m
    remove m _ = m

scalar :: Ty -> Bool
scalar t = case integerWidth t of
  Just (_,w) -> w <= 128
  Nothing -> False

literal :: Expr -> Maybe Integer
literal (Expr t _ (ELit n)) | scalar t = Just n
literal _ = Nothing

-- Checked integer expressions fold only when the exact result fits in
-- the target type. A failing expression keeps its normal panic path.
arithmetic :: Expr -> Expr
arithmetic e@(Expr t sp (EIntrinsic op _ [a,b]))
  | scalar t, exprTy a == t, exprTy b == t =
      let evaluate x y = case op of
            "add" -> Just (x+y)
            "sub" -> Just (x-y)
            "mul" -> Just (x*y)
            "div" | x >= 0 && y > 0 -> Just (x `quot` y)
            "mod" | x >= 0 && y > 0 -> Just (x `rem` y)
            _ -> Nothing
      in case (op,literal a,literal b) of
          (_,Just x,Just y)
            | Just z <- evaluate x y
            , Just (lo,hi) <- integerRange t, lo <= z && z <= hi -> Expr t sp (ELit z)
          ("add",Just 0,_) -> b
          ("add",_,Just 0) -> a
          ("sub",_,Just 0) -> a
          ("mul",Just 1,_) -> b
          ("mul",_,Just 1) -> a
          _ -> e
arithmetic e = e

simplify :: Known -> Expr -> Expr
simplify known e = arithmetic $ case exprKind e of
  EVar v | Just n <- Map.lookup v known -> e {exprKind = ELit n}
  ELet p rhs body ->
    let value = simplify known rhs
        next = invalidate rhs known
        facts = case (p,literal value) of
          (PBind v, Just n) -> Map.insert v n next
          _ -> next
    in e {exprKind = ELet p value (simplify facts body)}
  ESeq before after -> e {exprKind = ESeq (simplify known before) (simplify (invalidate before known) after)}
  -- If any child mutates a binding, don't assume its old value within
  -- siblings. EAssign reads its RHS before writing the destination.
  EAssign v rhs -> e {exprKind = EAssign v (simplify known rhs)}
  EMatch x arms -> e {exprKind = EMatch (simplify known x)
     [MatchArmC p (simplify (invalidate x known) body) | MatchArmC p body <- arms]}
  EIf cond yes no ->
    let next = invalidate cond known
    in e {exprKind = EIf (simplify known cond) (simplify next yes) (simplify next no)}
  _ -> runIdentity (mapChildren (Identity . simplify (invalidate e known)) e)

-- A closed literal input needs no stack space at the specialised call
-- site. Initialise the corresponding Core variable so any earlier return
-- still returns the original value for a ref parameter.
instantiateLoop :: FnDecl -> Choice -> FnDecl
instantiateLoop fn choice =
  let body = fnBody fn
      sp = exprSpan body
      bound = [(p,n) | (p,Just n) <- zip (fnParams fn) choice]
      facts = Map.fromList [(paramVar p,n) | (p,n) <- bound]
      initVar (p,n) rest =
        let rhs = Expr (paramTy p) sp (ELit n)
            assign = Expr unit sp (EAssign (paramVar p) rhs)
        in Expr (exprTy rest) sp (ESeq assign rest)
      name = QualName [nameText (fnName fn) <> "{" <>
        T.concat [maybe "NotSpecialized" decimal x <> ", " | x <- choice] <> "}"]
  in fn {fnName = name, fnBody = foldr initVar (simplify facts body) bound}

-- The CLI prices all candidate bodies in one provisional Sierra program.
-- Skip the extra compilation when no arithmetic was actually eliminated.
arithmeticCount :: FnDecl -> Int
arithmeticCount f = length [() | Expr _ _ (EIntrinsic op _ _) <- descendants (fnBody f)
                               , op `elem` ["add","sub","mul","div","mod"]]

-- Take literals from SSA definitions, not source spellings. A user call
-- whose argument merely happens to be a constant at run time is unaffected.
site :: Map QualName FnDecl -> LFunction -> LStatement -> Maybe (QualName,Choice)
site loops caller (Invoke (Op "function_call" [UserFn q]) args _)
  | q /= lfnName caller, Just fn <- Map.lookup q loops =
      let values = Map.fromList [(v,n) | LBlock ss _ <- Map.elems (lfnBlocks caller)
                         , Invoke (Op "const_as_immediate" [Type (TyCon _ [GType t,GConst (ConstInt n)])]) [] [v] <- ss
                         , scalar t]
          choice = [Map.lookup v values | v <- drop (length (fnImplicits fn)) args]
      in if all isNothing choice then Nothing else Just (q,choice)
site _ _ _ = Nothing

dynamic :: Choice -> [LVar] -> [LVar]
dynamic choice args =
  let (fixed,actual) = splitAt (length args - length choice) args
  in fixed <> [v | (v,Nothing) <- zip actual choice]

specializeLoops :: ([Lowered] -> Maybe [Int]) -> (FnDecl -> Either FrontError Lowered)
                -> Set QualName -> [FnDecl] -> Either FrontError [Lowered]
specializeLoops measure lower loops fns = do
  base <- traverse lower fns
  let declarations = Map.fromList [(fnName fn,fn) | fn <- fns, Set.member (fnName fn) loops]
      requests = Set.fromList [key | (f,_) <- base, LBlock ss _ <- Map.elems (lfnBlocks f)
                                  , s <- ss, Just key <- [site declarations f s]]
  proposed <- fmap catMaybes $ forM (Set.toList requests) $ \key@(q,choice) ->
    case Map.lookup q declarations of
      Just f | let candidate = instantiateLoop f choice
             , arithmeticCount candidate < arithmeticCount f -> do
                 (generated,panics) <- lower candidate
                 let generated' = generated {lfnParams = dynamic choice (lfnParams generated)}
                 pure (Just (key,(generated',panics)))
      _ -> pure Nothing
  -- An unavailable measurement is never a reason to keep a new body.
  let trial = base <> map snd proposed
      sizes = case measure trial of
        Just ns | length ns >= length trial ->
          Map.fromList [(lfnName f,n) | ((f,_),n) <- zip trial ns]
        _ -> Map.empty
      profitable ((q,_),(candidate,_)) = case (Map.lookup q sizes, Map.lookup (lfnName candidate) sizes) of
        (Just original,Just reduced) -> reduced > 0 && 10 * reduced < 8 * original
        _ -> False
      fresh = Map.fromList (filter profitable proposed)
      rewrite f s@(Invoke _ args outs)
        | Just key@(_,choice) <- site declarations f s
        , Just (target,_) <- Map.lookup key fresh =
            Invoke (Op "function_call" [UserFn (lfnName target)]) (dynamic choice args) outs
        | otherwise = s
      visit f b = b {lblockStmts = map (rewrite f) (lblockStmts b)}
      assemble (f,panics) =
        [body | ((q,_),body) <- Map.toAscList fresh, q == lfnName f]
        <> [(f {lfnBlocks = fmap (visit f) (lfnBlocks f)},panics)]
  pure (if Map.null fresh then base else concatMap assemble base)
