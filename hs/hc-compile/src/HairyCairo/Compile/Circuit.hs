-- | Arithmetic circuit instructions. Layout follows Cairo 2.19.6,
-- invocations/circuit.rs. The offsets are computed independently from types.
module HairyCairo.Compile.Circuit (compileCircuit) where

import Control.Monad (forM_, replicateM, unless, when)
import Data.Int (Int16)
import HairyCairo.Casm.Assembly (Body (..), instr)
import HairyCairo.Casm.Builder
import HairyCairo.Casm.Expression (CellExpr (..), CellOperator (..))
import HairyCairo.Casm.Operand
import HairyCairo.Compile.Invocation
import HairyCairo.Sierra.Circuit (CircuitOp (..))

type Result = Either InvocationError Compiled

advance :: Var -> Int -> Casm Var
advance ptr n = constVar (toInteger n) >>= binOp CAdd ptr

compute :: CellOperator -> Var -> Var -> Casm Var
compute op x y = binOp op x y >>= assertEqStoreTo

load :: Var -> Int16 -> Casm Var
load ptr i = doubleDeref ptr i >>= assertEqStoreTo

bindCells :: Var -> [Var] -> Casm ()
bindCells ptr cells = forM_ (zip [0 ..] cells) $ \(i, v) -> doubleDeref ptr i >>= assertEq v

finish :: [[Var]] -> Casm [Exit]
finish xs = pure [("Fallthrough", xs, Nothing)]

compileCircuit :: Ctx -> CircuitOp -> Result
compileCircuit ctx op = case (op, refCells ctx) of
  (Descriptor t adds muls _, []) ->
    let push val = instr (AssertEq (ap 0) val) True
        ptr offset n = push (ResBinOp OpAdd (ap offset) (Imm n))
        code =
          [ instr (Call True (Imm 0)) False, ptr (-1) 1, push (ResImm (toInteger adds))
          , ptr (-2) (3 * toInteger adds), push (ResImm (toInteger muls))
          ]
     in build ctx code [Reloc i (RelCircuit t) | i <- [0, 1]] [[[EDeref (ap i) | i <- [-4 .. -1]]]]
  (Modulus, [[lo, b, c, d]]) -> branching $ do
    low <- inputDeref lo
    upper <- traverse inputDeref [b, c, d]
    one <- constVar 1
    test <- tempvar
    mapM_ (\v -> jumpNz v "Valid") (reverse upper)
    jumpNz low "Nonzero"
    jump "Other"
    label "Nonzero"
    assertBinOp test CSub low one
    jumpNz test "Valid"
    jump "Other"
    label "Valid"
    pure ([low : upper], [])
  (Init end cells, [[rc0]]) -> buildFromCasm ctx $ do
    rc <- inputBuffer 1 rc0
    start <- advance rc 4
    limit <- advance rc end
    next <- advance rc cells
    finish [[next], [start, limit]]
  (Input, [[first, lastCell], limbs]) | length limbs == 4 -> branching $ do
    start <- inputBuffer 4 first
    end <- inputDeref lastCell
    forM_ limbs $ \v -> inputDeref v >>= bufferWriteAndInc start
    next <- assertEqStoreTo start
    diff <- compute CSub end next
    jumpNz diff "Other"
    pure ([[end]], [[next, end]])
  (Eval end adds _, [[a], [m], [ao, na, mo, nm], [p], modulus, [z], [o]])
    | length modulus == 4 -> branching $ do
        add <- inputBuffer 7 a
        mul <- inputBuffer 7 m
        tailPtr <- inputBuffer 4 p
        addOffsets <- inputDeref ao
        nAdds <- inputDeref na
        mulOffsets <- inputDeref mo
        nMuls <- inputDeref nm
        mods <- traverse inputDeref modulus
        zero <- inputDeref z
        one <- inputDeref o
        values <- constVar (toInteger end) >>= compute CSub tailPtr
        bindCells values [one, zero, zero, zero]
        when (adds > 0) (bindCells add (mods <> [values, addOffsets, nAdds]))
        bindCells mul (mods <> [values, mulOffsets])
        addHint "EvalCircuit"
          [ ("n_add_mods", nAdds), ("add_mod_builtin", add)
          , ("n_mul_mods", nMuls), ("mul_mod_builtin", mul)
          ] []
        used <- load mul 6
        addEnd <- advance add (7 * adds)
        delta <- constVar 7 >>= compute CMul used
        mulEnd <- binOp CAdd mul delta
        skipped <- compute CSub nMuls used
        jumpNz skipped "Other"
        let builtins = [[addEnd], [mulEnd]]
            results = values : mods
            witness = [mulOffsets, nMuls, used] <> results
        pure (builtins <> [results], builtins <> [results <> [used], witness])
  (Output offset, [p : modulus]) | length modulus == 4 -> buildFromCasm ctx $ do
    base <- inputDeref p
    mods <- traverse inputDeref modulus
    ptr <- constVar (toInteger offset) >>= compute CAdd base
    values <- traverse (load ptr) [0 .. 3]
    finish [values, values <> mods]
  (VerifyFailure, [[r], [m], table : count : index : p : modulus, [z], [o]])
    | length modulus == 4 -> buildFromCasm ctx $ do
        rc <- inputBuffer 6 r
        mul <- inputBuffer 7 m
        offsets <- inputDeref table
        n <- inputDeref count
        i <- inputDeref index
        values <- inputDeref p
        mods <- traverse inputDeref modulus
        zero <- inputDeref z
        one <- inputDeref o
        -- Bind the failed gate to an inverse equation and prove a nonzero
        -- nullifier via a further multiplication into a fresh zero value.
        delta <- constVar 3 >>= compute CMul i
        gate <- compute CAdd offsets delta
        doubleDeref gate 2 >>= assertEq zero
        x <- load gate 1
        y <- load gate 0
        zeroOffset <- compute CSub rc values
        mapM_ (bufferWriteAndInc rc) (replicate 4 zero)
        proof <- tempvar
        addHint "AllocSegment" [] [("dst", proof)]
        bindCells proof [y, x, zeroOffset]
        bufferWriteAndInc rc i
        compute CSub n i >>= bufferWriteAndInc rc
        bindCells mul (mods <> [values, proof, one])
        ptr <- compute CAdd values y
        limbs <- traverse (load ptr) [0 .. 3]
        mapM_ (\v -> jumpNz v "Nonzero") limbs
        assertEq one zero
        markUnreachable
        label "Nonzero"
        next <- advance mul 7
        finish [[rc], [next], limbs <> mods]
  (VerifyU96, [[r], [v]]) -> buildFromCasm ctx $ do
    rc <- inputBuffer 0 r
    inputDeref v >>= bufferWriteAndInc rc
    finish [[rc]]
  (CompareLimbs 1, [[x, y]]) -> buildFromCasm ctx $ do
    a <- inputDeref x
    b <- inputDeref y
    diff <- binOp CSub b a
    finish [[diff]]
  (CompareLimbs n, [xs]) | n >= 2 && length xs == 2 * n -> branching $ do
    let (as, bs) = splitAt n xs
    x <- addVar (last as)
    y <- addVar (last bs)
    rest <- traverse addVar (init as <> init bs)
    diff <- compute CSub y x
    jumpNz diff "Other"
    pure ([rest], [[diff]])
  (CompareAll n, [[r], xs]) | n >= 1 && n <= 4 && length xs == 2 * n -> buildFromCasm ctx $ do
    rc <- inputBuffer 0 r
    diffs <- replicateM n tempvar
    let (as, bs) = splitAt n xs
        tests = reverse (zip [0 :: Int ..] (zip3 as bs diffs))
        limb i = "Limb" <> show i
    forM_ tests $ \(i, (a, b, diff)) -> do
      x <- addVar a
      y <- addVar b
      assertBinOp diff CSub y x
      jumpNz diff (limb i)
    fail'
    forM_ tests $ \(i, (_, _, diff)) -> do
      label (limb i)
      bufferWriteAndInc rc diff
      unless (i == 0) (jump "End")
    label "End"
    finish [[rc]]
  _ -> Left (InvalidArgument "invalid circuit arguments")
  where
    branching body = do
      target <- nonFallthroughTarget ctx
      buildFromCasm ctx $ do
        (ok, other) <- body
        pure [("Fallthrough", ok, Nothing), ("Other", other, Just target)]
