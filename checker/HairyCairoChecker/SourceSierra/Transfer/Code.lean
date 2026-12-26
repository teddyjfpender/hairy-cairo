import HairyCairoChecker.SourceSierra.Recorded

/-!
# The unmetered u128 transfer in Sierra

Read the actual libfunc meanings, callee entries, bound variables and branch targets.
The recognizer below needs no CASM or placement. A recognized instruction has the
meaning used by the source checker, including the requirement to record appends.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra.Transfer

open HairyCairoSpec
open HairyCairoSpec.Refine (PStmt Returns)

/-- A Sierra statement with its implementation and both branches resolved. -/
inductive Line where
  /-- Return the given variables. -/
  | ret (xs : List Nat)
  /-- Call a resolved function entry. -/
  | call (entry : Nat) (params args xs : List Nat)
  /-- Apply a resolved operation. -/
  | invoke (op : Impl) (args : List Nat) (branches : List (Nat × List Nat))
  deriving DecidableEq

private def decode (p : V1.Sierra) (md : Meta) (i : Nat) : Option Line :=
  match p.stmts[i]? with
  | some (.ret xs) => some (.ret xs)
  | _ => match sourceAt p md i with
    | some (op, args, brs) =>
      if op ≠ .inverse ∧ (deferredAt p md i).isNone then
        some (.invoke op args (branchTargets i brs))
      else none
    | none => (directCallAt p md i).map fun (f, args, xs) =>
      .call f.entry (f.params.map Prod.fst) args xs

/-- The executed relation, requiring an append to record its data. -/
def Line.meaning : Line → PStmt
  | .ret xs => .ret xs
  | .call entry ps args xs => .call entry ps args xs
  | .invoke op args brs =>
    .invoke (if op = .arrayAppend then recordSem True op.sem else op.sem) args brs

private theorem decode_sound {p : V1.Sierra} {md : Meta} {i : Nat} {line : Line}
    (hit : decode p md i = some line) :
    recorded True p md i = some line.meaning := by
  unfold decode at hit
  split at hit
  · next xs h => cases hit; exact recorded_ret h
  · split at hit
    · next op args brs h =>
      split at hit
      · next ok =>
        cases hit
        obtain ⟨plain, hd⟩ := ok
        have none := Option.isNone_iff_eq_none.mp hd
        by_cases app : op = .arrayAppend
        · subst op; exact recorded_append h none
        · simpa only [Line.meaning, app, ite_false] using recorded_invoke h none plain app
      · cases hit
    · next h =>
      obtain ⟨⟨f, args, xs⟩, found, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact recorded_call h found

/-- The felt encoding of the Cairo corelib's `u128_sub Overflow`. -/
def debit : Felt := 39878429859763533771555484554338820190071

/-- The felt encoding of the Cairo corelib's `u128_add Overflow`. -/
def credit : Felt := 39878429859757942499084499860145094553463

private def body : List Line := [
  .invoke .dup [3] [(1,[3,4])],
  .invoke (.sub (2^128)) [0,1,4] [(2,[5,6]),(19,[7,8])],
  .invoke (.branchAlign 0) [] [(3,[])],
  .invoke .u128Add [5,2,3] [(4,[9,10]),(11,[11,12])],
  .invoke (.branchAlign 0) [] [(5,[])],
  .invoke .structConstruct [6,10] [(6,[13])],
  .invoke .structConstruct [13] [(7,[14])],
  .invoke (.enumInit 0 0) [14] [(8,[15])],
  .invoke .storeTemp [9] [(9,[9])],
  .invoke .storeTemp [15] [(10,[15])],
  .ret [9,15],
  .invoke (.branchAlign 0) [] [(12,[])],
  .invoke .drop [12] [(13,[])],
  .invoke .drop [6] [(14,[])],
  .call 28 [] [] [16],
  .invoke (.enumInit 1 0) [16] [(16,[17])],
  .invoke .storeTemp [11] [(17,[11])],
  .invoke .storeTemp [17] [(18,[17])],
  .ret [11,17],
  .invoke (.branchAlign 0) [] [(20,[])],
  .invoke .drop [8] [(21,[])],
  .invoke .drop [2] [(22,[])],
  .invoke .drop [3] [(23,[])],
  .call 32 [] [] [18],
  .invoke (.enumInit 1 0) [18] [(25,[19])],
  .invoke .storeTemp [7] [(26,[7])],
  .invoke .storeTemp [19] [(27,[19])],
  .ret [7,19],
  .invoke (.const credit.val) [] [(29,[0])],
  .invoke .storeTemp [0] [(30,[0])],
  .call 36 [0] [0] [1],
  .ret [1],
  .invoke (.const debit.val) [] [(33,[0])],
  .invoke .storeTemp [0] [(34,[0])],
  .call 36 [0] [0] [1],
  .ret [1],
  .invoke .arrayNew [] [(37,[1])],
  .invoke .arrayAppend [1,0] [(38,[2])],
  .invoke .structConstruct [] [(39,[3])],
  .invoke .structConstruct [3,2] [(40,[4])],
  .invoke .storeTemp [4] [(41,[4])],
  .ret [4]]

/-- The statement relation for which the constructive runs are given. -/
def code (i : Nat) : Option PStmt := body[i]?.map Line.meaning

/-- Compare a listing of unmetered instructions to the entire program. -/
def matchesLines (p : V1.Sierra) (md : Meta) (ls : List Line) : Bool :=
  p.stmts.size == ls.length && ls.zipIdx.all fun x => decide (decode p md x.2 = some x.1)

/-- Every entry in a matched listing has this meaning on the original program. -/
theorem recorded_line {p : V1.Sierra} {md : Meta} {ls : List Line} {i : Nat} {line : Line}
    (ok : matchesLines p md ls = true) (found : ls[i]? = some line) :
    recorded True p md i = some line.meaning :=
  decode_sound (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    (line,i) (List.mk_mem_zipIdx_iff_getElem?.mpr found)))

/-- Check all statements including the failure paths and the three panic helpers. -/
def recognizes (p : V1.Sierra) (md : Meta) : Bool := matchesLines p md body

private theorem present {p : V1.Sierra} {md : Meta} {i : Nat} {s : PStmt}
    (ok : recognizes p md = true) (h : code i = some s) : recorded True p md i = some s := by
  obtain ⟨line, found, rfl⟩ := Option.map_eq_some_iff.mp h
  exact recorded_line ok found

/-- A run proved against the listed instructions runs on the checked Sierra program. -/
theorem recorded_run {p : V1.Sierra} {md : Meta} {H : Sierra.RunContext}
    {i : Nat} {V : Refine.Env Refine.Value} {vs : List Refine.Value}
    (ok : recognizes p md = true) (run : Returns code H i V vs) :
    Returns (recorded True p md) H i V vs := by
  induction run with
  | ret a b => exact .ret (present ok a) b
  | invoke a b c d e f _ ih => exact .invoke (present ok a) b c d e f ih
  | call a b _ d _ ih ih' => exact .call (present ok a) b ih d ih'

end HairyCairoChecker.V1.SourceSierra.Transfer
