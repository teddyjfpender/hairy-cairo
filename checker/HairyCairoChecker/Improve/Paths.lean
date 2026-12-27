import HairyCairoChecker.Improve.Carry

/-! # The paths of an entry point, for a property that a user states

`Optimized.Valid.carry_blind` asks for a property on all paths of the original. This file finds those paths
and proves that there are no others. `explore` runs the rows of an entry point with symbols in place of numbers,
follows every branch, and gives a list of `Path`: what each path asks of Starknet, what is known on it, and what
it returns. `explore_sound` says that every run of the original shows one of them. It needs no loop
and no recursion, because the number of steps is bounded.

The rows and the meaning of the libfuncs come from a literal `Excerpt` that a tool writes. The kernel of Lean runs `explore`
on the literal. `Join.reads` compares the literal with the two programs that `accept` accepted, and a compiled program
runs that comparison.

Three parts of a call have names: the calldata, the replies of Starknet, and what the hash builtin computes. An operation that
`act` does not know can give any result, so a path through it says less. It is never left out.
-/

namespace HairyCairoChecker.Improve.Paths

open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Simulation (Row Listing Lts)
open HairyCairoSpec.Trust (AirFns)
open HairyCairoChecker.Gas.Pointers (strictSem)

/-! ## The literal -/

/-- What the paths need to know about a libfunc. -/
structure Lib where
  /-- Its id. -/
  id : Nat
  /-- How the comparison reads it. -/
  decl : Decl
  /-- Its implementation, for a libfunc whose meaning is not in `decl`. -/
  impl : Option Impl := none
  /-- The shapes of its operands, unless `decl` has its meaning. -/
  takes : List Shape := []
  /-- The shapes of its results on each branch, as far as they are of use. -/
  gives : List (List Shape) := []

/-- The meaning is in `decl`. -/
def Lib.plain (l : Lib) : Bool := match l.decl with
  | .known _ => true
  | _ => false

/-- Rows of a program by number, as a search tree, because the kernel reads a long list slowly. -/
inductive Rows where
  /-- These rows, and the number of the first one. -/
  | leaf (start : Nat) (rows : List Row)
  /-- The rows below `cut`, and the others. -/
  | node (cut : Nat) (below above : Rows)

/-- The parts of the tree. -/
def Rows.parts : Rows → List (Nat × List Row)
  | .leaf start rows => [(start, rows)]
  | .node _ below above => below.parts ++ above.parts

/-- The row at this place. -/
def Rows.at : Rows → Nat → Option Row
  | .leaf start rows, i => if start ≤ i then rows[i - start]? else none
  | .node cut below above, i => if i < cut then below.at i else above.at i

/-- Change each row. -/
def Rows.map (f : Row → Row) : Rows → Rows
  | .leaf start rows => .leaf start (rows.map f)
  | .node cut below above => .node cut (below.map f) (above.map f)

/-- An entry point and everything that it can reach. -/
structure Excerpt where
  /-- Its place in the table of entry points of the comparison. -/
  entry : Nat
  /-- Its first statement and its parameters. -/
  start : Nat × List Nat
  /-- The rows that it can reach. -/
  code : Rows
  /-- The libfuncs of these rows, in short parts, with the smallest id of each. The part with the largest ids is the first
  one in the list. -/
  libs : List (Nat × List Lib)

/-- The libfunc with this id. -/
def libIn : List (Nat × List Lib) → Nat → Option Lib
  | [], _ => none
  | (a, libs) :: rest, id => if a ≤ id then libs.find? (·.id == id) else libIn rest id

/-! ## Numbers and values with names -/

/-- What a call has: the hash builtin, the memory, the calldata, and the answers of Starknet in order. -/
structure Scene where
  /-- What the hash builtins compute. -/
  air : AirFns
  /-- The memory of the run. -/
  heap : Heap
  /-- Where the calldata starts. -/
  first : Felt
  /-- Where the calldata ends. -/
  last : Felt
  /-- What Starknet answered. -/
  answers : List Answer

/-- Word `k` of the calldata. -/
def Scene.word (C : Scene) (k : Nat) : Felt := (C.heap (C.first + Felt.ofNat' k).val).getD 0

/-- Word `i` of value `j` in answer `k`. -/
def Scene.told (C : Scene) (k j i : Nat) : Felt :=
  match C.answers[k]? with
  | some (.done data) => ((data[j]?.bind (·[i]?)).getD 0)
  | _ => 0

/-- A number with a name. -/
inductive Num where
  /-- This number. -/
  | lit (n : Nat)
  /-- A word of the calldata. -/
  | word (k : Nat)
  /-- Word `i` of value `j` in answer `k`. -/
  | told (k j i : Nat)
  /-- The Pedersen hash. -/
  | hash (x y : Num)
  /-- The base address of a storage variable. -/
  | base (x : Num)
  /-- The sum in the field. -/
  | add (x y : Num)
  /-- The difference in the field. -/
  | sub (x y : Num)
  /-- The sum without its carry. -/
  | addWord (x y : Num)
  /-- The difference with a borrow. -/
  | subWord (x y : Num)
deriving DecidableEq, Repr

/-- The hash builtin on two numbers. -/
def hashOf (F : AirFns) (x y : Felt) : Felt := (F.pedersen [x, y]).headD 0

/-- `storage_base_address_from_felt252`. -/
def baseOf (x : Felt) : Felt := Felt.ofNat' (x.val % storageBound)

/-- The number. -/
def Num.eval (C : Scene) : Num → Nat
  | .lit n => n
  | .word k => (C.word k).val
  | .told k j i => (C.told k j i).val
  | .hash x y => (hashOf C.air (Felt.ofNat' (x.eval C)) (Felt.ofNat' (y.eval C))).val
  | .base x => (Felt.ofNat' (x.eval C % storageBound)).val
  | .add x y => (Felt.ofNat' (x.eval C) + Felt.ofNat' (y.eval C)).val
  | .sub x y => (Felt.ofNat' (x.eval C) - Felt.ofNat' (y.eval C)).val
  | .addWord x y => (x.eval C + y.eval C) % wordBound
  | .subWord x y => (wordBound + x.eval C - y.eval C) % wordBound

/-- What a test on a path has shown. -/
inductive Found where
  /-- The first number is smaller. -/
  | lt (x y : Num)
  /-- The first number is not larger. -/
  | le (x y : Num)
  /-- The numbers differ. -/
  | ne (x y : Num)
  /-- The sum is below `2^128`. -/
  | fits (x y : Num)
  /-- The sum is not below `2^128`. -/
  | over (x y : Num)
  /-- The numbers are equal. -/
  | eq (x y : Num)
  /-- The calldata does not end after `k` words. -/
  | more (k : Nat)
  /-- The calldata ends after `k` words. -/
  | done (k : Nat)
deriving DecidableEq, Repr

/-- The fact is true. -/
def Found.Holds (C : Scene) : Found → Prop
  | .lt x y => x.eval C < y.eval C
  | .le x y => x.eval C ≤ y.eval C
  | .ne x y => x.eval C ≠ y.eval C
  | .fits x y => x.eval C + y.eval C < wordBound
  | .over x y => wordBound ≤ x.eval C + y.eval C
  | .eq x y => x.eval C = y.eval C
  | .more k => C.first + Felt.ofNat' k ≠ C.last
  | .done k => C.first + Felt.ofNat' k = C.last

/-- What holds if the test fails. -/
def Found.no : Found → Found
  | .lt x y => .le y x
  | .le x y => .lt y x
  | .ne x y => .eq x y
  | .eq x y => .ne x y
  | .fits x y => .over x y
  | .over x y => .fits x y
  | .more k => .done k
  | .done k => .more k

theorem Found.no_iff {C : Scene} {f : Found} : f.no.Holds C ↔ ¬ f.Holds C := by
  cases f <;> simp only [no, Holds, ne_eq, Nat.not_lt, Nat.not_le, Decidable.not_not]

/-- A value with a name. -/
inductive Term where
  /-- Any value. -/
  | any
  /-- A number. -/
  | num (n : Num)
  /-- A cursor or the gas counter. -/
  | token
  /-- No members. -/
  | nil
  /-- A first member, and the rest. -/
  | cons (x y : Term)
  /-- An enum value. -/
  | variant (i : Nat) (x : Term)
  /-- The calldata after its first `k` words. -/
  | rest (k : Nat)
  /-- A box with word `k` of the calldata. -/
  | box (k : Nat)
  /-- A box with value `j` of answer `k`, which has `n` words. -/
  | reply (k j n : Nat)
  /-- An array of these numbers that the program made. -/
  | built (xs : List Num)
  /-- The reason of answer `k`, which is a failure. -/
  | failed (k : Nat)
deriving DecidableEq, Repr

/-- The value fits the term. -/
def Term.Is (C : Scene) : Term → Val → Prop
  | .any, _ => True
  | .num n, v => v = .word (n.eval C)
  | .token, v => v = .token
  | .nil, v => v = .nil
  | .cons x y, v => ∃ p q, v = .cons p q ∧ x.Is C p ∧ y.Is C q
  | .variant i x, v => ∃ p, v = .variant i p ∧ x.Is C p
  | .rest k, v => v = Shape.kept [C.first + Felt.ofNat' k, C.last]
  | .box k, v => v = Shape.kept [C.first + Felt.ofNat' k]
  | .reply k j n, v => ∃ p data, v = Shape.kept [p] ∧ C.answers[k]? = some (.done data) ∧
      data[j]? = some (Shape.between C.heap p.val (p.val + n))
  | .built xs, v => ∃ p, v = Shape.kept [p, p + Felt.ofNat' xs.length] ∧
      ∀ j n, xs[j]? = some n → C.heap (p.val + j) = some (Felt.ofNat' (n.eval C))
  -- The first case is a reply that is not the one in the record. No accepted run has it (`Join.reply`).
  | .failed k, v => v = .token ∨ ∃ p q, v = Shape.kept [p, q] ∧
      C.answers[k]? = some (.failed (Shape.span C.heap p.val q.val))

/-- As many values as terms, and each fits. -/
def AllIs (C : Scene) : List Term → List Val → Prop
  | [], [] => True
  | t :: ts, v :: vs => t.Is C v ∧ AllIs C ts vs
  | _, _ => False

/-- A struct with these members. -/
def Term.list : List Term → Term
  | [] => .nil
  | x :: xs => .cons x (.list xs)

/-- The first `n` members of a struct that has exactly `n`. -/
def Term.members : Nat → Term → Option (List Term)
  | 0, .nil => some []
  | n + 1, .cons x xs => (xs.members n).map (x :: ·)
  | _, _ => none

/-- A known value. -/
def Term.of : Val → Term
  | .word n => .num (.lit n)
  | .nil => .nil
  | .cons x y => .cons (.of x) (.of y)
  | _ => .any

/-! ## One operation -/

/-- What an operation does on one branch. -/
inductive Effect where
  /-- The branch cannot be taken. -/
  | never
  /-- These results, and these facts. -/
  | gives (results : List Term) (facts : List Found)
  /-- Nothing is known about the results. -/
  | unknown

/-- An operation with a fixed meaning. -/
def opOf : Op → List Term → Nat → Effect
  | .keep, [x], b => if b = 0 then .gives [x] [] else .never
  | .dup, [x], b => if b = 0 then .gives [x, x] [] else .never
  | .drop, [_], b => if b = 0 then .gives [] [] else .never
  | .nothing, [], b => if b = 0 then .gives [] [] else .never
  | .const v, [], b => if b = 0 then .gives [.of v] [] else .never
  | .build _, xs, b => if b = 0 then .gives [.list xs] [] else .never
  | .split n, [x], b => match x.members n with
    | some xs => if b = 0 then .gives xs [] else .never
    | none => .unknown
  | .limbs, [.cons (.num x) (.cons (.num y) .nil)], b =>
    if b = 0 then .gives [.num x, .num y] [.lt x (.lit wordBound), .lt y (.lit wordBound)] else .never
  | .init i, [x], b => if b = 0 then .gives [.variant i x] [] else .never
  | .pick _, [.variant i x], b => if b = i then .gives [x] [] else .never
  | .feltSplit, [_, .num x], b =>
    if b = 0 then .gives [.any, .num x] [.lt x (.lit wordBound)] else .gives [.any, .any, .any] [.le (.lit wordBound) x]
  | .addOver, [_, .num x, .num y], b =>
    if b = 0 then .gives [.any, .num (.addWord x y)] [.fits x y]
    else .gives [.any, .num (.addWord x y)] [.over x y]
  | .subOver, [_, .num x, .num y], b =>
    if b = 0 then .gives [.any, .num (.subWord x y)] [.le y x]
    else .gives [.any, .num (.subWord x y)] [.lt x y]
  | .feltAdd, [.num x, .num y], b => if b = 0 then .gives [.num (.add x y)] [] else .never
  | _, _, _ => .unknown

/-- The number is a field element, whatever the call is. -/
def Num.isWord : Num → Bool
  | .word _ | .told .. | .hash .. | .base _ | .add .. | .sub .. => true
  | _ => false

/-- A function of its operands, after its cursors. -/
def functionOf : Impl → List Term → Nat → Effect
  | .builtin .pedersen, [.num x, .num y], b => if b = 0 then .gives [.num (.hash x y)] [] else .never
  | .storageBase, [.num x], b => if b = 0 then .gives [.num (.base x)] [] else .never
  | .feltBinOp .add, [.num x, .num y], b => if b = 0 then .gives [.num (.add x y)] [] else .never
  | .feltBinOp .sub, [.num x, .num y], b =>
    if b = 0 then .gives [.num (if x.isWord ∧ y = .lit 0 then x else .sub x y)] [] else .never
  | .feltIsZero, [.num x], b => if b = 0 then .gives [] [.eq x (.lit 0)] else .gives [.num x] [.ne x (.lit 0)]
  | .wideInterval n, [.num x], b =>
    if b = 0 then .gives [.num x] (if x.isWord then [.lt x (.lit n)] else [])
    else .gives [] (if x.isWord then [.le (.lit n) x] else [])
  | .eq, [.num x, .num y], b => if b = 0 then .gives [] [.ne x y] else .gives [] [.eq x y]
  | .const c, [], b => if b = 0 then .gives [.num (.lit (Felt.ofInt c).val)] [] else .never
  | _, _, _ => .unknown

/-- What is in a box whose words are `at_`. -/
def opened (at_ : Nat → Num) : List Shape → Nat → Term
  | [], _ => .nil
  | .word _ :: ss, i => .cons (.num (at_ i)) (opened at_ ss (i + 1))
  | s :: ss, i => .cons .any (opened at_ ss (i + s.size))

/-- An operation that the comparison does not interpret, with the shapes of its operands and results. -/
def otherOf : Impl → List Shape → List (List Shape) → List Term → Nat → Effect
  | .arrayPopFront 1 false, [.array _], [[.array _, .box _], [.array _]], [.rest k], b =>
    if b = 0 then .gives [.rest (k + 1), .box k] [.more k] else if b = 1 then .gives [.rest k] [.done k] else .unknown
  | .unbox 1, [.box _], [[.word _]], [.box k], b => if b = 0 then .gives [.num (.word k)] [] else .never
  | .unbox n, [.box _], [[.struct ss]], [.reply k j m], b =>
    if b = 0 then if n = m ∧ Shape.total ss = n then .gives [opened (.told k j) ss 0] [] else .unknown else .never
  | .trim t, [.word _], [_, [.word _]], [.num x], b =>
    if b = 1 then .gives [.num x] [.ne x (.lit (Felt.ofInt t).val)] else if b = 0 then .gives [] [.eq x (.lit (Felt.ofInt t).val)]
    else .unknown
  | .arrayNew, [], [[.array _]], [], b => if b = 0 then .gives [.built []] [] else .never
  | .arrayAppend, [.array _, .word _], [[.array _]], [.built xs, .num x], b =>
    if b = 0 then .gives [.built (xs ++ [x])] [] else .never
  | _, _, _, _, _ => .unknown

/-- An operation that asks Starknet nothing. -/
def act (l : Lib) (args : List Term) (b : Nat) : Effect :=
  match l.decl, l.impl with
  | .known op, _ => opOf op args b
  | .function n, some i => match functionOf i (args.drop n) b with
    | .gives ts fs => .gives (List.replicate (min n args.length) .any ++ ts) fs
    | o => o
  | .other, some i => otherOf i l.takes l.gives args b
  | _, _ => .unknown

/-! ## System calls -/

/-- A system call on a path. -/
structure Ask where
  /-- Which one. -/
  op : SystemCall
  /-- Its arguments as words. `none` is an argument that the path does not know. -/
  args : List (Option (List Num))
  /-- The program took the branch for success. -/
  ok : Bool
deriving DecidableEq, Repr

/-- What the host sees of an argument. -/
def sent : Shape → Term → Option (List Num)
  | .word _, .num n => some [n]
  | .array _, .built xs | .struct [.array _], .cons (.built xs) .nil => if xs.length < PRIME then some xs else none
  | _, _ => none

/-- The results of a system call that succeeded, where `k` calls came before it. -/
def replied (k : Nat) : List Shape → Nat → List Term
  | [], _ => []
  | .word _ :: ss, j => .num (.told k j 0) :: replied k ss (j + 1)
  | .box n :: ss, j => .reply k j n :: replied k ss (j + 1)
  | _ :: ss, j => .any :: replied k ss (j + 1)

/-- The `m` results of a system call on branch `b`, after `k` other calls. -/
def Lib.results (l : Lib) (k b m : Nat) : List Term :=
  if b = 0 then .any :: .any :: replied k ((l.gives.headD []).drop 2) 0
  else if b = 1 then match l.gives[1]? with
    | some [_, _, Shape.array _] => if m = 3 then [.any, .any, .failed k] else List.replicate m .any
    | _ => List.replicate m .any
  else List.replicate m .any

/-! ## All paths -/

/-- A path from the entry point to its return. -/
structure Path where
  /-- What the tests on it have shown. -/
  facts : List Found
  /-- The system calls in order. -/
  asks : List Ask
  /-- What it returns. -/
  result : List Term
deriving DecidableEq, Repr

/-- A suspended caller. -/
structure Caller where
  /-- Where to resume. -/
  pc : Nat
  /-- Its other variables. -/
  saved : Refine.Env Term
  /-- Where to put the results. -/
  results : List Nat

/-- A place on a path. -/
structure Place where
  /-- Next statement. -/
  pc : Nat
  /-- Live variables. -/
  env : Refine.Env Term
  /-- Suspended callers. -/
  stack : List Caller
  /-- What is known. -/
  facts : List Found
  /-- The system calls so far, the last one first. -/
  asks : List Ask

/-- The branches of a statement, one after another. -/
def branches (go : Nat → Nat → List Nat → Option (List Path)) : Nat → List (Nat × List Nat) → Option (List Path)
  | _, [] => some []
  | b, (t, xs) :: brs => match go b t xs, branches go (b + 1) brs with
    | some ps, some qs => some (ps ++ qs)
    | _, _ => none

/-- Every path from here, with at most this many steps, or nothing if a path is longer or leaves the literal. -/
def explore (P : Excerpt) : Nat → Place → Option (List Path)
  | 0, _ => none
  | n + 1, s => match P.code.at s.pc with
    | none => none
    | some (.skip t) => explore P n { s with pc := t }
    | some (.call entry ps args xs) => match s.env.get args with
      | none => none
      | some vs => explore P n { s with pc := entry, env := .ofList ps vs, stack := ⟨s.pc + 1, s.env.drop args, xs⟩ :: s.stack }
    | some (.ret args) => match s.env.get args with
      | none => none
      | some vs => match s.stack with
        | [] => some [⟨s.facts, s.asks.reverse, vs⟩]
        | f :: k => explore P n { s with pc := f.pc, env := f.saved.setAll f.results vs, stack := k }
    | some (.op lib _ args brs) => match libIn P.libs lib, s.env.get args with
      | some l, some vs =>
        let on (t : Nat) (xs : List Nat) (outs : List Term) := { s with pc := t, env := (s.env.drop args).setAll xs outs }
        match l.decl, l.impl with
        | .syscall _, some (.syscallFrame op) => if l.gives.isEmpty then none else branches (fun b t xs =>
            explore P n { on t xs (l.results s.asks.length b xs.length) with
              asks := ⟨op, List.zipWith sent (l.takes.drop 2) (vs.drop 2), b == 0⟩ :: s.asks }) 0 brs
        | .syscall _, _ => none
        | _, _ => branches (fun b t xs => match act l vs b with
            | .never => some []
            | .gives outs fs =>
              if outs.length = xs.length then
                -- Two facts that exclude each other: no run is here.
                if fs.any fun f => s.facts.contains f.no then some []
                else explore P n { on t xs outs with facts := fs.filter (!s.facts.contains ·) ++ s.facts }
              else none
            | .unknown => explore P n (on t xs (List.replicate xs.length .any))) 0 brs
      | _, _ => none

/-- Every path of the entry point on these arguments. -/
def Excerpt.paths (P : Excerpt) (fuel : Nat) (args : List Term) : Option (List Path) :=
  explore P fuel ⟨P.start.1, .ofList P.start.2 args, [], [], []⟩

/-! ## What a path claims -/

/-- The words of an argument are these numbers, where the path knows them. -/
def Sent (C : Scene) : List (Option (List Num)) → List (List Felt) → Prop
  | [], [] => True
  | x :: xs, v :: vs => (∀ ns, x = some ns → v = ns.map fun n => Felt.ofNat' (n.eval C)) ∧ Sent C xs vs
  | _, _ => False

/-- The call of a path is this exchange with Starknet. -/
structure Ask.Is (C : Scene) (a : Ask) (e : EndToEnd.Event Request Reply) : Prop where
  /-- The same system call. -/
  op : e.request.selector = Felt.ofInt a.op.selector
  /-- The arguments that the path knows. -/
  args : Sent C a.args e.request.args
  /-- Where the program went on as after a success, Starknet answered with a success. -/
  ok : a.ok = true → ∃ data, e.response.answer = .done data

/-- As many exchanges as calls, and each fits. -/
def AskIs (C : Scene) : List Ask → List (EndToEnd.Event Request Reply) → Prop
  | [], [] => True
  | a :: as, e :: es => a.Is C e ∧ AskIs C as es
  | _, _ => False

/-- The run with these exchanges and results took this path. -/
structure Path.Is (C : Scene) (p : Path) (asked : List (EndToEnd.Event Request Reply)) (vs : List Val) : Prop where
  /-- What its tests have shown is true. -/
  facts : ∀ f ∈ p.facts, f.Holds C
  /-- Its system calls, all of them and in this order. -/
  asks : AskIs C p.asks asked
  /-- Its results. -/
  result : AllIs C p.result vs

end HairyCairoChecker.Improve.Paths
