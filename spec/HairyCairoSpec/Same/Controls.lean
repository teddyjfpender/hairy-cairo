import HairyCairoSpec.Same.GraphSound

/-!
# Test data for the checker of the same behaviour

Pairs of small programs. For each rule one harmless change is accepted, and next to it a wrong use of the
same rule is refused. The kernel runs the checker on all of them. A small search builds the graphs: it lets
the old program move alone as far as it can, then the new one, and then both. The checker trusts none of it.
-/

namespace HairyCairoSpec.Same.Controls

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Improve (Val Opened)
open HairyCairoSpec.Simulation (Listing Row)

/-! ## Programs -/

/-- The libfuncs of the test programs. -/
private def fns : List Fn := [
  .fn .add, .fn .sub, .fn .mul, .fn .isZero, .fn .equal, .lib 5 [1],                  -- 0 to 5
  .fn (.const (.word 0)), .fn (.const (.word 1)), .fn (.const (.word 2)),             -- 6 to 8
  .fn (.overSub 256), .fn (.overAdd 256), .fn (.trimLast 256), .fn (.trimLast 255),   -- 9 to 12
  .fn (.trim (.word 0)), .fn (.below 128), .fn (.below 129), .fn (.constrain 128),    -- 13 to 16
  .fn (.build 2), .fn (.split 2), .fn (.init 1 0), .fn (.init 1 1), .fn (.pick 1),    -- 17 to 21
  .fn .not, .fn .append, .fn .length, .fn (.front true), .fn (.front false),          -- 22 to 26
  .fn .base, .fn (.const (.word (baseBound + 3))), .fn (.const (.word 3)),            -- 27 to 29
  .fn (.const (.word 4)), .fn .divide, .fn (.const (.word 7)), .fn (.tag 1),          -- 30 to 33
  .fn .halves, .fn (.below (2 ^ 128)), .lib 36 [0, 1], .fn (.const .nil),             -- 34 to 37
  .fn .copy, .fn .keep, .fn .wideZero, .fn (.const (.wide 0 0)),                      -- 38 to 41
  .fn (.const (.word (2 ^ 128 * 3 + 7))), .fn (.const (.variant 1 .nil)), .fn .which] -- 42 to 44

private def ask := 90
private def tell := 91
private def withdraw := 92
private def refund := 93
private def hint := 94
private def look := 95

private def decl (lib : Nat) : Option Decl :=
  if lib = ask ∨ lib = tell then some (.syscall [3, 3]) else
  if lib = withdraw then some .withdraw else if lib = refund then some .refund else
  if lib = hint then some (.other 0) else
  if lib = look then some (.sure 2 (.sole look [1, 1]) 1) else (fns[lib]?).map (.sure 0)

/-- The same with withdrawals of gas that always succeed. -/
private def funded (lib : Nat) : Option Decl :=
  if lib = withdraw then some (.sure 2 (.sole withdraw [0, 0])) else decl lib

/-- One step of a program that goes on with the next statement. -/
private def one (i lib : Nat) (args xs : List Nat) : Row := .op lib 0 args [(i + 1, xs)]

/-- The entry point has the parameters `params`. -/
private def program (params : List Nat) (rows : List Row) : Listing := ⟨rows.toArray, #[(0, params)]⟩

/-! ## A small search -/

private structure Here where
  src : Nat
  tgt : Nat
  old : Places
  new : Places
  held : Opened := []
  held' : Opened := []
  known : Known := []

private def walk (decl : Nat → Option Decl) (p q : Listing) : Nat → Here → Array Node → Array Node
  | 0, _, ns => ns
  | fuel + 1, s, ns =>
    let i := ns.size
    let node (tag : Tag) : Node := ⟨s.src, s.tgt, s.old, s.new, s.held, s.held', s.known, tag, fuel, fuel, 0⟩
    let all (ss : List Here) (tag : List Go → Tag) : Array Node :=
      let (ns, gs) := ss.foldl (fun (ns, gs) s => (walk decl p q fuel s ns, gs ++ [⟨ns.size, none⟩])) (ns.push default, [])
      ns.setIfInBounds i (node (tag gs))
    match alone decl p s.src s.held s.old s.known, alone decl q s.tgt s.held' s.new s.known with
    | some as, _ => all (as.map fun a =>
        { s with src := a.to, old := a.places, held := a.held, known := a.known ++ s.known }) .left
    | none, some as => all (as.map fun a =>
        { s with tgt := a.to, new := a.places, held' := a.held, known := a.known ++ s.known }) .right
    | none, none => match p.rows[s.src]?, q.rows[s.tgt]? with
      | some (.op lib _ args brs), some (.op _ _ args' brs') =>
        let es := (s.old.reads args).getD []
        let binds (n : Nat) := ((decl lib).bind (·.binds es (node (.op [])).fresh n)).getD []
        all ((brs.zip brs').map fun (b, b') => { s with
          src := b.1, tgt := b'.1, old := s.old.bind args b.2 (binds b.2.length)
          new := s.new.bind args' b'.2 (binds b.2.length) }) .op
      | some (.ret args), _ => ns.push (node (.ret ⟨0, some ((s.old.reads args).getD []).toArray⟩))
      | _, _ => ns

/-- `n` arguments, `m` results. -/
private def graph (n m : Nat) (old new : List Row) (decl : Nat → Option Decl := decl) : Array (List Deal) × Array Node :=
  let ps := List.range n
  let start := params ps (news 0 n)
  (#[[⟨news 0 m, news 0 m, []⟩]], walk decl (program ps old) (program ps new) 40 { src := 0, tgt := 0, old := start, new := start } #[])

private def verdict (n m : Nat) (old new : List Row) (decl : Nat → Option Decl := decl) : Bool :=
  let g := graph n m old new decl
  accepts decl (program (List.range n) old) (program (List.range n) new) g.1 g.2 0 (0, List.range n) (0, List.range n)

/-! ## Independent operations in another order -/

private def sum := [one 0 0 [0, 1] [3], one 1 2 [2, 2] [4], .ret [3, 4]]

theorem reordered : verdict 3 2 sum [one 0 2 [2, 2] [4], one 1 0 [0, 1] [3], .ret [3, 4]] = true := by decide +kernel
/-- The results change places. -/
theorem reordered_results : verdict 3 2 sum [one 0 2 [2, 2] [4], one 1 0 [0, 1] [3], .ret [4, 3]] = false := by
  decide +kernel

theorem commuted : verdict 3 2 sum [one 0 0 [1, 0] [3], one 1 2 [2, 2] [4], .ret [3, 4]] = true := by decide +kernel
/-- A difference does not commute. -/
theorem commuted_difference : verdict 2 1 [one 0 1 [0, 1] [3], .ret [3]] [one 0 1 [1, 0] [3], .ret [3]] = false := by
  decide +kernel
/-- Nor does an operation that the checker does not look into. -/
theorem commuted_unknown : verdict 2 1 [one 0 5 [0, 1] [3], .ret [3]] [one 0 5 [1, 0] [3], .ret [3]] = false := by
  decide +kernel

/-! ## Checks -/

/-- Fail with constant `c` if variable `x` is zero, then with constant `d` if `y` is. -/
private def checks (x y c d : Nat) : List Row := [
  one 0 38 [x] [x, 2], .op 3 0 [2] [(5, []), (2, [3])], one 2 38 [y] [y, 2], .op 3 0 [2] [(7, []), (4, [3])], .ret [0],
  one 5 c [] [4], .ret [4], one 7 d [] [4], .ret [4]]

theorem checks_reordered : verdict 2 1 (checks 0 1 7 7) (checks 1 0 7 7) = true := by decide +kernel
/-- The two checks fail in different ways, so the first one decides. -/
theorem checks_with_other_failures : verdict 2 1 (checks 0 1 7 8) (checks 1 0 8 7) = false := by decide +kernel
/-- A check gets lost. -/
theorem check_dropped : verdict 2 1 (checks 0 1 7 7) (checks 0 0 7 7) = false := by decide +kernel
/-- A check that was made before is not needed again. -/
theorem check_repeated : verdict 1 1 (checks 0 0 7 8) [
    one 0 38 [0] [0, 2], .op 3 0 [2] [(3, []), (2, [2])], .ret [0], one 3 7 [] [4], .ret [4]] = true := by decide +kernel

/-- Give the constants `yes` and `no` for the two branches of `row`. -/
private def asked (row : List (Nat × List Nat) → Row) (first second : List Nat) (yes no : Nat) : List Row :=
  [row [(1, first), (3, second)], one 1 yes [] [9], .ret [9], one 3 no [] [9], .ret [9]]

/-- The branch for zero of a difference is the branch for equal numbers. -/
private def difference (yes no : Nat) : List Row :=
  [one 0 1 [0, 1] [2], .op 3 0 [2] [(2, []), (4, [3])], one 2 yes [] [9], .ret [9], one 4 no [] [9], .ret [9]]

theorem difference_zero : verdict 2 1 (difference 7 6) (asked (.op 4 0 [0, 1]) [] [] 6 7) = true := by decide +kernel
/-- Branch 1 of the comparison is for equal numbers. -/
theorem difference_zero_flipped : verdict 2 1 (difference 7 6) (asked (.op 4 0 [0, 1]) [] [] 7 6) = false := by
  decide +kernel
/-- Comparisons have no order of operands. -/
theorem equal_commuted : verdict 2 1 (asked (.op 4 0 [0, 1]) [] [] 6 7) (asked (.op 4 0 [1, 0]) [] [] 6 7) = true := by
  decide +kernel
theorem wide_zero : verdict 1 1 (asked (.op 40 0 [0]) [] [1] 7 6) (asked (.op 40 0 [0]) [] [1] 7 6) = true := by
  decide +kernel
/-- Zero as a number is not zero as a `u256`. -/
theorem wide_zero_is_no_word : verdict 1 1 (asked (.op 40 0 [0]) [] [1] 7 6) (asked (.op 3 0 [0]) [] [1] 7 6) = false := by
  decide +kernel

/-! ## Comparisons with zero and with bounds -/

/-- `x - c` with a branch for a negative difference. -/
private def less (c yes no : Nat) : List Row := [
  one 0 c [] [1], .op 9 0 [0, 1] [(2, [2]), (4, [3])], one 2 yes [] [9], .ret [9], one 4 no [] [9], .ret [9]]

theorem less_than_one : verdict 1 1 (less 7 6 7) (asked (.op 3 0 [0]) [] [1] 7 6) = true := by decide +kernel
/-- One is also less than two. -/
theorem less_than_two : verdict 1 1 (less 8 6 7) (asked (.op 3 0 [0]) [] [1] 7 6) = false := by decide +kernel
/-- Nothing is less than zero. -/
theorem less_than_zero : verdict 1 1 (less 6 6 7) [one 0 6 [] [9], .ret [9]] = true := by decide +kernel
theorem less_than_zero_never : verdict 1 1 (less 6 6 7) [one 0 7 [] [9], .ret [9]] = false := by decide +kernel
theorem trimmed_zero : verdict 1 1 (asked (.op 13 0 [0]) [] [1] 7 6) (asked (.op 3 0 [0]) [] [1] 7 6) = true := by
  decide +kernel

/-- The number that a check for zero hands on, or 0 or 1. -/
private def nonzero (check c : Nat) : List Row :=
  [one 0 38 [0] [0, 1], .op check 0 [1] [(2, []), (4, [2])], one 2 c [] [9], .ret [9], .ret [2]]
/-- For zero it returns 0, which is the number itself. -/
theorem zero_or_itself : verdict 1 1 (nonzero 3 6) [.ret [0]] = true := by decide +kernel
theorem one_or_itself : verdict 1 1 (nonzero 3 7) [.ret [0]] = false := by decide +kernel
theorem nonzero_value : verdict 1 1 (nonzero 3 6) (nonzero 13 6) = true := by decide +kernel
theorem nonzero_value_other : verdict 1 1 (nonzero 3 6) (nonzero 13 7) = false := by decide +kernel

/-- `x + 1`, or a failure. -/
private def next : List Row := [one 0 7 [] [1], .op 10 0 [0, 1] [(2, [2]), (3, [3])], .ret [2], one 3 6 [] [9], .ret [9]]
/-- Leave the last number out with libfunc `lib`, and add 1. -/
private def trimmed (lib : Nat) : List Row :=
  [.op lib 0 [0] [(3, []), (1, [2])], one 1 7 [] [1], one 2 0 [2, 1] [9], one 3 6 [] [9], .ret [9]]
private def trimmed' (lib : Nat) : List Row :=
  [.op lib 0 [0] [(4, []), (1, [2])], one 1 7 [] [1], one 2 0 [2, 1] [9], .ret [9], one 4 6 [] [9], .ret [9]]

theorem next_trimmed : verdict 1 1 next (trimmed' 11) = true := by decide +kernel
/-- Another last number. -/
theorem next_trimmed_other : verdict 1 1 next (trimmed' 12) = false := by decide +kernel
/-- The code for a failure runs also after a sum. -/
theorem next_falls_through : verdict 1 1 next (trimmed 11) = false := by decide +kernel

/-- The result of a subtraction, `yes` for the branch that returns it. -/
private def minus_ (swapped : Bool) : List Row :=
  [.op 9 0 (if swapped then [1, 0] else [0, 1]) [(1, [2]), (2, [3])], .ret [2], one 2 6 [] [9], .ret [9]]
private def minus' (negative : Bool) : List Row :=
  [one 0 38 [0] [0, 4], one 1 38 [1] [1, 5], .op 9 0 [4, 5] [(3, [2]), (5, [3])], one 3 1 [0, 1] [9], .ret [9],
    if negative then one 5 1 [0, 1] [9] else one 5 6 [] [9], .ret [9]]

/-- A difference that is not negative is the difference in the field. -/
theorem known_difference : verdict 2 1 (minus_ false) (minus' false) = true := by decide +kernel
theorem known_difference_other : verdict 2 1 (minus_ true) (minus' false) = false := by decide +kernel
/-- The bound is added to a negative one. -/
theorem negative_difference : verdict 2 1 [.op 9 0 [0, 1] [(1, [2]), (2, [2])], .ret [2], .ret [2]] (minus' true) = false := by
  decide +kernel

/-- A number below a bound stays as it is. -/
private def bounded (lib : Nat) (own : Bool) : List Row :=
  [one 0 38 [0] [0, 2], .op lib 0 [2] [(2, [1]), (3, [])], .ret [if own then 0 else 1], one 3 6 [] [9], .ret [9]]

theorem below_keeps : verdict 1 1 (bounded 14 false) (bounded 14 true) = true := by decide +kernel
theorem below_other_bound : verdict 1 1 (bounded 14 false) (bounded 15 false) = false := by decide +kernel
theorem below_constrain : verdict 1 1 (bounded 14 false)
    [.op 16 0 [0] [(1, [1]), (2, [2])], .ret [1], one 2 6 [] [9], .ret [9]] = true := by decide +kernel
/-- The branches of a bound change places. -/
theorem below_flipped : verdict 1 1 (bounded 14 false)
    [.op 16 0 [0] [(2, [1]), (1, [1])], .ret [1], one 2 6 [] [9], .ret [9]] = false := by decide +kernel
theorem halves_low : verdict 1 1 [.op 34 0 [0] [(1, [1]), (2, [2, 3])], .ret [1], one 2 6 [] [9], .ret [9]] (bounded 35 true) =
    true := by decide +kernel
/-- The low half of a larger number is not the number. -/
theorem halves_wide : verdict 1 1 [.op 34 0 [0] [(1, [1]), (2, [2, 1])], .ret [1], .ret [1]]
    [.ret [0]] = false := by decide +kernel

/-! ## Constants and storage addresses -/

private def constant (c : Nat) : List Row := [one 0 c [] [9], .ret [9]]

theorem folded_sum : verdict 0 1 [one 0 29 [] [1], one 1 30 [] [2], one 2 0 [1, 2] [3], .ret [3]] (constant 32) = true := by
  decide +kernel
theorem folded_sum_other : verdict 0 1 [one 0 29 [] [1], one 1 30 [] [2], one 2 0 [1, 2] [3], .ret [3]] (constant 30) = false := by
  decide +kernel
/-- The address of a variable in storage at compile time. -/
theorem folded_base : verdict 0 1 [one 0 28 [] [1], one 1 27 [1] [2], .ret [2]] (constant 29) = true := by decide +kernel
/-- The number itself is not the address. -/
theorem folded_base_other : verdict 0 1 [one 0 28 [] [1], one 1 27 [1] [2], .ret [2]] (constant 28) = false := by
  decide +kernel
/-- 7 = 1 * 4 + 3. -/
private def division (first : Bool) : List Row :=
  [one 0 32 [] [1], one 1 30 [] [2], one 2 31 [1, 2] [3, 4], .ret [if first then 3 else 4]]
theorem folded_division : verdict 0 1 (division true) (constant 7) = true := by decide +kernel
theorem folded_remainder : verdict 0 1 (division false) (constant 7) = false := by decide +kernel
/-- The branch of a constant is known. -/
theorem folded_branch : verdict 0 1 [one 0 29 [] [1], .op 3 0 [1] [(2, []), (4, [2])], one 2 6 [] [9], .ret [9], .ret [2]]
    (constant 29) = true := by decide +kernel
theorem folded_branch_other : verdict 0 1 [one 0 29 [] [1], .op 3 0 [1] [(2, []), (4, [2])], one 2 6 [] [9], .ret [9], .ret [2]]
    (constant 6) = false := by decide +kernel
/-- `u128s_from_felt252` gives the high part first. -/
private def halved (first : Bool) : List Row :=
  [one 0 42 [] [1], .op 34 0 [1] [(2, [2]), (3, [3, 4])], .ret [2], .ret [if first then 3 else 4]]
theorem folded_high : verdict 0 1 (halved true) (constant 29) = true := by decide +kernel
theorem folded_low : verdict 0 1 (halved false) (constant 29) = false := by decide +kernel
/-- Variant 1 without a value from the number 1. -/
theorem folded_tag : verdict 0 1 [one 0 7 [] [1], one 1 33 [1] [2], .ret [2]] (constant 43) = true := by decide +kernel
theorem folded_tag_other : verdict 0 1 [one 0 6 [] [1], one 1 33 [1] [2], .ret [2]] (constant 43) = false := by decide +kernel

/-! ## Structs, enums and arrays -/

private def rebuilt (swapped : Bool) : List Row :=
  [one 0 18 [0] [1, 2], one 1 17 (if swapped then [2, 1] else [1, 2]) [3], .ret [3]]

theorem struct_rebuilt : verdict 1 1 (rebuilt false) [.ret [0]] = true := by decide +kernel
theorem struct_swapped : verdict 1 1 (rebuilt true) [.ret [0]] = false := by decide +kernel
theorem struct_opened : verdict 2 1 [one 0 17 [0, 1] [2], one 1 18 [2] [3, 4], .ret [4]] [.ret [1]] = true := by
  decide +kernel
theorem struct_opened_other : verdict 2 1 [one 0 17 [0, 1] [2], one 1 18 [2] [3, 4], .ret [4]] [.ret [0]] = false := by
  decide +kernel

/-- Take an enum apart and build variants `a` and `b` again. -/
private def variants (a b : Nat) : List Row :=
  [.op 21 0 [0] [(1, [1]), (3, [1])], one 1 a [1] [2], .ret [2], one 3 b [1] [2], .ret [2]]

theorem enum_rebuilt : verdict 1 1 (variants 19 20) [.ret [0]] = true := by decide +kernel
theorem enum_other_variant : verdict 1 1 (variants 19 19) [.ret [0]] = false := by decide +kernel
theorem enum_negated : verdict 1 1 [one 0 22 [0] [1], one 1 22 [1] [2], .ret [2]] [.ret [0]] = true := by decide +kernel
theorem enum_negated_once : verdict 1 1 [one 0 22 [0] [1], .ret [1]] [.ret [0]] = false := by decide +kernel
/-- The branch of a negated Boolean. -/
private def negated : List Row :=
  [one 0 22 [0] [1], .op 21 0 [1] [(2, [2]), (4, [2])], one 2 6 [] [9], .ret [9], one 4 7 [] [9], .ret [9]]
theorem negated_branch : verdict 1 1 negated (asked (.op 21 0 [0]) [2] [2] 7 6) = true := by decide +kernel
theorem negated_branch_flipped : verdict 1 1 negated (asked (.op 21 0 [0]) [2] [2] 6 7) = false := by decide +kernel

/-- The number of a Boolean, computed or by cases. -/
theorem bool_number : verdict 1 1 [one 0 44 [0] [1], .ret [1]] (asked (.op 21 0 [0]) [2] [2] 6 7) = true := by decide +kernel
theorem bool_number_flipped : verdict 1 1 [one 0 44 [0] [1], .ret [1]] (asked (.op 21 0 [0]) [2] [2] 7 6) = false := by
  decide +kernel

/-- An array of the two arguments. -/
private def pair : List Row := [one 0 37 [] [2], one 1 23 [2, 0] [3], one 2 23 [3, 1] [4]]

theorem array_length : verdict 2 1 (pair ++ [one 3 24 [4] [5], .ret [5]]) (constant 8) = true := by decide +kernel
theorem array_length_other : verdict 2 1 (pair ++ [one 3 24 [4] [5], .ret [5]]) (constant 7) = false := by decide +kernel
theorem array_first : verdict 2 1 (pair ++ [.op 25 0 [4] [(4, [5, 6]), (5, [5])], .ret [6], .ret [0]]) [.ret [0]] = true := by
  decide +kernel
theorem array_first_other : verdict 2 1 (pair ++ [.op 25 0 [4] [(4, [5, 6]), (5, [5])], .ret [6], .ret [0]]) [.ret [1]] =
    false := by decide +kernel
theorem array_second : verdict 2 1 (pair ++ [.op 26 0 [4] [(4, [5, 6]), (5, [])], .op 26 0 [5] [(6, [7, 8]), (5, [])], .ret [0],
    .ret [8]]) [.ret [1]] = true := by decide +kernel
/-- An unknown array may be empty. -/
theorem array_unknown : verdict 1 1 [.op 26 0 [0] [(1, [5, 6]), (2, [])], .ret [6], one 2 6 [] [9], .ret [9]]
    [.op 26 0 [0] [(1, [5, 6]), (2, [])], .ret [6], one 2 7 [] [9], .ret [9]] = false := by decide +kernel

/-! ## Calls that only one program makes -/

/-- Call the function at statement 2, which adds the constant `c`. -/
private def helper (c : Nat) : List Row :=
  [.call 2 [0] [0] [1], .ret [1], one 2 c [] [1], one 3 0 [0, 1] [2], .ret [2]]

theorem inlined : verdict 1 1 (helper 8) [one 0 8 [] [1], one 1 0 [1, 0] [2], .ret [2]] = true := by decide +kernel
theorem inlined_other : verdict 1 1 (helper 8) [one 0 7 [] [1], one 1 0 [1, 0] [2], .ret [2]] = false := by decide +kernel

/-! ## What stays in order -/

/-- Two system calls with the operands `x` and `y`. -/
private def calls (first second x y : Nat) : List Row := [
  .op first 0 [0, 1, x] [(1, [0, 1, 4]), (2, [0, 1, 4])], .op second 0 [0, 1, y] [(3, [0, 1, 5]), (2, [0, 1, 4])],
  .ret [4], .ret [5]]

theorem calls_kept : verdict 4 1 (calls ask tell 2 3) (calls ask tell 2 3) = true := by decide +kernel
theorem calls_swapped : verdict 4 1 (calls ask tell 2 3) (calls tell ask 3 2) = false := by decide +kernel
theorem calls_other_data : verdict 4 1 (calls ask tell 2 3) (calls ask tell 3 2) = false := by decide +kernel

/-- A function runs before or after a system call. -/
private def around (before : Bool) : List Row := if before then
    [one 0 38 [2] [2, 5], one 1 0 [5, 3] [6], .op ask 0 [0, 1, 2] [(3, [0, 1, 4]), (3, [0, 1, 4])], .ret [4, 6]]
  else [one 0 38 [2] [2, 5], .op ask 0 [0, 1, 2] [(2, [0, 1, 4]), (2, [0, 1, 4])], one 2 0 [3, 5] [6], .ret [4, 6]]
theorem moved_over_call : verdict 4 2 (around true) (around false) = true := by decide +kernel
/-- A system call that depends on a check stays behind it. -/
private def guarded (first : Bool) : List Row := if first then
    [.op 3 0 [3] [(1, []), (2, [6])], .ret [2], .op ask 0 [0, 1, 2] [(3, [0, 1, 4]), (3, [0, 1, 4])], .ret [4]]
  else [one 0 38 [2] [2, 5], .op ask 0 [0, 1, 2] [(2, [0, 1, 4]), (2, [0, 1, 4])], .op 3 0 [3] [(3, []), (4, [6])],
    .ret [5], .ret [4]]
theorem check_moved_over_call : verdict 4 1 (guarded true) (guarded false) = false := by decide +kernel

/-- Two choices of a prover need not agree. -/
private def choices (x y : Nat) : List Row :=
  [one 0 38 [0] [0, 3], one 1 hint [0] [1], one 2 hint [3] [2], .ret [x, y]]
theorem choice_shared : verdict 1 2 (choices 1 2) (choices 1 2) = true := by decide +kernel
theorem choice_swapped : verdict 1 2 (choices 1 2) (choices 2 1) = false := by decide +kernel

/-- A withdrawal of gas is a step of both programs, a refund is not. -/
private def paid (back : Bool) : List Row :=
  [.op withdraw 0 [0, 1] [(1, [2, 3]), (2, [2, 3])], if back then one 1 refund [3] [3] else one 1 39 [3] [3], .ret [2, 3]]
theorem refund_dropped : verdict 2 2 (paid true) (paid false) = true := by decide +kernel
theorem withdrawal_dropped : verdict 2 2 (paid true) [.ret [0, 1]] = false := by decide +kernel

/-! ## Forged graphs -/

/-- The verdict on a graph after a change. -/
private def forged (change : Array Node → Array Node) (deals : List Deal := [⟨news 0 2, news 0 2, []⟩]) : Bool :=
  let new := [one 0 2 [2, 2] [4], one 1 0 [0, 1] [3], .ret [3, 4]]
  accepts decl (program [0, 1, 2] sum) (program [0, 1, 2] new) #[deals] (change (graph 3 2 sum new).2) 0 (0, [0, 1, 2]) (0, [0, 1, 2])

theorem original : forged id = true := by decide +kernel
/-- The graph claims a fact that nothing shows. -/
theorem forged_fact : forged (·.modify 1 fun n => { n with known := [(.atom 0, 1)] }) = false := by decide +kernel
/-- A variable is said to hold something else. -/
theorem forged_place : forged (·.modify 2 fun n => { n with old := ((0, 3), .atom 0) :: n.old }) = false := by decide +kernel
/-- A program may not move alone for ever. -/
theorem forged_rank : forged (·.map fun n => { n with rank := 5 }) = false := by decide +kernel
/-- The two return other things than the graph says. -/
theorem forged_return : forged id [⟨[.atom 0, .atom 1], [.atom 1, .atom 0], []⟩] = false := by decide +kernel
/-- A way to return that needs a fact. -/
theorem forged_return_fact : forged id [⟨news 0 2, news 0 2, [(.atom 0, 1)]⟩] = false := by decide +kernel
/-- The last node is missing. -/
theorem forged_end : forged (·.pop) = false := by decide +kernel

/-! ## Functions that both programs call

Function `count` calls itself until its first argument is zero. The new one takes its arguments in the
other order. -/

/-- `count n s = if n = 0 then s else count (n - 1) (s + c)`. -/
private def loop (flip : Bool) (c : Nat) : List Row :=
  let ps := if flip then [1, 0] else [0, 1]
  [.call 2 ps ps [2], .ret [2],
    .op 3 0 [0] [(3, []), (4, [3])], .ret [1],
    one 4 7 [] [4], one 5 1 [3, 4] [5], one 6 c [] [6], one 7 0 [1, 6] [7],
    .call 2 ps (if flip then [7, 5] else [5, 7]) [8], .ret [8]]

private def loops (c c' : Nat) (result : Ex) : Bool :=
  let x := Ex.atom 0
  let y := Ex.atom 1
  let one_ := Ex.lit (.word 1)
  let k : Known := [(x.same (.lit (.word 0)), 0)]
  let n (src tgt : Nat) (old new : Places) (known : Known) (tag : Tag) (rank rank' post : Nat) : Node :=
    ⟨src, tgt, old, new, [], [], known, tag, rank, rank', post⟩
  let ps (es : List (Nat × Ex)) : Places := es.map fun e => ((0, e.1), e.2)
  let start := ps [(0, x), (1, y)]
  let zero : Known := [(x.same (.lit (.word 0)), 1)]
  let old := (alone decl (program [0, 1] (loop false c)) 2 [] start []).getD []
  let new := fun ks => (alone decl (program [0, 1] (loop true c')) 2 [] start ks).getD []
  let line (first : Bool) (from_ : Nat) (s : Places) (len : Nat) : List Places :=
    (List.range len).foldl (fun acc j =>
      let s := (acc.getLast?).getD s
      let p := program [0, 1] (if first then loop false c else loop true c')
      acc ++ [((alone decl p (from_ + j) [] s k).getD []).headD default |>.places]) [s]
  let a := line true 4 ((old.getD 1 default).places) 4
  let b := line false 4 (((new k).getD 0 default).places) 4
  let nodes : Array Node := #[
    n 0 0 start start [] (.call ⟨2, none⟩ [⟨1, none⟩]) 0 0 0,
    n 1 1 (ps [(2, .atom 2)]) (ps [(2, .atom 2)]) [] (.ret ⟨0, some #[.atom 2]⟩) 0 0 0,
    n 2 2 start start [] (.left [⟨3, none⟩, ⟨5, none⟩]) 9 9 1,
    n 3 2 (ps [(1, y)]) start zero (.right [⟨4, none⟩]) 8 9 1,
    n 3 3 (ps [(1, y)]) (ps [(1, y)]) zero (.ret ⟨0, some #[y]⟩) 8 8 1,
    n 4 2 (a.getD 0 []) start k (.left [⟨6, none⟩]) 8 9 1,
    n 5 2 (a.getD 1 []) start k (.left [⟨7, none⟩]) 7 9 1,
    n 6 2 (a.getD 2 []) start k (.left [⟨8, none⟩]) 6 9 1,
    n 7 2 (a.getD 3 []) start k (.left [⟨9, none⟩]) 5 9 1,
    n 8 2 (a.getD 4 []) start k (.right [⟨10, none⟩]) 4 9 1,
    n 8 4 (a.getD 4 []) (b.getD 0 []) k (.right [⟨11, none⟩]) 4 8 1,
    n 8 5 (a.getD 4 []) (b.getD 1 []) k (.right [⟨12, none⟩]) 4 7 1,
    n 8 6 (a.getD 4 []) (b.getD 2 []) k (.right [⟨13, none⟩]) 4 6 1,
    n 8 7 (a.getD 4 []) (b.getD 3 []) k (.right [⟨14, none⟩]) 4 5 1,
    n 8 8 (a.getD 4 []) (b.getD 4 []) k
      (.call ⟨2, some #[x.minus one_, y.plus (.lit (.word (if c = 7 then 1 else 2)))]⟩ [⟨15, none⟩]) 0 0 1,
    n 9 9 (ps [(8, .atom 2)]) (ps [(8, .atom 2)]) [] (.ret ⟨0, some #[.atom 2]⟩) 0 0 1]
  accepts decl (program [0, 1] (loop false c)) (program [0, 1] (loop true c')) #[[⟨[.atom 0], [.atom 0], []⟩], [⟨[.atom 0], [result], []⟩]]
    nodes 0 (0, [0, 1]) (0, [0, 1])

theorem loop_reordered : loops 7 7 (.atom 0) = true := by decide +kernel
/-- The new function adds 2 in each round. -/
theorem loop_other_step : loops 7 8 (.atom 0) = false := by decide +kernel
/-- The graph claims more about the results than the end of the loop shows. -/
theorem loop_other_result : loops 7 7 (.lit (.word 0)) = false := by decide +kernel

/-! ## Reads that depend on the state

`look` takes the gas (variable 0), the system pointer (variable 1) and an address. It returns the first two
as they were, and a value that depends on the last two. It never takes its second branch, so that may lead
anywhere. -/

private def read (i place x : Nat) : Row := .op look 0 [0, 1, place] [(i + 1, [0, 1, x]), (90, [0, 1, x])]
private def call (i lib place x : Nat) : Row :=
  .op lib 0 [0, 1, place] [(i + 1, [0, 1, x]), (i + 1, [0, 1, x])]
/-- The variables 2, 5 and 6 have the same address, 3 has another one. -/
private def copies (rows : List Row) : List Row := [one 0 38 [2] [2, 5], one 1 38 [5] [5, 6]] ++ rows

/-- One read serves twice. -/
theorem read_repeated : verdict 4 4 (copies [read 2 2 7, read 3 5 8, .ret [0, 1, 7, 8]])
    (copies [read 2 2 7, one 3 38 [7] [7, 8], .ret [0, 1, 7, 8]]) = true := by decide +kernel
/-- Another place has another value. -/
theorem read_other_place : verdict 4 4 (copies [read 2 2 7, read 3 3 8, .ret [0, 1, 7, 8]])
    (copies [read 2 2 7, one 3 38 [7] [7, 8], .ret [0, 1, 7, 8]]) = false := by decide +kernel
/-- A branch that can happen has to lead somewhere. -/
theorem read_not_sole : verdict 1 1 [.op 36 0 [0] [(90, []), (1, [2])], .ret [2]]
    [.op 36 0 [0] [(90, []), (1, [2])], .ret [2]] = false := by decide +kernel
theorem reads_reordered : verdict 4 4 [read 0 2 7, read 1 3 8, .ret [0, 1, 7, 8]]
    [read 0 3 8, read 1 2 7, .ret [0, 1, 7, 8]] = true := by decide +kernel
/-- Nobody needs the value. -/
theorem read_dropped : verdict 4 3 (copies [read 2 2 7, .ret [0, 1, 5]]) (copies [.ret [0, 1, 5]]) = true := by
  decide +kernel
/-- The gas that comes back tells nothing about the state. -/
theorem read_with_other_gas : verdict 4 2 [read 0 2 7, .ret [1, 7]]
    [.op look 0 [3, 1, 2] [(1, [3, 1, 7]), (90, [3, 1, 7])], .ret [1, 7]] = true := by decide +kernel
/-- The system pointer does. -/
theorem read_in_other_state : verdict 4 1 [read 0 2 7, .ret [7]]
    [.op look 0 [0, 3, 2] [(1, [0, 3, 7]), (90, [0, 3, 7])], .ret [7]] = false := by decide +kernel
/-- A call changes the state, so a read before it says nothing about one after it. -/
theorem read_over_call : verdict 4 4 (copies [read 2 2 7, call 3 ask 5 8, .ret [0, 1, 7, 8]])
    (copies [call 2 ask 5 8, read 3 2 7, .ret [0, 1, 7, 8]]) = false := by decide +kernel
theorem read_shared_over_call :
    verdict 4 5 (copies [read 2 2 7, call 3 ask 5 8, read 4 6 9, .ret [0, 1, 7, 8, 9]])
      (copies [read 2 2 7, call 3 ask 5 8, one 4 38 [7] [7, 9], .ret [0, 1, 7, 8, 9]]) = false := by decide +kernel
/-- Two reads after the same call. -/
theorem read_repeated_after_call :
    verdict 4 5 (copies [call 2 ask 2 7, read 3 5 8, read 4 6 9, .ret [0, 1, 7, 8, 9]])
      (copies [call 2 ask 2 7, read 3 5 8, one 4 38 [8] [8, 9], .ret [0, 1, 7, 8, 9]]) = true := by decide +kernel
/-- The calls stay in their order, whatever is read between them. -/
theorem read_between_calls : verdict 4 3 (copies [call 2 ask 2 7, read 3 5 8, call 4 tell 7 9, .ret [0, 1, 9]])
    (copies [call 2 ask 2 7, call 3 tell 7 9, .ret [0, 1, 9]]) = true := by decide +kernel
theorem calls_with_reads_reordered :
    verdict 4 4 (copies [call 2 ask 2 7, read 3 5 8, call 4 tell 3 9, .ret [0, 1, 7, 9]])
      (copies [call 2 tell 3 9, read 3 5 8, call 4 ask 2 7, .ret [0, 1, 7, 9]]) = false := by decide +kernel

/-! ## The data of a panic -/

/-- Return variant `i` with the constant that `c` gives. -/
private def finish (i c : Nat) : List Row := [one 0 c [] [1], one 1 (19 + i) [1] [2], .ret [2]]

/-- The old program returns variant `i` with the constant 1, and the new one variant `j` with 2. -/
private def apart (quiet : Bool) (i j : Nat) : Bool :=
  let (old, new) := (finish i 7, finish j 8)
  let result (i c : Nat) : Ex := .app (.result (.fn (.init 1 i)) 0) (.list [.atom c])
  let nodes := (graph 1 1 old new).2.map fun n => match n.tag with
    | .ret _ => { n with tag := .ret ⟨0, some #[.lit (.word 1), .lit (.word 2)]⟩ }
    | _ => n
  accepts decl (program [0] old) (program [0] new) #[[⟨[result i 0], [result j 1], []⟩]] nodes 0 (0, [0]) (0, [0]) quiet

/-- Both panic, and only the data differ. -/
theorem panic_data : apart true 1 1 = true := by decide +kernel
/-- That is a difference for everybody who did not ask for the weaker claim. -/
theorem panic_data_counts : apart false 1 1 = false := by decide +kernel
/-- The data of a call that returns always count. -/
theorem returned_data_counts : apart true 0 0 = false := by decide +kernel
/-- A panic in place of a return is a difference. -/
theorem panic_for_return : apart true 0 1 = false ∧ apart true 1 0 = false := by decide +kernel

/-! ## Withdrawals of gas at other places -/

/-- Ask for gas `n` times, and then return result `x`. Without enough gas return a constant. -/
private def withdrawals (x : Nat) : Nat → List Row
  | 1 => [.op withdraw 0 [0, 1] [(1, [3, 4]), (2, [3, 4])], .ret [x], one 2 7 [] [9], .ret [9]]
  | _ => [.op withdraw 0 [0, 1] [(1, [3, 4]), (3, [3, 4])], .op withdraw 0 [3, 4] [(2, [5, 6]), (3, [5, 6])], .ret [x],
      one 3 7 [] [9], .ret [9]]

/-- With little gas the second withdrawal fails, and only one of the two programs has it. -/
theorem second_withdrawal : verdict 3 1 (withdrawals 2 2) (withdrawals 2 1) = false := by decide +kernel
/-- If no withdrawal fails, nothing differs. -/
theorem second_withdrawal_funded : verdict 3 1 (withdrawals 2 2) (withdrawals 2 1) funded = true := by decide +kernel
/-- Another result differs also then. -/
theorem funded_other_result : verdict 3 1 (withdrawals 2 2) (withdrawals 0 1) funded = false := by decide +kernel
/-- The end after a withdrawal that fails is left out. This is what the weaker claim gives up. -/
theorem funded_other_failure : verdict 3 1 (withdrawals 2 1)
    [.op withdraw 0 [0, 1] [(1, [3, 4]), (2, [3, 4])], .ret [2], one 2 6 [] [9], .ret [9]] funded = true := by
  decide +kernel

end HairyCairoSpec.Same.Controls
