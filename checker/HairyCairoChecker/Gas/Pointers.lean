import HairyCairoChecker.Gas.Compose
import HairyCairoSpec.Gas.Trace

/-! # Builtin pointers through a program

`Gas.Tariff` reads the range checks of a fragment off its declared range-check base, and the
builtin records off its implementation. This module supplies what makes those counts complete: it
follows, through the whole program, the variable holding the pointer into each of the five priced
builtin segments (range checks, Pedersen, Poseidon, Bitwise, EcOp) and into the segment arena,
starting from the function parameters whose *declared Sierra type* is that builtin.

`ptrMove` lists the implementations that may take such a pointer, and `ptrMove_sound` proves from
the Sierra relation of each (the relation its CASM refines) the slot it comes back in and the exact
number of cells it is advanced by: a constant, except for the range checks of
`felt252_dict_squash`, which depend on the dictionary (`Cells`). Any other implementation that is
handed a tracked pointer is refused, so a fragment that declares no range-check base, or a libfunc
that is not in the token model, provably never receives one: it is counted as consuming nothing
because the pointer passes around it. `HairyCairoSpec.Gas.Cursors.Sound.advance` turns the decided conditions into the
statement about executions: the returned pointer is the entry pointer plus the cells counted.
-/

namespace HairyCairoChecker.Gas.Pointers

open HairyCairoSpec HairyCairoSpec.Refine
open HairyCairoSpec.Gas (Advances Cursors Edges Traced)
open HairyCairoChecker.V1
open HairyCairoChecker.Gas.Compose

/-! ## The relation of a statement in the strict meaning -/

/-- The relation the strict meaning gives a statement with implementation `impl`: the guaranteed
relation for a deferred producer, the implementation's own otherwise. -/
def strictSem : Impl → Sierra.ExecSem
  | .mulWitness => fun _ => productDeferred.strong
  | .doubleDiv => fun _ => doubleDivDeferred.strong
  | .quadDiv => fun _ => quadDivDeferred.strong
  | .inverse => fun _ => Sierra.guaranteedInverse
  | impl => impl.sem

theorem strict_of_source {p : V1.Sierra} {md : Meta} {i : Nat} {impl : Impl} {args : List Nat}
    {brs : List SBranch} (h : sourceAt p md i = some (impl, args, brs)) (nw : impl ≠ .wordWitness) :
    strictMeaning p md i = some (.invoke (strictSem impl) args (branchTargets i brs)) := by
  by_cases pl : plainImpl impl = true
  · rw [strict_of_plain h pl]
    cases impl <;> simp_all [plainImpl, strictSem]
  · have he : exportsAt p md i = false := by
      unfold exportsAt; rw [h]; split <;> simp_all
    cases impl <;> simp_all [plainImpl] <;>
      simp [strictMeaning, he, arithmeticMeaning, deferredAt, withInversion, h, strictSem]

/-! ## How each implementation moves a pointer -/

/-- The builtin types whose cells are counted: range checks, then the record tokens in order, then
the segment arena (a record per dictionary allocated and one per dictionary squashed). -/
def kinds : List String := ["RangeCheck", "Pedersen", "Poseidon", "Bitwise", "EcOp", "SegmentArena"]

/-- Cells per instance: one per range check, one record per token, three per arena record. -/
def width : Nat → Nat
  | 0 => 1
  | 1 => Sierra.Builtin.pedersen.width
  | 2 => Sierra.Builtin.poseidon.width
  | 3 => Sierra.Builtin.bitwise.width
  | 4 => Sierra.Builtin.ecOp.width
  | _ => 3

/-- The cells a branch advances a pointer by. -/
inductive Cells where
  /-- Always this many. -/
  | fixed (n : Nat)
  /-- The range checks of a dictionary squash, as its related values show them. -/
  | squash
  deriving DecidableEq, Repr, Inhabited

/-- The cells advanced on related values. -/
def Cells.at : Cells → List Value → List Value → Nat
  | .fixed n, _, _ => n
  | .squash, vals, outs => HairyCairoSpec.Gas.squashChecks vals outs

/-- Range checks consumed on branch `b` by an implementation that takes and returns the range-check
pointer in slot 0. -/
def rcCells : Impl → Nat → Option Nat
  | .u128Add, _ | .smallAdd _, _ | .sub _, _ | .downcast _ _, _ | .positiveCast _ _ _, _
  | .arrayGet _, _ | .arraySlice _, _ | .intRangeTryNew, _ | .gasReserveCreate, _ | .intDiff _, _
  | .withdrawGas _, _ | .pricedWithdrawal _ _ _, _ | .withdrawGasAll _ _, _ | .multiPop _ _, _
  | .constrainInt _, _ | .downcastNonnegative _, _ => some 1
  | .divmod _, _ | .boundedDiv _ _, _ | .constantDiv _ _, _ | .wideInterval _, _
  | .storageBase, _ => some 3
  | .wideDiv _ _ _ _, _ | .uint128Divmod, _ | .uintSqrt, _ => some 4
  | .verifyU32, _ => some 2
  | .doubleRoot, _ => some 7
  | .verifyMul, _ => some 9
  | .compactMul, _ => some (compactVerifyMulUses true)
  | .doubleDiv, _ => some 6
  | .quadDiv, _ => some 12
  | .qmUnpack, _ => some 5
  | .uint128sFromFelt, b => some (if b = 0 then 1 else 3)
  | .narrowInterval _ len, b => some (if b = 0 then narrowUses len else 3)
  | .fieldDowncast _ _, b => some (if b = 0 then 2 else 3)
  | .downcastBoth _ _, b => some (if b = 0 then 2 else 1)
  | .signedOverflow _ h _, b => some (if b = 0 then Sierra.signedChecks h else 1)
  | .inverse, b => some (if b = 0 then 9 else 7)
  | .ecFromX, b => some (if b = 0 then 3 else 0)
  | _, _ => none

/-- Argument slot, result slot and cells advanced when an implementation takes the pointer of
builtin `k` (`kinds` order) on branch `b`. -/
def ptrMove (k : Nat) (impl : Impl) (b : Nat) : Option (Nat × Nat × Cells) :=
  match impl with
  | .rename | .storeTemp => some (0, 0, .fixed 0)
  | .storeLocal => some (1, 0, .fixed 0)
  | .builtin op => if k = builtinToken op + 1 then some (0, 0, .fixed op.width) else none
  | .byteReverse => if k = 3 then some (0, 0, .fixed 20) else none
  | .ecAddMul => if k = 4 then some (0, 0, .fixed 7) else none
  | .dictNew => if k = 5 then some (0, 0, .fixed 3) else none
  | .dictSquash => if k = 0 then some (0, 0, .squash) else if k = 5 then some (2, 2, .fixed 3) else none
  | impl => if k = 0 then (rcCells impl b).map fun n => (0, 0, .fixed n) else none

private theorem one_cell : Felt.ofNat' 1 = 1 := rfl

private theorem three_cells : Felt.ofNat' 3 = 3 := rfl

theorem rcCells_sound {impl : Impl} {b n : Nat} (h : rcCells impl b = some n)
    (H : Sierra.RunContext) : Advances (strictSem impl) H b 0 0 fun _ _ => n := by
  intro vals outs p rel at_a
  have z := HairyCairoSpec.Gas.add_ofNat'_zero p
  cases impl <;> simp only [rcCells, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [strictSem, Impl.sem, Sierra.uintOverflowingAdd, Sierra.uintOverflowingSub,
      Sierra.downcast, Sierra.positiveCast, Sierra.arrayGet, Sierra.arraySlice,
      Sierra.intRangeTryNew, Sierra.gasReserveCreate, Sierra.intDiff, Sierra.withdrawGas,
      Sierra.pricedWithdrawal, Sierra.withdrawGasAll, Sierra.HeapSem.atRun, Sierra.multiPop,
      Sierra.constrainInt, Sierra.downcastNonnegative, Sierra.uintSafeDivmod, Sierra.rangedDivmod,
      Sierra.constantDivmod, Sierra.intoInterval, Sierra.storageBase, Sierra.fourCheckDivmod,
      Sierra.uint128Divmod, Sierra.uintSqrt, Sierra.verifyU32, Sierra.doubleRoot, Sierra.verifyMul, compactVerifyMulSem,
      doubleDivDeferred, Sierra.guaranteedDoubleDiv, quadDivDeferred, Sierra.guaranteedQuadDiv,
      Sierra.Qm.unpack, Sierra.uint128sFromFelt, Sierra.fieldDowncast, Sierra.downcastBoth,
      Sierra.signedOverflow, Sierra.guaranteedInverse, Sierra.ModInverse.Outcome,
      Sierra.Curve.fromX] at rel <;>
    grind [one_cell, three_cells]

theorem ptrMove_sound {k : Nat} {impl : Impl} {b a o : Nat} {n : Cells}
    (h : ptrMove k impl b = some (a, o, n)) (H : Sierra.RunContext) :
    Advances (strictSem impl) H b a o n.at := by
  have z := HairyCairoSpec.Gas.add_ofNat'_zero
  have fx : ∀ n vs ws, (Cells.fixed n).at vs ws = n := fun _ _ _ => rfl
  unfold ptrMove at h
  split at h
  · cases h
    intro vals outs p rel at_a
    simp only [strictSem, Impl.sem, Sierra.identity] at rel
    grind
  · cases h
    intro vals outs p rel at_a
    simp only [strictSem, Impl.sem, Sierra.identity] at rel
    grind
  · cases h
    intro vals outs p rel at_a
    simp only [strictSem, Impl.sem, Sierra.storeLocal] at rel
    grind
  · split at h <;> cases h
    rintro vals outs p ⟨-, q, xs, ys, rfl, rfl, -⟩ at_a
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a ⊢
    rw [at_a, fx]
  · split at h <;> cases h
    intro vals outs p rel at_a
    simp only [strictSem, Impl.sem, Sierra.HeapSem.atRun, Sierra.byteReverse] at rel
    grind
  · split at h <;> cases h
    intro vals outs p rel at_a
    simp only [strictSem, Impl.sem, Sierra.HeapSem.atRun, Sierra.Curve.addMul] at rel
    grind
  · split at h <;> cases h
    rintro vals outs p ⟨-, q, _, _, _, _, _, rfl, -, -, rfl⟩ at_a
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a ⊢
    rw [at_a]; rfl
  · split at h
    · cases h
      rintro vals outs p' ⟨-, r, g, a, d, r', g', a', p, q, u, rfl, rfl, -⟩ at_a
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a ⊢
      subst at_a
      have e : Felt.ofNat' (r' - r).val = r' - r := by
        apply Fin.ext; rw [Felt.val_ofNat', Nat.mod_eq_of_lt (r' - r).isLt]
      show r' = r + Felt.ofNat' (r' - r).val
      rw [e]; grind
    · split at h <;> cases h
      rintro vals outs p' ⟨-, r, g, a, d, r', g', a', p, q, u, rfl, rfl, tr⟩ at_a
      obtain ⟨-, _, _, -, -, -, ha, -⟩ := tr
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        List.cons.injEq, and_true] at at_a ⊢
      rw [ha, at_a]; rfl
  · split at h
    · obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact rcCells_sound hm H
    · cases h

theorem not_wordWitness {k : Nat} {impl : Impl} {b : Nat} {m : Nat × Nat × Cells}
    (h : ptrMove k impl b = some m) : impl ≠ .wordWitness := by
  rintro rfl
  simp [ptrMove, rcCells] at h

/-! ## The decided accounting -/

/-- The proposed positions of one builtin's pointer: the variable holding it at each statement
(`Slot.gas x`; `Slot.gasless` in a function without one), and its position among the enclosing
function's returned values. -/
structure Track where
  /-- Holder of the pointer. -/
  own : Array Slot
  /-- Position among the returned values. -/
  ret : Array (Option Nat)
  deriving Inhabited

/-- Cells of builtin `k` that branch `b` of statement `i` consumes: the table's advance if the
statement is handed the tracked pointer, none otherwise. -/
def cellsAt (p : V1.Sierra) (md : Meta) (t : Track) (k i b : Nat) : Cells :=
  match ownerOf t.own i, sourceAt p md i with
  | some x, some (impl, args, _) =>
    if x ∈ args then ((ptrMove k impl b).map (·.2.2)).getD (.fixed 0) else .fixed 0
  | _, _ => .fixed 0

/-- The pointer's accounting, for `HairyCairoSpec.Gas.Cursors.Sound.advance`. -/
def Track.cursors (p : V1.Sierra) (md : Meta) (t : Track) (k : Nat) : Cursors where
  owner := ownerOf t.own
  retPos i := (t.ret[i]?).join
  adv i b := (cellsAt p md t k i b).at

section Checks

variable (p : V1.Sierra) (md : Meta) (t : Track) (k : Nat)

/-- Branch `b` moves the held pointer `x` as the table says. -/
def TakeOk (i x : Nat) (args : List Nat) (b j : Nat) (xs : List Nat) : Prop :=
  match (sourceAt p md i).bind fun s => ptrMove k s.1 b with
  | some (a, o, n) =>
    args[a]? = some x ∧ cellsAt p md t k i b = n ∧
      match xs[o]? with
      | some y => (∀ m, m < xs.length → xs[m]? = some y → m = o) ∧ ownerOf t.own j = some y
      | none => False
  | none => False

instance (i x : Nat) (args : List Nat) (b j : Nat) (xs : List Nat) :
    Decidable (TakeOk p md t k i x args b j xs) := by
  unfold TakeOk
  split
  · have : ∀ (P Q : Prop), Decidable P → Decidable Q → Decidable (P ∧ Q) := fun _ _ _ _ =>
      inferInstance
    apply this
    · infer_instance
    · apply this
      · infer_instance
      · split <;> infer_instance
  · infer_instance

/-- The pointer across branch `b` of an invocation. -/
def BranchPtr (i : Nat) (args : List Nat) (b : Nat) (br : Nat × List Nat) : Prop :=
  (t.ret[br.1]?).join = (t.ret[i]?).join ∧
    match ownerOf t.own i with
    | none => ownerOf t.own br.1 = none ∧ cellsAt p md t k i b = .fixed 0
    | some x =>
      if x ∈ args then TakeOk p md t k i x args b br.1 br.2
      else x ∉ br.2 ∧ ownerOf t.own br.1 = some x ∧ cellsAt p md t k i b = .fixed 0

instance (i : Nat) (args : List Nat) (b : Nat) (br : Nat × List Nat) :
    Decidable (BranchPtr p md t k i args b br) := by
  unfold BranchPtr
  have : ∀ (P Q : Prop), Decidable P → Decidable Q → Decidable (P ∧ Q) := fun _ _ _ _ =>
    inferInstance
  apply this
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

/-- The pointer across statement `i`. -/
def PtrOk (i : Nat) : Prop :=
  match strictMeaning p md i with
  | some (.ret args) => RetCheck t.own t.ret i args
  | some (.invoke _ args brs) =>
    ∀ b, b < brs.length → ∀ q, brs[b]? = some q → BranchPtr p md t k i args b q
  | some (.call e ps args xs) =>
    (t.ret[i + 1]?).join = (t.ret[i]?).join ∧ cellsAt p md t k i 0 = .fixed 0 ∧
      PassOk t.own t.ret i e ps args xs
  | none => False

instance (i : Nat) : Decidable (PtrOk p md t k i) := by
  unfold PtrOk; split <;> infer_instance

/-- The type is builtin `k`. -/
def isKind (ty : Nat) : Bool := (p.types.lookup ty).any fun d => some d.generic == kinds[k]?

/-- At a function entry the holder is the unique parameter of the builtin's type, returned in the
unique result of that type; a function with no such parameter returns none. -/
def EntryPtr (f : SFunc) : Prop :=
  match ownerOf t.own f.entry with
  | some x => (f.params.filter fun q => isKind p k q.2).map (·.1) = [x] ∧
      (f.rets.filter (isKind p k)).length = 1 ∧
      (t.ret[f.entry]?).join = some (f.rets.findIdx (isKind p k))
  | none => f.params.filter (fun q => isKind p k q.2) = [] ∧ f.rets.filter (isKind p k) = []

instance (f : SFunc) : Decidable (EntryPtr p t k f) := by
  unfold EntryPtr; split <;> infer_instance

/-- No declared type other than `Uninitialized` (an unwritten local) is built from a priced
builtin's pointer type: a value of any other type cannot carry a pointer. -/
def barePointers : Bool :=
  p.types.all fun (_, d) => d.generic == "Uninitialized" ||
    d.args.all fun a => match typeArg a with
      | some ty => (List.range kinds.length).all fun k => !isKind p k ty
      | none => true

end Checks

theorem moves_of {p : V1.Sierra} {md : Meta} {t : Track} {k i : Nat} {H : Sierra.RunContext}
    {sem : Sierra.ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (hp : strictMeaning p md i = some (.invoke sem args brs)) {b j : Nat} {xs : List Nat}
    (ok : BranchPtr p md t k i args b (j, xs)) :
    (t.cursors p md k).Moves H i sem args b j xs := by
  have ok := ok.2
  unfold Cursors.Moves
  show match ownerOf t.own i with
    | none => _
    | some x => _
  split
  · rename_i h; rw [h] at ok
    refine ⟨ok.1, fun vals outs => ?_⟩
    show (cellsAt p md t k i b).at vals outs = 0
    rw [ok.2]; rfl
  · rename_i x h
    rw [h] at ok
    dsimp only at ok
    split at ok
    · unfold TakeOk at ok
      split at ok
      case h_2 => exact ok.elim
      rename_i a o n hm
      obtain ⟨at_a, ha, rest⟩ := ok
      split at rest
      case h_2 => exact rest.elim
      rename_i y at_o
      obtain ⟨⟨impl, args', brs'⟩, hs, hm⟩ := Option.bind_eq_some_iff.mp hm
      have e := strict_of_source hs (not_wordWitness hm)
      rw [hp] at e
      cases e
      refine .inr ⟨a, o, y, at_a, at_o, fun m hm' => rest.1 m (List.getElem?_eq_some_iff.mp hm').choose hm',
        rest.2, ?_⟩
      show Advances _ H b a o (cellsAt p md t k i b).at
      rw [ha]
      exact ptrMove_sound hm H
    · rename_i na
      refine .inl ⟨na, ok.1, ok.2.1, fun vals outs => ?_⟩
      show (cellsAt p md t k i b).at vals outs = 0
      rw [ok.2.2]; rfl

/-- **The decided conditions are the pointer's local conditions**, in every run context. -/
theorem cursors_sound {p : V1.Sierra} {md : Meta} {t : Track} {k : Nat} {dom : Nat → Prop}
    (ok : ∀ i, dom i → PtrOk p md t k i) (H : Sierra.RunContext) :
    (t.cursors p md k).Sound (strictMeaning p md) dom H where
  invoke := by
    intro i sem args brs d hp b j xs br
    have o := ok i d
    unfold PtrOk at o
    simp only [hp] at o
    have o := o b (List.getElem?_eq_some_iff.mp br).choose _ br
    exact ⟨o.1, moves_of hp o⟩
  call := by
    intro i e ps args xs d hp
    have o := ok i d
    unfold PtrOk at o
    simp only [hp] at o
    exact ⟨o.1, (by show (cellsAt p md t k i 0).at [] [] = 0; rw [o.2.1]; rfl), passes_of (L := (t.cursors p md k).layout _ _) rfl rfl o.2.2⟩
  ret := by
    intro i args d hp
    have o := ok i d
    unfold PtrOk at o
    simp only [hp] at o
    exact retOk_of (L := (t.cursors p md k).layout _ _) rfl rfl o

/-! ## Proposing the positions (untrusted) -/

private def libName (p : V1.Sierra) (i : Nat) : String :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => ((p.libfuncs.lookup lf).map (·.generic)).getD "undeclared"
  | _ => "return"

/-- Follow the pointer of builtin `k` from the function entries. Only `PtrOk` and `EntryPtr`
carry authority; this computation proposes. -/
def propose (p : V1.Sierra) (md : Meta) (n k : Nat) : Except String Track := do
  let name := kinds.getD k "builtin"
  let mut own : Array Slot := Array.replicate n .out
  let mut ret : Array (Option Nat) := Array.replicate n none
  let mut work : List Nat := []
  for f in p.funcs do
    unless f.entry < n do throw s!"function {f.id}: entry out of range"
    match f.params.filter (fun q => isKind p k q.2), f.rets.filter (isKind p k) with
    | [], [] => own := own.set! f.entry .gasless
    | [(x, _)], [_] =>
      own := own.set! f.entry (.gas x)
      ret := ret.set! f.entry (some (f.rets.findIdx (isKind p k)))
    | _, _ => throw s!"function {f.id}: unsupported {name} signature (one parameter and one return)"
    work := f.entry :: work
  for _ in [0:n + 1] do
    match work with
    | [] => break
    | i :: rest =>
      work := rest
      let here := own[i]!
      let next : List (Nat × Slot) ← match strictMeaning p md i with
        | some (.invoke _ args brs) => brs.zipIdx.mapM fun ((j, xs), b) =>
          match here with
          | .gas x =>
            if x ∈ args then
              match (sourceAt p md i).bind fun s => ptrMove k s.1 b with
              | some (_, o, _) => match xs[o]? with
                | some y => pure (j, .gas y)
                | none => throw s!"statement {i}: {libName p i} has no {name} result"
              | none => throw s!"statement {i}: {name} pointer consumed by {libName p i}, which the pointer table does not cover"
            else pure (j, here)
          | _ => pure (j, here)
        | some (.call e _ _ xs) => match here, own[e]?.getD .out with
          | .gas _, .gas _ => match ((ret[e]?).join).bind (xs[·]?) with
            | some y => pure [(i + 1, .gas y)]
            | none => throw s!"statement {i}: call without the {name} result"
          | .gasless, .gas _ => throw s!"statement {i}: call into a {name} function without the pointer"
          | _, _ => pure [(i + 1, here)]
        | _ => pure []
      for (j, s) in next do
        unless j < n do throw s!"statement {i}: target out of range"
        if own[j]! == .out then
          own := own.set! j s
          ret := ret.set! j ret[i]!
          work := j :: work
        else unless own[j]! == s && ret[j]! == ret[i]! do
          throw s!"statement {j}: inconsistent {name} pointer across joins or functions"
  return ⟨own, ret⟩

end HairyCairoChecker.Gas.Pointers
