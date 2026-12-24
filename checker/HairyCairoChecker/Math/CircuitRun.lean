import HairyCairoChecker.Math.CircuitData

/-! # Circuit evaluation and its failure verifier

`eval_circuit<C>` writes the constant one before the inputs and one record on
each modular builtin segment, for every layout `C`. It succeeds exactly when
the multiplication record holds the requested gate count. Otherwise the
second branch returns the count it holds and a token naming the first missing
gate. `circuit_failure_guarantee_verify` consumes that token and writes the
extra multiplication record of a positive nullifier.

The rules state those records and pointers. That a record implies its modular
equations is `Circuit.BatchContract`, a premise about the builtins:
`Circuit.evaluated` and `Circuit.failed_gate` need it, and the checker keeps
the statement's external circuit obligation.
-/

namespace HairyCairoChecker.Math.CircuitRun

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/circuit-run/v1"

/-- The two operations. -/
inductive Shape where
  /-- Run every gate of a layout. -/
  | eval (l : Circuit.Layout)
  /-- Verify a missing gate. -/
  | failure
  deriving DecidableEq

/-- Generic name of each shape. -/
def names : Shape → List String
  | .eval _ => ["eval_circuit"]
  | .failure => ["circuit_failure_guarantee_verify"]

/-- Number of generic arguments. -/
def arity : Shape → Nat
  | .eval _ => 1
  | .failure => 0

/-- Registry implementation. -/
def impl : Shape → Impl
  | .eval l => .circuitEval l
  | .failure => .circuitFailure

/-- Sierra relation. -/
def sem : Shape → HeapSem
  | .eval l => Circuit.evaluate l
  | .failure => Circuit.failure

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .circuitEval l => some (.eval l)
  | .circuitFailure => some .failure
  | _ => none

/-- Consecutive cells at one of the two addresses of a pointer. -/
def region (H : Heap) (p : Felt) (xs : Value) : Bool :=
  (Cells.either p fun a => if Cells.Near xs.length p a ∧ H.Cells a xs then some () else none).isSome

theorem region_sound {H : Heap} {p : Felt} {xs : Value} (small : xs.length ≤ 2 ^ 15)
    (h : region H p xs = true) : Circuit.Region H p xs := by
  have at_ : ∀ a, (if Cells.Near xs.length p a ∧ H.Cells a xs then some () else none).isSome = true →
      Circuit.Region H p xs := by
    intro a h
    split at h
    · next q =>
      obtain ⟨base, k, fits, eq, rfl⟩ := q.1.split small
      exact ⟨base, k, fits, eq, q.2⟩
    · cases h
  unfold region Cells.either at h
  dsimp only at h
  generalize first : (if Cells.Near xs.length p p.val ∧ H.Cells p.val xs then some () else none) = x at h
  cases x with
  | some _ => exact at_ p.val (by rw [first]; rfl)
  | none => exact at_ (PRIME + p.val) h

theorem region_total {H : Heap} {p : Felt} {xs : Value} (wide : 0 < xs.length)
    (h : Circuit.Region H p xs) : region H p xs = true := by
  obtain ⟨base, k, fits, eq, cells⟩ := h
  obtain ⟨near, place⟩ := Cells.Near.of fits wide eq
  apply Cells.either_total place
  rw [ite_eq_left ⟨near, cells⟩]
  rfl

/-- Try the candidates of a hint cell for arguments in this exact form. -/
def attempt {sem : LibfuncSem} (args xs : List Value) (candidates : List Felt)
    (run : Felt → Option (Executable.Witness sem args)) : Option (Executable.Witness sem xs) :=
  if h : args = xs then candidates.findSome? fun x => (run x).map (h ▸ ·) else none

theorem attempt_total {sem : LibfuncSem} {args : List Value} {candidates : List Felt}
    {run : Felt → Option (Executable.Witness sem args)} {x : Felt} (mem : x ∈ candidates)
    (h : (run x).isSome) : (attempt args args candidates run).isSome := by
  unfold attempt
  rw [dite_eq_left_of_eq_true (eq_true rfl), List.findSome?_isSome_iff]
  exact ⟨x, mem, by rw [Option.isSome_map]; exact h⟩

/-- The last cell of a multiplication record. -/
def counts (H : Heap) (p : Felt) : List Felt := (H (p.val + 6)).toList ++ (H (PRIME + p.val + 6)).toList

theorem counts_total {H : Heap} {p x : Felt} {xs : Value} (six : xs.length = 6)
    (h : Circuit.Region H p (xs ++ [x])) : x ∈ counts H p := by
  obtain ⟨base, k, fits, eq, cells⟩ := h
  obtain ⟨near, _⟩ := Cells.Near.of fits (by simp) eq
  have last := (Circuit.split_cells cells).2.1
  rw [six] at last
  unfold counts
  rcases near with e | ⟨e, _⟩ <;> rw [e] at last <;> simp [last]

private def valid (l : Circuit.Layout) (q : Circuit.Query) (H : Heap) (actual : Felt) : Prop :=
  H.Cells (q.base l).val [1,0,0,0] ∧
    (0 < l.adds.length → region H q.add (q.m ++ [q.base l,q.adds,q.na]) = true) ∧
    region H q.mul (q.m ++ [q.base l,q.muls,actual]) = true

private instance (l : Circuit.Layout) (q : Circuit.Query) (H : Heap) (actual : Felt) :
    Decidable (valid l q H actual) := by
  unfold valid; infer_instance

private theorem valid_iff {l : Circuit.Layout} {q : Circuit.Query} {H : Heap} {actual : Felt}
    (four : q.m.length = 4) : valid l q H actual ↔ q.records l H actual := by
  have len : ∀ x y z : Felt, (q.m ++ [x,y,z]).length = 7 := by simp [four]
  constructor
  · rintro ⟨one, add, mul⟩
    exact ⟨one, fun h => region_sound (by rw [len]; decide) (add h), region_sound (by rw [len]; decide) mul⟩
  · rintro ⟨one, add, mul⟩
    exact ⟨one, fun h => region_total (by rw [len]; decide) (add h), region_total (by rw [len]; decide) mul⟩

private def evalAt (l : Circuit.Layout) (H : Heap) (q : Circuit.Query) (actual : Felt) :
    Option (Executable.Witness (Circuit.evaluate l H) q.args) :=
  if h : q.m.length = 4 ∧ valid l q H actual then
    if same : actual = q.nm then
      some ⟨0, q.outputs l, ⟨rfl, rfl⟩,
        ⟨q, rfl, h.1, .inl ⟨rfl, same ▸ (valid_iff h.1).mp h.2, rfl⟩⟩⟩
    else some ⟨1, q.failure l actual, ⟨rfl, rfl⟩,
      ⟨q, rfl, h.1, .inr ⟨rfl, actual, same, (valid_iff h.1).mp h.2, rfl⟩⟩⟩
  else none

private def evalStep (l : Circuit.Layout) (H : Heap) (xs : List Value) :
    Option (Executable.Witness (Circuit.evaluate l H) xs) :=
  match xs with
  | [[add], [mul], [adds,na,muls,nm], [tail], m, _, _] =>
    attempt (Circuit.Query.args ⟨add,mul,adds,na,muls,nm,tail,m⟩) _ (counts H mul) (evalAt l H _)
  | _ => none

private theorem eval_total {l : Circuit.Layout} {H : Heap} {xs : List Value} {b : Nat} {ys : List Value}
    (rel : (Circuit.evaluate l H).rel b xs ys) : (evalStep l H xs).isSome := by
  obtain ⟨q, rfl, four, alternatives⟩ := rel
  have found : ∃ actual, q.records l H actual := by
    rcases alternatives with ⟨_, r, _⟩ | ⟨_, a, _, r, _⟩
    · exact ⟨_, r⟩
    · exact ⟨a, r⟩
  obtain ⟨actual, r⟩ := found
  have member := counts_total (xs := q.m ++ [q.base l,q.muls]) (by simp [four]) (by simpa using r.2.2)
  have good := (valid_iff four).mpr r
  refine attempt_total (args := q.args) member ?_
  unfold evalAt
  rw [dite_eq_left_of_eq_true (eq_true ⟨four, good⟩)]
  split <;> rfl

/-- The descriptor pointer in a multiplication record. -/
def starts (H : Heap) (p : Felt) : List Felt := (H (p.val + 5)).toList ++ (H (PRIME + p.val + 5)).toList

private theorem starts_total {H : Heap} {p x y : Felt} {xs : Value} (five : xs.length = 5)
    (h : Circuit.Region H p (xs ++ [x,y])) : x ∈ starts H p := by
  obtain ⟨base, k, fits, eq, cells⟩ := h
  obtain ⟨near, _⟩ := Cells.Near.of fits (by simp) eq
  have last := (Circuit.split_cells cells).2.1
  rw [five] at last
  unfold starts
  rcases near with e | ⟨e, _⟩ <;> rw [e] at last <;> simp [last]

private def failAt (H : Heap) (f : Circuit.Failure) (ptr : Felt) :
    Option (Executable.Witness (Circuit.failure H) f.args) :=
  match H f.gate.val, H (f.gate.val + 1) with
  | some a, some b =>
    (Cells.fetch H (f.base + a).val 4).bind fun xs =>
      if h : f.m.length = 4 ∧ H.Cells f.gate.val [a,b,0] ∧
          H.Cells f.rc.val [0,0,0,0,f.index,f.count-f.index] ∧ H.Cells ptr.val (f.extra a b).cells ∧
          region H f.mul (f.m ++ [f.base,ptr,1]) = true ∧ 0 < Circuit.word xs.val then
        some ⟨0, f.outputs (xs.val ++ f.m), ⟨rfl, rfl⟩, ⟨rfl, f, a, b, ptr, xs.val, rfl, h.1,
          ⟨h.2.1, h.2.2.1, h.2.2.2.1, region_sound (by simp [h.1]) h.2.2.2.2.1, xs.property.2,
            xs.property.1, h.2.2.2.2.2⟩, rfl⟩⟩
      else none
  | _, _ => none

private def failStep (H : Heap) (xs : List Value) :
    Option (Executable.Witness (Circuit.failure H) xs) :=
  match xs with
  | [[rc], [mul], [table,count,index,base,a,b,c,d], _, _] =>
    attempt (Circuit.Failure.args ⟨rc,mul,table,count,index,base,[a,b,c,d]⟩) _ (starts H mul) (failAt H _)
  | _ => none

private theorem fail_total {H : Heap} {xs : List Value} {b : Nat} {ys : List Value}
    (rel : (Circuit.failure H).rel b xs ys) : (failStep H xs).isSome := by
  obtain ⟨-, f, a, b, ptr, xs, rfl, four, ⟨gate, rc, extra, record, cells, len, pos⟩, -⟩ := rel
  have member := starts_total (xs := f.m ++ [f.base]) (by simp [four]) (by simpa using record)
  obtain ⟨w, found, same⟩ := Cells.fetch_total len cells
  have known := region_total (by simp) record
  obtain ⟨r,mul,table,count,index,base,m⟩ := f
  match m, four with
  | [_,_,_,_], _ =>
    refine attempt_total (args := Circuit.Failure.args _) member ?_
    unfold failAt
    split
    · next a' b' ha hb =>
      cases ha.symm.trans gate.1
      cases hb.symm.trans gate.2.1
      rw [found, Option.bind_some,
        dite_eq_left_of_eq_true (eq_true ⟨rfl, gate, rc, extra, known, same ▸ pos⟩)]
      rfl
    · next none => exact (none _ _ gate.1 gate.2.1).elim

/-- Evaluate from the cells the builtins and the host wrote. -/
def answer (s : Shape) (H : Heap) (_ : Felt) (xs : List Value) :
    Option (Executable.Witness (sem s H) xs) :=
  match s with
  | .eval l => evalStep l H xs
  | .failure => failStep H xs

/-- Cells of a small address space, for the samples below. -/
private def cells (xs : List (Nat × Felt)) : Heap := fun a => some ((xs.lookup a).getD 0)

private theorem sample (s : Shape) : ∃ H xs b ys, (sem s H).pre xs ∧ (sem s H).rel b xs ys := by
  cases s with
  | failure =>
    exact ⟨cells [(1000, 0), (100, 0), (105, 1), (200, 0), (202, 100), (300, 2), (304, 0), (305, 200), (306, 1),
      (0, 1)], Circuit.Failure.args ⟨100, 300, 1000, 1, 0, 0, [2,0,0,0]⟩, 0, _, ⟨rfl, rfl⟩, rfl,
      ⟨100, 300, 1000, 1, 0, 0, [2,0,0,0]⟩, 0, 0, 200, [1,0,0,0], rfl, rfl,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel,
        region_sound (by decide) (by decide +kernel), by decide +kernel, rfl, by decide +kernel⟩, rfl⟩
  | eval l =>
    let q : Circuit.Query := ⟨10, 10, 0, 0, 0, 0, Felt.ofNat' l.inputEnd, [2,0,0,0]⟩
    have base : q.base l = 0 := by
      show Felt.ofNat' l.inputEnd - Felt.ofNat' l.inputEnd = 0
      grind
    refine ⟨cells [(0, 1), (10, 2)], q.args, 0, _, ⟨rfl, rfl⟩, q, rfl, rfl, .inl ⟨rfl, ?_, rfl⟩⟩
    unfold Circuit.Query.records
    rw [base]
    have record : Circuit.Region (cells [(0, 1), (10, 2)]) 10 ([2,0,0,0] ++ [0,0,0]) :=
      region_sound (by decide) (by decide +kernel)
    exact ⟨by decide +kernel, fun _ => record, record⟩

/-- Mathematical reading. Success means that the record holds the requested
count. The verifier returns the positive nullifier next to the modulus. -/
def Law : Shape → Heap → List Value → Nat → List Value → Prop
  | .eval l, H, xs, b, ys => ∃ (q : Circuit.Query) (actual : Felt), xs = q.args ∧ q.records l H actual ∧
      b ≤ 1 ∧ (b = 0 ↔ actual = q.nm) ∧ ys = if b = 0 then q.outputs l else q.failure l actual
  | .failure, H, xs, _, ys => ∃ (f : Circuit.Failure) (nullifier : Value), xs = f.args ∧
      ys = f.outputs (nullifier ++ f.m) ∧ 0 < Circuit.word nullifier ∧ H.Cells f.rc.val [0,0,0,0]

private theorem law (s : Shape) (H : Heap) (xs : List Value) (b : Nat) (ys : List Value)
    (rel : (sem s H).rel b xs ys) : Law s H xs b ys := by
  cases s with
  | eval l =>
    obtain ⟨q, rfl, _, ⟨rfl, r, rfl⟩ | ⟨rfl, a, ne, r, rfl⟩⟩ := rel
    · exact ⟨q, q.nm, rfl, r, by decide, by simp, rfl⟩
    · exact ⟨q, a, rfl, r, by decide, by simp [ne], rfl⟩
  | failure =>
    obtain ⟨-, f, _, _, _, xs, rfl, _, ⟨_, rc, _, _, _, _, pos⟩, rfl⟩ := rel
    exact ⟨f, xs, rfl, rfl, pos, rc.1, rc.2.1, rc.2.2.1, rc.2.2.2.1, trivial⟩

/-- The family record. -/
def relation : HeapRelation where
  key := "circuitRun"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["eval_circuit", "circuit_failure_guarantee_verify"]
  names := names
  arity := arity
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun s _ => by cases s <;> rfl
  helper := fun s => by cases s <;> rfl
  account := fun s => by cases s <;> rfl
  sample := fun s _ => sample s
  answer := answer
  total := fun s _ H xs b ys _ rel => ⟨0, by
    cases s with
    | eval l => exact eval_total rel
    | failure => exact fail_total rel⟩
  Law := Law
  law := fun s H xs b ys _ rel => law s H xs b ys rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- Both batches record one gate: the first branch. -/
theorem witness_eval : HeapRelation.Realized relation (Shape.eval CircuitData.doubling)
    [[200], [300], [500, 1, 503, 1], [1008], [7, 0, 0, 0], [0], [1]] := by
  derive_heap_frame (.circuitEval CircuitData.doubling) on
    [Direct.slot (-6), Direct.slot (-5),
      [.deref ⟨.fp, -4⟩, .deref ⟨.fp, -3⟩, .deref ⟨.fp, -2⟩, .deref ⟨.fp, -1⟩], Direct.slot 0,
      [.deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩, .deref ⟨.fp, 3⟩, .deref ⟨.fp, 4⟩], Direct.slot 5, Direct.slot 6]
    cells [(44, 200), (45, 300), (46, 500), (47, 1), (48, 503), (49, 1), (50, 1008), (51, 7), (52, 0),
      (53, 0), (54, 0), (55, 0), (56, 1), (60, 1000), (61, 1), (62, 7), (63, 0),
      (1000, 1), (1001, 0), (1002, 0), (1003, 0),
      (200, 7), (201, 0), (202, 0), (203, 0), (204, 1000), (205, 500), (206, 1),
      (300, 7), (301, 0), (302, 0), (303, 0), (304, 1000), (305, 503), (306, 1)]
    to ⟨26, 64, 50⟩ steps 22 typed ⟨rfl, rfl⟩

/-- The multiplication record holds no gate: the second branch. -/
theorem witness_missing : HeapRelation.Realized relation (Shape.eval CircuitData.doubling)
    [[200], [300], [500, 1, 503, 1], [1008], [7, 0, 0, 0], [0], [1]] := by
  derive_heap_frame (.circuitEval CircuitData.doubling) on
    [Direct.slot (-6), Direct.slot (-5),
      [.deref ⟨.fp, -4⟩, .deref ⟨.fp, -3⟩, .deref ⟨.fp, -2⟩, .deref ⟨.fp, -1⟩], Direct.slot 0,
      [.deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩, .deref ⟨.fp, 3⟩, .deref ⟨.fp, 4⟩], Direct.slot 5, Direct.slot 6]
    cells [(44, 200), (45, 300), (46, 500), (47, 1), (48, 503), (49, 1), (50, 1008), (51, 7), (52, 0),
      (53, 0), (54, 0), (55, 0), (56, 1), (60, 1000), (61, 0), (62, 0), (63, 1),
      (1000, 1), (1001, 0), (1002, 0), (1003, 0),
      (200, 7), (201, 0), (202, 0), (203, 0), (204, 1000), (205, 500), (206, 1),
      (300, 7), (301, 0), (302, 0), (303, 0), (304, 1000), (305, 503), (306, 0)]
    to ⟨1001, 64, 50⟩ steps 22 typed ⟨rfl, rfl⟩

private def tokenRefs : List RefExpr :=
  [Direct.slot (-6), Direct.slot (-5),
    [.deref ⟨.fp, -4⟩, .deref ⟨.fp, -3⟩, .deref ⟨.fp, -2⟩, .deref ⟨.fp, -1⟩,
      .deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩, .deref ⟨.fp, 3⟩, .deref ⟨.fp, 4⟩], Direct.slot 5, Direct.slot 6]

private def tokenCells : List (Nat × Felt) :=
  [(44, 3000), (45, 300), (46, 1000), (47, 2), (48, 1), (49, 2000), (51, 7), (52, 0), (53, 0),
    (54, 0), (55, 0), (56, 1), (60, 3), (61, 1003), (62, 8), (63, 4), (64, 1000), (65, 400), (66, 1),
    (67, 2004), (68, 3), (69, 0), (70, 0), (71, 0), (1003, 4), (1004, 8), (1005, 0),
    (3000, 0), (3001, 0), (3002, 0), (3003, 0), (3004, 1), (3005, 1), (400, 4), (401, 8), (402, 1000),
    (300, 7), (301, 0), (302, 0), (303, 0), (304, 2000), (305, 400), (306, 1),
    (2004, 3), (2005, 0), (2006, 0), (2007, 0)]

private theorem tokenRun : RunS (Direct.image (Direct.codeOf .circuitFailure tokenRefs) tokenCells)
    (fun r => InRange 1 38 r.pc) 29 ⟨1, 60, 50⟩ ⟨39, 72, 50⟩ := by
  derive_family (Direct.codeOf .circuitFailure tokenRefs)

/-- The second gate of a table is missing and its nullifier is 3. -/
theorem witness_failure : HeapRelation.Realized relation Shape.failure
    [[3000], [300], [1000, 2, 1, 2000, 7, 0, 0, 0], [0], [1]] := by
  have built : ∃ c, Impl.circuitFailure.build 1000 tokenRefs = some c := ⟨_, rfl⟩
  obtain ⟨c, built⟩ := built
  have code : Direct.codeOf .circuitFailure tokenRefs = c.code := by
    unfold Direct.codeOf
    rw [built]
    rfl
  have at_ : ∀ {q : Compiled → Bool}, (Impl.circuitFailure.build 1000 tokenRefs).any q = true → q c = true := by
    intro q h
    rw [built] at h
    exact h
  have size : c.size = 38 := by
    simpa using at_ (q := fun c => c.size == 38) (by decide +kernel)
  refine HeapRelation.frame (D := relation) (l := Shape.failure) (rs := tokenRefs) (cells := tokenCells) (ap := 60)
    (fp := 50) (t := ⟨39, 72, 50⟩) (n := 29) built ?_ (by decide) ?_ ?_ ⟨rfl, rfl⟩ ?_ ?_ ?_
  · rw [← code]; unfold Loaded; decide +kernel
  · simpa using at_ (q := fun c => decide (∀ br ∈ c.branches, ¬ InRange 1 c.size (br.exit.pc 1 c.size)))
      (by decide +kernel)
  · rw [← code]; decide +kernel
  · exact at_ (q := fun c => Direct.checkedCells (Direct.image c.code tokenCells) ⟨1, 60, 50⟩ c) (by decide +kernel)
  · rw [← code, size]; exact tokenRun
  · rw [size]; decide

end HairyCairoChecker.Math.CircuitRun
