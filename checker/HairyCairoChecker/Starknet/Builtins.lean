import HairyCairoChecker.Starknet.Events

/-! # Builtin results in contracts

The relation of `pedersen` says that three cells are one record of the Pedersen segment. It does not
say that the third cell is the hash. The proof system says that, for the part of the segment that the
run used. Without it a source program could show any storage address of a map.

`meant F` is the program in which every builtin record gives the function in `F`. Bitwise operations
and the 96-bit range check have a fixed meaning, and hashes and the curve operation are functions
that `F` names. `Traced.meant` proves that an execution of the original program is one of `meant F`,
if the segments between the pointers that went in and came out are `Served`.

The argument is the one for system calls (`Thread`): one linear pointer for each builtin, and a bounded
run cannot go round the field. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Sierra (Heap RunContext ExecSem)
open HairyCairoChecker.V1.Host (Traced Guard Inst Logged guardP guardSem)
open HairyCairoChecker.V1.Provenance (needs step Post moveOf move_sound builtinKind)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-! ## Which statements use a segment -/

/-- The segment that an implementation uses, if it takes the pointer first and uses a fixed number of
records. Circuits do neither. -/
def consumer : Impl → Option Kind
  | .builtin op => some (builtinKind op)
  | .byteReverse => some .bitwise
  | .ecAddMul => some .ecOp
  | .u96Verify | .u96All _ => some .rc96
  | _ => none

/-- The segment that a statement uses. -/
def segmentAt (p : Sierra) (md : Meta) (i : Nat) : Option Kind :=
  match sourceAt p md i with
  | some (op, _, _) => if appendsAt p i = false then consumer op else none
  | none => none

/-- Libfuncs whose Sierra relation leaves results open for a reason that is not modelled here: reads of
dictionaries, circuits and services of a test runner. -/
def loose (op : Impl) : Bool := match ProofScope.classify op with
  | some .external_dictionary | some .external_arena | some .external_squash | some .external_circuit
  | some .external_cheatcode | some .external_debug => true
  | _ => false

/-- **The Sierra program fixes its results.** Every use of a segment is one of `segmentAt`, no libfunc is
open, and no unchecked witness leaves the program. Otherwise the source would allow results that the
program cannot have. -/
def definite (p : Sierra) (md : Meta) : Bool :=
  (List.range p.stmts.size).all fun i => match sourceAt p md i with
    | some (op, _, _) => ((needs op).isEmpty || (segmentAt p md i).isSome) && !loose op && !exportsAt p md i
    | none => true

/-- Does the program use this segment? -/
def employs (p : Sierra) (md : Meta) (K : Kind) : Bool :=
  (List.range p.stmts.size).any fun i => segmentAt p md i == some K

/-- The pointer of one segment. -/
def portOf (p : Sierra) (md : Meta) (K : Kind) : Port := fun i => if segmentAt p md i = some K then some 0 else none

variable {p : Sierra} {md : Meta} {i : Nat} {F : AirFns} {K : Kind} {H : RunContext}

/-! ## Their meaning -/

/-- The records that a statement used give the functions of `F`. -/
def results (F : AirFns) (p : Sierra) (md : Meta) : Nat → Option Guard := fun i =>
  match sourceAt p md i with
  | some (op, _, _) => if (segmentAt p md i).isSome then some fun H b vals outs => Post op F H.heap b vals outs else none
  | none => none

/-- **The meaning of a contract's code**: `recordedStrict`, and builtins compute their functions. -/
def meant (F : AirFns) (p : Sierra) (md : Meta) : Nat → Option PStmt := guardP (recordedStrict p md) (results F p md)

private theorem consumer_plain {op : Impl} (h : consumer op = some K) : op ≠ .inverse ∧ needs op = [(K, 0)] := by
  cases op <;> cases h <;> exact ⟨by simp, rfl⟩

/-- One use of a segment. -/
theorem segmentAt_sound (h : segmentAt p md i = some K) : ∃ op args brs, sourceAt p md i = some (op, args, brs) ∧
    consumer op = some K ∧ recordedStrict p md i = some (.invoke op.sem args (branchTargets i brs)) := by
  unfold segmentAt at h
  split at h
  · rename_i op args brs src
    split at h
    · rename_i plain
      have := consumer_plain h
      refine ⟨op, args, brs, src, h, at_source src plain ?_ this.1⟩
      unfold deferredAt
      rw [src]
      cases op <;> cases h <;> rfl
    · cases h
  · cases h

/-- A statement that uses a segment is in the program. -/
theorem employs_at (h : segmentAt p md i = some K) : employs p md K = true := by
  obtain ⟨_, _, _, src, _⟩ := segmentAt_sound h
  refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr ?_, by simp [h]⟩
  refine Nat.lt_of_not_le fun le => ?_
  have none : p.stmts[i]? = none := by simp [le]
  simp [sourceAt, none] at src

/-- The pointer moves over the records that were used. There is at least one, and at most four. -/
theorem consumer_moves {op : Impl} (h : consumer op = some K) {b : Nat} {vals outs : List Value}
    (rel : (op.sem H).rel b vals outs) : ∃ q, vals[0]? = some [q] ∧
      outs[0]? = some [q + Felt.ofNat' (step op K b vals outs * K.width)] ∧
      0 < step op K b vals outs ∧ step op K b vals outs * K.width ≤ 2 ^ 6 := by
  have go : ∀ q, vals[0]? = some [q] → b = 0 → moveOf op K 0 0 = some 0 → ∃ q, vals[0]? = some [q] ∧
      outs[0]? = some [q + Felt.ofNat' (step op K b vals outs * K.width)] := by
    rintro q at_ rfl m
    exact ⟨q, at_, move_sound m rel at_⟩
  cases op <;> cases h
  case builtin op =>
    obtain ⟨rfl, q, xs, ys, rfl, -, -⟩ := id rel
    obtain ⟨q, a, c⟩ := go q rfl rfl (by simp [moveOf])
    exact ⟨q, a, c, Nat.one_pos, by cases op <;> exact Nat.le_of_ble_eq_true rfl⟩
  case byteReverse =>
    obtain ⟨rfl, q, x, _, _, _, _, rfl, -⟩ := id rel
    obtain ⟨q, a, c⟩ := go q rfl rfl rfl
    exact ⟨q, a, c, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  case ecAddMul =>
    obtain ⟨rfl, _, _, _, _, _, _, _, _, _, rfl, -⟩ := id rel
    obtain ⟨q, a, c⟩ := go _ rfl rfl rfl
    exact ⟨q, a, c, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  case u96Verify =>
    obtain ⟨rfl, q, x, rfl, -⟩ := id rel
    obtain ⟨q, a, c⟩ := go q rfl rfl rfl
    exact ⟨q, a, c, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  case u96All n =>
    obtain ⟨rfl, q, x, rfl, -⟩ := id rel
    obtain ⟨q, a, c⟩ := go q rfl rfl rfl
    exact ⟨q, a, c, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem portOf_means : (portOf p md K).Means (keep p md) (recordedStrict p md) H where
  uses {i k sem args brs} on stmt b vals outs rel := by
    unfold portOf at on
    split at on <;> cases on
    rename_i here
    obtain ⟨op, _, _, -, use, same⟩ := segmentAt_sound here
    cases same.symm.trans stmt
    obtain ⟨q, a, c, -⟩ := consumer_moves use rel
    exact ⟨q, _, a, c⟩
  moves on stmt _ _ _ rel := keep_moves on stmt rel

/-! ## The segment between two pointers -/

/-- The position of a pointer in a signature. -/
def slot (p : Sierra) (K : Kind) (ts : List Nat) : Option Nat := ts.findIdx? fun t => plainType p t K.typeName

/-- **What the proof system gives for one segment** between the pointer that went into a run and the one
that came out. If they are `c` records apart, those records are good. -/
def Served (F : AirFns) (K : Kind) (H : Heap) (start stop : Felt) : Prop :=
  ∀ c, c * K.width < PRIME → stop = Chain K.width start c → AirContract F K H start c

/-- A chain of uses covers the records from the first pointer to the last. If those are good, each use
got the functions of `F`. -/
theorem linked_segment {base a z : Felt} {L : List Inst} (link : Linked (portOf p md K) a L z)
    (all : ∀ x ∈ L, (portOf p md K x.1).isSome → Logged (recordedStrict p md) (fun _ => some fun _ _ _ _ => True) H x) :
    ∀ k, a = Chain K.width base k → ∃ c, k ≤ c ∧ z = Chain K.width base c ∧
      (c - k) * K.width ≤ 2 ^ 6 * (uses (portOf p md K) L).length ∧
      ((∀ j, k ≤ j → j < c → K.Instance F H.heap (Chain K.width base j)) →
        ∀ x ∈ L, segmentAt p md x.1 = some K → ∀ G, results F p md x.1 = some G → G H x.2.1 x.2.2.1 x.2.2.2) := by
  induction link with
  | nil => intro k at_; exact ⟨k, Nat.le_refl _, at_, by simp, fun _ _ m => nomatch m⟩
  | @skip _ _ x _ no _ ih =>
    intro k at_
    obtain ⟨c, le, last, few, good⟩ := ih (fun y m => all y (List.mem_cons_of_mem _ m)) k at_
    refine ⟨c, le, last, by simpa [uses, no] using few, fun ok y m on => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · simp [portOf, on] at no
    · exact good ok y m on
  | @step a q z k x L on ha hq _ ih =>
    intro n at_
    have here : segmentAt p md x.1 = some K := by
      unfold portOf at on
      split at on
      · assumption
      · cases on
    obtain rfl : k = 0 := by simpa [portOf, here, eq_comm] using on
    obtain ⟨_, _, _, _, stmt, -, rel⟩ := all x List.mem_cons_self (by rw [on]; rfl)
    obtain ⟨op, _, _, src, use, same⟩ := segmentAt_sound here
    cases same.symm.trans stmt
    obtain ⟨r, hr, hs, pos, small⟩ := consumer_moves use rel
    cases hr.symm.trans ha
    cases hs.symm.trans hq
    subst at_
    obtain ⟨c, le, last, few, good⟩ := ih (fun y m => all y (List.mem_cons_of_mem _ m))
      (n + step op K x.2.1 x.2.2.1 x.2.2.2) (Lift.chain_add ..)
    refine ⟨c, by omega, last, ?_, fun ok y m seg G hG => ?_⟩
    · have : (uses (portOf p md K) (x :: L)).length = (uses (portOf p md K) L).length + 1 := by simp [uses, on]
      rw [this, show c - n = step op K x.2.1 x.2.2.1 x.2.2.2 + (c - (n + step op K x.2.1 x.2.2.1 x.2.2.2)) by omega,
        Nat.add_mul]
      omega
    · rcases List.mem_cons.mp m with rfl | m
      · simp only [results, src, here, Option.isSome_some, ite_true, Option.some.injEq] at hG
        subst hG
        intro K' a mem q at_ j lt
        rw [(consumer_plain use).2, List.mem_singleton] at mem
        cases mem
        cases hr.symm.trans at_
        rw [Lift.chain_add]
        exact ok _ (Nat.le_add_right _ _) (by omega)
      · exact good (fun j lo hi => ok j (by omega) hi) y m seg G hG

/-! ## Logs -/

section Logs

variable {P : Nat → Option PStmt} {g r : Nat → Option Guard} {V : Refine.Env Value} {vs : List Value} {L : List Inst}

/-- Log fewer statements. -/
theorem _root_.HairyCairoChecker.V1.Host.Traced.project (sub : ∀ i, (r i).isSome → (g i).isSome)
    (t : Traced P g H i V vs L) : Traced P r H i V vs (L.filter fun x => (r x.1).isSome) := by
  induction t with
  | ret a b => exact .ret a b
  | @invoke i V sem args brs b vals outs t xs vs L a c d e f h _ ih =>
    have same : (if (g i).isSome then [(i, b, vals, outs)] else []).filter (fun x => (r x.1).isSome) =
        if (r i).isSome then [(i, b, vals, outs)] else [] := by
      cases hr : (r i).isSome with
      | true => simp [sub i hr, hr]
      | false => cases (g i).isSome <;> simp [hr]
    rw [List.filter_append, same]
    exact .invoke a c d e f h ih
  | call a b _ d _ ih ih' => rw [List.filter_append]; exact .call a b ih d ih'

/-- Strengthen the logged invocations that a second guard speaks about. The log stays. -/
theorem _root_.HairyCairoChecker.V1.Host.Traced.answered (sub : ∀ i, (r i).isSome → (g i).isSome)
    (t : Traced P g H i V vs L) : (∀ x ∈ L, ∀ G, r x.1 = some G → G H x.2.1 x.2.2.1 x.2.2.2) →
      Traced (guardP P r) g H i V vs L := by
  induction t with
  | ret a b => intro _; exact .ret (by simp [guardP, a]) b
  | @invoke i V sem args brs b vals outs t xs vs L a c d e f h _ ih =>
    intro ok
    have rest := ih fun x m => ok x (List.mem_append_right _ m)
    cases hr : r i with
    | none => exact .invoke (by simp [guardP, a, hr]) c d e f h rest
    | some G =>
      have here := ok (i, b, vals, outs) (List.mem_append_left _ (by simp [sub i (by rw [hr]; rfl)])) G hr
      exact .invoke (sem := guardSem sem G) (by simp [guardP, a, hr]) c d ⟨e, here⟩ f h rest
  | call a b _ d _ ih ih' =>
    intro ok
    exact .call (by simp [guardP, a]) b (ih fun x m => ok x (List.mem_append_left _ m)) d
      (ih' fun x m => ok x (List.mem_append_right _ m))

end Logs

/-- Log the system calls and the uses of segments. -/
def both (p : Sierra) (md : Meta) : Nat → Option Guard := fun i =>
  if (callAt p md i).isSome || (segmentAt p md i).isSome then some fun _ _ _ _ => True else none

theorem results_segment {G : Guard} (h : results F p md i = some G) : ∃ K, segmentAt p md i = some K := by
  unfold results at h
  split at h
  · split at h
    · rename_i on; exact Option.isSome_iff_exists.mp on
    · cases h
  · cases h

theorem both_covers : (∀ i, (logged p md i).isSome → (both p md i).isSome) ∧
    (∀ i, (results F p md i).isSome → (both p md i).isSome) ∧
    ∀ i, (portOf p md K i).isSome → (both p md i).isSome := by
  refine ⟨fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
  · simp only [logged, Option.isSome_map] at h
    simp [both, h]
  · obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨K, hK⟩ := results_segment hG
    simp [both, hK]
  · unfold portOf at h
    split at h
    · rename_i hK; simp [both, hK]
    · cases h

private theorem uses_advance {L : List Inst} (all : ∀ x ∈ L, Logged (recordedStrict p md) (both p md) H x) :
    Advances (portOf p md K) L := by
  intro x m k a q on ha hq
  unfold portOf at on
  split at on <;> cases on
  rename_i here
  obtain ⟨op, _, _, -, use, same⟩ := segmentAt_sound here
  obtain ⟨_, _, _, _, stmt, _, rel⟩ := all x m
  cases same.symm.trans stmt
  obtain ⟨r, hr, hs, pos, small⟩ := consumer_moves use rel
  cases hr.symm.trans ha
  cases hs.symm.trans hq
  have wide : 0 < K.width := by cases K <;> decide
  exact ⟨_, Nat.mul_pos pos wide, small, rfl⟩

/-- **Every use of a segment gave its function.** The run enters with the pointer `a` of the segment `K`
where the plan has it, and the proof system serves the segment from `a` to the returned pointer. If
the entry point has no such pointer, there is no use. -/
theorem answers {A : Annot} {mem : Casm.Memory} {base N limit entry out : Nat} {s u : Casm.Registers}
    {V : Refine.Env Value} {vs : List Value} {L : List Inst} {plan : Array (Option Place)}
    (ok : threadOk p md (portOf p md K) plan = true) (strong : Strengthens A.stmt (recordedStrict p md))
    (run : Casm.RunS mem (A.Live mem true base s.fp) N s u) (stop : ¬ A.Live mem true base s.fp u)
    (small : (N + 1) * A.n < 2 ^ 128) (t : Traced (A.seen mem true base s) (both p md) ⟨mem, limit⟩ entry V vs L)
    (enter : (plan[entry]?).join = some ⟨none, out⟩ ∨ ∃ y a, (plan[entry]?).join = some ⟨some y, out⟩ ∧
      V.find? y = some [a] ∧ ∀ z, vs[out]? = some [z] → Served F K mem a z) :
    ∀ x ∈ L, segmentAt p md x.1 = some K → ∀ G, results F p md x.1 = some G →
      G ⟨mem, limit⟩ x.2.1 x.2.2.1 x.2.2.2 := by
  have source := t.unseen.strengthen strong
  have kept := source.linked (threadOk_sound ok) portOf_means (both_covers (F := F)).2.2
  rcases enter with none | ⟨y, a, some, here, served⟩
  · intro x m on
    have := kept _ none x m
    simp [portOf, on] at this
  · obtain ⟨z, last, link⟩ := kept _ some a here
    have few := link.few (uses_advance source.logged) run stop t.arrives small
    obtain ⟨c, -, last', len, good⟩ := linked_segment (F := F) (base := a) link
      (fun x m _ => by
        obtain ⟨sem, args, brs, _, stmt, _, rel⟩ := source.logged x m
        exact ⟨sem, args, brs, _, stmt, rfl, rel⟩) 0 (Lift.chain_zero ..).symm
    have room : (2 : Nat) ^ 6 * 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide
    refine good fun j _ lt => served z last c ?_ last' j lt
    rw [Nat.sub_zero] at len
    omega

end HairyCairoChecker.V1.Starknet
