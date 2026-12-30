import HairyCairoChecker.Starknet.Given

/-!
# Gas on a concrete System chain

A selector word in code or calldata need not start a record. The checker starts at
one *System pointer*, follows the reader, and stops only when there is no further
record there. The check rejects a garbled reply and a reply with more gas than
the request. Fuel bounds the check. Running out of fuel at a record is a refusal.

`Rules.returns` and `Rules.illTyped` carry the pointer invariant through the strict
Sierra relations. Thus guarding the gas of a reply does not remove a return or
hide an ill-typed execution in the checked memory. These theorems do not suppose
that a terminating or well-typed execution exists.
-/

namespace HairyCairoChecker.V1.Starknet.ReplyChain

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.EndToEnd HairyCairoSpec.Starknet
open HairyCairoSpec.Sierra (Heap RunContext ExecSem SystemCall syscallFrame)
local notation "Value" => HairyCairoSpec.Sierra.Value

/-- A finite chain of valid records with a nonincreasing counter at each reply. -/
def check (m : Heap) : Nat → Felt → Bool
  | 0, a => (recordAt m a).isNone
  | fuel + 1, a => match recordAt m a with
    | none => true
    | some (e, q) => e.response.answer != .garbled && e.response.gas ≤ e.request.gas && check m fuel q

/-- The suffix starting here can be checked in finitely many steps. -/
def Suffix (m : Heap) (a : Felt) : Prop := ∃ fuel, check m fuel a = true

theorem Suffix.step {m : Heap} {a q : Felt} {e : Event Request Reply}
    (h : Suffix m a) (read : recordAt m a = some (e, q)) :
    e.response.answer ≠ .garbled ∧ e.response.gas ≤ e.request.gas ∧ Suffix m q := by
  obtain ⟨_ | n, checked⟩ := h
  · simp [check, read] at checked
  · simp only [check, read, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at checked
    exact ⟨checked.1.1, checked.1.2, n, checked.2⟩

/-- Gas is the first cell in the first operand and the first result of a system call. -/
def counter (vs : List Value) : Nat := ((vs.headD []).headD 0).val

private theorem exchange_gas {m : Heap} {op : SystemCall} {g left flag : Felt} {args data : List Value}
    {e : Event Request Reply} (h : exchange m op g args left flag data = some e) :
    e.request.gas = g.val ∧ e.response.gas = left.val := by
  unfold exchange at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact ⟨rfl, rfl⟩
      · cases h
    · cases h
      exact ⟨rfl, rfl⟩

/-- The reader determines the next pointer and both counters for every allowed
result of this instruction, even when the request address wraps around the field. -/
theorem follows {m : Heap} {op : SystemCall} {a : Felt} {b : Nat} {vals outs : List Value}
    (total : ∀ i, (m i).isSome) (field : FieldMemory m) (known : op ∈ calls)
    (rel : (syscallFrame op m).rel b vals outs) (ptr : vals[1]? = some [a]) (h : Suffix m a) :
    counter outs ≤ counter vals ∧ ∃ q, outs[1]? = some [q] ∧ Suffix m q := by
  obtain ⟨g, p, args, left, q, data, e, e', rfl, rfl, _, _, own, record, same⟩ :=
    record_read known total field rel
  cases ptr
  obtain ⟨good, bound, next⟩ := h.step record
  cases same.resolve_right good
  obtain ⟨one, two⟩ := exchange_gas own
  rw [one, two] at bound
  exact ⟨bound, q, rfl, next⟩

/-- Keep the original precondition. At the marked instructions retain the
results that return at most the supplied gas. -/
def restrict (mark : Bool) (sem : ExecSem) : ExecSem := fun H =>
  { sem H with rel := fun b xs ys => (sem H).rel b xs ys ∧ (mark → counter ys ≤ counter xs) }

/-- Apply the guard exactly at the statements in the System plan. -/
def guarded (port : Port) (P : Nat → Option PStmt) (i : Nat) : Option PStmt :=
  (P i).map fun
    | .invoke sem args brs => .invoke (restrict (port i).isSome sem) args brs
    | st => st

/-- Local facts about the pointer, including its moves across temporary variables. -/
structure Rules (F : Plan) (port : Port) (keep : Keep) (P : Nat → Option PStmt) (H : RunContext) : Prop where
  /-- The statement follows the plan. -/
  checked : ∀ i here st, F i = some here → P i = some st → stmtOk F port keep i here st = true
  /-- Every use consumes the next record. -/
  uses : ∀ {i k sem args brs}, port i = some k → P i = some (.invoke sem args brs) →
    ∀ {b vals outs}, (sem H).rel b vals outs → ∀ {a}, vals[k]? = some [a] → Suffix H.heap a →
      counter outs ≤ counter vals ∧ ∃ q, outs[k]? = some [q] ∧ Suffix H.heap q
  /-- Other instructions that pass the pointer preserve its value. -/
  moves : ∀ {i k j sem args brs}, keep i k = some j → P i = some (.invoke sem args brs) →
    ∀ {b vals outs}, (sem H).rel b vals outs → outs[j]? = vals[k]?

variable {F : Plan} {d : Port} {u : Keep} {P : Nat → Option PStmt} {H : RunContext}

/-- The planned variable, if present, holds a pointer to a checked suffix. -/
def Holds (m : Heap) (here : Place) (V : Refine.Env Value) : Prop :=
  ∀ x, here.var = some x → ∃ a, V.find? x = some [a] ∧ Suffix m a

/-- Returning a pointer preserves the invariant for the caller. -/
def Back (m : Heap) (here : Place) (vs : List Value) : Prop :=
  here.var.isSome → ∃ a, vs[here.out]? = some [a] ∧ Suffix m a

private theorem index {args : List Nat} {x : Nat} (h : args.contains x = true) :
    args[args.idxOf x]? = some x := by
  have lt := List.idxOf_lt_length_iff.mpr (show x ∈ args by simpa using h)
  rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

private theorem lands {t out : Nat} {var : Option Nat}
    (h : (F t == some ⟨var, out⟩) = true) : F t = some ⟨var, out⟩ := by simpa using h

private theorem branch {t out k : Nat} {xs : List Nat}
    (h : (match bound xs k with
      | some y => F t == some ⟨some y, out⟩
      | none => false) = true) :
    ∃ y, bound xs k = some y ∧ F t = some ⟨some y, out⟩ := by
  split at h
  · next y e => exact ⟨y, e, lands h⟩
  · cases h

private theorem carried {m : Heap} {V : Refine.Env Value} {x out : Nat} {a : Felt}
    (ptr : V.find? x = some [a]) (h : Suffix m a) : Holds m ⟨some x, out⟩ V := by
  intro y eq
  cases eq
  exact ⟨_, ptr, h⟩

private theorem absent {m : Heap} {V : Refine.Env Value} {out : Nat} : Holds m ⟨none, out⟩ V := by
  intro x h
  cases h

private theorem Rules.invoke (h : Rules F d u P H) {i b t : Nat} {V : Refine.Env Value}
    {sem : ExecSem} {args xs : List Nat} {brs : List (Nat × List Nat)} {vals outs : List Value}
    (stmt : P i = some (.invoke sem args brs)) (get : V.get args = some vals)
    (rel : (sem H).rel b vals outs) (target : brs[b]? = some (t, xs))
    {here : Place} (at_ : F i = some here) (seen : Holds H.heap here V) :
    ((d i).isSome → counter outs ≤ counter vals) ∧
    ∃ next, F t = some next ∧ Holds H.heap next ((V.drop args).setAll xs outs) ∧
      ∀ vs, Back H.heap next vs → Back H.heap here vs := by
  have check := h.checked _ _ _ at_ stmt
  have mem : (t, xs) ∈ brs := List.mem_of_getElem? target
  simp only [stmtOk] at check
  split at check
  · next k x use var =>
    obtain ⟨a, ptr, suffix⟩ := seen x var
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at check
    obtain ⟨y, last, next⟩ := branch (F := F) (t := t) (xs := xs) (out := here.out) (k := k) (check.2 _ mem)
    obtain ⟨gas, q, back, more⟩ := h.uses use stmt rel ((Env.get_index get check.1).trans ptr) suffix
    exact ⟨fun _ => gas, _, next, carried (set_at last back) more, fun _ after _ => after rfl⟩
  · cases check
  · next no var =>
    exact ⟨by simp [no], _, lands (F := F) (t := t) (out := here.out) (var := none)
      (List.all_eq_true.mp check _ mem), absent, by simp [Back, var]⟩
  · next x no var =>
    obtain ⟨a, ptr, suffix⟩ := seen x var
    refine ⟨by simp [no], ?_⟩
    split at check
    · next inside =>
      split at check
      · next j move =>
        obtain ⟨y, last, next⟩ := branch (F := F) (t := t) (xs := xs) (out := here.out) (k := j)
          (List.all_eq_true.mp check _ mem)
        have out := h.moves move stmt rel
        rw [Env.get_index get (index inside), ptr] at out
        exact ⟨_, next, carried (set_at last out) suffix, fun _ after _ => after rfl⟩
      · cases check
    · next outside =>
      have chk := List.all_eq_true.mp check _ mem
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at chk
      refine ⟨_, lands (F := F) (t := t) (out := here.out) (var := some x) chk.2, carried ?_ suffix,
        fun _ after _ => after rfl⟩
      rw [Env.find?_setAll_of_not_mem chk.1, Env.find?_drop_of_not_mem (by simpa using outside), ptr]

private theorem Rules.call (h : Rules F d u P H) {i entry : Nat} {V : Refine.Env Value}
    {ps args xs : List Nat} {vals : List Value}
    (stmt : P i = some (.call entry ps args xs)) (get : V.get args = some vals)
    {here : Place} (at_ : F i = some here) (seen : Holds H.heap here V) :
    ∃ callee, F entry = some callee ∧ Holds H.heap callee (Env.ofList ps vals) ∧
      ∀ rets, Back H.heap callee rets → ∃ next, F (i + 1) = some next ∧
        Holds H.heap next ((V.drop args).setAll xs rets) ∧ ∀ vs, Back H.heap next vs → Back H.heap here vs := by
  have check := h.checked _ _ _ at_ stmt
  simp only [stmtOk] at check
  split at check
  · next var enter =>
    exact ⟨_, enter, absent, fun _ _ => ⟨_, lands (F := F) (t := i+1) (out := here.out) (var := none) check,
      absent, by simp [Back, var]⟩⟩
  · next x c o var enter =>
    obtain ⟨a, ptr, suffix⟩ := seen x var
    split at check
    · next inside =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at check
      obtain ⟨⟨⟨y, rfl⟩, formal⟩, check⟩ := check
      obtain ⟨z, last, next⟩ := branch (F := F) (t := i+1) (xs := xs) (out := here.out) (k := o) check
      refine ⟨_, enter, carried (set_at formal ((Env.get_index get (index inside)).trans ptr)) suffix, ?_⟩
      intro rets back
      obtain ⟨q, returned, more⟩ := back rfl
      exact ⟨_, next, carried (set_at last returned) more, fun _ after _ => after rfl⟩
    · next outside =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at check
      obtain ⟨⟨rfl, away⟩, next⟩ := check
      refine ⟨_, enter, absent, fun _ _ => ⟨_, lands (F := F) (t := i+1) (out := here.out) (var := some x) next,
        carried ?_ suffix, fun _ after _ => after rfl⟩⟩
      rw [Env.find?_setAll_of_not_mem away, Env.find?_drop_of_not_mem (by simpa using outside), ptr]
  · cases check

private theorem atRet {i : Nat} {args : List Nat} (h : P i = some (.ret args)) :
    guarded d P i = some (.ret args) := by simp [guarded, h]

private theorem atUse {i : Nat} {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (h : P i = some (.invoke sem args brs)) :
    guarded d P i = some (.invoke (restrict (d i).isSome sem) args brs) := by simp [guarded, h]

private theorem atCall {i entry : Nat} {ps args xs : List Nat} (h : P i = some (.call entry ps args xs)) :
    guarded d P i = some (.call entry ps args xs) := by simp [guarded, h]

/-- Every return of the original program remains a return and preserves the planned pointer. -/
theorem Rules.returns (h : Rules F d u P H) {i : Nat} {V : Refine.Env Value} {vs : List Value}
    (run : Returns P H i V vs) :
    ∀ here, F i = some here → Holds H.heap here V → Returns (guarded d P) H i V vs ∧ Back H.heap here vs := by
  induction run with
  | ret stmt get =>
    intro here at_ seen
    refine ⟨.ret (atRet stmt) get, ?_⟩
    have chk := h.checked _ _ _ at_ stmt
    simp only [stmtOk] at chk
    split at chk
    · next none => simp [Back, none]
    · next x var =>
      obtain ⟨a, ptr, suffix⟩ := seen x var
      exact fun _ => ⟨a, (Env.get_index get (by simpa using chk)).trans ptr, suffix⟩
  | invoke stmt get pre rel target len _ ih =>
    intro here at_ seen
    obtain ⟨gas, next, step, valid, back⟩ := h.invoke stmt get rel target at_ seen
    obtain ⟨rest, end_⟩ := ih next step valid
    exact ⟨.invoke (atUse stmt) get pre ⟨rel, gas⟩ target len rest, back _ end_⟩
  | call stmt get _ len _ ih rest =>
    intro here at_ seen
    obtain ⟨fn, entry, valid, back⟩ := h.call stmt get at_ seen
    obtain ⟨callee, returned⟩ := ih fn entry valid
    obtain ⟨next, step, valid', back'⟩ := back _ returned
    obtain ⟨tail, end_⟩ := rest next step valid'
    exact ⟨.call (atCall stmt) get callee len tail, back' _ end_⟩

/-- Guarding replies cannot hide a forbidden input. This includes calls that
never return to the caller. -/
theorem Rules.illTyped (h : Rules F d u P H) {i : Nat} {V : Refine.Env Value} (bad : IllTyped P H i V) :
    ∀ here, F i = some here → Holds H.heap here V → IllTyped (guarded d P) H i V := by
  induction bad with
  | here stmt get no =>
    intro _ _ _
    exact .here (atUse stmt) get no
  | invoke stmt get pre rel target len _ ih =>
    intro here at_ seen
    obtain ⟨gas, next, step, valid, _⟩ := h.invoke stmt get rel target at_ seen
    exact .invoke (atUse stmt) get pre ⟨rel, gas⟩ target len (ih next step valid)
  | callIn stmt get _ ih =>
    intro here at_ seen
    obtain ⟨fn, entry, valid, _⟩ := h.call stmt get at_ seen
    exact .callIn (atCall stmt) get (ih fn entry valid)
  | callRet stmt get run len _ ih =>
    intro here at_ seen
    obtain ⟨fn, entry, valid, back⟩ := h.call stmt get at_ seen
    obtain ⟨callee, returned⟩ := h.returns run fn entry valid
    obtain ⟨next, step, valid', _⟩ := back _ returned
    exact .callRet (atCall stmt) get callee len (ih next step valid')

variable {p : Sierra} {md : Meta}

/-- A recognized system call has the standard syscall relation before adding
the record of array appends. -/
theorem strictCall {i : Nat} {op : SystemCall} (h : callAt p md i = some op) :
    op ∈ calls ∧ ∃ args brs, strictMeaning p md i = some (.invoke (Impl.syscallFrame op).sem args brs) := by
  unfold callAt at h
  split at h
  · rename_i src
    split at h
    · rename_i ok
      cases h
      exact ⟨ok.1, _, _, Automatic.ordinary src (by simp [deferredAt, src]) (by simp)⟩
    · cases h
  · cases h

private theorem move_plain {i k j : Nat} (h : keep p md i k = some j) : appendsAt p i = false := by
  unfold keep at h
  split at h <;> try cases h
  all_goals
    split at h <;> try cases h
    rename_i ok
    exact ok.2

/-- The existing System threading certificate and field memory suffice. The
ordinary price premise `K` may be added independently. -/
theorem rules {plan : Array (Option Place)} {K : RunContext → Prop}
    (thread : threadOk p md (port p md) plan = true)
    (total : ∀ i, (H.heap i).isSome) (field : FieldMemory H.heap) :
    Rules (fun i => (plan[i]?).join) (port p md) (keep p md) (given K (strictMeaning p md)) H where
  checked i here st placed code := by
    obtain ⟨src, at_, rfl⟩ := Option.map_eq_some_iff.mp code
    have logged : recordedStrict p md i = some (src.recorded (appendsAt p i)) := by
      simp only [recordedStrict, recordedProgram, at_, Option.map_some]
    have ok := threadOk_sound thread i here _ placed logged
    cases src <;> exact ok
  uses {i k sem args brs} on stmt b vals outs rel a ptr seen := by
    obtain ⟨op, call, rfl⟩ := Option.map_eq_some_iff.mp on
    obtain ⟨known, _, _, code⟩ := strictCall call
    simp only [given, code, Option.map_some, PStmt.given, Option.some.injEq, PStmt.invoke.injEq] at stmt
    obtain ⟨rfl, rfl, rfl⟩ := stmt
    exact follows total field known rel.2 ptr seen
  moves {i k j sem args brs} on stmt b vals outs rel := by
    obtain ⟨src, at_, eq⟩ := Option.map_eq_some_iff.mp stmt
    cases src <;> cases eq
    exact keep_moves (args := args) (brs := brs) on (by simp only [recordedStrict, recordedProgram, at_, Option.map_some,
      PStmt.recorded, move_plain on, Bool.false_eq_true, ite_false]) rel.2

/-! ## Executable controls

The initial four cells contain an unrelated selector and an apparent
increase of gas. The first real pointer skips them. A successful read is
followed by a failed write, with an empty panic span. -/

private def sample (gas flag : Felt) : Heap :=
  let words : List Felt := [text "StorageRead", 0, 0, 0,
    text "StorageRead", 50, 0, 7, 40, 0, 87,
    text "StorageWrite", 40, 0, 8, 88, gas, flag, 0, 0]
  fun i => some (words.getD (i % PRIME) 0)

#guard check (sample 30 1) 2 4 == true
#guard check (sample 30 1) 1 4 == false
#guard check (sample 41 1) 2 4 == false
#guard check (sample 30 2) 2 4 == false
#guard check (sample 30 1) 2 0 == false

end HairyCairoChecker.V1.Starknet.ReplyChain
