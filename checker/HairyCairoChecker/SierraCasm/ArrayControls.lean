import HairyCairoChecker.SierraCasm.ArrayContents

/-! # Controls for the whole-run array theorem

* `demo` is a function that makes an array, appends two of its arguments, takes
  a snapshot, pops the first element, opens its box and measures the snapshot.
  `demo_checked` and `demo_sound` are the two halves of the static check.
* `demo_runs` is a run of it in one concrete memory, so no premise of the
  theorem is empty. The array lies at address 64, which nothing reserved for it.
* `demo_reads` applies the theorem to **every** run in every memory of field
  addresses. The opened box holds the first argument, the snapshot still holds
  both and has length 2, and the popped array holds the second.
* `append_unrecorded`: without the recorded store the same relation holds of a
  memory with another element. This is why the recorded program is needed.
* `refuse_*`: the check refuses a claim that the operation does not give.
-/

namespace HairyCairoChecker.V1.ArrayContents

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.ArrayFlow
open HairyCairoSpec.Refine.DictFlow (Call)
open HairyCairoSpec.Refine.WriteOnce (Holds)

/-- The variables are 0, 1, 2: arguments, 3: the array, 4: its snapshot, 5: the box,
6: the opened element, 7: the length. -/
def demo (i : Nat) : Option PStmt :=
  match i with
  | 0 => some (.invoke (fun _ => Sierra.arrayNew) [] [(1, [3])])
  | 1 => some (.invoke (recordSem fun _ => Sierra.arrayAppend) [3, 0] [(2, [3])])
  | 2 => some (.invoke (recordSem fun _ => Sierra.arrayAppend) [3, 1] [(3, [3])])
  | 3 => some (.invoke (fun _ => ⟨1, fun _ => True, fun b ins outs => b = 0 ∧ ∃ a z, ins = [[a, z]] ∧ outs = ins ++ ins⟩) [3] [(4, [3, 4])])
  | 4 => some (.invoke (fun _ => Sierra.arrayPopFront 1 false) [3] [(5, [3, 5]), (8, [3])])
  | 5 => some (.invoke (fun H => Sierra.unbox 1 H.heap) [5] [(6, [6])])
  | 6 => some (.invoke (fun _ => Sierra.arrayLength 1) [4] [(7, [7])])
  | 7 => some (.ret [6, 3, 7])
  | 8 => some (.ret [2, 3, 2])
  | _ => none

/-- An array of cells. -/
private abbrev cells : Slot := (2, .array 1 .plain)

/-- The analysis of `demo`. -/
def demoPlan : Plan where
  op i := [Op.new 1 .plain, .append, .append, .dup, .popFront 1, .unbox 1, .len 1][i]?
  widths i := [[[2]], [[2]], [[2]], [[2, 2]], [[2, 1], [2]], [[1]], [[1]]].getD i []
  ctx i := ([ [(0, 1, .plain), (1, 1, .plain), (2, 1, .plain)],
    [(3, cells), (0, 1, .plain), (1, 1, .plain), (2, 1, .plain)],
    [(3, cells), (1, 1, .plain), (2, 1, .plain)],
    [(3, cells), (2, 1, .plain)],
    [(4, cells), (3, cells), (2, 1, .plain)],
    [(5, 1, .box 1 .plain), (3, cells), (4, cells), (2, 1, .plain)],
    [(6, 1, .plain), (3, cells), (4, cells)],
    [(7, 1, .plain), (6, 1, .plain), (3, cells)],
    [(3, cells), (2, 1, .plain)] ] : List (Refine.Env Slot))[i]?
  ret _ := [(1, .plain), cells, (1, .plain)]

/-- The static check accepts it. -/
theorem demo_checked : demoPlan.Ok demo := by
  intro i c s hc hs
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> cases hc <;> cases hs <;> decide +kernel

/-- The operations and widths are those of the relations. -/
theorem demo_sound (H : Sierra.RunContext) : demoPlan.Sound demo H := by
  intro i sem args brs op hp hop b vals outs pre rel
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> cases hop <;> cases hp
  · obtain ⟨rfl, _, _, rfl⟩ := id rel; exact ⟨rel, rfl⟩
  · obtain ⟨⟨rfl, _, _, _, _, rfl⟩, _⟩ := id rel; exact ⟨rel, rfl⟩
  · obtain ⟨⟨rfl, _, _, _, _, rfl⟩, _⟩ := id rel; exact ⟨rel, rfl⟩
  · obtain ⟨rfl, _, _, rfl, rfl⟩ := id rel; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, rfl, ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := id rel <;> exact ⟨⟨by decide, _, rel⟩, rfl⟩
  · obtain ⟨rfl, _, _, rfl, read, rfl⟩ := id rel; exact ⟨rel, by simp [demoPlan, WriteOnce.read_length read]⟩
  · obtain ⟨rfl, _, _, rfl, rfl⟩ := id rel; exact ⟨⟨by decide, rel⟩, rfl⟩

/-! ## One run -/

/-- The elements 5 and 7 are at 64 and 65. Every other cell is zero. -/
def demoMemory : Casm.Memory := fun a => some (if a % PRIME = 64 then 5 else if a % PRIME = 65 then 7 else 0)

/-- The memory has field addresses. -/
theorem demo_field : FieldMemory demoMemory := fun a => by simp [demoMemory]

private theorem demo_cell (a : Felt) (v x : Felt) (h : demoMemory a.val = some x) (e : v = x) :
    AppendStored demoMemory [[64, a], [v]] := by
  rintro _ _ _ ⟨⟩
  subst e
  exact ⟨a.val, ⟨(Nat.mod_eq_of_lt a.isLt).symm, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right ..)⟩, h, trivial⟩

/-- The invocations of the run. -/
def demoCalls : List Call :=
  [ ⟨0, [], [[64, 64]]⟩, ⟨1, [[64, 64], [5]], [[64, 65]]⟩, ⟨2, [[64, 65], [7]], [[64, 66]]⟩,
    ⟨3, [[64, 66]], [[64, 66], [64, 66]]⟩, ⟨4, [[64, 66]], [[65, 66], [64]]⟩, ⟨5, [[64]], [[5]]⟩,
    ⟨6, [[64, 66]], [[2]]⟩ ]

/-- **The premises hold together**: `demo` runs in this memory. -/
theorem demo_runs : Traced demo ⟨demoMemory, 0⟩ 0 [(0, [5]), (1, [7]), (2, [9])] [[5], [65, 66], [2]] demoCalls := by
  refine .invoke (b := 0) (outs := [[64, 64]]) rfl rfl rfl ⟨rfl, rfl, _, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (outs := [[64, 65]]) rfl rfl ⟨_, _, _, rfl⟩
    ⟨⟨rfl, _, _, _, rfl, by decide +kernel⟩, demo_cell 64 5 5 (by decide +kernel) rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (outs := [[64, 66]]) rfl rfl ⟨_, _, _, rfl⟩
    ⟨⟨rfl, _, _, _, rfl, by decide +kernel⟩, demo_cell 65 7 7 (by decide +kernel) rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (outs := [[64, 66], [64, 66]]) rfl rfl trivial ⟨rfl, _, _, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (outs := [[65, 66], [64]]) rfl rfl ⟨_, _, rfl⟩
    ⟨_, _, rfl, .inl ⟨rfl, by decide, by decide +kernel⟩⟩ rfl rfl ?_
  refine .invoke (b := 0) (outs := [[5]]) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, _, rfl, by decide +kernel, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (outs := [[2]]) rfl rfl ⟨_, _, rfl⟩ ⟨rfl, _, _, rfl, by decide +kernel⟩ rfl rfl ?_
  exact .ret rfl rfl

/-! ## Every run -/

private theorem step {P : Nat → Option PStmt} {H : Sierra.RunContext} {i : Nat} {V : Refine.Env Refine.Value}
    {vs : List Refine.Value} {es : List Call} {sem : Sierra.ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (run : Traced P H i V vs es) (hp : P i = some (.invoke sem args brs)) :
    ∃ b vals outs t xs rest, V.get args = some vals ∧ (sem H).rel b vals outs ∧ brs[b]? = some (t, xs) ∧
      Traced P H t ((V.drop args).setAll xs outs) vs rest ∧ es = ⟨i, vals, outs⟩ :: rest := by
  cases run with
  | ret h => cases hp.symm.trans h
  | invoke h hv _ rel hb _ rest => cases hp.symm.trans h; exact ⟨_, _, _, _, _, _, hv, rel, hb, rest, rfl⟩
  | call h => cases hp.symm.trans h

/-- The execution before `demo`, with nothing passed in. -/
def demoWorld (H : Sierra.Heap) : World := ⟨H, demoPlan.op, fun _ _ _ => False, 0, []⟩

/-- **What `demo` returns in every memory**: the first argument, an array of the
second, and the length 2 of the snapshot. The empty branch of the pop is never
taken. No allocator or prover is assumed honest. -/
theorem demo_reads {H : Sierra.RunContext} (field : FieldMemory H.heap) {x y z : Felt} {vs : List Refine.Value}
    {es : List Call} (run : Traced demo H 0 [(0, [x]), (1, [y]), (2, [z])] vs es) :
    ∃ a b, vs = [[x], [a, b], [2]] ∧ Holds H.heap 1 a b [[y]] := by
  have told : ∀ (W : World), W = demoWorld H.heap → (W.after es).bound < 2 ^ 128 → AllTold demoPlan demo W es :=
    fun W e small => (Plan.contents demo_checked (demo_sound H) field run _ W (e ▸ rfl) (e ▸ rfl) rfl (by
      intro k s hk
      match k with
      | 0 => cases hk; exact ⟨_, rfl, rfl, trivial⟩
      | 1 => cases hk; exact ⟨_, rfl, rfl, trivial⟩
      | 2 => cases hk; exact ⟨_, rfl, rfl, trivial⟩
      | k + 3 => simp [Env.find?] at hk) small).1
  have told := told _ rfl
  have now := step run rfl; clear run
  obtain ⟨_, _, _, _, _, _, hv, ⟨rfl, rfl, p, rfl⟩, hb, run, rfl⟩ := now
  cases hb
  have now := step run rfl; clear run
  obtain ⟨_, _, _, _, _, _, hv, ⟨⟨rfl, _, _, _, rfl, rfl⟩, -⟩, hb, run, rfl⟩ := now
  cases hb; cases hv
  have now := step run rfl; clear run
  obtain ⟨_, _, _, _, _, _, hv, ⟨⟨rfl, _, _, _, rfl, rfl⟩, -⟩, hb, run, rfl⟩ := now
  cases hb; cases hv
  have now := step run rfl; clear run
  obtain ⟨_, _, _, _, _, _, hv, ⟨rfl, _, _, rfl, rfl⟩, hb, run, rfl⟩ := now
  cases hb; cases hv
  have now := step run rfl; clear run
  obtain ⟨_, _, _, _, _, _, hv, ⟨_, _, rfl, ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩⟩, hb, run, rfl⟩ := now
  · cases hb; cases hv
    have now := step run rfl; clear run
    obtain ⟨_, _, _, _, _, _, hv, ⟨rfl, _, _, rfl, open', rfl⟩, hb, run, rfl⟩ := now
    cases hb; cases hv
    have now := step run rfl; clear run
    obtain ⟨_, _, _, _, _, _, hv, ⟨rfl, _, _, rfl, rfl⟩, hb, run, rfl⟩ := now
    cases hb; cases hv
    cases run with
    | invoke h => cases h
    | call h => cases h
    | ret h hv =>
    cases h; cases hv
    obtain ⟨e₀, e₁, e₂, -, e₄, -, e₆, -⟩ :=
      told (by show 2 < 2 ^ 128; decide)
    obtain ⟨_, ⟨⟩, h₀⟩ := e₀.at rfl
    obtain ⟨_, _, _, ⟨⟩, ⟨⟩, h₁⟩ := e₁.at rfl
    obtain ⟨_, _, _, ⟨⟩, ⟨⟩, h₂⟩ := e₂.at rfl
    have both := h₂ _ (h₁ _ (h₀ 1))
    obtain ⟨_, ⟨⟩, h₄⟩ := e₄.at rfl
    obtain ⟨_, ⟨⟩, h₆⟩ := e₆.at rfl
    have two := h₆ _ (both.after [_, _, _])
    rcases h₄ _ (both.after [_]) with ⟨_, _, _, _, eq, ⟨⟩, held, read⟩ | ⟨h, -⟩
    · cases eq
      cases open'.symm.trans read
      obtain ⟨_, _, ⟨⟩, holds, -, -⟩ := held
      injection two with two
      rw [two]
      exact ⟨_, _, rfl, holds⟩
    · cases h
  · cases hb; cases hv
    cases run with
    | invoke h => cases h
    | call h => cases h
    | ret h hv =>
    cases h; cases hv
    obtain ⟨e₀, e₁, e₂, -, e₄, -⟩ :=
      told (by show 2 < 2 ^ 128; decide)
    obtain ⟨_, ⟨⟩, h₀⟩ := e₀.at rfl
    obtain ⟨_, _, _, ⟨⟩, ⟨⟩, h₁⟩ := e₁.at rfl
    obtain ⟨_, _, _, ⟨⟩, ⟨⟩, h₂⟩ := e₂.at rfl
    obtain ⟨_, ⟨⟩, h₄⟩ := e₄.at rfl
    rcases h₄ _ ((h₂ _ (h₁ _ (h₀ 1))).after [_]) with ⟨_, _, _, _, _, h, -⟩ | ⟨h, -⟩ <;> cases h

/-! ## Why the store is recorded -/

/-- The original relation of `array_append` holds here, and the array does not
hold the element. -/
theorem append_unrecorded : Sierra.arrayAppend.rel 0 [[64, 64], [6]] [[64, 65]] ∧
    ¬Holds demoMemory 1 64 65 [[6]] ∧ ¬AppendStored demoMemory [[64, 64], [6]] := by
  have no : ¬Holds demoMemory 1 64 65 [[6]] := fun h =>
    absurd h.1.1 (by decide +kernel)
  refine ⟨⟨rfl, _, _, _, rfl, by decide +kernel⟩, no, fun h => no ?_⟩
  exact (Holds.new (n := 1) (H := demoMemory) (a := 64) (b := 64) ⟨rfl, rfl, _, rfl⟩).append ((h _ _ _ rfl).read demo_field)
    ⟨rfl, _, _, _, rfl, by decide +kernel⟩

/-- An append whose declaration was not seen gives no list. -/
theorem refuse_unrecorded : (opOf {} .arrayAppend).outs [cells, (1, .plain)] [[2]] 0 = [(2, .plain)] := by
  decide +kernel

/-! ## Refused claims -/

/-- A new array has the width of its type, so an element of another width gives no list. -/
theorem refuse_width : Op.append.outs [cells, (2, .plain)] [[2]] 0 = [(2, .plain)] := by decide +kernel

/-- Reading an array of cells as an array of pairs gives nothing. -/
theorem refuse_view : (Op.get 2).outs [(1, .plain), cells, (1, .plain)] [[1, 1], [1]] 0 =
    [(1, .plain), (1, .plain)] := by decide +kernel

/-- A libfunc that is not followed, such as a system call, returns no known array. -/
theorem refuse_other : Op.other.outs [cells] [[2]] 0 = [(2, .plain)] := by decide +kernel

/-- An array of arrays loses the inner lists when an unknown array is appended. -/
theorem refuse_inner : Op.append.outs [(2, .array 2 (.array 1 .plain)), (2, .plain)] [[2]] 0 =
    [(2, .array 2 .plain)] := by decide +kernel

/-- The payload of one variant is not claimed in the branch of another. -/
theorem refuse_variant : (Op.select [(0, 0), (1, 0)]).outs [(3, .variant 0 0 (.array 1 .plain) .plain)]
    [[2], [2]] 1 = [(2, .plain)] := by decide +kernel

/-- A return claim that the returned value does not support is refused. -/
theorem refuse_return : ({ demoPlan with ret := fun _ => [cells, cells, (1, .plain)] } : Plan).stmtOk 7
    [(7, 1, .plain), (6, 1, .plain), (3, cells)] (.ret [6, 3, 7]) = false := by decide +kernel

/-- A claim at a branch target that the branch does not support is refused. -/
theorem refuse_claim : ({ demoPlan with ctx := fun _ => some [(3, 2, .array 2 .plain)] } : Plan).stmtOk 0 []
    (.invoke (fun _ => Sierra.arrayNew) [] [(1, [3])]) = false := by decide +kernel

end HairyCairoChecker.V1.ArrayContents
