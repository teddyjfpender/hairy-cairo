import HairyCairoChecker.Gas.Pointers

/-! Controls for the whole-program gas composition (`Gas/Compose.lean`).

The first part is kernel-checked when this file is elaborated: the ledger's
hypotheses are satisfiable and its conclusions are not vacuous on a concrete
two-statement program that reaches a positive refund and returns.

The second part runs the decision procedure on small programs priced by the
checked solver. Accepted programs must cite exactly their gas sites and entry
wallets; every mutation must be refused with an OBL-GAS-COMPOSE reason.

The third part runs the builtin pointer accounting (`Gas/Pointers.lean`) on the same programs: a
pointer must be a declared parameter, move only through the proved table, and be returned.
-/

open HairyCairoChecker HairyCairoSpec

namespace Vacuity

open HairyCairoSpec.Gas HairyCairoSpec.Refine

/-- `redeposit_gas<5>(g0) -> (g1); return(g1)` with wallet 5 before the refund. -/
def L : Layout where
  P i := if i = 0 then some (.invoke (fun _ => Sierra.redepositGas 5) [0] [(1, [1])])
    else if i = 1 then some (.ret [1]) else none
  dom i := i < 2
  w i := if i = 0 then 5 else 0
  fee _ _ := 0
  owner i := if i = 0 then some 0 else if i = 1 then some 1 else none
  retPos _ := some 0

theorem sound (H : Sierra.RunContext) : Sound L H (fun _ _ => True) := by
  refine ⟨fun _ _ => Int.le_refl _, ?_, ?_, ?_, fun _ _ _ _ _ _ => Int.le_refl _⟩
  · intro i sem args brs dom hp b t xs br
    have : i = 0 := by
      simp only [L] at dom hp
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp_all
    subst this
    simp only [L, ↓reduceIte, Option.some.injEq, PStmt.invoke.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    cases b with
    | succ b => simp at br
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at br
      obtain ⟨rfl, rfl⟩ := br
      refine ⟨by simp [L], by simp [L], by simp [L], rfl, rfl, ?_, fun y hy => by simp [L] at hy,
        fun _ _ _ _ _ _ _ => ⟨Int.le_refl _, Int.le_refl _⟩⟩
      unfold Moves
      simp only [L, ↓reduceIte]
      refine Or.inr ⟨0, 0, 1, none, none, rfl, rfl, ?_, by simp, trivial, Or.inl rfl, ?_⟩
      · intro j hj; cases j with
        | zero => rfl
        | succ j => simp at hj
      · exact (delta_redeposit (k := 5) (by simp) (by simp)).toR.toC
          fun _ _ _ _ => Int.le_refl _
  · intro i e ps args xs dom hp
    simp only [L] at dom hp
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp_all
  · intro i args dom hp
    simp only [L] at dom hp
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp at hp
    · have : args = [1] := by simpa using hp.symm
      subst this
      exact ⟨0, rfl, rfl⟩

/-- A run from counter 3: the refund site is reached at level 3 and the call returns 8,
with `8 + 0 ≤ 3 + 5`. -/
example (H : Sierra.RunContext) :
    ∃ s, Costed L H 0 [(0, [3])] [[3 + Felt.ofNat' 5]] s ∧ 0 ≤ s ∧
      ∃ out, outLevel L 0 [[3 + Felt.ofNat' 5]] = some out ∧ 0 ≤ out ∧ out + s ≤ 3 + 5 := by
  have run : Returns L.P H 0 [(0, [3])] [[3 + Felt.ofNat' 5]] := by
    refine .invoke (sem := fun _ => Sierra.redepositGas 5) (args := [0]) (brs := [(1, [1])])
      (b := 0) (t := 1) (xs := [1]) (outs := [[3 + Felt.ofNat' 5]]) (vals := [[3]])
      (by simp [L]) rfl ⟨_, rfl⟩ ⟨rfl, 3, rfl, rfl⟩ rfl rfl ?_
    exact .ret (args := [1]) (by simp [L]) rfl
  have r0 : resVal L 0 [(0, [3])] = 0 := resVal_none rfl
  obtain ⟨s, c, sp, out, ol, op, ob⟩ := (sound H).returns closed_all run (by simp [L]) (g := 3)
    rfl (by rw [r0]; simp [L]) (by simp [L]) (fun x hx => by simp [L] at hx) trivial
  exact ⟨s, c, sp, out, ol, op, by rw [r0] at ob; simpa [L] using ob⟩

/-- The site itself is reached, with headroom, by the empty prefix. -/
example (H : Sierra.RunContext) :
    L.dom 0 ∧ 0 ≤ L.w 0 ∧ ∃ g', level L 0 [(0, [3])] = some g' ∧ 0 ≤ g' ∧ g' + L.w 0 ≤ 3 + 5 := by
  have r0 : resVal L 0 [(0, [3])] = 0 := resVal_none rfl
  have w5 : L.w 0 = 5 := rfl
  have h3 : (((3 : Felt).val : Nat) : Int) = 3 := rfl
  have h := (sound H).reach closed_all (H := H) (i := 0) (V := [(0, [3])]) .here (by simp [L]) (g := (((3 : Felt).val : Nat) : Int)) rfl
    (by rw [r0, w5, h3]; decide) (by simp [L]) (fun x hx => by simp [L] at hx) trivial
  obtain ⟨d, w, -, g', lv, gp, b⟩ := h
  rw [r0, w5, h3] at b
  exact ⟨d, w, g', lv, gp, by rw [w5]; omega⟩

end Vacuity

private def userType (id : Nat) : Lean.Json := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def gasTypes : List (Nat × V1.Decl) := [(1, ⟨"GasBuiltin", []⟩), (2, ⟨"RangeCheck", []⟩),
  (3, ⟨"Pedersen", []⟩), (4, ⟨"felt252", []⟩), (5, ⟨"BuiltinCosts", []⟩), (6, ⟨"System", []⟩),
  (7, ⟨"SegmentArena", []⟩), (8, ⟨"Felt252Dict", [userType 4]⟩), (9, ⟨"Felt252DictEntry", [userType 4]⟩),
  (10, ⟨"SquashedFelt252Dict", [userType 4]⟩)]

private def program (stmts : Array V1.SStmt) (libs : List (Nat × V1.Decl))
    (funcs : List V1.SFunc) : V1.Sierra :=
  { types := gasTypes, libfuncs := libs, funcs, stmts,
    sizes := Sierra.typeSizes (gasTypes.map fun (i,t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

private def userFunc (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("UserFunc", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def zeros : List Nat := List.replicate 7 0

private def report (sites : List Nat) : V1.Report :=
  { certified := 0, glue := 0, uncertified := [], hints := 0,
    reversedUses := (sites.map fun i => (i, V1.ProofScope.gas_metadata)).reverse }

private def run (p : V1.Sierra) (c : Gas.Costs) (sites : List Nat) :
    Except String (List Nat × List (Nat × Int × List Int) × List Nat × List Nat) := do
  let ⟨md, a⟩ ← Math.Redeposit.price p c "x"
  let composed ← Gas.Compose.check p md (report sites) a
  unless composed.host == !composed.hostAt.isEmpty do throw "host flag differs from the host sites"
  unless composed.arena == !composed.arenaAt.isEmpty do throw "arena flag differs from the arena sites"
  return (composed.discharged, composed.entryWallets, composed.hostAt, composed.arenaAt)

private def require (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"[OBL-GAS-COMPOSE] gas composition: {label}")

/-- An accepted program must cite exactly its gas sites, entry wallets and the syscall statements
where it relies on STARKNET-SYSCALL-GAS-HOST (`host`) and SEGMENT-ARENA-VALIDATED (`arena`), none
by default. -/
private def accepts (label : String) (p : V1.Sierra) (c : Gas.Costs) (sites : List Nat)
    (entries : List (Nat × Int × List Int)) (host arena : List Nat := []) :
    IO Unit :=
  match run p c sites with
  | .ok (got, wallets, hs, as) =>
    require (got == sites && wallets == entries && hs == host && as == arena)
      s!"{label}: sites {got} wallets {wallets} host sites {hs} arena sites {as}"
  | .error e => throw (IO.userError s!"[OBL-GAS-COMPOSE] {label}: unexpected refusal {e}")

private def refuses (label : String) (p : V1.Sierra) (c : Gas.Costs) (sites : List Nat)
    (marker : String := "OBL-GAS-COMPOSE:") : IO Unit :=
  match run p c sites with
  | .ok _ => throw (IO.userError s!"[OBL-GAS-COMPOSE] {label}: accepted")
  | .error e => do
    require (marker.isPrefixOf e || (e.splitOn marker).length > 1) s!"{label}: {e}"
    IO.println s!"refused {label}: {e}"

/-- `f(gas) { redeposit_gas(gas) -> (g); return(g) }`. -/
private def refund (ret : List Nat := [6]) (params : List (Nat × Nat) := [(5, 1)]) : V1.Sierra :=
  program #[.invoke 3 [5] [⟨none, [6]⟩], .ret ret] [(3, ⟨"redeposit_gas", []⟩)]
    [⟨0, 0, params, [1]⟩]

/-- A withdrawal whose success branch calls a gasless function of cost `ConstCost::steps(2)`,
then a jump of cost `jump`. -/
private def loop (extraCall : Bool := false) : V1.Sierra :=
  program #[
      .invoke 10 [4, 5] [⟨none, [4, 6]⟩, ⟨some 4, [4, 7]⟩],
      .invoke 11 (if extraCall then [6] else []) [⟨none, []⟩],
      .invoke 12 [] [⟨some 3, []⟩],
      .ret [4, 6],
      .ret [4, 7],
      .ret []]
    [(10, ⟨"withdraw_gas", []⟩), (11, ⟨"function_call", [userFunc 1]⟩), (12, ⟨"jump", []⟩)]
    [⟨0, 0, [(4, 2), (5, 1)], [2, 1]⟩, ⟨1, 5, [], []⟩]

private def loopCosts (jump : Int) : Gas.Costs :=
  ⟨"x", [(11, "function_call", [Gas.constCost 2 0 0 0]), (12, "jump", [jump])], [],
    [(0, zeros)], []⟩

/-- A loop that hashes once per iteration and withdraws at its head:
`0: withdraw_gas(rc, gas) {ft(rc, g) 4: (rc, g')}; 1: pedersen(ped, a, b) -> (ped, h);
2: rename(g) -> (gas); 3: jump 0; 4: return(rc, g', ped)`. -/
private def hashLoop : V1.Sierra :=
  program #[
      .invoke 10 [4, 5] [⟨none, [4, 6]⟩, ⟨some 4, [4, 7]⟩],
      .invoke 13 [8, 9, 10] [⟨none, [8, 11]⟩],
      .invoke 14 [6] [⟨none, [5]⟩],
      .invoke 12 [] [⟨some 0, []⟩],
      .ret [4, 7, 8]]
    [(10, ⟨"withdraw_gas", []⟩), (12, ⟨"jump", []⟩), (13, ⟨"pedersen", []⟩), (14, ⟨"rename", []⟩)]
    [⟨0, 0, [(4, 2), (5, 1), (8, 3), (9, 4), (10, 4)], [2, 1, 3]⟩]

/-- The loop's costs; `paid` Pedersen tokens are withdrawn per iteration. -/
private def hashCosts (paid : Nat) : Gas.Costs :=
  ⟨"x", [(12, "jump", [100]), (13, "pedersen", [200]), (14, "rename", [0])], [],
    [(0, [paid, 0, 0, 0, 0, 0, 0])], []⟩

/-- `0: get_builtin_costs() -> (t); 1: withdraw_gas_all(rc, gas, table) {ft 2 | 3}; 2, 3: return`,
with the table from `get_builtin_costs` (`pinned`) or from a felt parameter. -/
private def withdrawAll (pinned : Bool) : V1.Sierra :=
  program #[
      .invoke 15 [] [⟨none, [9]⟩],
      .invoke 16 [4, 5, if pinned then 9 else 8] [⟨none, [4, 6]⟩, ⟨some 3, [4, 7]⟩],
      .ret [4, 6],
      .ret [4, 7]]
    [(15, ⟨"get_builtin_costs", []⟩), (16, ⟨"withdraw_gas_all", []⟩)]
    [⟨0, 0, [(4, 2), (5, 1), (8, 4)], [2, 1]⟩]

private def withdrawAllCosts : Gas.Costs :=
  ⟨"x", [(15, "get_builtin_costs", [Gas.constCost 3 0 0 0])], [], [(1, [0, 1, 0, 0, 0, 0, 0])], []⟩

/-- `0: storage_read_syscall(gas, system, domain, key) {ft(g, s, v) | 2: (g, s, err)}`, then
return the syscall's gas result (`keep`) or the gas it consumed. -/
private def syscall (keep : Bool) : V1.Sierra :=
  program #[
      .invoke 17 [5, 8, 9, 10] [⟨none, [6, 8, 11]⟩, ⟨some 2, [6, 8, 12]⟩],
      .ret [if keep then 6 else 5, 8],
      .ret [6, 8]]
    [(17, ⟨"storage_read_syscall", []⟩)]
    [⟨0, 0, [(5, 1), (8, 6), (9, 4), (10, 4)], [1, 6]⟩]

private def syscallCosts : Gas.Costs :=
  ⟨"x", [(17, "storage_read_syscall", [Gas.constCost 10 0 0 0, Gas.constCost 10 0 0 0])], [], [], []⟩

/-- A syscall inside a loop whose withdrawal pays for it:
`0: withdraw_gas(rc, gas) {ft(rc, g) | 3: (rc, g')}; 1: storage_read_syscall(g, sys, d, k)
{ft(gas, sys, v) | 4: (gas2, sys, err)}; 2: jump 0; 3, 4: return`. -/
private def syscallLoop : V1.Sierra :=
  program #[
      .invoke 10 [4, 5] [⟨none, [4, 6]⟩, ⟨some 3, [4, 7]⟩],
      .invoke 17 [6, 8, 9, 10] [⟨none, [5, 8, 11]⟩, ⟨some 4, [13, 8, 12]⟩],
      .invoke 12 [] [⟨some 0, []⟩],
      .ret [4, 7, 8],
      .ret [4, 13, 8]]
    [(10, ⟨"withdraw_gas", []⟩), (12, ⟨"jump", []⟩), (17, ⟨"storage_read_syscall", []⟩)]
    [⟨0, 0, [(4, 2), (5, 1), (8, 6), (9, 4), (10, 4)], [2, 1, 6]⟩]

private def syscallLoopCosts : Gas.Costs :=
  ⟨"x", [(12, "jump", [100]),
    (17, "storage_read_syscall", [Gas.constCost 10 0 0 0, Gas.constCost 10 0 0 0])], [], [(0, zeros)], []⟩

private def dictLibs : List (Nat × V1.Decl) :=
  let elem := [userType 4]
  [(10, ⟨"withdraw_gas", []⟩), (12, ⟨"jump", []⟩), (19, ⟨"felt252_add", []⟩),
    (30, ⟨"felt252_dict_new", elem⟩), (31, ⟨"felt252_dict_entry_get", elem⟩),
    (32, ⟨"felt252_dict_entry_finalize", elem⟩), (33, ⟨"felt252_dict_squash", elem⟩),
    (34, ⟨"function_call", [userFunc 1]⟩), (35, ⟨"dup", elem⟩)]

/-- Upstream's constants, with the access at `get`. -/
private def dictCosts (get : Int := 5120) : Gas.Costs :=
  ⟨"x", [(12, "jump", [100]), (19, "felt252_add", [100]), (30, "felt252_dict_new", [1700]),
    (31, "felt252_dict_entry_get", [get]), (32, "felt252_dict_entry_finalize", [100]),
    (33, "felt252_dict_squash", [5910]), (34, "function_call", [200]), (35, "dup", [0])], [],
    [], []⟩

/-- Parameters `(rc, gas, arena, key)` as `(4, 5, 20, 9)`; the squash returns the first three. -/
private def dictFunc : V1.SFunc := ⟨0, 0, [(4, 2), (5, 1), (20, 7), (9, 4)], [2, 1, 7]⟩

private def newDict : V1.SStmt := .invoke 30 [20] [⟨none, [20, 21]⟩]
/-- Squash variable `d` and return. -/
private def squashOf (d : Nat) : List V1.SStmt :=
  [.invoke 33 [4, 5, 20, d] [⟨none, [4, 6, 20, 25]⟩], .ret [4, 6, 20]]

/-- `0: new; 1: entry_get(d, key) -> (e, v); 2: entry_finalize(e, v) -> (d'); 3: squash(d');
4: return`. -/
private def dictOnce : V1.Sierra :=
  program (#[newDict, .invoke 31 [21, 9] [⟨none, [22, 23]⟩], .invoke 32 [22, 23] [⟨none, [24]⟩]] ++
    squashOf 24) dictLibs [dictFunc]

/-- The access inside a loop whose withdrawal pays for it, the dictionary carried around it. -/
private def dictLoop : V1.Sierra :=
  program #[newDict,
      .invoke 10 [4, 5] [⟨none, [4, 6]⟩, ⟨some 6, [4, 7]⟩],
      .invoke 31 [21, 9] [⟨none, [22, 23]⟩],
      .invoke 32 [22, 23] [⟨none, [21]⟩],
      .invoke 36 [6] [⟨none, [5]⟩],
      .invoke 12 [] [⟨some 1, []⟩],
      .invoke 33 [4, 7, 20, 21] [⟨none, [4, 8, 20, 25]⟩],
      .ret [4, 8, 20]]
    ((36, ⟨"rename", []⟩) :: dictLibs) [dictFunc]

/-- An access, then a call that squashes the dictionary, or (`forged`) a felt the program computed. -/
private def dictCall (forged : Bool) : V1.Sierra :=
  program (#[newDict, .invoke 31 [21, 9] [⟨none, [22, 23]⟩], .invoke 32 [22, 23] [⟨none, [24]⟩],
      .invoke 34 [4, 5, 20, if forged then 9 else 24] [⟨none, [4, 6, 20]⟩], .ret [4, 6, 20]] ++
      squashOf 21) dictLibs
    [dictFunc, ⟨1, 5, [(4, 2), (5, 1), (20, 7), (21, 8)], [2, 1, 7]⟩]

/-- `0: entry_get(d, key) -> (e, v); 1: entry_finalize(e, v) -> (d'); 2: return d'` on a
dictionary parameter: no allocation and no squash. -/
private def dictParam : V1.Sierra :=
  program #[.invoke 31 [21, 9] [⟨none, [22, 23]⟩], .invoke 32 [22, 23] [⟨none, [24]⟩], .ret [4, 5, 24]]
    dictLibs [⟨0, 0, [(4, 2), (5, 1), (21, 8), (9, 4)], [2, 1, 8]⟩]

/-- Follow the pointer of builtin `k` and decide its conditions at every reached statement, as
`Gas.Tariff.check` does. -/
private def track (p : V1.Sierra) (c : Gas.Costs) (k : Nat) : Except String Unit := do
  let ⟨md, _⟩ ← Math.Redeposit.price p c "x"
  unless Gas.Pointers.barePointers p do throw "a declared type contains a builtin pointer"
  let t ← Gas.Pointers.propose p md p.stmts.size k
  for f in p.funcs do
    unless decide (Gas.Pointers.EntryPtr p t k f) do throw s!"function {f.id}: signature"
  for i in [0:p.stmts.size] do
    if Gas.Compose.inDom t.own i && !decide (Gas.Pointers.PtrOk p md t k i) then
      throw s!"statement {i}: pointer condition"

private def tracks (label : String) (p : V1.Sierra) (c : Gas.Costs) (k : Nat) : IO Unit :=
  match track p c k with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"[OBL-LF-COST] {label}: unexpected refusal {e}")

private def loses (label : String) (p : V1.Sierra) (c : Gas.Costs) (k : Nat) (marker : String) :
    IO Unit :=
  match track p c k with
  | .ok _ => throw (IO.userError s!"[OBL-LF-COST] {label}: accepted")
  | .error e => do
    require ((e.splitOn marker).length > 1) s!"{label}: {e}"
    IO.println s!"refused {label}: {e}"

def main : IO Unit := do
  let refundCosts : Gas.Costs := ⟨"x", [], [], [(0, zeros)], []⟩
  accepts "refund" (refund) refundCosts [0] [(0, 0, zeros.map Int.ofNat)]
  refuses "returned gas slot" (refund (ret := [5])) refundCosts [0]
  refuses "second gas parameter" (refund (params := [(5, 1), (7, 1)])) refundCosts [0]
  refuses "site outside the gas libfuncs" (refund) refundCosts [0, 1]
  -- A runtime-priced refund of one Pedersen token needs one token in the entry's token wallet.
  accepts "runtime-priced refund" (refund) ⟨"x", [], [], [(0, [1, 0, 0, 0, 0, 0, 0])], []⟩ [0]
    [(0, 600, [1, 0, 0, 0, 0, 0, 0])]
  -- The entry wallet is the failure branch (470); success withdraws the call and jump.
  let z : List Int := zeros.map Int.ofNat
  accepts "withdraw, call, jump" (loop) (loopCosts 100) [0] [(0, 470, z), (5, 0, z)]
  accepts "withdraw, zero jump" (loop) (loopCosts 0) [0] [(0, 470, z), (5, 0, z)]
  -- Each iteration's withdrawal pays for the Pedersen record the iteration writes.
  accepts "hash loop paid per iteration" hashLoop (hashCosts 1) [0] [(0, 1170, z)]
  refuses "hash loop without builtin tokens" hashLoop (hashCosts 0) [0]
  accepts "withdraw_gas_all on the runner's table" (withdrawAll true) withdrawAllCosts [1]
    [(0, 1070, z)]
  refuses "withdraw_gas_all on an unpinned table" (withdrawAll false) withdrawAllCosts [1]
  refuses "negative regular constant" (loop) (loopCosts (-5)) [0]
  refuses "gas passed to a gasless callee" (loop (extraCall := true)) (loopCosts 100) [0]
  -- Gas reserves: a second ledger account, conserved from create to utilize.
  let reserve := program #[.invoke 3 [4, 5, 8] [⟨none, [4, 6, 9]⟩, ⟨some 2, [4, 6]⟩], .ret [4, 6],
      .ret [4, 6]] [(3, ⟨"gas_reserve_create", []⟩)] [⟨0, 0, [(4, 2), (5, 1), (8, 2)], [2, 1]⟩]
  accepts "gas reserve dropped" reserve ⟨"x", [(3, "gas_reserve_create", [370, 570])], [], [], []⟩ []
    [(0, 570, z)]
  let reserveCosts : Gas.Costs :=
    ⟨"x", [(3, "gas_reserve_create", [370, 570]), (18, "gas_reserve_utilize", [0])], [], [], []⟩
  -- `0: gas_reserve_create(rc, gas, amount) {ft(rc, g, r) | 3: (rc, g)};
  -- 1: gas_reserve_utilize(g, x) -> (g2); [2: gas_reserve_utilize(g2, r) -> (g3)]; return`.
  let utilize (arg : Nat) (twice : Bool) : V1.Sierra :=
    program (#[.invoke 3 [4, 5, 8] [⟨none, [4, 6, 9]⟩, ⟨some (if twice then 4 else 3), [4, 6]⟩],
        .invoke 18 [6, arg] [⟨none, [7]⟩]] ++
        (if twice then #[.invoke 18 [7, 9] [⟨none, [10]⟩], .ret [4, 10]] else #[.ret [4, 7]]) ++
        #[.ret [4, 6]])
      [(3, ⟨"gas_reserve_create", []⟩), (18, ⟨"gas_reserve_utilize", []⟩)]
      [⟨0, 0, [(4, 2), (5, 1), (8, 2)], [2, 1]⟩]
  accepts "gas reserve created and utilized" (utilize 9 false) reserveCosts [] [(0, 570, z)]
  refuses "utilize of a value that is not the live reserve" (utilize 8 false) reserveCosts []
  refuses "gas reserve utilized twice" (utilize 9 true) reserveCosts []
  let caller := program #[.invoke 11 [5] [⟨none, [6]⟩], .ret [], .invoke 3 [5] [⟨none, [6]⟩], .ret [6]]
    [(11, ⟨"function_call", [userFunc 1]⟩), (3, ⟨"redeposit_gas", []⟩)]
    [⟨0, 0, [], []⟩, ⟨1, 2, [(5, 1)], [1]⟩]
  refuses "gasless caller of a gas function" caller
    ⟨"x", [(11, "function_call", [Gas.constCost 2 0 0 0])], [], [(2, zeros)], []⟩ [2]
  -- Syscalls are opaque calls: accepted only as host sites (STARKNET-SYSCALL-GAS-HOST).
  accepts "syscall under the host contract" (syscall true) syscallCosts [] [(0, 1000, z)] [0]
  refuses "syscall gas result dropped" (syscall false) syscallCosts []
  accepts "syscall in a paid loop" syscallLoop syscallLoopCosts [0] [(0, 470, z)] [1]
  refuses "syscall loop with a negative jump" syscallLoop
    ⟨"x", [(12, "jump", [-5]),
      (17, "storage_read_syscall", [Gas.constCost 10 0 0 0, Gas.constCost 10 0 0 0])], [], [(0, zeros)], []⟩ [0]
  -- Dictionaries: the ledger's third account, credited at each access and drawn at the squash,
  -- under SEGMENT-ARENA-VALIDATED (the arena sites are the dictionary statements).
  accepts "dictionary accessed and squashed" dictOnce (dictCosts) [] [(0, 12830, z)] [] [0, 1, 2, 3]
  let noDeposit := "OBL-GAS-COMPOSE:"
  refuses "access that does not prepay its squash" dictOnce (dictCosts 5010) [] noDeposit
  accepts "dictionary around a paid loop" dictLoop
    { dictCosts with libfuncs := (36, "rename", [0]) :: (dictCosts).libfuncs, usages := [(1, zeros)] } [1] [(0, 8080, z)] [] [0, 2, 3, 6]
  accepts "dictionary squashed by a callee" (dictCall false) (dictCosts) []
    [(0, 13030, z), (5, 5910, z)] [] [0, 1, 2, 5]
  -- A dictionary parameter that is only accessed still names the contract: its credit is read off
  -- the arena's table, at the entry and in the returned value.
  accepts "dictionary parameter only accessed" dictParam (dictCosts) [] [(0, 5220, z)] [] [0, 1]
  let credit := "dictionary credit is not accounted for"
  refuses "callee handed a value that is no dictionary" (dictCall true) (dictCosts) [] credit
  refuses "squash of a computed value" (program (#[newDict, .invoke 19 [21, 9] [⟨none, [24]⟩]] ++
    squashOf 24) dictLibs [dictFunc]) (dictCosts) [] credit
  -- Duplicating the pointer would let one deposit be drawn twice.
  refuses "squash of a duplicated dictionary" (program (#[newDict, .invoke 31 [21, 9] [⟨none, [22, 23]⟩],
    .invoke 32 [22, 23] [⟨none, [24]⟩], .invoke 35 [24] [⟨none, [24, 26]⟩]] ++ squashOf 24)
    dictLibs [dictFunc]) (dictCosts) [] credit
  IO.println "gas composition: 14 accepted, 16 refused"
  -- Builtin pointers: 0 is the range-check pointer, 1 Pedersen's.
  tracks "range-check pointer through a call" (loop) (loopCosts 100) 0
  tracks "range-check pointer around a hash loop" hashLoop (hashCosts 1) 0
  tracks "Pedersen pointer around a hash loop" hashLoop (hashCosts 1) 1
  tracks "no Pedersen pointer in the signature" (loop) (loopCosts 100) 1
  let felt (args : List Nat) (params : List (Nat × Nat)) (rets : List Nat) (ret : Nat) : V1.Sierra :=
    program #[.invoke 19 args [⟨none, [6]⟩], .ret [ret]] [(19, ⟨"felt252_add", []⟩)]
      [⟨0, 0, params, rets⟩]
  let feltCosts : Gas.Costs := ⟨"x", [(19, "felt252_add", [100])], [], [], []⟩
  tracks "pointer kept beside an addition" (felt [8, 9] [(4, 2), (8, 4), (9, 4)] [2] 4) feltCosts 0
  -- A libfunc outside the pointer table may not take the pointer: its cells would go uncounted.
  loses "pointer passed to an addition" (felt [4, 9] [(4, 2), (9, 4)] [2] 6) feltCosts 0 "pointer table"
  loses "another value returned as the pointer" (felt [8, 9] [(4, 2), (8, 4), (9, 4)] [2] 6)
    feltCosts 0 "pointer condition"
  loses "two range-check parameters" (felt [8, 9] [(4, 2), (7, 2), (8, 4), (9, 4)] [2] 4)
    feltCosts 0 "signature"
  loses "a range-check pointer that is not returned" (felt [8, 9] [(4, 2), (8, 4), (9, 4)] [4] 6)
    feltCosts 0 "signature"
  let boxed := felt [8, 9] [(4, 2), (8, 4), (9, 4)] [2] 4
  let hidden : Lean.Json := userType 2
  loses "a type that can carry the pointer"
    { boxed with types := (20, ⟨"Box", [hidden]⟩) :: boxed.types } feltCosts 0 "contains a builtin pointer"
  tracks "an unwritten local for the pointer"
    { boxed with types := (20, ⟨"Uninitialized", [hidden]⟩) :: boxed.types } feltCosts 0
  IO.println "builtin pointers: 6 accepted, 5 refused"
