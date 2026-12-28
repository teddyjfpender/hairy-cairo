import HairyCairoSpec.Refine.Prefix

/-! # Whole-program gas ledger

The local gas theorems say what one statement does to the counter. This module composes them over
whole Sierra executions, across sequence, branches, calls (including recursive ones) and returns.

A `Layout` names, for every statement of the checked domain, the variable that owns the gas
counter there (`owner`; `none` in a function without gas), the position of the counter in the
enclosing function's return values (`retPos`), the solved wallet `w` (the gas the code from that
statement on has prepaid) and the modelled fee of each branch (`fee`; for a call, the constant
part only, the callee pays for its own body). `Sound` collects the local conditions a checker
establishes statement by statement:

* an invocation either leaves the owner untouched (it is in neither the arguments nor the
  results) and its fee fits the wallet difference, or it moves the owner from one argument slot
  to one result slot and its relation moves the counter by at most the wallet difference minus
  the fee (`Delta`);
* a call moves the owner through the callee's parameter and return slots (or leaves it untouched
  for a callee without gas), and the callee's wallet plus the call fee fits the wallet difference;
* a return returns the owner in its slot.

The *level* at a state is the counter value (`0` in a function without gas). The theorems:

* `Sound.costed`: on every execution that returns, with modelled cost `s` (the sum of the fees
  of every branch taken, inside callees as well; an index of `Costed`, not a free witness),
  `returned counter + s ≤ entry counter + w(entry)`, and `0 ≤ s`;
* `Sound.reach`: on every finite prefix, including those of executions that never return,
  the state reached has `counter + w ≤ entry counter + w(entry)`.

Both need the entry precondition `counter + w(entry) < 2^64`; the relation conditions may use it
(a refund must not wrap the field). Nothing here depends on the checker.

**One run context.** The conditions are stated for a fixed `RunContext` `H`: a layout may price
its wallet and fees with values read from `H` (the runtime `BuiltinCosts` table), so `Sound L H`
and the theorems all refer to the same `H` as the executions.

**Pinned variables.** Besides the counter, the layout may name, at every statement, variables
known to hold one fixed cell `table` (`pin`; the checker uses the `BuiltinCosts` pointer). They
are an invariant carried with the level (`PinsHold`): an invocation may rely on its pinned
arguments holding `table` (`ArgsPinned`, the `ok` argument of `Delta`), and must re-establish
every variable pinned after it, either as an untouched pinned variable or as a result its
relation produces as `table` (`PinOut`). A callee's pinned parameters must be passed pinned
arguments; nothing pinned survives as a call's result.

**Reached states.** `Sound L H R` is also indexed by a set `R` of states (statement and
environment). A counter-moving relation need only satisfy `Delta` on inputs read at a state of
`R` (`Seen`). The theorems ask for `R` to be closed under prefixes of executions (`Closed`) and
to contain the starting state. Taking `R` to be the states reached from one entry lets a
relation condition depend on a property of the run that holds only at reached states (the
syscall host contract of `Gas.Host` does); taking `R` to be everything recovers the plain
conditions.

**Credit (a third account).** A layout may also carry a nonnegative *credit*, `cred i V`, a function
of the state: value prepaid by earlier statements that a later one will draw on. The checker uses
it for dictionaries: each access prepays the squash of one record, and the squash draws the whole
prepaid amount (`Gas.Credit`). A branch draws `draw i b vals outs` from the credit (negative: it
deposits) and has, besides its fee, a cost `dyn i b vals outs` that may depend on the values it
relates; the two enter the step's condition as one difference, `net`. The bounds are then on the
counter plus the reserve plus the credit, and `Costed` counts `fee + dyn`. A call hands a callee
credit of its arguments and takes back that of its results (`CallCredit`); credit that is not
carried on is dropped, which only lowers the total. A layout without the account (the default)
has all of these equal to zero.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext ExecSem)

/-- The ledger's view of a program. -/
structure Layout where
  /-- Statement meanings. -/
  P : Nat → Option PStmt
  /-- Statements the layout covers. -/
  dom : Nat → Prop
  /-- Solved wallet at each statement. -/
  w : Nat → Int
  /-- Modelled fee of branch `b` of statement `i` (a call: the constant part). -/
  fee : Nat → Nat → Int
  /-- Variable owning the counter at the statement; `none` in a function without gas. -/
  owner : Nat → Option Nat
  /-- Position of the counter among the enclosing function's returned values. -/
  retPos : Nat → Option Nat
  /-- Variables known to hold `table` at each statement. -/
  pin : Nat → List Nat := fun _ => []
  /-- The cell every pinned variable holds. -/
  table : Felt := 0
  /-- The variable holding a live gas reserve at each statement (`gas_reserve_create`'s result,
  not yet returned to the counter by `gas_reserve_utilize`); at most one. -/
  res : Nat → Option Nat := fun _ => none
  /-- Prepaid credit held at a state. -/
  cred : Nat → Env Value → Int := fun _ _ => 0
  /-- Prepaid credit among the enclosing function's returned values. -/
  credOut : Nat → List Value → Int := fun _ _ => 0
  /-- The cost of branch `b` beyond its fee, on the values it relates. -/
  dyn : Nat → Nat → List Value → List Value → Int := fun _ _ _ _ => 0
  /-- The credit branch `b` draws (negative: deposits), on the values it relates. -/
  draw : Nat → Nat → List Value → List Value → Int := fun _ _ _ _ => 0

/-- The value-dependent cost of a branch less the credit it draws. -/
def Layout.net (L : Layout) (i b : Nat) (vals outs : List Value) : Int :=
  L.dyn i b vals outs - L.draw i b vals outs

/-! ## Environment facts -/

section Env

variable {α : Type}

theorem find?_setAll_not_mem (e : Env α) {x : Nat} {xs : List Nat} (as : List α) (h : x ∉ xs) :
    (e.setAll xs as).find? x = e.find? x := by
  induction xs generalizing e as with
  | nil => cases as <;> rfl
  | cons y ys ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [Env.setAll]
      rw [ih _ _ (fun m => h (List.mem_cons_of_mem _ m)), Env.find?_set]
      have : x ≠ y := fun e => h (e ▸ List.mem_cons_self)
      simp [this]

theorem find?_setAll_unique (e : Env α) {y : Nat} {xs : List Nat} {as : List α} {o : Nat}
    (at_o : xs[o]? = some y) (only : ∀ j, xs[j]? = some y → j = o) (len : o < as.length) :
    (e.setAll xs as).find? y = as[o]? := by
  induction xs generalizing e as o with
  | nil => simp at at_o
  | cons x xs ih =>
    cases as with
    | nil => simp at len
    | cons a as =>
      simp only [Env.setAll]
      cases o with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_o
        subst at_o
        have notIn : x ∉ xs := by
          intro m
          obtain ⟨j, hj, hx⟩ := List.mem_iff_getElem.mp m
          have := only (j + 1) (by simp [List.getElem?_eq_getElem hj, hx])
          omega
        rw [find?_setAll_not_mem _ _ notIn, Env.find?_set]
        simp
      | succ o =>
        simp only [List.getElem?_cons_succ] at at_o
        have rest : ∀ j, xs[j]? = some y → j = o := fun j hj => by
          have := only (j + 1) (by simpa using hj)
          omega
        rw [ih _ at_o rest (by simpa using len)]
        simp

theorem get_at {V : Env α} {args : List Nat} {vals : List α} (h : V.get args = some vals)
    {a x : Nat} (at_a : args[a]? = some x) : ∃ v, V.find? x = some v ∧ vals[a]? = some v := by
  induction args generalizing vals a with
  | nil => simp at at_a
  | cons y ys ih =>
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_a
      subst at_a
      exact ⟨v, hv, rfl⟩
    | succ a =>
      simp only [List.getElem?_cons_succ] at at_a
      exact ih hvs at_a

theorem get_length {V : Env α} {args : List Nat} {vals : List α} (h : V.get args = some vals) :
    vals.length = args.length := mapM_length h

theorem find?_drop_not_mem (V : Env α) {x : Nat} {args : List Nat} (h : x ∉ args) :
    (V.drop args).find? x = V.find? x := by
  rw [Env.find?_drop]
  split <;> simp_all

end Env

/-! ## Levels and local conditions -/

/-- The counter value at a state: the owner's single cell, or `0` without gas. -/
def level (L : Layout) (i : Nat) (V : Env Value) : Option Int :=
  match L.owner i with
  | none => some 0
  | some x =>
    match V.find? x with
    | some [g] => some (g.val : Int)
    | _ => none

/-- The counter among the values a return of the enclosing function produces. -/
def outLevel (L : Layout) (i : Nat) (vs : List Value) : Option Int :=
  match L.owner i with
  | none => some 0
  | some _ =>
    match L.retPos i with
    | none => none
    | some o =>
      match vs[o]? with
      | some [g] => some (g.val : Int)
      | _ => none

theorem level_none {L : Layout} {i : Nat} {V : Env Value} (ho : L.owner i = none) :
    level L i V = some 0 := by
  simp [level, ho]

theorem level_some {L : Layout} {i x : Nat} {V : Env Value} {g : Int} (ho : L.owner i = some x) :
    level L i V = some g ↔ ∃ c : Felt, V.find? x = some [c] ∧ g = c.val := by
  simp only [level, ho]
  split
  · rename_i c hc
    simp only [Option.some.injEq]
    constructor
    · intro h; exact ⟨c, hc, h.symm⟩
    · rintro ⟨d, hd, rfl⟩; rw [hc] at hd; cases hd; rfl
  · rename_i hc
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro c hx _
    exact hc c hx

theorem level_nonneg {L : Layout} {i : Nat} {V : Env Value} {g : Int} (lv : level L i V = some g) :
    0 ≤ g := by
  cases ho : L.owner i with
  | none => rw [level_none ho] at lv; cases lv; exact Int.le_refl _
  | some x =>
    obtain ⟨c, _, rfl⟩ := (level_some ho).mp lv
    omega

/-! ## The reserve account

A gas reserve is gas taken out of the counter that is still owed to it. The ledger keeps it as a
second account: the *total* at a state is the counter plus the value of the live reserve
(`resVal`), and every bound of the ledger is on the total. `gas_reserve_create` moves value from
the counter to a fresh reserve, `gas_reserve_utilize` moves it back; any other use of the reserve
variable drops it from the account, which can only lower the total. -/

/-- A single-cell binding as an integer, `0` otherwise. -/
def cellVal : Option Value → Int
  | some [c] => (c.val : Int)
  | _ => 0

theorem cellVal_nonneg (v : Option Value) : 0 ≤ cellVal v := by
  unfold cellVal; split <;> omega

/-- The value of the live reserve at a state (`0` without one). -/
def resVal (L : Layout) (i : Nat) (V : Env Value) : Int :=
  match L.res i with
  | none => 0
  | some r => cellVal (V.find? r)

/-- The value in an optional slot of a value list (`0` for no slot). -/
def cellAt (vs : List Value) : Option Nat → Int
  | none => 0
  | some q => cellVal vs[q]?

theorem resVal_nonneg {L : Layout} {i : Nat} {V : Env Value} : 0 ≤ resVal L i V := by
  unfold resVal; split
  · exact Int.le_refl _
  · exact cellVal_nonneg _

theorem resVal_none {L : Layout} {i : Nat} {V : Env Value} (h : L.res i = none) :
    resVal L i V = 0 := by
  simp [resVal, h]

/-- How a relation, in run context `H`, may move the counter from argument slot `a` to result slot
`o`, given the wallet before (`wi`) and after (`wt`) and the fee `c`: on inputs satisfying `ok`
and under headroom, the result counter plus the remaining wallet plus the fee does not exceed the
input counter plus the wallet. -/
def Delta (sem : ExecSem) (H : RunContext) (ok : List Value → Prop) (b a o : Nat) (wi wt c : Int) :
    Prop :=
  ∀ vals outs (g : Felt), (sem H).rel b vals outs → ok vals → vals[a]? = some [g] →
    (g.val : Int) + wi < 2^64 → ∃ g' : Felt, outs[o]? = some [g'] ∧ (g'.val : Int) + wt + c ≤ g.val + wi

/-- `Delta` with the reserve account: the relation may also consume a reserve passed in argument
slot `rin` into the counter, or produce a reserve in result slot `rout`; the counter plus the
reserve produced, plus the remaining wallet and the fee, does not exceed the counter plus the
reserve consumed plus the wallet. -/
def DeltaR (sem : ExecSem) (H : RunContext) (ok : List Value → Prop) (b a o : Nat)
    (rin rout : Option Nat) (wi wt c : Int) : Prop :=
  ∀ vals outs (g : Felt), (sem H).rel b vals outs → ok vals → vals[a]? = some [g] →
    (g.val : Int) + cellAt vals rin + wi < 2^64 → ∃ g' : Felt, outs[o]? = some [g'] ∧
      (g'.val : Int) + cellAt outs rout + wt + c ≤ g.val + cellAt vals rin + wi

/-- A delta without reserves. -/
theorem Delta.toR {sem : ExecSem} {H : RunContext} {ok : List Value → Prop} {b a o : Nat}
    {wi wt c : Int} (h : Delta sem H ok b a o wi wt c) : DeltaR sem H ok b a o none none wi wt c := by
  intro vals outs g rel hok at_a room
  simp only [cellAt] at room ⊢
  obtain ⟨g', h1, h2⟩ := h vals outs g rel hok at_a (by omega)
  exact ⟨g', h1, by omega⟩

/-- `DeltaR` with a value-dependent net cost `x`, on related values. -/
def DeltaC (sem : ExecSem) (H : RunContext) (ok : List Value → Prop) (b a o : Nat)
    (rin rout : Option Nat) (wi wt c : Int) (x : List Value → List Value → Int) : Prop :=
  ∀ vals outs (g : Felt), (sem H).rel b vals outs → ok vals → vals[a]? = some [g] →
    (g.val : Int) + cellAt vals rin + wi < 2^64 → ∃ g' : Felt, outs[o]? = some [g'] ∧
      (g'.val : Int) + cellAt outs rout + wt + c + x vals outs ≤ g.val + cellAt vals rin + wi

/-- A delta without a net cost. -/
theorem DeltaR.toC {sem : ExecSem} {H : RunContext} {ok : List Value → Prop} {b a o : Nat}
    {rin rout : Option Nat} {wi wt c : Int} {x : List Value → List Value → Int}
    (h : DeltaR sem H ok b a o rin rout wi wt c)
    (zero : ∀ vals outs, (sem H).rel b vals outs → ok vals → x vals outs ≤ 0) :
    DeltaC sem H ok b a o rin rout wi wt c x := by
  intro vals outs g rel hok at_a room
  obtain ⟨g', h1, h2⟩ := h vals outs g rel hok at_a room
  have := zero vals outs rel hok
  exact ⟨g', h1, by omega⟩

/-- The reserve after a step that does not move it: none, or the same variable, untouched. -/
def ResKeep (L : Layout) (i t : Nat) (args xs : List Nat) : Prop :=
  L.res t = none ∨ ∃ r, L.res t = some r ∧ L.res i = some r ∧ r ∉ args ∧ r ∉ xs

/-- The argument slot a step consumes the reserve from holds the live reserve. -/
def ResIn (L : Layout) (i : Nat) (args : List Nat) : Option Nat → Prop
  | none => True
  | some q => ∃ r, args[q]? = some r ∧ L.res i = some r

/-- The reserve after a step: the result in slot `rout`, or (without one) none or the live
reserve kept untouched when nothing was consumed. -/
def ResOut (L : Layout) (i t : Nat) (args xs : List Nat) (rin : Option Nat) : Option Nat → Prop
  | none => L.res t = none ∨
      (rin = none ∧ ∃ r, L.res t = some r ∧ L.res i = some r ∧ r ∉ args ∧ r ∉ xs)
  | some q => ∃ y, xs[q]? = some y ∧ (∀ j : Nat, xs[j]? = some y → j = q) ∧ L.res t = some y

/-- Every pinned variable holds `table`. -/
def PinsHold (L : Layout) (i : Nat) (V : Env Value) : Prop :=
  ∀ x ∈ L.pin i, V.find? x = some [L.table]

/-- The arguments that are pinned variables hold `table`. -/
def ArgsPinned (L : Layout) (i : Nat) (args : List Nat) (vals : List Value) : Prop :=
  ∀ (q x : Nat), args[q]? = some x → x ∈ L.pin i → vals[q]? = some [L.table]

/-- On inputs satisfying `ok`, branch `b` produces `table` in result slot `o`. -/
def PinOut (sem : ExecSem) (H : RunContext) (ok : List Value → Prop) (b o : Nat) (table : Felt) :
    Prop :=
  ∀ vals outs, (sem H).rel b vals outs → ok vals → outs[o]? = some [table]

/-- Every variable pinned after branch `b` is an untouched pinned variable or a result that
the relation produces as `table`. -/
def PinsOk (L : Layout) (H : RunContext) (i : Nat) (sem : ExecSem) (args : List Nat) (b t : Nat)
    (xs : List Nat) : Prop :=
  ∀ y ∈ L.pin t, (y ∈ L.pin i ∧ y ∉ args ∧ y ∉ xs) ∨
    ∃ o, xs[o]? = some y ∧ (∀ j : Nat, xs[j]? = some y → j = o) ∧
      PinOut sem H (ArgsPinned L i args) b o L.table

/-- The argument values `vals` are read from `args` at a state of `R` at statement `i`. -/
def Seen (R : Nat → Env Value → Prop) (i : Nat) (args : List Nat) (vals : List Value) : Prop :=
  ∃ V, R i V ∧ V.get args = some vals

/-- `R` is closed under finite prefixes of executions of `P`. -/
def Closed (P : Nat → Option PStmt) (H : RunContext) (R : Nat → Env Value → Prop) : Prop :=
  ∀ {i j : Nat} {V W : Env Value}, R i V → Prefix P H i V j W → R j W

/-- The states reached from `(i0, V0)` are closed under prefixes. -/
theorem closed_prefix {P : Nat → Option PStmt} {H : RunContext} {i0 : Nat} {V0 : Env Value} :
    Closed P H (fun j W => Prefix P H i0 V0 j W) :=
  fun r pf => r.trans pf

/-- Every state: closed. -/
theorem closed_all {P : Nat → Option PStmt} {H : RunContext} : Closed P H (fun _ _ => True) :=
  fun _ _ => trivial

/-- What a branch may rely on: pinned arguments, read at a state of `R`. -/
def Inputs (L : Layout) (R : Nat → Env Value → Prop) (i : Nat) (args : List Nat)
    (vals : List Value) : Prop :=
  ArgsPinned L i args vals ∧ Seen R i args vals

/-- A branch that leaves the counter alone fits the wallet difference. -/
def Fits (L : Layout) (H : RunContext) (R : Nat → Env Value → Prop) (i : Nat) (sem : ExecSem)
    (args : List Nat) (b t : Nat) : Prop :=
  ∀ vals outs, (sem H).rel b vals outs → Inputs L R i args vals →
    L.fee i b + L.net i b vals outs + L.w t ≤ L.w i

/-- **The credit across a branch**: what is held after it plus what it drew is at most what was
held before it, and its value-dependent cost is not negative. -/
def Credits (L : Layout) (H : RunContext) (R : Nat → Env Value → Prop) (i : Nat) (sem : ExecSem)
    (args : List Nat) (b t : Nat) (xs : List Nat) : Prop :=
  ∀ V vals outs, R i V → V.get args = some vals → (sem H).rel b vals outs →
    outs.length = xs.length → 0 ≤ L.dyn i b vals outs ∧
      L.cred t ((V.drop args).setAll xs outs) + L.draw i b vals outs ≤ L.cred i V

/-- The owner after branch `b` of an invocation of `sem` on `args` with results `xs`. -/
def Moves (L : Layout) (H : RunContext) (R : Nat → Env Value → Prop) (i : Nat) (sem : ExecSem)
    (args : List Nat) (b t : Nat) (xs : List Nat) : Prop :=
  match L.owner i with
  | none => L.owner t = none ∧ Fits L H R i sem args b t ∧ ResKeep L i t args xs
  | some x =>
    (x ∉ args ∧ x ∉ xs ∧ L.owner t = some x ∧ Fits L H R i sem args b t ∧
      ResKeep L i t args xs) ∨
    ∃ (a o y : Nat) (rin rout : Option Nat), args[a]? = some x ∧ xs[o]? = some y ∧
      (∀ j : Nat, xs[j]? = some y → j = o) ∧ L.owner t = some y ∧ ResIn L i args rin ∧
      ResOut L i t args xs rin rout ∧
      DeltaC sem H (Inputs L R i args) b a o rin rout (L.w i) (L.w t) (L.fee i b) (L.net i b)

/-- One branch of an invocation. -/
def InvokeOk (L : Layout) (H : RunContext) (R : Nat → Env Value → Prop) (i : Nat) (sem : ExecSem)
    (args : List Nat) (b t : Nat) (xs : List Nat) : Prop :=
  L.dom t ∧ 0 ≤ L.fee i b ∧ 0 ≤ L.w t ∧ L.retPos t = L.retPos i ∧ L.credOut t = L.credOut i ∧
    Moves L H R i sem args b t xs ∧
    PinsOk L H i sem args b t xs ∧ Credits L H R i sem args b t xs

/-- The owner across a call. -/
def Passes (L : Layout) (i e : Nat) (ps args xs : List Nat) : Prop :=
  match L.owner i, L.owner e with
  | none, none => L.owner (i + 1) = none
  | some x, none => x ∉ args ∧ x ∉ xs ∧ L.owner (i + 1) = some x
  | some x, some z => ∃ a o y : Nat, args[a]? = some x ∧ ps[a]? = some z ∧
      (∀ j : Nat, ps[j]? = some z → j = a) ∧ L.retPos e = some o ∧ xs[o]? = some y ∧
      (∀ j : Nat, xs[j]? = some y → j = o) ∧ L.owner (i + 1) = some y
  | none, some _ => False

/-- Pinned variables across a call: the callee's pinned parameters receive pinned arguments, and
what is pinned after the call was pinned before and is neither an argument nor a result. -/
def CallPins (L : Layout) (i e : Nat) (ps args xs : List Nat) : Prop :=
  (∀ z ∈ L.pin e, ∃ a x, ps[a]? = some z ∧ (∀ j : Nat, ps[j]? = some z → j = a) ∧
    args[a]? = some x ∧ x ∈ L.pin i) ∧
  (∀ y ∈ L.pin (i + 1), y ∈ L.pin i ∧ y ∉ args ∧ y ∉ xs)

/-- **The credit across a call.** A part `k` of the credit held stays with the caller; what the
callee's parameters hold comes out of the rest, and after the call the caller holds at most `k` and
what the callee returned. -/
def CallCredit (L : Layout) (R : Nat → Env Value → Prop) (i e : Nat) (ps args xs : List Nat) :
    Prop :=
  ∀ V vals, R i V → V.get args = some vals → ∃ k : Int, 0 ≤ k ∧
    L.cred e (Env.ofList ps vals) + k ≤ L.cred i V ∧
    ∀ rets : List Value, rets.length = xs.length →
      L.cred (i + 1) ((V.drop args).setAll xs rets) ≤ k + L.credOut e rets

/-- A call statement. -/
def CallOk (L : Layout) (R : Nat → Env Value → Prop) (i e : Nat) (ps args xs : List Nat) : Prop :=
  L.dom e ∧ L.dom (i + 1) ∧ 0 ≤ L.fee i 0 ∧ 0 ≤ L.w e ∧ 0 ≤ L.w (i + 1) ∧
    L.retPos (i + 1) = L.retPos i ∧ L.w e + L.fee i 0 + L.w (i + 1) ≤ L.w i ∧
    Passes L i e ps args xs ∧ CallPins L i e ps args xs ∧ L.res e = none ∧
    ResKeep L i (i + 1) args xs ∧ L.credOut (i + 1) = L.credOut i ∧ CallCredit L R i e ps args xs

/-- A return statement. -/
def RetOk (L : Layout) (i : Nat) (args : List Nat) : Prop :=
  match L.owner i with
  | none => True
  | some x => ∃ o, L.retPos i = some o ∧ args[o]? = some x

/-- The local conditions, at every statement of the domain, in run context `H`, with
counter-moving relations constrained on inputs read at states of `R`. -/
structure Sound (L : Layout) (H : RunContext) (R : Nat → Env Value → Prop) : Prop where
  /-- Credit is never negative. -/
  credit : ∀ i V, 0 ≤ L.cred i V
  /-- Every branch of every invocation. -/
  invoke : ∀ {i sem args brs}, L.dom i → L.P i = some (.invoke sem args brs) →
    ∀ {b t xs}, brs[b]? = some (t, xs) → InvokeOk L H R i sem args b t xs
  /-- Every call. -/
  call : ∀ {i e ps args xs}, L.dom i → L.P i = some (.call e ps args xs) → CallOk L R i e ps args xs
  /-- Every return. -/
  ret : ∀ {i args}, L.dom i → L.P i = some (.ret args) → RetOk L i args
  /-- Every return returns no more credit than was held. -/
  retCredit : ∀ {i args}, L.dom i → L.P i = some (.ret args) → ∀ V vs, R i V →
    V.get args = some vs → L.credOut i vs ≤ L.cred i V

/-! ## Executions with their modelled cost -/

/-- `Returns` with the modelled cost of the execution as an index: the sum of the fees and
value-dependent costs of the branches taken, the callees' costs included. -/
inductive Costed (L : Layout) (H : RunContext) : Nat → Env Value → List Value → Int → Prop where
  /-- `return(args)`. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      L.P i = some (.ret args) → V.get args = some vs → Costed L H i V vs 0
  /-- An invocation taking branch `b`. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} {s : Int} :
      L.P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Costed L H t ((V.drop args).setAll xs outs) vs s →
      Costed L H i V vs (L.fee i b + L.dyn i b vals outs + s)
  /-- A call that returns, then the rest of the caller. -/
  | call {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals rets : List Value}
      {vs : List Value} {sc s : Int} :
      L.P i = some (.call entry ps args xs) → V.get args = some vals →
      Costed L H entry (Env.ofList ps vals) rets sc → rets.length = xs.length →
      Costed L H (i + 1) ((V.drop args).setAll xs rets) vs s → Costed L H i V vs (sc + L.fee i 0 + s)

variable {L : Layout} {H : RunContext} {R : Nat → Env Value → Prop}

/-- Every returning execution has its modelled cost. -/
theorem Costed.of_returns {i : Nat} {V : Env Value} {vs : List Value} (h : Returns L.P H i V vs) :
    ∃ s, Costed L H i V vs s := by
  induction h with
  | ret hp hv => exact ⟨0, .ret hp hv⟩
  | invoke hp hv pre rel br len _ ih =>
    obtain ⟨s, c⟩ := ih
    exact ⟨_, .invoke hp hv pre rel br len c⟩
  | call hp hv _ len _ ihc ihr =>
    obtain ⟨sc, c⟩ := ihc
    obtain ⟨s, r⟩ := ihr
    exact ⟨_, .call hp hv c len r⟩

/-- A costed execution is an execution. -/
theorem Costed.returns {i : Nat} {V : Env Value} {vs : List Value} {s : Int}
    (h : Costed L H i V vs s) : Returns L.P H i V vs := by
  induction h with
  | ret hp hv => exact .ret hp hv
  | invoke hp hv pre rel br len _ ih => exact .invoke hp hv pre rel br len ih
  | call hp hv _ len _ ihc ihr => exact .call hp hv ihc len ihr

/-! ## One step -/

/-- The owner is in neither the arguments nor the results: its binding survives. -/
theorem level_silent {i t : Nat} {V : Env Value} {args xs : List Nat} {outs : List Value} {x : Nat}
    (hi : L.owner i = some x) (ht : L.owner t = some x) (na : x ∉ args) (nx : x ∉ xs) :
    level L t ((V.drop args).setAll xs outs) = level L i V := by
  simp only [level, hi, ht, find?_setAll_not_mem _ _ nx, find?_drop_not_mem _ na]

/-- The owner is the result in slot `o`: its binding is the value there. -/
theorem find?_moved {V : Env Value} {args xs : List Nat} {outs : List Value} {o y : Nat}
    (at_o : xs[o]? = some y) (only : ∀ j, xs[j]? = some y → j = o) (len : outs.length = xs.length) :
    ((V.drop args).setAll xs outs).find? y = outs[o]? := by
  have : o < outs.length := by
    rw [len]; exact (List.getElem?_eq_some_iff.mp at_o).choose
  exact find?_setAll_unique _ at_o only this

/-- A parameter has the value of the variable that is passed for it. -/
theorem find?_passed {V : Env Value} {ps args : List Nat} {vals : List Value} {a x z : Nat}
    (hv : V.get args = some vals) (at_a : args[a]? = some x) (at_p : ps[a]? = some z)
    (only : ∀ j, ps[j]? = some z → j = a) : (Env.ofList ps vals).find? z = V.find? x := by
  obtain ⟨v, hx, hva⟩ := get_at hv at_a
  rw [Env.ofList, find?_setAll_unique _ at_p only (List.getElem?_eq_some_iff.mp hva).choose, hva, hx]

/-- Pinned arguments hold `table`. -/
theorem argsPinned_of {i : Nat} {V : Env Value} {args : List Nat} {vals : List Value}
    (pins : PinsHold L i V) (hv : V.get args = some vals) : ArgsPinned L i args vals := by
  intro q x at_q mem
  obtain ⟨v, hx, hvq⟩ := get_at hv at_q
  rw [pins x mem] at hx
  cases hx
  exact hvq

/-- An invocation branch re-establishes the pinned variables. -/
theorem pins_step {i t : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat} {b : Nat}
    {vals outs : List Value} {xs : List Nat} (ok : PinsOk L H i sem args b t xs)
    (hv : V.get args = some vals) (rel : (sem H).rel b vals outs) (len : outs.length = xs.length)
    (pins : PinsHold L i V) : PinsHold L t ((V.drop args).setAll xs outs) := by
  intro y hy
  rcases ok y hy with ⟨mi, na, nx⟩ | ⟨o, at_o, only, out⟩
  · rw [find?_setAll_not_mem _ _ nx, find?_drop_not_mem _ na]; exact pins y mi
  · rw [find?_moved at_o only len]; exact out vals outs rel (argsPinned_of pins hv)

/-- A callee's pinned parameters hold `table` at its entry. -/
theorem pins_enter {i e : Nat} {V : Env Value} {ps args xs : List Nat} {vals : List Value}
    (cp : CallPins L i e ps args xs) (hv : V.get args = some vals) (pins : PinsHold L i V) :
    PinsHold L e (Env.ofList ps vals) := by
  intro z hz
  obtain ⟨a, x, at_p, only, at_a, mem⟩ := cp.1 z hz
  rw [find?_passed hv at_a at_p only, pins x mem]

/-- The caller's pinned variables survive a call. -/
theorem pins_return {i e : Nat} {V : Env Value} {ps args xs : List Nat} {rets : List Value}
    (cp : CallPins L i e ps args xs) (pins : PinsHold L i V) :
    PinsHold L (i + 1) ((V.drop args).setAll xs rets) := by
  intro y hy
  obtain ⟨mi, na, nx⟩ := cp.2 y hy
  rw [find?_setAll_not_mem _ _ nx, find?_drop_not_mem _ na]
  exact pins y mi

/-- A reserve that is kept stays at most what it was. -/
theorem resKeep_le {i t : Nat} {V : Env Value} {args xs : List Nat} {outs : List Value}
    (k : ResKeep L i t args xs) : resVal L t ((V.drop args).setAll xs outs) ≤ resVal L i V := by
  rcases k with h | ⟨r, ht, hi, na, nx⟩
  · rw [resVal_none h]; exact resVal_nonneg
  · simp only [resVal, ht, hi, find?_setAll_not_mem _ _ nx, find?_drop_not_mem _ na]
    exact Int.le_refl _

/-- The reserve a step consumes is the live reserve. -/
theorem resIn_le {i : Nat} {V : Env Value} {args : List Nat} {vals : List Value}
    {rin : Option Nat} (hv : V.get args = some vals) (h : ResIn L i args rin) :
    cellAt vals rin ≤ resVal L i V := by
  cases rin with
  | none => exact resVal_nonneg
  | some q =>
    obtain ⟨r, at_q, hr⟩ := h
    obtain ⟨v, hx, hvq⟩ := get_at hv at_q
    simp only [cellAt, resVal, hr, hx, hvq]
    exact Int.le_refl _

/-- **Reserve conservation across a step.** The reserve after it plus what was consumed into
the counter does not exceed the reserve before it plus what was produced. -/
theorem resFlow {i t : Nat} {V : Env Value} {args xs : List Nat} {vals outs : List Value}
    {rin rout : Option Nat} (hv : V.get args = some vals) (len : outs.length = xs.length)
    (hin : ResIn L i args rin) (hout : ResOut L i t args xs rin rout) :
    resVal L t ((V.drop args).setAll xs outs) + cellAt vals rin ≤
      resVal L i V + cellAt outs rout := by
  have le := resIn_le hv hin
  cases rout with
  | none =>
    have z : cellAt outs none = 0 := rfl
    rcases hout with h | ⟨rfl, r, ht, hi, na, nx⟩
    · rw [resVal_none h]; omega
    · have := resKeep_le (V := V) (outs := outs) (Or.inr ⟨r, ht, hi, na, nx⟩)
      have z' : cellAt vals none = 0 := rfl
      omega
  | some q =>
    obtain ⟨y, at_q, only, ht⟩ := hout
    have : resVal L t ((V.drop args).setAll xs outs) = cellAt outs (some q) := by
      simp only [resVal, ht, cellAt, find?_moved at_q only len]
    omega

/-- One invocation branch preserves the ledger: the counter plus the reserve. -/
theorem Sound.step (S : Sound L H R) {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
    {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat} {xs : List Nat}
    (dom : L.dom i) (hp : L.P i = some (.invoke sem args brs)) (hv : V.get args = some vals)
    (rel : (sem H).rel b vals outs) (br : brs[b]? = some (t, xs)) (len : outs.length = xs.length)
    {g : Int} (lv : level L i V = some g) (room : g + resVal L i V + L.cred i V + L.w i < 2^64)
    (pins : PinsHold L i V) (rch : R i V) :
    L.dom t ∧ 0 ≤ L.fee i b + L.dyn i b vals outs ∧ 0 ≤ L.w t ∧ L.retPos t = L.retPos i ∧
      L.credOut t = L.credOut i ∧
      (L.owner t = none ↔ L.owner i = none) ∧ PinsHold L t ((V.drop args).setAll xs outs) ∧
      ∃ g', level L t ((V.drop args).setAll xs outs) = some g' ∧ 0 ≤ g' ∧
        g' + resVal L t ((V.drop args).setAll xs outs) +
            L.cred t ((V.drop args).setAll xs outs) + L.w t +
            (L.fee i b + L.dyn i b vals outs) ≤
          g + resVal L i V + L.cred i V + L.w i := by
  obtain ⟨dt, fee, wt, rp, co, mv, pk, cr⟩ := S.invoke dom hp br
  obtain ⟨dy, cr⟩ := cr V vals outs rch hv rel len
  have cn := S.credit i V
  refine ⟨dt, by omega, wt, rp, co, ?_⟩
  have inputs : Inputs L R i args vals := ⟨argsPinned_of pins hv, V, rch, hv⟩
  have pins' := pins_step pk hv rel len pins
  suffices h : (L.owner t = none ↔ L.owner i = none) ∧
      ∃ g', level L t ((V.drop args).setAll xs outs) = some g' ∧ 0 ≤ g' ∧
        g' + resVal L t ((V.drop args).setAll xs outs) + L.w t + L.fee i b +
            L.net i b vals outs ≤ g + resVal L i V + L.w i by
    obtain ⟨same, g', lt, pos, le⟩ := h
    unfold Layout.net at le
    exact ⟨same, pins', g', lt, pos, by omega⟩
  unfold Moves at mv
  revert lv mv
  cases ho : L.owner i with
  | none =>
    intro lv mv
    simp only [level, ho, Option.some.injEq] at lv
    subst lv
    have := resKeep_le (V := V) (outs := outs) mv.2.2
    have := mv.2.1 vals outs rel inputs
    refine ⟨by simp [mv.1], 0, by simp [level, mv.1], Int.le_refl _, by omega⟩
  | some x =>
    intro lv mv
    rcases mv with ⟨na, nx, ht, ok, keep⟩ |
        ⟨a, o, y, rin, rout, at_a, at_o, only, ht, hin, hout, delta⟩
    · have := resKeep_le (V := V) (outs := outs) keep
      have := ok vals outs rel inputs
      refine ⟨by simp [ht], g, ?_, ?_, by omega⟩
      · rw [level_silent ho ht na nx, lv]
      · simp only [level, ho] at lv
        split at lv <;> simp at lv
        omega
    · refine ⟨by simp [ht], ?_⟩
      simp only [level, ho] at lv
      split at lv
      · rename_i cell hx
        simp only [Option.some.injEq] at lv
        subst lv
        obtain ⟨v, hx', hva⟩ := get_at hv at_a
        rw [hx] at hx'
        cases hx'
        have le := resIn_le hv hin
        have flow := resFlow hv len hin hout
        obtain ⟨g', ho', bound⟩ := delta vals outs cell rel inputs hva
          (by omega)
        refine ⟨g'.val, ?_, by omega, by omega⟩
        simp only [level, ht, find?_moved at_o only len, ho']
      · cases lv

/-- The entry level of a callee. -/
theorem level_enter {i e : Nat} {V : Env Value} {ps args xs : List Nat} {vals : List Value}
    (pass : Passes L i e ps args xs) (hv : V.get args = some vals) {g : Int}
    (lv : level L i V = some g) :
    ∃ ge, level L e (Env.ofList ps vals) = some ge ∧ 0 ≤ ge ∧ ge ≤ g := by
  unfold Passes at pass
  revert pass lv
  cases hi : L.owner i <;> cases he : L.owner e <;> intro pass lv
  · exact ⟨0, by simp [level, he], Int.le_refl _, by simp [level, hi] at lv; omega⟩
  · exact pass.elim
  · refine ⟨0, by simp [level, he], Int.le_refl _, ?_⟩
    simp only [level, hi] at lv
    split at lv <;> simp at lv
    omega
  · rename_i x z
    obtain ⟨a, o, y, at_a, at_p, only, _, _, _, _⟩ := pass
    simp only [level, hi] at lv
    split at lv
    · rename_i cell hx
      simp only [Option.some.injEq] at lv
      subst lv
      refine ⟨cell.val, ?_, by omega, Int.le_refl _⟩
      simp only [level, he, find?_passed hv at_a at_p only, hx]
    · cases lv

/-- The caller's level after a call, from the callee's returned level. -/
theorem level_return {i e : Nat} {V : Env Value} {ps args xs : List Nat} {rets : List Value}
    (pass : Passes L i e ps args xs) (len : rets.length = xs.length) {g out : Int}
    (lv : level L i V = some g) (ol : outLevel L e rets = some out) :
    (L.owner (i + 1) = none ↔ L.owner i = none) ∧
    ∃ g', level L (i + 1) ((V.drop args).setAll xs rets) = some g' ∧ 0 ≤ g' ∧
      (L.owner e = none → g' = g) ∧ (L.owner e ≠ none → g' = out) := by
  unfold Passes at pass
  revert pass lv ol
  cases hi : L.owner i <;> cases he : L.owner e <;> intro pass lv ol
  · simp only [level, hi, Option.some.injEq] at lv
    subst lv
    exact ⟨by simp [pass], 0, by simp [level, pass], Int.le_refl _, fun _ => rfl, fun h => (h rfl).elim⟩
  · exact pass.elim
  · rename_i x
    obtain ⟨na, nx, ht⟩ := pass
    refine ⟨by simp [ht], g, ?_, ?_, fun _ => rfl, fun h => (h rfl).elim⟩
    · rw [level_silent hi ht na nx, lv]
    · simp only [level, hi] at lv
      split at lv <;> simp at lv
      omega
  · rename_i x z
    obtain ⟨a, o, y, _, _, _, hro, at_o, only, ht⟩ := pass
    simp only [outLevel, he, hro] at ol
    split at ol
    · rename_i cell hc
      simp only [Option.some.injEq] at ol
      subst ol
      refine ⟨by simp [ht], cell.val, ?_, by omega, fun h => by simp at h, fun _ => rfl⟩
      simp only [level, ht, find?_moved at_o only len, hc]
    · cases ol

/-- The returned level does not depend on which variable owns the counter. -/
theorem outLevel_congr {i j : Nat} {vs : List Value} (rp : L.retPos j = L.retPos i)
    (same : L.owner j = none ↔ L.owner i = none) : outLevel L j vs = outLevel L i vs := by
  unfold outLevel
  rw [rp]
  cases hi : L.owner i <;> cases hj : L.owner j <;> simp_all

/-- A return gives back the level of the state. -/
theorem Sound.at_ret (S : Sound L H R) {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value}
    (dom : L.dom i) (hp : L.P i = some (.ret args)) (hv : V.get args = some vs) {g : Int}
    (lv : level L i V = some g) : outLevel L i vs = some g := by
  have rk := S.ret dom hp
  unfold RetOk at rk
  cases ho : L.owner i with
  | none =>
    rw [level_none ho] at lv
    cases lv
    simp [outLevel, ho]
  | some x =>
    rw [ho] at rk
    obtain ⟨o, hro, at_o⟩ := rk
    obtain ⟨v, hx, hvo⟩ := get_at hv at_o
    obtain ⟨c, hc, rfl⟩ := (level_some ho).mp lv
    cases hx.symm.trans hc
    simp [outLevel, ho, hro, hvo]

/-- **The ledger into a call.** The callee starts with no more counter and credit than the caller has. -/
theorem Sound.enter (S : Sound L H R) {i e : Nat} {V : Env Value} {ps args xs : List Nat} {vals : List Value}
    (dom : L.dom i) (hp : L.P i = some (.call e ps args xs)) (hv : V.get args = some vals) {g : Int}
    (lv : level L i V = some g) (pins : PinsHold L i V) (rch : R i V) :
    PinsHold L e (Env.ofList ps vals) ∧ ∃ ge, level L e (Env.ofList ps vals) = some ge ∧
      ge + L.cred e (Env.ofList ps vals) ≤ g + L.cred i V := by
  obtain ⟨-, -, -, -, -, -, -, pass, cp, -, -, -, credit⟩ := S.call dom hp
  obtain ⟨k, k0, enter, -⟩ := credit V vals rch hv
  obtain ⟨ge, le, -, gele⟩ := level_enter pass hv lv
  exact ⟨pins_enter cp hv pins, ge, le, by omega⟩

/-- **The ledger out of a call.** The caller goes on with what it had, less what the callee started
with, plus what the callee returned. -/
theorem Sound.leave (S : Sound L H R) {i e : Nat} {V : Env Value} {ps args xs : List Nat} {vals rets : List Value}
    (dom : L.dom i) (hp : L.P i = some (.call e ps args xs)) (hv : V.get args = some vals)
    (len : rets.length = xs.length) {g ge out : Int} (lv : level L i V = some g) (pins : PinsHold L i V)
    (rch : R i V) (le : level L e (Env.ofList ps vals) = some ge) (ol : outLevel L e rets = some out) :
    (L.owner (i + 1) = none ↔ L.owner i = none) ∧ PinsHold L (i + 1) ((V.drop args).setAll xs rets) ∧
      ∃ g', level L (i + 1) ((V.drop args).setAll xs rets) = some g' ∧
        g' + resVal L (i + 1) ((V.drop args).setAll xs rets) +
            L.cred (i + 1) ((V.drop args).setAll xs rets) + (ge + L.cred e (Env.ofList ps vals)) ≤
          g + resVal L i V + L.cred i V + (out + L.credOut e rets) := by
  obtain ⟨-, -, -, -, -, -, -, pass, cp, -, keep, -, credit⟩ := S.call dom hp
  obtain ⟨k, -, enter, after⟩ := credit V vals rch hv
  have after := after rets len
  obtain ⟨ge', le', -, gele⟩ := level_enter pass hv lv
  cases le.symm.trans le'
  obtain ⟨same, g', ln, -, which⟩ := level_return pass len lv ol
  have kept := resKeep_le (V := V) (outs := rets) keep
  refine ⟨same, pins_return cp pins, g', ln, ?_⟩
  by_cases hn : L.owner e = none
  · rw [which.1 hn]
    have : out = 0 := by simp [outLevel, hn] at ol; omega
    have : ge = 0 := by simp [level, hn] at le; omega
    omega
  · rw [which.2 hn]; omega

/-! ## Composition -/

/-- **Ledger for returning executions.** From a state of the domain at level `g` with live
reserve `resVal` and `g + resVal + cred + w(i) < 2^64`, every execution that returns, with modelled
cost `s`, returns a counter `out` with `out + s ≤ g + resVal + w(i)`, and `0 ≤ s`. -/
theorem Sound.costed (S : Sound L H R) (cl : Closed L.P H R) {i : Nat} {V : Env Value}
    {vs : List Value} {s : Int}
    (h : Costed L H i V vs s) (dom : L.dom i) {g : Int} (lv : level L i V = some g)
    (room : g + resVal L i V + L.cred i V + L.w i < 2^64) (wi : 0 ≤ L.w i) (pins : PinsHold L i V)
    (rch : R i V) :
    0 ≤ s ∧ ∃ out, outLevel L i vs = some out ∧ 0 ≤ out ∧
      out + L.credOut i vs + s ≤ g + resVal L i V + L.cred i V + L.w i := by
  induction h generalizing g with
  | @ret i V args vs hp hv =>
    have := resVal_nonneg (L := L) (i := i) (V := V)
    have := S.retCredit dom hp V vs rch hv
    exact ⟨Int.le_refl _, g, S.at_ret dom hp hv lv, level_nonneg lv, by omega⟩
  | @invoke i V sem args brs b vals outs t xs vs s hp hv pre rel br len _ ih =>
    obtain ⟨dt, fee, wt, rp, co, same, pt, g', lt, _, bound⟩ :=
      S.step dom hp hv rel br len lv room pins rch
    have := resVal_nonneg (L := L) (i := t) (V := (V.drop args).setAll xs outs)
    obtain ⟨sp, out, ol, opos, ob⟩ :=
      ih dt lt (by omega) wt pt (cl rch (Prefix.step hp hv pre rel br len))
    rw [co] at ob
    refine ⟨by omega, out, ?_, opos, by omega⟩
    rw [← outLevel_congr rp same, ol]
  | @call i V e ps args xs vals rets vs sc s hp hv cc len _ ihc ihr =>
    obtain ⟨de, dn, fee, we, wn, rp, cost, -, -, empty, -, co, -⟩ := S.call dom hp
    have := resVal_nonneg (L := L) (i := i) (V := V)
    have := resVal_none (V := Env.ofList ps vals) empty
    obtain ⟨pe, ge, le, enter⟩ := S.enter dom hp hv lv pins rch
    obtain ⟨scp, _, olc, -, ocb⟩ := ihc de le (by omega) we pe (cl rch (.callIn hp hv .here))
    obtain ⟨same, pn, g', ln, bound⟩ := S.leave dom hp hv len lv pins rch le olc
    have := resVal_nonneg (L := L) (i := i + 1) (V := (V.drop args).setAll xs rets)
    obtain ⟨sp, out, ol, opos, ob⟩ :=
      ihr dn ln (by omega) wn pn (cl rch (.callRet hp hv cc.returns len .here))
    rw [co] at ob
    refine ⟨by omega, out, ?_, opos, by omega⟩
    rw [← outLevel_congr rp same, ol]

/-- **Ledger for every finite prefix.** From a state of the domain at level `g` with live
reserve `resVal` and `g + resVal + w(i) < 2^64`, every state any prefix reaches is in the domain
and has a level `g'` with `g' + resVal' + w(j) ≤ g + resVal + w(i)`. This covers executions that
panic or never return. -/
theorem Sound.reach (S : Sound L H R) (cl : Closed L.P H R) {i j : Nat} {V W : Env Value}
    (h : Prefix L.P H i V j W)
    (dom : L.dom i) {g : Int} (lv : level L i V = some g) (room : g + resVal L i V + L.cred i V + L.w i < 2^64)
    (wi : 0 ≤ L.w i) (pins : PinsHold L i V) (rch : R i V) :
    L.dom j ∧ 0 ≤ L.w j ∧ PinsHold L j W ∧
      ∃ g', level L j W = some g' ∧ 0 ≤ g' ∧
        g' + resVal L j W + L.cred j W + L.w j ≤ g + resVal L i V + L.cred i V + L.w i := by
  induction h generalizing g with
  | here => exact ⟨dom, wi, pins, g, lv, level_nonneg lv, Int.le_refl _⟩
  | @invoke i V sem args brs b vals outs t xs j W hp hv pre rel br len _ ih =>
    obtain ⟨dt, fee, wt, _, _, _, pt, g', lt, _, bound⟩ :=
      S.step dom hp hv rel br len lv room pins rch
    have := resVal_nonneg (L := L) (i := t) (V := (V.drop args).setAll xs outs)
    obtain ⟨dj, wj, pj, g'', lj, gp, b⟩ :=
      ih dt lt (by omega) wt pt (cl rch (Prefix.step hp hv pre rel br len))
    exact ⟨dj, wj, pj, g'', lj, gp, by omega⟩
  | @callIn i V e ps args xs vals j W hp hv _ ih =>
    obtain ⟨de, -, fee, we, wn, -, cost, -, -, empty, -⟩ := S.call dom hp
    have := resVal_nonneg (L := L) (i := i) (V := V)
    have := resVal_none (V := Env.ofList ps vals) empty
    obtain ⟨pe, ge, le, enter⟩ := S.enter dom hp hv lv pins rch
    obtain ⟨dj, wj, pj, g'', lj, gp, b⟩ := ih de le (by omega) we pe (cl rch (.callIn hp hv .here))
    exact ⟨dj, wj, pj, g'', lj, gp, by omega⟩
  | @callRet i V e ps args xs vals rets j W hp hv ret len _ ih =>
    obtain ⟨de, dn, fee, we, wn, -, cost, -, -, empty, -⟩ := S.call dom hp
    have := resVal_nonneg (L := L) (i := i) (V := V)
    have := resVal_none (V := Env.ofList ps vals) empty
    obtain ⟨pe, ge, le, enter⟩ := S.enter dom hp hv lv pins rch
    obtain ⟨_, c⟩ := Costed.of_returns (L := L) ret
    obtain ⟨scp, _, olc, -, ocb⟩ := S.costed cl c de le (by omega) we pe (cl rch (.callIn hp hv .here))
    obtain ⟨-, pn, g', ln, bound⟩ := S.leave dom hp hv len lv pins rch le olc
    obtain ⟨dj, wj, pj, g'', lj, gp, b⟩ :=
      ih dn ln (by omega) wn pn (cl rch (.callRet hp hv ret len .here))
    exact ⟨dj, wj, pj, g'', lj, gp, by omega⟩

/-- Returning executions, without the cost index: the returned counter does not exceed the entry
counter plus the entry reserve plus the entry wallet. -/
theorem Sound.returns (S : Sound L H R) (cl : Closed L.P H R) {i : Nat} {V : Env Value}
    {vs : List Value}
    (h : Returns L.P H i V vs) (dom : L.dom i) {g : Int} (lv : level L i V = some g)
    (room : g + resVal L i V + L.cred i V + L.w i < 2^64) (wi : 0 ≤ L.w i) (pins : PinsHold L i V)
    (rch : R i V) :
    ∃ s, Costed L H i V vs s ∧ 0 ≤ s ∧
      ∃ out, outLevel L i vs = some out ∧ 0 ≤ out ∧
      out + L.credOut i vs + s ≤ g + resVal L i V + L.cred i V + L.w i := by
  obtain ⟨s, c⟩ := Costed.of_returns h
  exact ⟨s, c, S.costed cl c dom lv room wi pins rch⟩

end HairyCairoSpec.Gas
