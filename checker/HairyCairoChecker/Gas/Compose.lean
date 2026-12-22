import HairyCairoChecker.Math.Redeposit
import HairyCairoChecker.Gas.Credits
import HairyCairoSpec.Gas.Deltas
import HairyCairoSpec.Gas.Tokens
import HairyCairoSpec.Gas.Host
import HairyCairoSpec.Gas.Reserve

/-! # Whole-program gas composition

`Math.Redeposit` and `Math.GasRead` prove what one gas statement does, and leave the
`gas_metadata` premise open: nothing ties the charges at the different statements together into
a whole execution. This module discharges it for whole programs with the ledger of
`HairyCairoSpec.Gas.Ledger`.

The checker computes, independently of the certificate, which variable owns the gas counter at
every statement reachable from a function entry (`propagate`) and then *decides* the local
conditions of the ledger at every such statement, against

* the Sierra meaning `strictMeaning p md` (the relation every whole-program theorem uses),
* the solver's graph and its solution, retained by `Math.Redeposit.Pricing` (`funded` holds
  for them by `Gas.solve_funded`).

The decided conditions imply `Gas.Sound` (`Composed.sound`), so `Gas.Sound.costed` and
`Gas.Sound.reach` apply. `Composed.discharges` states the result per function entry: on every
finite prefix the counter at each `gas_metadata` site has headroom (a refund cannot wrap, a
withdrawal's typing precondition holds), and on every returning execution the returned counter
plus the modelled cost does not exceed the entry counter plus the entry wallet. The precondition
is the entry bound `counter + wallet(entry) < 2^64`, satisfiable because every entry wallet is
checked to be below `2^64`.

**Builtin tokens.** Upstream also charges builtins (Pedersen, Poseidon, Bitwise, EcOp, ...) in
their own cost tokens, priced at run time from the `BuiltinCosts` table (`Gas.Tokens`). The
ledger here is priced: the checker computes a *token wallet* `tw(i, j)` for every statement and
token, and for a run context `H` the ledger's wallet is `w(i) + Σ_j price_j · tw(i, j)` and the
fee of a branch `base + Σ_j price_j · tokFee(i, b, j)`, with `price_j` read from the runner's
table in `H`. The decided token conditions are componentwise: every branch's token fee plus its
token transfer plus the target's token wallet fits the statement's token wallet (a runtime-priced
withdrawal credits its token counts on success, a runtime-priced refund debits them), every call
fits the callee's and the continuation's token wallets, and every token wallet is nonnegative.
The token fee of a `builtin` record libfunc (`pedersen`, `hades_permutation`, `bitwise`,
`u*_bitwise`) is one instance of its token, `u128_byte_reverse`'s four Bitwise instances and
`ec_state_add_mul`'s one EcOp instance; every other libfunc's is zero.

Accepted gas libfuncs: `withdraw_gas`, `redeposit_gas`, `get_unspent_gas`, their runtime-priced
forms (builtin token counts priced through the runner's table pointer), `withdraw_gas_all` (the
table passed as an argument, which must be a variable *pinned* to the runner's table: produced by
`get_builtin_costs`, copied by `store_temp`/`rename`/`dup`, or a `BuiltinCosts` parameter whose
callers pass pinned arguments), `get_available_gas`, and the moves `store_temp`, `rename`,
`store_local`, the Starknet syscalls, gas reserves and dictionary squashes (all below). Calls to
functions with more than one gas parameter are refused.

**Gas reserves (a second account).** `gas_reserve_create` sets a runtime amount aside from the
counter into a `GasReserve` value; `gas_reserve_utilize` (a field addition) returns it. The
checker tracks the variable holding the live reserve at every statement (`res`, at most one; none
at every function entry and every callee entry) and the ledger's bounds are on the counter plus
that reserve (`Gas.resVal`): create moves value between the two accounts (`delta_reserve_ok`),
utilize moves it back (`delta_reserve_utilize`), and any other use of the reserve variable, a
call or a join that disagrees drops or refuses it. The amount needs no static wallet.

**Syscalls (opaque calls).** A syscall hands the counter to the Starknet OS and receives back
whatever gas the OS leaves (`Sierra.syscallFrame`, slot `0` to slot `0` on both branches). The
ledger treats it as an opaque call whose static fee is charged from the wallet and whose
counter does not increase. That last fact is not provable from the VM: it is the named host
contract `HairyCairoSpec.Gas.SyscallGasHost` (STARKNET-SYSCALL-GAS-HOST), stated only for the
records the reached syscall invocations read at the System pointers they pass (the ledger's
`Sound` is indexed by the states reached from the entry). It is a *hypothesis*
of `Composed.sound` and `Composed.discharges`, needed only when the domain contains a syscall
(`Composed.host`; the statements are `hostSites`). For a program without syscalls the
hypothesis is vacuous. A receipt that needs it carries a distinct status naming the
assumption, and the release gate counts it only on an explicit opt-in.

**Dictionaries (a third account).** `felt252_dict_entry_get` charges for the squash of one record in
advance, and `felt252_dict_squash` refunds what repeated keys did not need. Neither is a static
amount: the ledger keeps the prepaid part as *credit* on the dictionary pointer
(`Gas.Arena.credit`, 5020 per record), which `Gas.Credits` follows through moves, calls, joins and
loops. An access deposits 5020 of its 5120 (its own fee is the remaining 100); the squash draws all
of its dictionary's credit, and what the refund leaves is its value-dependent cost (`dynAt`), which
is never negative. How many records a dictionary has is read off the segment arena's table, so this
rests on the named contract `HairyCairoSpec.Gas.ArenaHost` (SEGMENT-ARENA-VALIDATED): a
*hypothesis* of `Composed.sound` and `Composed.discharges`, needed only when the domain has a
dictionary statement (`Composed.arena`; the statements are `arenaSites`). That includes a program
that only accesses a dictionary it was given: its credit, in the entry bound and in the returned
value, counts records only if the table is the validated one. It is separate from
the syscall contract: a receipt names each one it needs, and the release gate has a separate
opt-in for each.

The precondition of `Composed.discharges` is the priced entry bound
`counter + credit(entry) + w(entry) + Σ_j price_j · tw(entry, j) < 2^64` (and, for a function with
a `BuiltinCosts` parameter, that the parameter holds the runner's table pointer; for one with
dictionary parameters, that each is one cell; the entry credit is that of those parameters, and
zero without them). Prices are read
from memory, so the bound is a premise about the run; every entry is checked to satisfy it for
all prices below `Price.cap = 2^32`.

The relation between these amounts and the machine's actual branch costs (OBL-LF-COST) is not
part of this theorem; `Gas.Tariff` decides it separately, and a receipt needs both.
-/

namespace HairyCairoChecker.Gas.Compose

open HairyCairoSpec HairyCairoSpec.Refine
open HairyCairoSpec.Gas (Arena BCost GStmt Layout Delta level outLevel Costed Edges Sound tokenSum
  tokenCount PinsHold WidthsHold)
open HairyCairoChecker.V1
open HairyCairoChecker.Gas.Credits

/-! ## Data -/

/-- The role of a statement in the composition. -/
inductive Slot where
  /-- Not reached from any function entry. -/
  | out
  /-- In a function without gas. -/
  | gasless
  /-- In a gas function; the variable owning the counter. -/
  | gas (x : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The constant of a branch cost. -/
def base : BCost → Int
  | .regular c | .call _ c _ | .align c | .withdraw _ c | .redeposit c | .unspent c => c

/-- Calls and coupon refunds. -/
def isCall : BCost → Bool
  | .call .. => true
  | _ => false

/-- Branches that move no funds between the counter and the wallet. -/
def zeroTransfer : BCost → Bool
  | .withdraw true _ | .redeposit _ | .call .. => false
  | _ => true

/-- The slots an implementation moves the counter between, if it may. -/
def moveOf : Impl → Option (Nat × Nat)
  | .rename => some (0, 0)
  | .storeTemp => some (0, 0)
  | .dup => some (0, 0)
  | .redepositGas _ => some (0, 0)
  | .unspentGas _ => some (0, 0)
  | .pricedRefund _ _ _ _ => some (0, 0)
  | .storeLocal => some (1, 0)
  | .withdrawGas _ => some (1, 1)
  | .pricedWithdrawal _ _ _ => some (1, 1)
  | .withdrawGasAll _ _ => some (1, 1)
  | .syscallFrame _ => some (0, 0)
  | _ => none

/-- The slots a gas-reserve implementation moves the counter between: `gas_reserve_create`
takes the counter in slot 1, `gas_reserve_utilize` (a field addition) in slot 0. -/
def resMove : Impl → Option (Nat × Nat)
  | .gasReserveCreate => some (1, 1)
  | .feltBinOp .add => some (0, 0)
  | _ => none

/-- `felt252_dict_squash` takes the counter in slot 1 and returns it, with the refund, in slot 1. -/
def squashMove : Impl → Option (Nat × Nat)
  | .dictSquash => some (1, 1)
  | _ => none

/-- Every implementation that may move the counter. -/
def gasMove (impl : Impl) : Option (Nat × Nat) :=
  match moveOf impl with
  | some m => some m
  | none => match resMove impl with
    | some m => some m
    | none => squashMove impl

/-- The reserve slots of branch `b` (consumed argument, produced result): a successful
`gas_reserve_create` produces the reserve in result slot 2, `gas_reserve_utilize` consumes the
reserve in argument slot 1. -/
def resSlots : Impl → Nat → Option Nat × Option Nat
  | .gasReserveCreate, 0 => (none, some 2)
  | .feltBinOp .add, _ => (some 1, none)
  | _, _ => (none, none)

/-- The two branches of a constant withdrawal: success transfers the amount. -/
def withdrawFits (n : Nat) (amount : Int) : Nat → BCost → Bool
  | 0, .withdraw true _ => amount == n
  | 1, .withdraw false _ => true
  | _, _ => false

/-- A constant refund transfers the amount back. -/
def redepositFits (n : Nat) (amount : Int) : BCost → Bool
  | .redeposit _ => amount == n
  | _ => false

/-- A token count vector is empty or has one count per builtin token. -/
def shaped (cs : List Nat) : Bool := cs.isEmpty || cs.length == tokenCount

theorem shaped_sound {cs : List Nat} (h : shaped cs = true) : HairyCairoSpec.Gas.Shaped cs := by
  unfold shaped at h
  unfold HairyCairoSpec.Gas.Shaped
  simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  exact h

/-- The solver's branch kind agrees with the implementation and the transferred amount. A
runtime-priced form carries one count per builtin token (or none). -/
def kindFits (impl : Impl) (amount : Int) (b : Nat) (k : BCost) : Bool :=
  match impl with
  | .withdrawGas n => withdrawFits n amount b k
  | .pricedWithdrawal _ n cs => shaped cs && withdrawFits n amount b k
  | .withdrawGasAll n cs => shaped cs && withdrawFits n amount b k
  | .redepositGas n => redepositFits n amount k
  | .pricedRefund false _ n cs => shaped cs && redepositFits n amount k
  | .pricedRefund true _ _ cs => shaped cs && zeroTransfer k
  | _ => zeroTransfer k

/-! ## Builtin tokens -/

/-- The cost token of a builtin record, in precost order (Pedersen, Poseidon, Bitwise, EcOp). -/
def builtinToken : Sierra.Builtin → Nat
  | .pedersen => 0
  | .poseidon => 1
  | .bitwise => 2
  | .ecOp => 3

/-- Builtin records branch `b` writes, per token: one for a builtin record libfunc, four Bitwise
records for `u128_byte_reverse`, one EcOp record for `ec_state_add_mul`. -/
def tokRecords : Impl → Nat → Nat → Nat
  | .builtin op, _, j => if j = builtinToken op then 1 else 0
  | .byteReverse, _, j => if j = builtinToken .bitwise then 4 else 0
  | .ecAddMul, _, j => if j = builtinToken .ecOp then 1 else 0
  | _, _, _ => 0

/-- The modelled token fee of branch `b`: one instance of its token per record written. -/
def tokFee (impl : Impl) (b j : Nat) : Int := tokRecords impl b j

/-- The token transfer of branch `b`: a priced withdrawal's success credits its counts, a priced
refund debits them. -/
def tokMove : Impl → Nat → Nat → Int
  | .pricedWithdrawal _ _ cs, 0, j => -(cs.getD j 0 : Int)
  | .withdrawGasAll _ cs, 0, j => -(cs.getD j 0 : Int)
  | .pricedRefund false _ _ cs, _, j => (cs.getD j 0 : Int)
  | _, _, _ => 0

/-- Token wallet of statement `i` for token `j`. -/
def twOf (tw : Array (List Int)) (i j : Nat) : Int := ((tw[i]?).bind (·[j]?)).getD 0

/-- Variables pinned to the runner's table at statement `i`. -/
def pinOf (pin : Array (List Nat)) (i : Nat) : List Nat := (pin[i]?).getD []

/-- The variable holding the live gas reserve at statement `i`. -/
def resOf (res : Array (Option Nat)) (i : Nat) : Option Nat := (res[i]?).join

/-- The token fee at statement `i`, branch `b`. -/
def tokFeeAt (p : V1.Sierra) (md : Meta) (i b j : Nat) : Int :=
  match sourceAt p md i with
  | some (impl, _, _) => tokFee impl b j
  | none => 0

/-- The token transfer at statement `i`, branch `b`. -/
def tokMoveAt (p : V1.Sierra) (md : Meta) (i b j : Nat) : Int :=
  match sourceAt p md i with
  | some (impl, _, _) => tokMove impl b j
  | none => 0

/-- The `BuiltinCosts` parameters of a function. -/
def costParams (p : V1.Sierra) (f : SFunc) : List Nat :=
  (f.params.filter fun (_, ty) => (p.types.lookup ty).any (·.generic == "BuiltinCosts")).map (·.1)

/-- The owner at a statement. -/
def ownerOf (own : Array Slot) (i : Nat) : Option Nat :=
  match own[i]? with
  | some (.gas x) => some x
  | _ => none

/-- Statements of the domain. -/
def inDom (own : Array Slot) (i : Nat) : Bool :=
  match own[i]? with
  | some .gasless | some (.gas _) => true
  | _ => false

/-- The ledger fee: the branch constant, plus the callee's wallet for a call. -/
def feeOf (G : Array GStmt) (w : Nat → Int) (i b : Nat) : Int :=
  match G[i]? with
  | some (some bs) =>
    match bs[b]? with
    | some (_, .call _ c _) => c
    | some (_, k) => HairyCairoSpec.Gas.fee w k
    | none => 0
  | _ => 0

/-- The ledger view of the checked program in run context `H`, with segment arena `A`: wallets and
fees priced with the runner's table; an access's deposit is taken out of its fee and held as
credit. -/
def layout (p : V1.Sierra) (md : Meta) (G : Array GStmt) (w : Nat → Int) (tw : Array (List Int))
    (pin : Array (List Nat)) (own : Array Slot) (rp : Array (Option Nat)) (res : Array (Option Nat))
    (cr : Proposal) (H : Sierra.RunContext) (A : Arena) : Layout where
  P := strictMeaning p md
  dom i := inDom own i = true
  w i := w i + tokenSum H.prices (twOf tw i)
  fee i b := feeOf G w i b - depositAt p md i + tokenSum H.prices (tokFeeAt p md i b)
  owner := ownerOf own
  retPos i := (rp[i]?).join
  pin := pinOf pin
  table := H.priceTable
  res := resOf res
  cred := cr.held A H
  credOut := cr.returned A H
  dyn i _ vals outs := dynAt p md A H i vals outs
  draw i _ vals _ := drawAt p md A H i vals

/-! ## Decided local conditions -/

section Checks

variable (p : V1.Sierra) (md : Meta) (G : Array GStmt) (w amt : Nat → Int) (tw : Array (List Int))
  (pin : Array (List Nat)) (own : Array Slot) (rp : Array (Option Nat)) (res : Array (Option Nat))

/-- The reserve after a step that does not move it: none, or the live one, untouched. -/
def ResKeepOk (i t : Nat) (args xs : List Nat) : Prop :=
  match resOf res t with
  | none => True
  | some r => resOf res i = some r ∧ r ∉ args ∧ r ∉ xs

instance (i t : Nat) (args xs : List Nat) : Decidable (ResKeepOk res i t args xs) := by
  unfold ResKeepOk; split <;> infer_instance

/-- The argument a step consumes into the counter is the live reserve. -/
def ResInOk (i : Nat) (args : List Nat) : Option Nat → Prop
  | none => True
  | some q =>
    match args[q]? with
    | some r => resOf res i = some r
    | none => False

instance (i : Nat) (args : List Nat) (q : Option Nat) : Decidable (ResInOk res i args q) := by
  unfold ResInOk; split
  · infer_instance
  · split <;> infer_instance

/-- The reserve after a step: the result it produces, or (without one) none or the live reserve
kept untouched when nothing was consumed. -/
def ResOutOk (i t : Nat) (args xs : List Nat) (rin : Option Nat) : Option Nat → Prop
  | none =>
    match resOf res t with
    | none => True
    | some r => rin = none ∧ resOf res i = some r ∧ r ∉ args ∧ r ∉ xs
  | some q =>
    match xs[q]? with
    | some y => (∀ j, j < xs.length → xs[j]? = some y → j = q) ∧ resOf res t = some y
    | none => False

instance (i t : Nat) (args xs : List Nat) (rin q : Option Nat) :
    Decidable (ResOutOk res i t args xs rin q) := by
  unfold ResOutOk; split
  · split <;> infer_instance
  · split <;> infer_instance

/-- `withdraw_gas_all`'s table argument is pinned to the runner's table. -/
def TableOk (impl : Impl) (args : List Nat) (i : Nat) : Prop :=
  match impl with
  | .withdrawGasAll _ _ =>
    match args[2]? with
    | some x => x ∈ pinOf pin i
    | none => False
  | _ => True

instance (impl : Impl) (args : List Nat) (i : Nat) : Decidable (TableOk pin impl args i) := by
  unfold TableOk; split
  · split <;> infer_instance
  · infer_instance

/-- The owner after branch `b` when it is an argument: it moves through a gas implementation. -/
def MoveOk (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (k : BCost) (x : Nat) : Prop :=
  match sourceAt p md i with
  | some (impl, _, _) =>
    match gasMove impl with
    | some (a, o) =>
      args[a]? = some x ∧ kindFits impl (amt i) b k = true ∧ TableOk pin impl args i ∧
        ResInOk res i args (resSlots impl b).1 ∧
        ResOutOk res i t args xs (resSlots impl b).1 (resSlots impl b).2 ∧
        match xs[o]? with
        | some y => (∀ j, j < xs.length → xs[j]? = some y → j = o) ∧ ownerOf own t = some y
        | none => False
    | none => False
  | none => False

instance (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (k : BCost) (x : Nat) :
    Decidable (MoveOk p md amt pin own res i args b t xs k x) := by
  unfold MoveOk
  split
  · split
    · split <;> infer_instance
    · infer_instance
  · infer_instance

/-- A branch that leaves the counter alone transfers no tokens out of the wallet, and is not a
squash. -/
def NoCredit (i b : Nat) : Prop :=
  (∀ j, j < tokenCount → 0 ≤ tokMoveAt p md i b j) ∧ squashAt p md i = false

instance (i b : Nat) : Decidable (NoCredit p md i b) := by unfold NoCredit; infer_instance

/-- How the owner continues on one branch. -/
def OwnerOk (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (k : BCost) : Prop :=
  match ownerOf own i with
  | none => ownerOf own t = none ∧ zeroTransfer k = true ∧ NoCredit p md i b ∧
      ResKeepOk res i t args xs
  | some x =>
    if x ∈ args then MoveOk p md amt pin own res i args b t xs k x
    else x ∉ xs ∧ ownerOf own t = some x ∧ zeroTransfer k = true ∧ NoCredit p md i b ∧
      ResKeepOk res i t args xs

instance (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (k : BCost) :
    Decidable (OwnerOk p md amt pin own res i args b t xs k) := by
  unfold OwnerOk
  split
  · infer_instance
  · split <;> infer_instance

/-- The token condition of one branch: fee plus transfer plus the target's token wallet fits. -/
def TokCheck (i b t : Nat) : Prop :=
  ∀ j, j < tokenCount → tokFeeAt p md i b j + tokMoveAt p md i b j + twOf tw t j ≤ twOf tw i j

instance (i b t : Nat) : Decidable (TokCheck p md tw i b t) := by unfold TokCheck; infer_instance

/-- How an implementation produces a pinned result in slot `o`. -/
def PinSrc (impl : Impl) (args : List Nat) (i o : Nat) : Prop :=
  match impl with
  | .getBuiltinCosts _ => o = 0
  | .rename | .storeTemp =>
    o = 0 ∧ match args[0]? with
      | some x => x ∈ pinOf pin i
      | none => False
  | .dup =>
    (o = 0 ∨ o = 1) ∧ match args[0]? with
      | some x => x ∈ pinOf pin i
      | none => False
  | _ => False

instance (impl : Impl) (args : List Nat) (i o : Nat) : Decidable (PinSrc pin impl args i o) := by
  unfold PinSrc; split
  · infer_instance
  · split <;> infer_instance
  · split <;> infer_instance
  · split <;> infer_instance
  · infer_instance

/-- The source of a pinned result of statement `i`. -/
def PinFrom (i : Nat) (args : List Nat) (o : Nat) : Prop :=
  match sourceAt p md i with
  | some (impl, _, _) => PinSrc pin impl args i o
  | none => False

instance (i : Nat) (args : List Nat) (o : Nat) : Decidable (PinFrom p md pin i args o) := by
  unfold PinFrom; split <;> infer_instance

/-- One pinned variable after a branch. -/
def PinAfter (i : Nat) (args xs : List Nat) (y : Nat) : Prop :=
  (y ∈ pinOf pin i ∧ y ∉ args ∧ y ∉ xs) ∨
    (xs[xs.idxOf y]? = some y ∧ (∀ j, j < xs.length → xs[j]? = some y → j = xs.idxOf y) ∧
      PinFrom p md pin i args (xs.idxOf y))

instance (i : Nat) (args xs : List Nat) (y : Nat) : Decidable (PinAfter p md pin i args xs y) := by
  unfold PinAfter; infer_instance

/-- Every variable pinned after a branch. -/
def PinsCheck (i : Nat) (args : List Nat) (t : Nat) (xs : List Nat) : Prop :=
  ∀ y ∈ pinOf pin t, PinAfter p md pin i args xs y

instance (i : Nat) (args : List Nat) (t : Nat) (xs : List Nat) :
    Decidable (PinsCheck p md pin i args t xs) := by unfold PinsCheck; infer_instance

/-- One branch of an invocation against one branch of the solver's graph. -/
def BranchOk (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (t' : Nat) (k : BCost) :
    Prop :=
  t' = t ∧ isCall k = false ∧ depositAt p md i ≤ base k ∧ inDom own t = true ∧ (rp[t]?).join = (rp[i]?).join ∧
    OwnerOk p md amt pin own res i args b t xs k ∧ TokCheck p md tw i b t ∧
    PinsCheck p md pin i args t xs

instance (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (t' : Nat) (k : BCost) :
    Decidable (BranchOk p md amt tw pin own rp res i args b t xs t' k) := by
  unfold BranchOk; infer_instance

/-- Branch `b` of an invocation. -/
def BranchAt (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) (bs : List (Nat × BCost))
    (b : Nat) : Prop :=
  match brs[b]?, bs[b]? with
  | some (t, xs), some (t', k) => BranchOk p md amt tw pin own rp res i args b t xs t' k
  | _, _ => False

instance (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) (bs : List (Nat × BCost))
    (b : Nat) : Decidable (BranchAt p md amt tw pin own rp res i args brs bs b) := by
  unfold BranchAt; split <;> infer_instance

/-- The owner across a call. -/
def PassOk (i e : Nat) (ps args xs : List Nat) : Prop :=
  match ownerOf own i, ownerOf own e with
  | none, none => ownerOf own (i + 1) = none
  | some x, none => x ∉ args ∧ x ∉ xs ∧ ownerOf own (i + 1) = some x
  | some x, some z =>
    args[args.idxOf x]? = some x ∧ ps[args.idxOf x]? = some z ∧
      (∀ j, j < ps.length → ps[j]? = some z → j = args.idxOf x) ∧
      match (rp[e]?).join with
      | some o =>
        match xs[o]? with
        | some y => (∀ j, j < xs.length → xs[j]? = some y → j = o) ∧ ownerOf own (i + 1) = some y
        | none => False
      | none => False
  | none, some _ => False

instance (i e : Nat) (ps args xs : List Nat) : Decidable (PassOk own rp i e ps args xs) := by
  unfold PassOk
  split
  · infer_instance
  · infer_instance
  · split
    · split <;> infer_instance
    · infer_instance
  · infer_instance

/-- One pinned parameter of a callee receives a pinned argument. -/
def ParamPinned (i : Nat) (ps args : List Nat) (z : Nat) : Prop :=
  ps[ps.idxOf z]? = some z ∧ (∀ j, j < ps.length → ps[j]? = some z → j = ps.idxOf z) ∧
    match args[ps.idxOf z]? with
    | some x => x ∈ pinOf pin i
    | none => False

instance (i : Nat) (ps args : List Nat) (z : Nat) : Decidable (ParamPinned pin i ps args z) := by
  unfold ParamPinned
  split <;> infer_instance

/-- Pinned variables across a call. -/
def CallPinsCheck (i e : Nat) (ps args xs : List Nat) : Prop :=
  (∀ z ∈ pinOf pin e, ParamPinned pin i ps args z) ∧
    (∀ y ∈ pinOf pin (i + 1), y ∈ pinOf pin i ∧ y ∉ args ∧ y ∉ xs)

instance (i e : Nat) (ps args xs : List Nat) : Decidable (CallPinsCheck pin i e ps args xs) := by
  unfold CallPinsCheck; infer_instance

/-- The returned values carry the owner in the function's gas slot. -/
def RetCheck (i : Nat) (args : List Nat) : Prop :=
  match ownerOf own i with
  | none => True
  | some x =>
    match (rp[i]?).join with
    | some o => args[o]? = some x
    | none => False

instance (i : Nat) (args : List Nat) : Decidable (RetCheck own rp i args) := by
  unfold RetCheck; split
  · infer_instance
  · split <;> infer_instance

/-- An invocation against the solver's row. -/
def InvokeCheck (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) : Prop :=
  match G[i]? with
  | some (some bs) =>
    bs.length = brs.length ∧ ∀ b, b < brs.length → BranchAt p md amt tw pin own rp res i args brs bs b
  | _ => False

instance (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) :
    Decidable (InvokeCheck p md G amt tw pin own rp res i args brs) := by
  unfold InvokeCheck; split <;> infer_instance

/-- The token condition of a call: the callee's and the continuation's token wallets fit. -/
def CallTok (i e : Nat) : Prop :=
  ∀ j, j < tokenCount → tokFeeAt p md i 0 j + twOf tw e j + twOf tw (i + 1) j ≤ twOf tw i j

instance (i e : Nat) : Decidable (CallTok p md tw i e) := by unfold CallTok; infer_instance

/-- A call against the solver's row. -/
def CallCheck (i e : Nat) (ps args xs : List Nat) : Prop :=
  match G[i]? with
  | some (some [(t', .call e' c false)]) =>
    t' = i + 1 ∧ e' = e ∧ e < G.size ∧ 0 ≤ c ∧ inDom own e = true ∧ inDom own (i + 1) = true ∧
      (rp[i + 1]?).join = (rp[i]?).join ∧ PassOk own rp i e ps args xs ∧ CallTok p md tw i e ∧
      CallPinsCheck pin i e ps args xs ∧ resOf res e = none ∧ ResKeepOk res i (i + 1) args xs ∧
      depositAt p md i = 0
  | _ => False

instance (i e : Nat) (ps args xs : List Nat) :
    Decidable (CallCheck p md G tw pin own rp res i e ps args xs) := by
  unfold CallCheck; split <;> infer_instance

/-- **The decided local condition at statement `i`.** -/
def StmtOk (i : Nat) : Prop :=
  (∀ j, j < tokenCount → 0 ≤ twOf tw i j) ∧
  match strictMeaning p md i with
  | some (.ret args) => G[i]? = some none ∧ RetCheck own rp i args
  | some (.invoke _ args brs) => InvokeCheck p md G amt tw pin own rp res i args brs
  | some (.call e ps args xs) => CallCheck p md G tw pin own rp res i e ps args xs
  | none => False

instance (i : Nat) : Decidable (StmtOk p md G amt tw pin own rp res i) := by
  unfold StmtOk
  have : ∀ (P : Prop) (Q : Prop), Decidable P → Decidable Q → Decidable (P ∧ Q) := fun _ _ _ _ =>
    inferInstance
  apply this
  · infer_instance
  · split <;> infer_instance

/-- Every statement of the domain. -/
def AllOk : Prop := ∀ i, i < G.size → inDom own i = true → StmtOk p md G amt tw pin own rp res i

instance : Decidable (AllOk p md G amt tw pin own rp res) := by unfold AllOk; infer_instance

/-- A runtime-priced refund or query's counts fit the token wallet. -/
def CountsFit (j : Nat) (cs : List Nat) : Prop :=
  shaped cs = true ∧ ∀ jj, jj < tokenCount → (cs.getD jj 0 : Int) ≤ twOf tw j jj

instance (j : Nat) (cs : List Nat) : Decidable (CountsFit tw j cs) := by
  unfold CountsFit; infer_instance

/-- The kind of a `gas_metadata` site: a gas libfunc whose amount fits the wallet. -/
def SiteKind (j : Nat) : Prop :=
  match sourceAt p md j with
  | some (.withdrawGas _, _, _) => True
  | some (.pricedWithdrawal _ _ _, _, _) => True
  | some (.withdrawGasAll _ _, _, _) => True
  | some (.redepositGas k, _, _) => (k : Int) ≤ w j
  | some (.unspentGas k, _, _) => (k : Int) ≤ w j
  | some (.pricedRefund _ _ k cs, _, _) => (k : Int) ≤ w j ∧ CountsFit tw j cs
  | _ => False

instance (j : Nat) : Decidable (SiteKind p md w tw j) := by
  unfold SiteKind; split <;> infer_instance

/-- A `gas_metadata` site: a gas libfunc on the owner, whose amount fits the wallet. -/
def SiteOk (j : Nat) : Prop :=
  inDom own j = true ∧ (ownerOf own j).isSome = true ∧ SiteKind p md w tw j

instance (j : Nat) : Decidable (SiteOk p md w tw own j) := by
  unfold SiteOk; infer_instance

/-- The owner at an entry is the function's unique gas parameter, or it has none; the pinned
variables are its `BuiltinCosts` parameters. -/
def EntryOwner (f : SFunc) : Prop :=
  pinOf pin f.entry = costParams p f ∧
  match ownerOf own f.entry, Automatic.gasId p with
  | some x, some ty => f.params.filter (·.2 == ty) = [(x, ty)] ∧ f.rets.count ty = 1 ∧
      (rp[f.entry]?).join = some (f.rets.idxOf ty)
  | none, some ty => f.params.filter (·.2 == ty) = [] ∧ f.rets.count ty = 0
  | none, none => True
  | some _, none => False

instance (f : SFunc) : Decidable (EntryOwner p pin own rp f) := by
  unfold EntryOwner
  have : ∀ (P : Prop) (Q : Prop), Decidable P → Decidable Q → Decidable (P ∧ Q) := fun _ _ _ _ =>
    inferInstance
  apply this
  · infer_instance
  · split <;> infer_instance

/-- A function entry: in the domain, with an entry bound satisfiable for all prices below
`Price.cap` (the theorem holds for the actual prices of the run), and the owner its unique gas parameter (or no gas parameter at all). -/
def EntryOk (f : SFunc) : Prop :=
  inDom own f.entry = true ∧ w f.entry + tokenSum (fun _ => Sierra.Price.cap) (twOf tw f.entry) < 2^64 ∧
    EntryOwner p pin own rp f ∧ resOf res f.entry = none

instance (f : SFunc) : Decidable (EntryOk p w tw pin own rp res f) := by
  unfold EntryOk; infer_instance

end Checks

/-! ## Syscall statements (STARKNET-SYSCALL-GAS-HOST) -/

/-- Statement `i` is a Starknet syscall. -/
def syscallAt (p : V1.Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.syscallFrame _, _, _) => true
  | _ => false

/-- The syscall statements of the domain: where the ledger relies on the host contract. -/
def hostSites (p : V1.Sierra) (md : Meta) (own : Array Slot) : List Nat :=
  (List.range own.size).filter fun i => inDom own i && syscallAt p md i

/-! ## Dictionary statements (SEGMENT-ARENA-VALIDATED) -/

/-- The dictionary statements of the domain: allocations and squashes, where the ledger uses the
arena contract, and entry accesses, whose credit is read off the same table. -/
def arenaSites (p : V1.Sierra) (md : Meta) (own : Array Slot) : List Nat :=
  (List.range own.size).filter fun i =>
    inDom own i && (newAt p md i || squashAt p md i || accessAt p md i)

/-! ## The receipt -/

/-- The decided composition, bound to the solver's actual graph and solution. -/
structure Composed (p : V1.Sierra) (md : Meta) (r : Report) where
  /-- The pricing receipt whose graph and solution are checked. -/
  pricing : Math.Redeposit.Pricing p md
  /-- The role of every statement. -/
  own : Array Slot
  /-- The gas slot among the enclosing function's returned values. -/
  rp : Array (Option Nat)
  /-- The token wallet of every statement. -/
  tw : Array (List Int)
  /-- The variables pinned to the runner's table at every statement. -/
  pin : Array (List Nat)
  /-- The variable holding the live gas reserve at every statement. -/
  res : Array (Option Nat)
  /-- Where dictionary credit is held at every statement. -/
  credits : Proposal
  /-- One role per statement of the graph. -/
  size : own.size = pricing.settlement.graph.size
  /-- The local conditions hold at every statement of the domain. -/
  stmts : AllOk p md pricing.settlement.graph pricing.settlement.solution.amount tw pin own rp res
  /-- Every `gas_metadata` obligation is a covered gas site. -/
  sites : ∀ x ∈ r.uses, x.2 = .gas_metadata →
    SiteOk p md pricing.settlement.solution.reserve tw own x.1
  /-- Every function entry is covered. -/
  entries : ∀ f ∈ p.funcs, EntryOk p pricing.settlement.solution.reserve tw pin own rp res f
  /-- Dictionary credit is accounted for at every statement of the domain. -/
  credited : ∀ i, i < pricing.settlement.graph.size → inDom own i = true → CreditOk p md credits i
  /-- The credit at every function entry is that of its dictionary parameters. -/
  entryCredit : ∀ f ∈ p.funcs, EntryCredit p credits f

namespace Composed

variable {p : V1.Sierra} {md : Meta} {r : Report}

/-- The solver's graph. -/
abbrev graph (c : Composed p md r) : Array GStmt := c.pricing.settlement.graph
/-- The solved wallet (`Const` token). -/
abbrev w (c : Composed p md r) : Nat → Int := c.pricing.settlement.solution.reserve
/-- The solved transfer amounts. -/
abbrev amt (c : Composed p md r) : Nat → Int := c.pricing.settlement.solution.amount
/-- The composition relies on the syscall host contract: its domain contains a syscall. -/
def host (c : Composed p md r) : Bool := !(hostSites p md c.own).isEmpty
/-- The composition relies on the segment-arena contract: its domain allocates, accesses or
squashes a dictionary. -/
def arena (c : Composed p md r) : Bool := !(arenaSites p md c.own).isEmpty
/-- The ledger view in run context `H` with segment arena `A`. -/
abbrev L (c : Composed p md r) (H : Sierra.RunContext) (A : Arena) : Layout :=
  layout p md c.graph c.w c.tw c.pin c.own c.rp c.res c.credits H A

theorem funded (c : Composed p md r) : HairyCairoSpec.Gas.funded c.graph c.w c.amt = true :=
  HairyCairoChecker.Gas.solve_funded c.pricing.settlement.solved

end Composed

/-! ## Soundness of the decided conditions -/

section Proofs

variable {p : V1.Sierra} {md : Meta}

/-- Implementations whose strict meaning is their relation. -/
def plainImpl : Impl → Bool
  | .mulWitness | .wordWitness | .doubleDiv | .quadDiv | .inverse => false
  | _ => true

theorem plain_of_move {impl : Impl} {a o : Nat} (h : moveOf impl = some (a, o)) :
    plainImpl impl = true := by
  cases impl <;> simp_all [moveOf, plainImpl]

/-- At a plain implementation the strict meaning is the implementation's relation. -/
theorem strict_of_plain {i : Nat} {impl : Impl} {args : List Nat} {brs : List SBranch}
    (h : sourceAt p md i = some (impl, args, brs)) (pl : plainImpl impl = true) :
    strictMeaning p md i = some (.invoke impl.sem args (branchTargets i brs)) := by
  have n1 : impl ≠ .mulWitness := by rintro rfl; simp [plainImpl] at pl
  have n2 : impl ≠ .wordWitness := by rintro rfl; simp [plainImpl] at pl
  have n3 : impl ≠ .doubleDiv := by rintro rfl; simp [plainImpl] at pl
  have n4 : impl ≠ .quadDiv := by rintro rfl; simp [plainImpl] at pl
  have n5 : impl ≠ .inverse := by rintro rfl; simp [plainImpl] at pl
  have hm := meaning_of_sourceAt h
  have hd : deferredAt p md i = none := by
    unfold deferredAt; rw [h]; split <;> simp_all
  have hw : withInversion p md i = meaning p md i := by
    unfold withInversion; rw [h]; split <;> simp_all
  have he : exportsAt p md i = false := by
    unfold exportsAt; rw [h]; split <;> simp_all
  simp only [strictMeaning, he, arithmeticMeaning, hd, hw, hm, Bool.false_eq_true, ↓reduceIte]

theorem inDom_lt {own : Array Slot} {i : Nat} (h : inDom own i = true) : i < own.size := by
  unfold inDom at h
  split at h
  · rename_i hs; exact (Array.getElem?_eq_some_iff.mp hs).choose
  · rename_i hs; exact (Array.getElem?_eq_some_iff.mp hs).choose
  · cases h

/-- A syscall of the domain is a host site. -/
theorem host_of_syscall {own : Array Slot} {i : Nat} {op : Sierra.SystemCall} {args : List Nat}
    {brs : List SBranch} (d : inDom own i = true)
    (src : sourceAt p md i = some (.syscallFrame op, args, brs)) :
    (hostSites p md own).isEmpty = false := by
  have mem : i ∈ hostSites p md own := by
    unfold hostSites
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true]
    exact ⟨inDom_lt d, d, by simp [syscallAt, src]⟩
  cases h : hostSites p md own with
  | nil => rw [h] at mem; cases mem
  | cons _ _ => rfl

/-- An allocation, squash or access of the domain is an arena site. -/
theorem arena_of_dict {own : Array Slot} {i : Nat} (d : inDom own i = true)
    (h : (newAt p md i = true ∨ squashAt p md i = true) ∨ accessAt p md i = true) : (arenaSites p md own).isEmpty = false := by
  have mem : i ∈ arenaSites p md own := by
    unfold arenaSites
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨inDom_lt d, d, h⟩
  cases h : arenaSites p md own with
  | nil => rw [h] at mem; cases mem
  | cons _ _ => rfl

/-- **Accesses alone need the contract.** A composition whose domain opens or closes an entry of a
dictionary relies on the segment-arena contract, also when the program neither allocates nor
squashes one. -/
theorem Composed.arena_of_access {r : Report} (c : Composed p md r) {i : Nat}
    (d : inDom c.own i = true) (h : accessAt p md i = true) : c.arena = true := by
  simp [Composed.arena, arena_of_dict (p := p) (md := md) d (.inr h)]

theorem plain_of_tracked {impl : Impl} (h : tracked impl = true) : plainImpl impl = true := by
  cases impl <;> simp_all [tracked, plainImpl]

/-- A tracked implementation's strict meaning is its relation. -/
theorem strict_of_tracked {i : Nat} {sem : Sierra.ExecSem} {args : List Nat}
    {brs : List (Nat × List Nat)} (hp : strictMeaning p md i = some (.invoke sem args brs)) :
    ∀ impl as bs, sourceAt p md i = some (impl, as, bs) → tracked impl = true → sem = impl.sem := by
  intro impl as bs src tr
  have := strict_of_plain src (plain_of_tracked tr)
  rw [hp] at this
  cases this
  rfl

/-- An implementation that moves the counter deposits no credit. -/
theorem deposit_of_move {i a o : Nat} {impl : Impl} {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (impl, args, brs)) (mv : gasMove impl = some (a, o)) :
    depositAt p md i = 0 := by
  unfold depositAt
  rw [src]
  split
  · rename_i e; cases e; cases mv
  · rfl

theorem squashAt_iff {i : Nat} {impl : Impl} {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (impl, args, brs)) :
    squashAt p md i = true ↔ impl = .dictSquash := by
  unfold squashAt
  rw [src]
  split
  · rename_i e; cases e; simp
  · rename_i ne
    exact ⟨fun h => (nomatch h), fun h => absurd (by rw [h]) (ne args brs)⟩

theorem feeOf_of {G : Array GStmt} {w : Nat → Int} {i b t : Nat} {bs : List (Nat × BCost)}
    {k : BCost} (row : G[i]? = some (some bs)) (hb : bs[b]? = some (t, k)) (nc : isCall k = false) :
    feeOf G w i b = base k := by
  unfold feeOf
  rw [row]
  simp only [hb]
  cases k <;> simp_all [isCall, base, HairyCairoSpec.Gas.fee]

theorem net_zero {w amt : Nat → Int} {i t : Nat} {k : BCost} (z : zeroTransfer k = true) :
    HairyCairoSpec.Gas.net w amt (i, t, k) = base k := by
  cases k with
  | withdraw ok c => cases ok <;> simp_all [zeroTransfer, base, HairyCairoSpec.Gas.net,
      HairyCairoSpec.Gas.fee, HairyCairoSpec.Gas.transfer]
  | _ => simp_all [zeroTransfer, base, HairyCairoSpec.Gas.net, HairyCairoSpec.Gas.fee,
      HairyCairoSpec.Gas.transfer]

theorem tokFee_nonneg (impl : Impl) (b j : Nat) : 0 ≤ tokFee impl b j := by
  unfold tokFee; omega

theorem tokFeeAt_nonneg (i b j : Nat) : 0 ≤ tokFeeAt p md i b j := by
  unfold tokFeeAt; split
  · exact tokFee_nonneg _ _ _
  · decide

private theorem prices_nonneg (H : Sierra.RunContext) : ∀ j, 0 ≤ H.prices j :=
  HairyCairoSpec.Gas.price_nonneg _ _

private theorem tokMove_sum_zero {ps : Nat → Int} {impl : Impl} {b : Nat}
    (h : ∀ j, tokMove impl b j = 0) : tokenSum ps (tokMove impl b) = 0 := by
  rw [HairyCairoSpec.Gas.tokenSum_congr h, HairyCairoSpec.Gas.tokenSum_zero]

/-- The relation of a gas-moving implementation moves the counter as the solved graph allows,
priced with the run's table. -/
theorem delta_of_impl {impl : Impl} {a o b t : Nat} {k : BCost} {w amt : Nat → Int} {i : Nat}
    {H : Sierra.RunContext} {ok : List Value → Prop} {Ti Tt Tf : Int}
    (mv : moveOf impl = some (a, o)) (fits : kindFits impl (amt i) b k = true)
    (priced : HairyCairoSpec.Gas.priced w amt i (t, k) = true)
    (edge : HairyCairoSpec.Gas.net w amt (i, t, k) + w t ≤ w i) (pos : 0 ≤ base k) (wt : 0 ≤ w t)
    (tok : Tf + tokenSum H.prices (tokMove impl b) + Tt ≤ Ti) (tf : 0 ≤ Tf) (tt : 0 ≤ Tt)
    (tbl : ∀ n cs, impl = .withdrawGasAll n cs → ∀ vals, ok vals → HairyCairoSpec.Gas.TableArg H vals)
    (host : ∀ op, impl = .syscallFrame op → ∀ vals, ok vals → HairyCairoSpec.Gas.HostBound op H vals) :
    Delta impl.sem H ok b a o (w i + Ti) (w t + Tt) (base k + Tf) := by
  have copy : zeroTransfer k = true → (∀ j, tokMove impl b j = 0) →
      base k + Tf + (w t + Tt) ≤ w i + Ti := fun z m => by
    rw [net_zero z] at edge
    rw [tokMove_sum_zero m] at tok
    omega
  unfold moveOf at mv
  split at mv
  · cases mv
    exact HairyCairoSpec.Gas.copies_identity.delta (copy (by simpa [kindFits] using fits) (fun _ => rfl))
  · cases mv
    exact HairyCairoSpec.Gas.copies_identity.delta (copy (by simpa [kindFits] using fits) (fun _ => rfl))
  · cases mv
    exact HairyCairoSpec.Gas.copies_duplicate.delta (copy (by simpa [kindFits] using fits) (fun _ => rfl))
  · rename_i n
    cases mv
    rw [tokMove_sum_zero (fun _ => rfl)] at tok
    simp only [kindFits] at fits
    unfold redepositFits at fits
    split at fits
    · rename_i c
      simp only [beq_iff_eq] at fits
      simp only [HairyCairoSpec.Gas.priced, HairyCairoSpec.Gas.fee, fits, beq_iff_eq] at priced
      simp only [base] at pos ⊢
      exact HairyCairoSpec.Gas.delta_redeposit (k := n) (by omega) (by omega)
    · contradiction
  · rename_i n
    cases mv
    exact (HairyCairoSpec.Gas.copies_unspent n).delta (copy (by simpa [kindFits] using fits) (fun _ => rfl))
  · rename_i q d n cs
    cases mv
    cases q with
    | true =>
      simp only [kindFits, Bool.and_eq_true] at fits
      exact (HairyCairoSpec.Gas.copies_query n cs).delta (copy fits.2 (fun _ => rfl))
    | false =>
      simp only [kindFits, Bool.and_eq_true] at fits
      obtain ⟨len, fits⟩ := fits
      unfold redepositFits at fits
      split at fits
      · rename_i c
        simp only [beq_iff_eq] at fits
        simp only [HairyCairoSpec.Gas.priced, HairyCairoSpec.Gas.fee, fits, beq_iff_eq] at priced
        simp only [base] at pos ⊢
        have ch := HairyCairoSpec.Gas.charge_eq H n (shaped_sound len)
        have hm : tokMove (.pricedRefund false d n cs) b = fun j => (cs.getD j 0 : Int) := rfl
        rw [hm] at tok
        exact HairyCairoSpec.Gas.delta_refund (by omega) (by omega)
      · contradiction
  · cases mv
    exact HairyCairoSpec.Gas.copies_storeLocal.delta (copy (by simpa [kindFits] using fits) (fun _ => rfl))
  · rename_i n
    cases mv
    rw [tokMove_sum_zero (fun _ => rfl)] at tok
    simp only [kindFits] at fits
    unfold withdrawFits at fits
    split at fits
    · rename_i c
      simp only [beq_iff_eq] at fits
      simp only [HairyCairoSpec.Gas.priced, HairyCairoSpec.Gas.fee, fits, beq_iff_eq] at priced
      simp only [base]
      exact HairyCairoSpec.Gas.delta_withdraw_ok (k := n) (by omega)
    · rename_i c
      simp only [HairyCairoSpec.Gas.net, HairyCairoSpec.Gas.fee, HairyCairoSpec.Gas.transfer] at edge
      simp only [base]
      exact HairyCairoSpec.Gas.delta_withdraw_fail (k := n) (by omega)
    · contradiction
  · rename_i d n cs
    cases mv
    simp only [kindFits, Bool.and_eq_true] at fits
    obtain ⟨len, fits⟩ := fits
    unfold withdrawFits at fits
    split at fits
    · rename_i c
      simp only [beq_iff_eq] at fits
      simp only [HairyCairoSpec.Gas.priced, HairyCairoSpec.Gas.fee, fits, beq_iff_eq] at priced
      simp only [base]
      have ch := HairyCairoSpec.Gas.charge_eq H n (shaped_sound len)
      have hm : tokMove (.pricedWithdrawal d n cs) 0 = fun j => -(cs.getD j 0 : Int) := rfl
      rw [hm, HairyCairoSpec.Gas.tokenSum_neg] at tok
      exact HairyCairoSpec.Gas.delta_priced_ok (by omega)
    · rename_i c
      rw [tokMove_sum_zero (fun _ => rfl)] at tok
      simp only [HairyCairoSpec.Gas.net, HairyCairoSpec.Gas.fee, HairyCairoSpec.Gas.transfer] at edge
      simp only [base]
      exact HairyCairoSpec.Gas.delta_priced_fail (by omega)
    · contradiction
  · rename_i n cs
    cases mv
    simp only [kindFits, Bool.and_eq_true] at fits
    obtain ⟨len, fits⟩ := fits
    unfold withdrawFits at fits
    split at fits
    · rename_i c
      simp only [beq_iff_eq] at fits
      simp only [HairyCairoSpec.Gas.priced, HairyCairoSpec.Gas.fee, fits, beq_iff_eq] at priced
      simp only [base]
      have ch := HairyCairoSpec.Gas.charge_eq H n (shaped_sound len)
      have hm : tokMove (.withdrawGasAll n cs) 0 = fun j => -(cs.getD j 0 : Int) := rfl
      rw [hm, HairyCairoSpec.Gas.tokenSum_neg] at tok
      exact (HairyCairoSpec.Gas.delta_all_ok (by omega)).mono (tbl n cs rfl)
    · rename_i c
      rw [tokMove_sum_zero (fun _ => rfl)] at tok
      simp only [HairyCairoSpec.Gas.net, HairyCairoSpec.Gas.fee, HairyCairoSpec.Gas.transfer] at edge
      simp only [base]
      exact HairyCairoSpec.Gas.delta_all_fail (by omega)
    · contradiction
  · rename_i op
    cases mv
    rw [tokMove_sum_zero (fun _ => rfl)] at tok
    have z : zeroTransfer k = true := by simpa [kindFits] using fits
    rw [net_zero z] at edge
    exact HairyCairoSpec.Gas.delta_syscall (host op rfl) (by omega)
  · cases mv

theorem plain_of_gasMove {impl : Impl} {a o : Nat} (h : gasMove impl = some (a, o)) :
    plainImpl impl = true := by
  unfold gasMove at h
  split at h
  · rename_i m hm; exact plain_of_move hm
  · split at h
    · rename_i m hm; cases impl <;> simp_all [resMove, plainImpl]
    · cases impl <;> simp_all [squashMove, plainImpl]

theorem resSlots_of_move {impl : Impl} {m : Nat × Nat} (h : moveOf impl = some m) (b : Nat) :
    resSlots impl b = (none, none) := by
  cases impl <;> simp_all [moveOf, resSlots]

/-- The relation of every counter-moving implementation, with the reserve slots of the branch and
the net value-dependent cost `x`, moves the counter plus the reserve as the solved graph allows.
`x` is zero except at a squash, where it is the squash's cost less the credit it draws. -/
theorem deltaC_of_impl {impl : Impl} {a o b t : Nat} {k : BCost} {w amt : Nat → Int} {i : Nat}
    {H : Sierra.RunContext} {A : Arena} {ok : List Value → Prop} {Ti Tt Tf : Int}
    {x : List Value → List Value → Int}
    (mv : gasMove impl = some (a, o)) (fits : kindFits impl (amt i) b k = true)
    (priced : HairyCairoSpec.Gas.priced w amt i (t, k) = true)
    (edge : HairyCairoSpec.Gas.net w amt (i, t, k) + w t ≤ w i) (pos : 0 ≤ base k) (wt : 0 ≤ w t)
    (tok : Tf + tokenSum H.prices (tokMove impl b) + Tt ≤ Ti) (tf : 0 ≤ Tf) (tt : 0 ≤ Tt)
    (tbl : ∀ n cs, impl = .withdrawGasAll n cs → ∀ vals, ok vals → HairyCairoSpec.Gas.TableArg H vals)
    (host : ∀ op, impl = .syscallFrame op → ∀ vals, ok vals → HairyCairoSpec.Gas.HostBound op H vals)
    (still : impl ≠ .dictSquash → ∀ vals outs, x vals outs = 0)
    (squash : impl = .dictSquash → x = fun vals outs =>
      HairyCairoSpec.Gas.squashDyn A H.heap vals outs -
        HairyCairoSpec.Gas.squashDraw (A.credit H.heap) vals) :
    HairyCairoSpec.Gas.DeltaC impl.sem H ok b a o (resSlots impl b).1 (resSlots impl b).2
      (w i + Ti) (w t + Tt) (base k + Tf) x := by
  unfold gasMove at mv
  split at mv
  · rename_i m hm
    cases mv
    rw [resSlots_of_move hm b]
    refine (delta_of_impl hm fits priced edge pos wt tok tf tt tbl host).toR.toC
      fun vals outs _ _ => Int.le_of_eq (still ?_ vals outs)
    rintro rfl; cases hm
  · rename_i hm
    have z : zeroTransfer k = true := by
      cases impl <;> simp_all [resMove, squashMove, kindFits]
    rw [net_zero z] at edge
    have tm : tokMove impl b = fun _ => 0 := by
      funext j; cases impl <;> simp_all [resMove, squashMove, tokMove]
    rw [tm, HairyCairoSpec.Gas.tokenSum_zero] at tok
    have fit : (w t + Tt) + (base k + Tf) ≤ w i + Ti := by omega
    split at mv
    · rename_i m hr
      cases mv
      unfold resMove at hr
      split at hr
      · cases hr
        refine HairyCairoSpec.Gas.DeltaR.toC ?_ fun vals outs _ _ =>
          Int.le_of_eq (still (by rintro ⟨⟩) vals outs)
        match b with
        | 0 => exact HairyCairoSpec.Gas.delta_reserve_ok fit
        | 1 => exact HairyCairoSpec.Gas.delta_reserve_fail fit
        | b + 2 =>
          apply HairyCairoSpec.Gas.Delta.toR
          rintro vals outs g ⟨rc, x, y, -, h⟩
          rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
      · cases hr
        exact (HairyCairoSpec.Gas.delta_reserve_utilize fit).toC fun vals outs _ _ =>
          Int.le_of_eq (still (by rintro ⟨⟩) vals outs)
      · cases hr
    · unfold squashMove at mv
      split at mv
      · cases mv
        rw [squash rfl]
        exact HairyCairoSpec.Gas.delta_squash fit
      · cases mv

section Reserve

variable {res : Array (Option Nat)} {L : Layout}

theorem resKeep_of (hr : L.res = resOf res) {i t : Nat} {args xs : List Nat}
    (h : ResKeepOk res i t args xs) : HairyCairoSpec.Gas.ResKeep L i t args xs := by
  unfold ResKeepOk at h
  unfold HairyCairoSpec.Gas.ResKeep
  rw [hr]
  split at h
  · rename_i ht; exact Or.inl ht
  · rename_i r ht; exact Or.inr ⟨r, ht, h⟩

theorem resIn_of (hr : L.res = resOf res) {i : Nat} {args : List Nat} {q : Option Nat}
    (h : ResInOk res i args q) : HairyCairoSpec.Gas.ResIn L i args q := by
  cases q with
  | none => trivial
  | some q =>
    simp only [ResInOk] at h
    simp only [HairyCairoSpec.Gas.ResIn, hr]
    cases hq : args[q]? with
    | none => rw [hq] at h; exact h.elim
    | some r => rw [hq] at h; exact ⟨r, rfl, h⟩

theorem resOut_of (hr : L.res = resOf res) {i t : Nat} {args xs : List Nat} {rin q : Option Nat}
    (h : ResOutOk res i t args xs rin q) : HairyCairoSpec.Gas.ResOut L i t args xs rin q := by
  cases q with
  | none =>
    simp only [ResOutOk] at h
    simp only [HairyCairoSpec.Gas.ResOut, hr]
    cases ht : resOf res t with
    | none => exact Or.inl rfl
    | some r => rw [ht] at h; exact Or.inr ⟨h.1, r, rfl, h.2⟩
  | some q =>
    simp only [ResOutOk] at h
    simp only [HairyCairoSpec.Gas.ResOut, hr]
    cases hq : xs[q]? with
    | none => rw [hq] at h; exact h.elim
    | some y =>
      rw [hq] at h
      exact ⟨y, rfl, fun j hj => h.1 j (List.getElem?_eq_some_iff.mp hj).choose hj, h.2⟩

end Reserve

/-- The relation of a pin source produces the runner's table in its slot. -/
theorem pinOut_of_src {impl : Impl} {args : List Nat} {pin : Array (List Nat)} {i o b : Nat}
    {H : Sierra.RunContext} {ok : List Value → Prop} (src : PinSrc pin impl args i o)
    (hok : ∀ vals, ok vals → ∀ x, args[0]? = some x → x ∈ pinOf pin i →
      vals[0]? = some [H.priceTable]) :
    HairyCairoSpec.Gas.PinOut impl.sem H ok b o H.priceTable := by
  unfold PinSrc at src
  split at src
  · subst src; exact (HairyCairoSpec.Gas.pin_getBuiltinCosts : HairyCairoSpec.Gas.PinOut
      Sierra.getBuiltinCosts H ok b 0 H.priceTable)
  · obtain ⟨rfl, src⟩ := src
    split at src
    · rename_i x hx
      exact HairyCairoSpec.Gas.copies_identity.pin.mono fun vals h => hok vals h x hx src
    · exact src.elim
  · obtain ⟨rfl, src⟩ := src
    split at src
    · rename_i x hx
      exact HairyCairoSpec.Gas.copies_identity.pin.mono fun vals h => hok vals h x hx src
    · exact src.elim
  · obtain ⟨ho, src⟩ := src
    split at src
    · rename_i x hx
      rcases ho with rfl | rfl
      · exact HairyCairoSpec.Gas.copies_duplicate.pin.mono fun vals h => hok vals h x hx src
      · exact HairyCairoSpec.Gas.copies_duplicate_second.pin.mono fun vals h => hok vals h x hx src
    · exact src.elim
  · exact src.elim

theorem plain_of_src {impl : Impl} {args : List Nat} {pin : Array (List Nat)} {i o : Nat}
    (src : PinSrc pin impl args i o) : plainImpl impl = true := by
  cases impl <;> simp_all [PinSrc, plainImpl]

/-- The decided owner across a call is the ledger's. -/
theorem passes_of {L : Layout} {own : Array Slot} {rp : Array (Option Nat)} {i e : Nat}
    {ps args xs : List Nat} (ho : L.owner = ownerOf own) (hr : L.retPos = fun j => (rp[j]?).join)
    (pass : PassOk own rp i e ps args xs) : HairyCairoSpec.Gas.Passes L i e ps args xs := by
  unfold HairyCairoSpec.Gas.Passes
  unfold PassOk at pass
  rw [ho, hr]
  split
  · rename_i hi he; rw [hi, he] at pass; exact pass
  · rename_i x hi he; rw [hi, he] at pass; exact pass
  · rename_i x z hi he
    rw [hi, he] at pass
    obtain ⟨at_a, at_p, onlyP, rest⟩ := pass
    split at rest
    case h_2 => exact rest.elim
    rename_i o hro
    split at rest
    case h_2 => exact rest.elim
    rename_i y at_o
    obtain ⟨onlyX, ht⟩ := rest
    exact ⟨args.idxOf x, o, y, at_a, at_p,
      fun j hj => onlyP j (List.getElem?_eq_some_iff.mp hj).choose hj, hro, at_o,
      fun j hj => onlyX j (List.getElem?_eq_some_iff.mp hj).choose hj, ht⟩
  · rename_i z hi he; rw [hi, he] at pass; exact pass

/-- The decided return slot is the ledger's. -/
theorem retOk_of {L : Layout} {own : Array Slot} {rp : Array (Option Nat)} {i : Nat}
    {args : List Nat} (ho : L.owner = ownerOf own) (hr : L.retPos = fun j => (rp[j]?).join)
    (ret : RetCheck own rp i args) : HairyCairoSpec.Gas.RetOk L i args := by
  unfold HairyCairoSpec.Gas.RetOk
  unfold RetCheck at ret
  rw [ho, hr]
  split
  · trivial
  · rename_i x hx
    rw [hx] at ret
    simp only at ret
    split at ret
    · rename_i o hro; exact ⟨o, hro, ret⟩
    · exact ret.elim

end Proofs

namespace Composed

variable {p : V1.Sierra} {md : Meta} {r : Report}

theorem stmtAt (c : Composed p md r) {i : Nat} (d : inDom c.own i = true) :
    StmtOk p md c.graph c.amt c.tw c.pin c.own c.rp c.res i :=
  c.stmts _ (c.size ▸ inDom_lt d) d

theorem tokenWallet_nonneg (c : Composed p md r) (H : Sierra.RunContext) {i : Nat}
    (d : inDom c.own i = true) : 0 ≤ tokenSum H.prices (twOf c.tw i) :=
  HairyCairoSpec.Gas.tokenSum_nonneg (prices_nonneg H) (c.stmtAt d).1

theorem tokenFee_nonneg (H : Sierra.RunContext) (i b : Nat) :
    0 ≤ tokenSum H.prices (tokFeeAt p md i b) :=
  HairyCairoSpec.Gas.tokenSum_nonneg (prices_nonneg H) fun j _ => tokFeeAt_nonneg i b j

/-- The composition domain is closed under the program's edges. -/
theorem edges (C : Composed p md r) : Edges (strictMeaning p md) (fun i => inDom C.own i = true) where
  invoke := by
    intro i sem args brs d hp b t xs br
    have ok := (C.stmtAt d).2
    simp only [hp] at ok
    unfold InvokeCheck at ok
    split at ok
    case h_2 => exact ok.elim
    have := ok.2 b (List.getElem?_eq_some_iff.mp br).choose
    unfold BranchAt at this
    rw [br] at this
    split at this
    · rename_i e _; cases e; exact this.2.2.2.1
    · exact this.elim
  call := by
    intro i e ps args xs d hp
    have ok := (C.stmtAt d).2
    simp only [hp] at ok
    unfold CallCheck at ok
    split at ok
    case h_2 => exact ok.elim
    exact ⟨ok.2.2.2.2.1, ok.2.2.2.2.2.1⟩

/-- The credit conditions at a statement of the domain. -/
theorem creditAt (c : Composed p md r) {i : Nat} (d : inDom c.own i = true) :
    CreditOk p md c.credits i :=
  c.credited i (c.size ▸ inDom_lt d) d

/-- The states of the domain where the known widths hold: every state an execution reaches from an
entry whose dictionary parameters are one cell each. -/
theorem states (c : Composed p md r) {f : SFunc} (hf : f ∈ p.funcs) {H : Sierra.RunContext}
    {V : Env Value} (widths : WidthsHold (c.credits.widAt f.entry) V) {j : Nat} {W : Env Value}
    (pf : Prefix (strictMeaning p md) H f.entry V j W) : WidthsHold (c.credits.widAt j) W :=
  widths_reach c.edges (fun _ d => c.creditAt d) (fun _ _ _ _ hp => strict_of_tracked hp) pf
    (c.entries f hf).1 widths

/-- A statement's value-dependent cost is not negative: a squash's by the arena contract. -/
theorem dyn_nonneg (c : Composed p md r) (H : Sierra.RunContext) (A : Arena)
    {R : Nat → Env Value → Prop}
    (arena : c.arena = true → HairyCairoSpec.Gas.ArenaBound (strictMeaning p md) H R A)
    {i b : Nat} {args : List Nat} {brs : List (Nat × List Nat)} {V : Env Value}
    {vals outs : List Value} {sem : Sierra.ExecSem} (d : inDom c.own i = true)
    (hp : strictMeaning p md i = some (.invoke sem args brs)) (rv : R i V)
    (hv : V.get args = some vals) (rel : (sem H).rel b vals outs) :
    0 ≤ dynAt p md A H i vals outs := by
  unfold dynAt
  split
  case isFalse => exact Int.le_refl _
  rename_i sq
  have site := arena_of_dict (p := p) (md := md) d (.inl (.inr sq))
  have bound := arena (by simp [Composed.arena, site])
  unfold squashAt at sq
  split at sq
  case h_2 => cases sq
  rename_i as bs src
  obtain rfl := strict_of_tracked hp _ _ _ src rfl
  exact (HairyCairoSpec.Gas.squash_spends bound.valid
    (bound.squash i V args brs vals rv hp hv) rel).1

/-- The credit across a branch of an invocation. -/
theorem invoke_credit (c : Composed p md r) (H : Sierra.RunContext) (A : Arena)
    {R : Nat → Env Value → Prop}
    (widths : ∀ i V, R i V → WidthsHold (c.credits.widAt i) V)
    (arena : c.arena = true → HairyCairoSpec.Gas.ArenaBound (strictMeaning p md) H R A)
    {i b t : Nat} {sem : Sierra.ExecSem} {args xs : List Nat} {brs : List (Nat × List Nat)}
    (dom : inDom c.own i = true) (hp : strictMeaning p md i = some (.invoke sem args brs))
    (br : brs[b]? = some (t, xs)) : HairyCairoSpec.Gas.Credits (c.L H A) H R i sem args b t xs := by
  have credit := c.creditAt dom
  unfold CreditOk at credit
  simp only [hp] at credit
  have credit := credit b (List.getElem?_eq_some_iff.mp br).choose _ br
  intro V vals outs rv hv rel len'
  refine ⟨c.dyn_nonneg H A arena dom hp rv hv rel, ?_⟩
  refine branch_credit credit (strict_of_tracked hp) (fun nw => ?_) (widths i V rv) hv rel len'
  have site := arena_of_dict (p := p) (md := md) dom (.inl (.inl nw))
  have bound := arena (by simp [Composed.arena, site])
  unfold newAt at nw
  split at nw
  case h_2 => cases nw
  rename_i as bs' src
  obtain rfl := strict_of_tracked hp _ _ _ src rfl
  exact bound.new i V args brs vals rv hp hv

/-- The pinned variables across a branch of an invocation. -/
theorem invoke_pins (c : Composed p md r) (H : Sierra.RunContext) (A : Arena)
    {i b t : Nat} {sem : Sierra.ExecSem} {args xs : List Nat} {brs : List (Nat × List Nat)}
    (hp : strictMeaning p md i = some (.invoke sem args brs))
    (pinc : PinsCheck p md c.pin i args t xs) :
    HairyCairoSpec.Gas.PinsOk (c.L H A) H i sem args b t xs := by
  have hpin : ∀ j, (c.L H A).pin j = pinOf c.pin j := fun _ => rfl
  have htab : (c.L H A).table = H.priceTable := rfl
  intro y hy
  rw [hpin] at hy
  rcases pinc y hy with ⟨mi, na, nx⟩ | ⟨at_o, only, from_⟩
  · exact Or.inl ⟨by rw [hpin]; exact mi, na, nx⟩
  · right
    refine ⟨xs.idxOf y, at_o, fun j hj => only j (List.getElem?_eq_some_iff.mp hj).choose hj, ?_⟩
    unfold PinFrom at from_
    split at from_
    case h_2 => exact from_.elim
    rename_i impl args' sbrs src
    have strict := strict_of_plain src (plain_of_src from_)
    rw [hp] at strict
    simp only [Option.some.injEq, PStmt.invoke.injEq] at strict
    obtain ⟨rfl, rfl, -⟩ := strict
    rw [htab]
    exact pinOut_of_src from_ fun vals h x hx mem => by
      have := h 0 x hx (by rw [hpin]; exact mem)
      rw [htab] at this
      exact this

/-- Every branch of an invocation of the domain meets the ledger's condition. -/
theorem sound_invoke (c : Composed p md r) (H : Sierra.RunContext) (A : Arena)
    {R : Nat → Env Value → Prop}
    (widths : ∀ i V, R i V → WidthsHold (c.credits.widAt i) V)
    (host : c.host = true → ∀ (i : Nat) (V : Env Value) (op : Sierra.SystemCall) (args : List Nat)
      (brs : List (Nat × List Nat)) (vals : List Value), R i V →
      strictMeaning p md i = some (.invoke (Sierra.syscallFrame op).atRun args brs) →
      V.get args = some vals → HairyCairoSpec.Gas.HostBound op H vals)
    (arena : c.arena = true → HairyCairoSpec.Gas.ArenaBound (strictMeaning p md) H R A)
    {i : Nat} {sem : Sierra.ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (dom : inDom c.own i = true) (hp : strictMeaning p md i = some (.invoke sem args brs))
    {b t : Nat} {xs : List Nat} (br : brs[b]? = some (t, xs)) :
    HairyCairoSpec.Gas.InvokeOk (c.L H A) H R i sem args b t xs := by
  have F := c.funded
  have wAt : ∀ {i}, inDom c.own i = true → 0 ≤ c.w i := fun d =>
    HairyCairoSpec.Gas.funded.statement F (c.size ▸ inDom_lt d)
  have hw : ∀ j, (c.L H A).w j = c.w j + tokenSum H.prices (twOf c.tw j) := fun _ => rfl
  have ho' : ∀ j, (c.L H A).owner j = ownerOf c.own j := fun _ => rfl
  have hpin : ∀ j, (c.L H A).pin j = pinOf c.pin j := fun _ => rfl
  have htab : (c.L H A).table = H.priceTable := rfl
  have hres : (c.L H A).res = resOf c.res := rfl
  have pos := prices_nonneg H
  have dep : ∀ i, 0 ≤ depositAt p md i := depositAt_nonneg p md
  have ok := (c.stmtAt dom).2
  simp only [hp] at ok
  unfold InvokeCheck at ok
  split at ok
  case h_2 => exact ok.elim
  rename_i bs row
  obtain ⟨len, all⟩ := ok
  have bl : b < brs.length := (List.getElem?_eq_some_iff.mp br).choose
  have at_b := all b bl
  unfold BranchAt at at_b
  rw [br] at at_b
  obtain ⟨⟨t', k⟩, hb⟩ : ∃ q, bs[b]? = some q :=
    ⟨_, List.getElem?_eq_getElem (len ▸ bl)⟩
  rw [hb] at at_b
  obtain ⟨ht', nc, bpos, dt, rpEq, owner, tokc, pinc⟩ := at_b
  subst t'
  have hi : i < c.graph.size := c.size ▸ inDom_lt dom
  obtain ⟨priced, edge⟩ := HairyCairoSpec.Gas.funded.edge F hi row (List.mem_of_getElem? hb)
  dsimp only at edge priced
  have dp := dep i
  have credit := (c.creditAt dom)
  unfold CreditOk at credit
  simp only [hp] at credit
  have credit := credit b bl _ br
  have fee : (c.L H A).fee i b =
      base k - depositAt p md i + tokenSum H.prices (tokFeeAt p md i b) := by
    show feeOf c.graph c.w i b - _ + _ = _
    rw [feeOf_of row hb nc]
  have tsum := HairyCairoSpec.Gas.tokenSum_split pos tokc
  have tt := c.tokenWallet_nonneg H dt
  have tf := tokenFee_nonneg (p := p) (md := md) H i b
  refine ⟨dt, ?_, ?_, rpEq, by show c.credits.returned A H t = _
                               unfold Proposal.returned; rw [credit.1]; rfl, ?_, ?_, ?_⟩
  · rw [fee]; omega
  · rw [hw]; have := wAt dt; omega
  · -- the owner
    unfold HairyCairoSpec.Gas.Moves
    simp only [ho']
    have silent : NoCredit p md i b → zeroTransfer k = true →
        HairyCairoSpec.Gas.Fits (c.L H A) H R i sem args b t := by
      intro nocr z vals outs _ _
      rw [net_zero z] at edge
      have := HairyCairoSpec.Gas.tokenSum_nonneg pos nocr.1
      have n : (c.L H A).net i b vals outs = depositAt p md i := by
        show dynAt p md A H i vals outs - drawAt p md A H i vals = _
        simp only [dynAt, drawAt, nocr.2, Bool.false_eq_true, ↓reduceIte]
        omega
      rw [fee, n, hw, hw]
      omega
    unfold OwnerOk at owner
    split
    · rename_i ho
      rw [ho] at owner
      obtain ⟨ht, z, nocr, keep⟩ := owner
      exact ⟨ht, silent nocr z, resKeep_of hres keep⟩
    · rename_i x ho
      rw [ho] at owner
      simp only at owner
      split at owner
      · rename_i mem
        right
        unfold MoveOk at owner
        split at owner
        case h_2 => exact owner.elim
        rename_i impl args' sbrs src
        split at owner
        case h_2 => exact owner.elim
        rename_i a o mv
        obtain ⟨at_a, fits, tbl, rin, rout, rest⟩ := owner
        split at rest
        case h_2 => exact rest.elim
        rename_i y at_o
        obtain ⟨only, ht⟩ := rest
        have strict := strict_of_plain src (plain_of_gasMove mv)
        rw [hp] at strict
        simp only [Option.some.injEq, PStmt.invoke.injEq] at strict
        obtain ⟨rfl, rfl, -⟩ := strict
        have hmv : tokMoveAt p md i b = tokMove impl b := by
          funext j; simp only [tokMoveAt, src]
        rw [hmv] at tsum
        refine ⟨a, o, y, (resSlots impl b).1, (resSlots impl b).2, at_a, at_o, fun j hj => only j
          (List.getElem?_eq_some_iff.mp hj).choose hj, ht, resIn_of hres rin,
          resOut_of hres rout, ?_⟩
        have nd : depositAt p md i = 0 := by
          exact deposit_of_move src mv
        rw [fee, hw, hw, nd, Int.sub_zero]
        refine deltaC_of_impl (A := A) mv fits priced edge (by omega) (wAt dt) tsum tf tt ?_
          (fun op hop vals hok => by
            subst hop
            obtain ⟨V, rv, hv⟩ := hok.2
            exact host (by simp [Composed.host, host_of_syscall dom src]) i V op args brs vals rv
              hp hv)
          (fun ns vals outs => by
            show dynAt p md A H i vals outs - drawAt p md A H i vals = 0
            have sq : squashAt p md i = false :=
              Bool.eq_false_iff.mpr fun h => ns ((squashAt_iff src).mp h)
            simp only [dynAt, drawAt, sq, Bool.false_eq_true, ↓reduceIte, nd]
            omega)
          (fun is => by
            funext vals outs
            show dynAt p md A H i vals outs - drawAt p md A H i vals = _
            have sq : squashAt p md i = true := (squashAt_iff src).mpr is
            simp only [dynAt, drawAt, sq, ↓reduceIte])
        rintro n cs rfl vals hok
        simp only [TableOk] at tbl
        split at tbl
        · rename_i x2 hx2
          have := hok.1 2 x2 hx2 (by rw [hpin]; exact tbl)
          rw [htab] at this
          exact this
        · exact tbl.elim
      · rename_i mem
        obtain ⟨nx, ht, z, nocr, keep⟩ := owner
        exact Or.inl ⟨mem, nx, ht, silent nocr z, resKeep_of hres keep⟩
  · exact c.invoke_pins H A hp pinc
  · exact c.invoke_credit H A widths arena dom hp br

/-- Every call of the domain meets the ledger's condition. -/
theorem sound_call (c : Composed p md r) (H : Sierra.RunContext) (A : Arena)
    {R : Nat → Env Value → Prop}
    {i e : Nat} {ps args xs : List Nat} (dom : inDom c.own i = true)
    (hp : strictMeaning p md i = some (.call e ps args xs)) :
    HairyCairoSpec.Gas.CallOk (c.L H A) R i e ps args xs := by
  have F := c.funded
  have wAt : ∀ {i}, inDom c.own i = true → 0 ≤ c.w i := fun d =>
    HairyCairoSpec.Gas.funded.statement F (c.size ▸ inDom_lt d)
  have hw : ∀ j, (c.L H A).w j = c.w j + tokenSum H.prices (twOf c.tw j) := fun _ => rfl
  have ho' : ∀ j, (c.L H A).owner j = ownerOf c.own j := fun _ => rfl
  have hpin : ∀ j, (c.L H A).pin j = pinOf c.pin j := fun _ => rfl
  have htab : (c.L H A).table = H.priceTable := rfl
  have hres : (c.L H A).res = resOf c.res := rfl
  have pos := prices_nonneg H
  have ok := (c.stmtAt dom).2
  simp only [hp] at ok
  unfold CallCheck at ok
  split at ok
  case h_2 => exact ok.elim
  rename_i t' e' cst row
  obtain ⟨ht', he', elt, cpos, de, dn, rpEq, pass, ctok, cpins, rese, keep, nd⟩ := ok
  have credit := (c.creditAt dom)
  unfold CreditOk at credit
  simp only [hp] at credit
  subst t'
  subst e'
  have hi : i < c.graph.size := c.size ▸ inDom_lt dom
  obtain ⟨-, edge⟩ := HairyCairoSpec.Gas.funded.edge F hi row (List.mem_singleton_self _)
  simp only [HairyCairoSpec.Gas.net, HairyCairoSpec.Gas.fee, HairyCairoSpec.Gas.transfer,
    Bool.false_eq_true, ↓reduceIte] at edge
  have fee : (c.L H A).fee i 0 = cst + tokenSum H.prices (tokFeeAt p md i 0) := by
    show feeOf c.graph c.w i 0 - _ + _ = _
    unfold feeOf; rw [row, nd, Int.sub_zero]; rfl
  have tsum := HairyCairoSpec.Gas.tokenSum_split pos ctok
  have te := c.tokenWallet_nonneg H de
  have tn := c.tokenWallet_nonneg H dn
  have tf := tokenFee_nonneg (p := p) (md := md) H i 0
  have we := HairyCairoSpec.Gas.funded.statement F elt
  refine ⟨de, dn, ?_, ?_, ?_, rpEq, ?_, ?_, ?_, ?_, resKeep_of hres keep, ?_,
    fun V vals rv hv => call_credit credit hv⟩
  · rw [fee]; omega
  · rw [hw]; omega
  · rw [hw]; have := wAt dn; omega
  · rw [fee, hw, hw, hw]; omega
  · exact passes_of (L := c.L H A) rfl rfl pass
  · obtain ⟨enter, after⟩ := cpins
    refine ⟨fun z hz => ?_, fun y hy => ?_⟩
    · rw [hpin] at hz
      obtain ⟨at_p, only, arg⟩ := enter z hz
      split at arg
      case h_2 => exact arg.elim
      rename_i x hx
      exact ⟨ps.idxOf z, x, at_p, fun j hj => only j (List.getElem?_eq_some_iff.mp hj).choose hj,
        hx, by rw [hpin]; exact arg⟩
    · rw [hpin] at hy
      obtain ⟨mi, na, nx⟩ := after y hy
      exact ⟨by rw [hpin]; exact mi, na, nx⟩
  · exact rese
  · show c.credits.returned A H (i + 1) = _
    unfold Proposal.returned; rw [credit.1]; rfl

/-- **The decided conditions are the ledger's local conditions**, in every run context, over any
set `R` of states where the known widths hold and the named contracts the composition needs
(`host`, `arena`) do. -/
theorem sound (c : Composed p md r) (H : Sierra.RunContext) (A : Arena)
    (R : Nat → Env Value → Prop)
    (widths : ∀ i V, R i V → WidthsHold (c.credits.widAt i) V)
    (host : c.host = true → ∀ (i : Nat) (V : Env Value) (op : Sierra.SystemCall) (args : List Nat)
      (brs : List (Nat × List Nat)) (vals : List Value), R i V →
      strictMeaning p md i = some (.invoke (Sierra.syscallFrame op).atRun args brs) →
      V.get args = some vals → HairyCairoSpec.Gas.HostBound op H vals)
    (arena : c.arena = true → HairyCairoSpec.Gas.ArenaBound (strictMeaning p md) H R A) :
    Sound (c.L H A) H R := by
  refine ⟨fun _ _ => HairyCairoSpec.Gas.envVal_nonneg,
    fun dom hp _ _ _ br => c.sound_invoke H A widths host arena dom hp br,
    fun dom hp => c.sound_call H A dom hp, ?_, ?_⟩
  · -- returns
    intro i args dom hp
    have ok := (c.stmtAt dom).2
    simp only [layout] at hp
    simp only [hp] at ok
    obtain ⟨-, ret⟩ := ok
    exact retOk_of (L := c.L H A) rfl rfl ret
  · -- the credit at returns
    intro i args dom hp V vs _ hv
    have credit := (c.creditAt dom)
    simp only [layout] at hp
    unfold CreditOk at credit
    simp only [hp] at credit
    exact ret_credit credit hv

/-- The credit at a function entry is that of its dictionary parameters; none without them. -/
theorem entry_credit (c : Composed p md r) {f : SFunc} (hf : f ∈ p.funcs) (H : Sierra.RunContext)
    (A : Arena) (V : Env Value) :
    0 ≤ (c.L H A).cred f.entry V ∧ (dictParams p f = [] → (c.L H A).cred f.entry V = 0) := by
  refine ⟨HairyCairoSpec.Gas.envVal_nonneg, fun no => ?_⟩
  show HairyCairoSpec.Gas.envVal _ (c.credits.credAt f.entry) V = 0
  rw [(c.entryCredit f hf).1, no]
  rfl

/-- Returned credit is never negative. -/
theorem credOut_nonneg (c : Composed p md r) (H : Sierra.RunContext) (A : Arena) (i : Nat)
    (vs : List Value) : 0 ≤ (c.L H A).credOut i vs :=
  HairyCairoSpec.Gas.slotVal_nonneg

/-- What a reachable `gas_metadata` site satisfies, with the wallet `W` of the run. -/
def SiteSafe (p : V1.Sierra) (md : Meta) (H : Sierra.RunContext) (W : Nat → Int)
    (owner : Nat → Option Nat) (j : Nat) (Wv : Env Value) : Prop :=
  ∃ x, ∃ g : Felt, owner j = some x ∧ Wv.find? x = some [g] ∧ (g.val : Int) + W j < 2^64 ∧
    match sourceAt p md j with
    | some (.withdrawGas _, _, _) => g.val < 2^128
    | some (.pricedWithdrawal _ _ _, _, _) => g.val < 2^128
    | some (.withdrawGasAll _ _, _, _) => g.val < 2^128
    | some (.redepositGas k, _, _) =>
      HairyCairoSpec.Math.Redeposit.Admits k g.val ∧ (g + Felt.ofNat' k).val = g.val + k
    | some (.unspentGas k, _, _) => g.val + k < 2^64
    | some (.pricedRefund false _ k cs, _, _) =>
      HairyCairoSpec.Math.Redeposit.Admits (H.charge k cs) g.val ∧
        (g + Felt.ofNat' (H.charge k cs)).val = g.val + H.charge k cs
    | some (.pricedRefund true _ k cs, _, _) => g.val + H.charge k cs < 2^64
    | _ => False

/-- A priced amount within the site's wallet. -/
private theorem charge_le (c : Composed p md r) (H : Sierra.RunContext) {j k : Nat} {cs : List Nat}
    (kw : (k : Int) ≤ c.w j) (fit : CountsFit c.tw j cs) :
    (H.charge k cs : Int) ≤ c.w j + tokenSum H.prices (twOf c.tw j) := by
  rw [HairyCairoSpec.Gas.charge_eq H k (shaped_sound fit.1)]
  have := HairyCairoSpec.Gas.tokenSum_mono (ps := H.prices) (prices_nonneg H) fit.2
  omega

/-- **Whole-program discharge of `gas_metadata`.** For every function of the program and every
run context `H`, every execution started at its entry with counter `g0`, with its
`BuiltinCosts` parameters holding the runner's table pointer and its dictionary parameters one
cell each, and with the priced entry bound
`g0 + credit(entry) + wallet(entry) + Σ_j price_j · token_wallet(entry, j) < 2^64` (`credit` is the
prepaid credit of the dictionary parameters, zero without them, `entry_credit`):

1. every finite prefix that reaches a statement carrying a `gas_metadata` obligation reaches it
   with the owner holding a counter `g` with `g + priced wallet < 2^64`; there a refund
   (constant or runtime-priced) does not wrap (`g + amount < 2^64` and the field sum is the
   integer sum), an unspent reading fits, and a withdrawal's typing precondition `g < 2^128`
   holds;
2. every returning execution, with its modelled cost `s ≥ 0` (the sum of the priced fees and
   squash costs of every branch taken, callees included), returns a counter `out` with
   `out + returned credit + s ≤ g0 + credit(entry) + priced wallet(entry)`.

When the domain contains a syscall (`c.host`), the run must also satisfy the named host contract
STARKNET-SYSCALL-GAS-HOST at this entry
(`HairyCairoSpec.Gas.SyscallGasHost (strictMeaning p md) H f.entry V`: every syscall invocation
reached from `(f.entry, V)` reads, at the System pointer it passes, a record whose response gas is
at most its request gas); otherwise that hypothesis is vacuous. When it allocates, accesses or
squashes a dictionary (`c.arena`), the run must satisfy the named segment-arena contract
SEGMENT-ARENA-VALIDATED for the table `A`
(`HairyCairoSpec.Gas.ArenaHost (strictMeaning p md) H f.entry V A`); otherwise that hypothesis is
vacuous too and `A` is irrelevant. -/
theorem discharges (c : Composed p md r) {f : SFunc} (hf : f ∈ p.funcs) {H : Sierra.RunContext}
    {A : Arena} {V : Env Value} {g0 : Int} (lv : level (c.L H A) f.entry V = some g0)
    (pins : PinsHold (c.L H A) f.entry V) (widths : WidthsHold (c.credits.widAt f.entry) V)
    (budget : g0 + (c.L H A).cred f.entry V + (c.L H A).w f.entry < 2^64)
    (host : c.host = true → HairyCairoSpec.Gas.SyscallGasHost (strictMeaning p md) H f.entry V)
    (arena : c.arena = true → HairyCairoSpec.Gas.ArenaHost (strictMeaning p md) H f.entry V A) :
    (∀ j W, (j, ProofScope.gas_metadata) ∈ r.uses → Prefix (strictMeaning p md) H f.entry V j W →
      SiteSafe p md H (c.L H A).w (ownerOf c.own) j W) ∧
    (∀ vs, Returns (strictMeaning p md) H f.entry V vs →
      ∃ s, Costed (c.L H A) H f.entry V vs s ∧ 0 ≤ s ∧
        ∃ out, outLevel (c.L H A) f.entry vs = some out ∧ 0 ≤ out ∧
          out + (c.L H A).credOut f.entry vs + s ≤
            g0 + (c.L H A).cred f.entry V + (c.L H A).w f.entry) := by
  have S := c.sound H A (fun j W => Prefix (strictMeaning p md) H f.entry V j W)
    (fun j W pf => c.states hf widths pf) (fun hh i W op args brs vals rch hp hv => host hh i W op args brs vals rch hp hv) arena
  have cl : HairyCairoSpec.Gas.Closed (c.L H A).P H
      (fun j W => Prefix (strictMeaning p md) H f.entry V j W) := HairyCairoSpec.Gas.closed_prefix
  have entry := c.entries f hf
  have dom : (c.L H A).dom f.entry := entry.1
  have we : 0 ≤ (c.L H A).w f.entry := by
    have := HairyCairoSpec.Gas.funded.statement c.funded (c.size ▸ inDom_lt entry.1)
    have := c.tokenWallet_nonneg H entry.1
    show 0 ≤ c.w f.entry + _
    omega
  have r0 : HairyCairoSpec.Gas.resVal (c.L H A) f.entry V = 0 :=
    HairyCairoSpec.Gas.resVal_none entry.2.2.2
  have room0 : g0 + HairyCairoSpec.Gas.resVal (c.L H A) f.entry V + (c.L H A).cred f.entry V +
      (c.L H A).w f.entry < 2^64 := by
    rw [r0]; omega
  refine ⟨fun j W use pf => ?_, fun vs ret => ?_⟩
  case refine_2 =>
    obtain ⟨s, cs, spos, out, ol, opos, ob⟩ := S.returns cl ret dom lv room0 we pins .here
    rw [r0] at ob
    exact ⟨s, cs, spos, out, ol, opos, by omega⟩
  obtain ⟨dj, wj, -, g', lj, gpos, bound⟩ := S.reach cl pf dom lv room0 we pins .here
  have rj := HairyCairoSpec.Gas.resVal_nonneg (L := c.L H A) (i := j) (V := W)
  have cj := S.credit j W
  rw [r0] at bound
  have site := c.sites (j, .gas_metadata) use rfl
  simp only at site
  obtain ⟨_, owned, kind⟩ := site
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp owned
  obtain ⟨cell, hc, rfl⟩ := (HairyCairoSpec.Gas.level_some (L := c.L H A) hx).mp lj
  have room : (cell.val : Int) + (c.L H A).w j < 2^64 := by omega
  have hwj : (c.L H A).w j = c.w j + tokenSum H.prices (twOf c.tw j) := rfl
  have tj := c.tokenWallet_nonneg H dj
  refine ⟨x, cell, hx, hc, room, ?_⟩
  unfold SiteKind at kind
  split at kind
  next _ _ _ hs => simp only [hs]; omega
  next _ _ _ _ hs => simp only [hs]; omega
  next _ _ _ _ hs => simp only [hs]; omega
  next k _ _ hs =>
    simp only [hs]
    have fit : (k : Int) ≤ c.w j := kind
    have admits : HairyCairoSpec.Math.Redeposit.Admits k cell.val := by
      unfold HairyCairoSpec.Math.Redeposit.Admits; omega
    exact ⟨admits, (HairyCairoSpec.Refine.MathRedeposit.no_wrap admits).1⟩
  next k _ _ hs =>
    simp only [hs]
    have fit : (k : Int) ≤ c.w j := kind
    omega
  next q d k cs _ _ hs =>
    have le := c.charge_le H kind.1 kind.2
    cases q with
    | false =>
      simp only [hs]
      have admits : HairyCairoSpec.Math.Redeposit.Admits (H.charge k cs) cell.val := by
        unfold HairyCairoSpec.Math.Redeposit.Admits; omega
      exact ⟨admits, (HairyCairoSpec.Refine.MathRedeposit.no_wrap admits).1⟩
    | true =>
      simp only [hs]
      omega
  next => exact kind.elim

/-- The level at an entry is the gas argument (or `0` without gas). -/
theorem entry_level (c : Composed p md r) (H : Sierra.RunContext) (A : Arena) {e x : Nat} {V : Env Value}
    {g : Felt} (owner : ownerOf c.own e = some x) (bound : V.find? x = some [g]) :
    level (c.L H A) e V = some (g.val : Int) :=
  (HairyCairoSpec.Gas.level_some (L := c.L H A) owner).mpr ⟨g, bound, rfl⟩

end Composed

/-! ## Computing the roles (untrusted) and deciding the receipt -/

/-- The theorem a receipt cites. -/
def theoremName : String := "HairyCairoChecker.Gas.Compose.Composed.discharges"

/-- The precondition a receipt states: the priced entry bound, with prices read from the runtime
`BuiltinCosts` table, and `BuiltinCosts` parameters holding the runner's table pointer. -/
def precondition : String :=
  "gas+credit(entry)+wallet(entry)+sum(price*token_wallet(entry))<2^64; BuiltinCosts parameters hold the runner's table; Felt252Dict parameters are one cell; credit(entry)=5020 per record they hold"

/-- The receipt status of a composition that relies on a named contract: the syscall host contract
or the segment-arena contract. It is not a discharge: the theorem holds only for executions that
satisfy the contracts, and nothing here shows that any does. A gate that does not opt into every contract the receipt names must
not count it as discharged. -/
def conditionalStatus : String := "conditional-on-contracts"

/-- The Lean predicate a conditional receipt's theorem takes as a hypothesis. -/
def hostPredicate : String := "HairyCairoSpec.Gas.SyscallGasHost"

/-- What the host contract states, recorded in a conditional receipt. -/
def hostContract : String :=
  "at every syscall invocation reached from the entry, the record read at the System pointer it passes has response gas <= request gas (the OS's cost is paid from the gas handed over)"

/-- The Lean predicate a receipt that relies on the segment arena takes as a hypothesis. -/
def arenaPredicate : String := "HairyCairoSpec.Gas.ArenaHost"

/-- What the segment-arena contract states, recorded in a receipt that relies on it. -/
def arenaContract : String :=
  "the segment arena's table is validated (each row's start <= its end, the next row starts one cell after), and every felt252_dict_new and felt252_dict_squash reached from the entry uses a row of it"

/-- A function's role at its entry and its gas return slot. -/
def entrySlot (gid : Option Nat) (f : SFunc) : Except String (Slot × Option Nat) :=
  match gid with
  | none => pure (.gasless, none)
  | some ty =>
    match f.params.filter (·.2 == ty), f.rets.count ty with
    | [], 0 => pure (.gasless, none)
    | [(x, _)], 1 => pure (.gas x, some (f.rets.idxOf ty))
    | _, _ => throw s!"function {f.id}: unsupported gas signature (one gas parameter and return)"

private def libName (p : V1.Sierra) (i : Nat) : String :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => ((p.libfuncs.lookup lf).map (·.generic)).getD "undeclared"
  | _ => "return"

/-- The pinned variables after branch `(t, xs)` of an invocation of `impl` on `args`. -/
def pinsAfter (impl : Option Impl) (args xs : List Nat) (ps : List Nat) : List Nat :=
  let kept := ps.filter fun y => !args.contains y && !xs.contains y
  let pinnedArg := match args[0]? with
    | some x => ps.contains x
    | none => false
  let fresh : List Nat := match impl with
    | some (.getBuiltinCosts _) => xs.take 1
    | some .rename | some .storeTemp => if pinnedArg then xs.take 1 else []
    | some .dup => if pinnedArg then xs.take 2 else []
    | _ => []
  kept ++ fresh.filter fun y => !kept.contains y

/-- The live reserve after a step that does not produce one: kept if untouched. -/
def resKept (args xs : List Nat) : Option Nat → Option Nat
  | some r => if args.contains r || xs.contains r then none else some r
  | none => none

/-- The roles (pinned variables and live reserve) after statement `i`. -/
def successors (p : V1.Sierra) (md : Meta) (own : Array Slot) (rp : Array (Option Nat)) (i : Nat)
    (s : Slot) (ps : List Nat) (rv : Option Nat) :
    Except String (List (Nat × Slot × List Nat × Option Nat)) :=
  match strictMeaning p md i with
  | some (.ret _) => pure []
  | some (.invoke _ args brs) =>
    let impl := (sourceAt p md i).map (·.1)
    brs.zipIdx.mapM fun ((t, xs), b) => do
      let ps' := pinsAfter impl args xs ps
      let kept := resKept args xs rv
      match s with
      | .gas x =>
        if x ∈ args then
          match sourceAt p md i with
          | some (impl, _, _) =>
            match gasMove impl with
            | some (_, o) =>
              let rv' := match (resSlots impl b).2 with
                | some q => xs[q]?
                | none => kept
              match xs[o]? with
              | some y => pure (t, .gas y, ps', rv')
              | none => throw s!"statement {i}: {libName p i} has no gas result"
            | none => throw s!"statement {i}: gas counter consumed by {libName p i}"
          | none => throw s!"statement {i}: gas counter consumed by {libName p i}"
        else pure (t, s, ps', kept)
      | _ => pure (t, s, ps', kept)
  | some (.call e _ args xs) =>
    let ps' := ps.filter fun y => !args.contains y && !xs.contains y
    let kept := resKept args xs rv
    match s, own[e]?.getD .out with
    | .gas _, .gas _ =>
      match (rp[e]?).join with
      | some o =>
        match xs[o]? with
        | some y => pure [(i + 1, .gas y, ps', kept)]
        | none => throw s!"statement {i}: call without the gas result"
      | none => throw s!"statement {i}: callee without a gas return"
    | .gas x, .gasless => pure [(i + 1, .gas x, ps', kept)]
    | .gasless, .gasless => pure [(i + 1, .gasless, ps', kept)]
    | _, _ => throw s!"statement {i}: call into a function outside the composition"
  | none => throw s!"statement {i}: no Sierra meaning for {libName p i}"

private def sameSet (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

/-- Assign the role, the pinned variables and the live reserve of every statement reachable
from a function entry. Only the decided conditions (`AllOk`) carry authority; this computation
proposes. -/
def propagate (p : V1.Sierra) (md : Meta) (n : Nat) :
    Except String (Array Slot × Array (Option Nat) × Array (List Nat) × Array (Option Nat)) := do
  let gid := Automatic.gasId p
  let mut own : Array Slot := Array.replicate n .out
  let mut rp : Array (Option Nat) := Array.replicate n none
  let mut pin : Array (List Nat) := Array.replicate n []
  let mut res : Array (Option Nat) := Array.replicate n none
  let mut work : List Nat := []
  for f in p.funcs do
    let (s, q) ← entrySlot gid f
    unless f.entry < n do throw s!"function {f.id}: entry out of range"
    unless own[f.entry]! == .out do throw s!"function {f.id}: shared entry"
    own := own.set! f.entry s
    rp := rp.set! f.entry q
    pin := pin.set! f.entry (costParams p f)
    work := f.entry :: work
  for _ in [0:n + 1] do
    match work with
    | [] => break
    | i :: rest =>
      work := rest
      let q := rp[i]!
      for (t, s', ps', rv') in ← successors p md own rp i own[i]! pin[i]! res[i]! do
        unless t < n do throw s!"statement {i}: target out of range"
        if own[t]! == .out then
          own := own.set! t s'
          rp := rp.set! t q
          pin := pin.set! t ps'
          res := res.set! t rv'
          work := t :: work
        else
          unless own[t]! == s' && rp[t]! == q do
            throw s!"statement {t}: inconsistent gas owner across joins or functions"
          unless sameSet pin[t]! ps' do
            throw s!"statement {t}: inconsistent BuiltinCosts variables across joins"
          unless res[t]! == rv' do
            throw s!"statement {t}: inconsistent gas reserve across joins"
  unless work.isEmpty do throw "unbounded propagation"
  return (own, rp, pin, res)

/-- The least token wallets meeting every token condition, by repeated relaxation (proposed,
then decided by `AllOk`). Unbounded wallets (a loop that consumes builtins its withdrawals do
not pay for) are refused. -/
def tokenWallets (p : V1.Sierra) (md : Meta) (own : Array Slot) (n : Nat) :
    Except String (Array (List Int)) := do
  let zero : List Int := List.replicate tokenCount 0
  let mut tw : Array (List Int) := Array.replicate n zero
  let get := fun (tw : Array (List Int)) (k : Nat) => (tw[k]?).getD zero
  let rounds := 2 * n + 8
  let mut stable := false
  for _ in [0:rounds] do
    unless stable do
      stable := true
      for idx in [0:n] do
        let i := n - 1 - idx
        if inDom own i then
          let reqs : List (List Int) := match strictMeaning p md i with
            | some (.invoke _ _ brs) =>
              (brs.zipIdx).map fun ((t, _), b) =>
                (List.range tokenCount).map fun j =>
                  tokFeeAt p md i b j + tokMoveAt p md i b j + (get tw t).getD j 0
            | some (.call e _ _ _) =>
              [(List.range tokenCount).map fun j =>
                tokFeeAt p md i 0 j + (get tw e).getD j 0 + (get tw (i + 1)).getD j 0]
            | _ => []
          let cur := get tw i
          let next := (List.range tokenCount).map fun j =>
            reqs.foldl (fun m r => max m (r.getD j 0)) (cur.getD j 0)
          if next != cur then
            tw := tw.set! i next
            stable := false
  unless stable do
    throw "builtin token wallets do not converge (a loop consumes builtin tokens its withdrawals do not pay for)"
  return tw

/-- **Decide the receipt.** Every refusal is reported with its reason. -/
def check (p : V1.Sierra) (md : Meta) (r : Report) (a : Math.Redeposit.Pricing p md) :
    Except String (Composed p md r) := do
  let G := a.settlement.graph
  let w := a.settlement.solution.reserve
  let amt := a.settlement.solution.amount
  let (own, rp, pin, res) ← (propagate p md G.size).mapError (s!"OBL-GAS-COMPOSE: {·}")
  let tw ← (tokenWallets p md own G.size).mapError (s!"OBL-GAS-COMPOSE: {·}")
  if hs : own.size = G.size then
    if hok : AllOk p md G amt tw pin own rp res then
      if hsite : ∀ x ∈ r.uses, x.2 = .gas_metadata → SiteOk p md w tw own x.1 then
        if hent : ∀ f ∈ p.funcs, EntryOk p w tw pin own rp res f then
          let credits := propose p md G.size
          if hcred : ∀ i, i < G.size → inDom own i = true → CreditOk p md credits i then
            if hec : ∀ f ∈ p.funcs, EntryCredit p credits f then
              return ⟨a, own, rp, tw, pin, res, credits, hs, hok, hsite, hent, hcred, hec⟩
            else throw "OBL-GAS-COMPOSE: dictionary credit at a function entry"
          else
            let bad := (List.range G.size).find? fun i =>
              inDom own i && !decide (CreditOk p md credits i)
            let at_ := bad.getD 0
            throw s!"OBL-GAS-COMPOSE: statement {at_}: dictionary credit is not accounted for at {libName p at_}"
        else
          let bad := (p.funcs.find? fun f => !decide (EntryOk p w tw pin own rp res f)).map (·.id)
          throw s!"OBL-GAS-COMPOSE: function {bad.getD 0}: entry wallet or signature"
      else
        let bad := (r.uses.find? fun x =>
          x.2 == .gas_metadata && !decide (SiteOk p md w tw own x.1))
        let at_ := (bad.map Prod.fst).getD 0
        throw s!"OBL-GAS-COMPOSE: statement {at_}: unsupported gas site {libName p at_}"
    else
      let bad := (List.range G.size).find? fun i =>
        inDom own i && !decide (StmtOk p md G amt tw pin own rp res i)
      let at_ := bad.getD 0
      throw s!"OBL-GAS-COMPOSE: statement {at_}: local ledger condition fails at {libName p at_}"
  else throw "OBL-GAS-COMPOSE: statement roles differ from the graph"

/-- `[entry, wallet, token wallets]` for every function, for the receipt. -/
def Composed.entryWallets {p : V1.Sierra} {md : Meta} {r : Report} (c : Composed p md r) :
    List (Nat × Int × List Int) :=
  p.funcs.map fun f => (f.entry, c.w f.entry, (List.range tokenCount).map (twOf c.tw f.entry))

/-- The syscall statements where the receipt relies on the host contract, in order. -/
def Composed.hostAt {p : V1.Sierra} {md : Meta} {r : Report} (c : Composed p md r) : List Nat :=
  hostSites p md c.own

/-- The statements where the receipt relies on the segment-arena contract, in order. -/
def Composed.arenaAt {p : V1.Sierra} {md : Meta} {r : Report} (c : Composed p md r) : List Nat :=
  arenaSites p md c.own

/-- The statements where the ledger holds a live gas reserve (its second account), in order. -/
def Composed.reserveAt {p : V1.Sierra} {md : Meta} {r : Report} (c : Composed p md r) :
    List Nat :=
  (List.range c.own.size).filter fun i => inDom c.own i && (resOf c.res i).isSome

/-- The `gas_metadata` obligations the receipt discharges, in order. -/
def Composed.discharged {p : V1.Sierra} {md : Meta} {r : Report} (_ : Composed p md r) :
    List Nat :=
  (r.uses.filter (·.2 == .gas_metadata)).map Prod.fst

/-- The trust-policy contracts a `conditional-on-contracts` receipt may rely on:
`HairyCairoSpec.Gas.SyscallGasHost`, named `STARKNET-SYSCALL-GAS-HOST` in receipts, and
`HairyCairoSpec.Gas.ArenaHost`, named `SEGMENT-ARENA-VALIDATED`
(`tools/trust-policy.json`, default off). -/
inductive GasContractId where
  /-- A syscall's response gas does not exceed its request gas. -/
  | syscall_gas
  /-- The segment arena's table is validated and reached allocations and squashes use its rows. -/
  | segment_arena
  deriving DecidableEq, Repr

/-- Public identifier of each gas contract, as `tools/trust-policy.json` declares it. -/
def GasContractId.label : GasContractId → String
  | .syscall_gas => "starknet_os.syscall_gas"
  | .segment_arena => "runtime.segment_arena_gas"

end HairyCairoChecker.Gas.Compose
