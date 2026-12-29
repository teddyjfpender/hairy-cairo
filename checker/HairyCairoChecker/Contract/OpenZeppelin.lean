import HairyCairoChecker.Contract.Summary

/-! # The Cairo source of four entry points of the OpenZeppelin ERC20

`transferAct`, `approveAct`, `transferFromAct` and `transferFromCamelAct` are what the reader gives for the source of
`ERC20Upgradeable` 4.0.1. They are written by hand here, and `summaryOf` compares them with what the reader gives in each run. The
theorems say that this source runs the summaries of `Calls/Erc20.lean` in the specification. So every property that follows from a
summary holds for the CASM of a class at each entry point with this source whose row `contract-source` accepts (`Link.carry`).

The numbers are places in the frame. The source copies its values often, because each function that is called gets its own places.
-/

namespace HairyCairoChecker.V1.Contract.OpenZeppelin

open HairyCairoSpec HairyCairoSpec.Cairo HairyCairoSpec.Contract
open HairyCairoSpec.Calls (Hashes)
open HairyCairoSpec.Calls.Erc20 hiding transfer approve transferFrom

/-! ## Parts of the source -/

private abbrev at_ (n : Nat) : Expr := .place ⟨n, []⟩
private abbrev copy (n : Nat) (next : Act) : Act := .letE (at_ n) next
private abbrev copies (n : Nat) (next : Act) : Act := copy n <| copy (n + 1) <| copy (n + 2) next
private abbrev nothing (next : Act) : Act := .letE (.lit .unit) next
private abbrev join (n : Nat) (next : Act) : Act := .letE (.struct [(0, at_ n), (1, at_ (n + 1))]) next
private abbrev zero : Expr := .struct [(0, .lit (.felt 0))]
private abbrev notZero (n : Nat) (why : Felt) (next : Act) : Act :=
  .letE (.prim .assert [.prim .not [.prim (.eq (.tup [.felt])) [at_ n, zero]], .lit (.felt why)]) next
private abbrev enough (n k : Nat) (why : Felt) (next : Act) : Act :=
  .letE (.prim .assert [.prim (.wide (.cmp .ge)) [at_ n, at_ k], .lit (.felt why)]) next
private abbrev isZero (n k d : Nat) (yes no : Act) : Act :=
  .letE (.prim (.eq (.tup [.felt])) [at_ n, at_ k]) (.test ⟨d, []⟩ yes no)
private abbrev arith (o : Ar) (n k : Nat) (next : Act) : Act := .letE (.prim (.wide (.ar o)) [at_ n, at_ k]) next

/-- Read the two cells of an amount and put them together. `d` is the first free place. -/
private abbrev load (cell : Nat → Contract.Arg) (d : Nat) (next : Act) : Act :=
  .ask ⟨"StorageRead", [1, 1], [1]⟩ [[.word 0], [cell 0]] none <| .take (.int u128) (Fin.ofNat _ Calls.Behaviour.notSmall) <|
  .ask ⟨"StorageRead", [1, 1], [1]⟩ [[.word 0], [cell 1]] none <| .take (.int u128) (Fin.ofNat _ Calls.Behaviour.notSmall) <| join d next

/-- Write the amount at `n`. -/
private abbrev store (cell : Nat → Contract.Arg) (n : Nat) (next : Act) : Act :=
  .ask ⟨"StorageWrite", [1, 1, 1], []⟩ [[.word 0], [cell 0], [.at ⟨n, [0]⟩ (.int u128)]] none <|
  .ask ⟨"StorageWrite", [1, 1, 1], []⟩ [[.word 0], [cell 1], [.at ⟨n, [1]⟩ (.int u128)]] none next

/-- Emit an event with two accounts and an amount, which stand at `n`. -/
private abbrev emit (name : Felt) (n : Nat) (next : Act) : Act :=
  .ask ⟨"EmitEvent", [2, 2], []⟩ [[.word name, .at ⟨n, []⟩ .address, .at ⟨n + 1, []⟩ .address],
    [.at ⟨n + 2, [0]⟩ (.int u128), .at ⟨n + 2, [1]⟩ (.int u128)]] none next

private abbrev balance (who j : Nat) : Contract.Arg := .slot (Fin.ofNat _ balancesName) [(⟨who, []⟩, .address)] j
private abbrev allowed (pair j : Nat) : Contract.Arg :=
  .slot (Fin.ofNat _ allowancesName) [(⟨pair, [0]⟩, .address), (⟨pair, [1]⟩, .address)] j

/-- `selector!("ERC20_total_supply")`. Only branches that no run reaches use it. -/
private abbrev supply (j : Nat) : Contract.Arg := .word (482148859801725464274198147480840119334382080162606228723774290742111978842 + Fin.ofNat _ j)

private abbrev address (name : Nat) (next : Act) : Act := .take .address (Fin.ofNat _ (Calls.Behaviour.badParam name)) next
private abbrev amount (name d : Nat) (next : Act) : Act :=
  .take (.int u128) (Fin.ofNat _ (Calls.Behaviour.badParam name)) <| .take (.int u128) (Fin.ofNat _ (Calls.Behaviour.badParam name)) <|
  join d <| .over (Fin.ofNat _ Calls.Behaviour.tooLong) next
private abbrev caller (d : Nat) (next : Act) : Act :=
  .ask ⟨"GetExecutionInfo", [], [1]⟩ [] (some 10) <| .take .felt 0 <| .letE (.struct [(0, at_ d)]) next
private abbrev yes_ (d : Nat) : Act := .letE (.lit (.bool true)) <| .ret [.at ⟨d, []⟩ .bool]

/-- The end of `update`: the event, and what follows it. `s` is the first of the places of sender, recipient and amount. -/
private abbrev moved (s d : Nat) : Act :=
  copies s <| emit (Fin.ofNat _ transferName) d <| nothing <| copies s <| nothing <| nothing <| nothing <| yes_ (d + 10)

/-- The second half of `update`: the recipient. -/
private abbrev credit (s d : Nat) : Act :=
  isZero (s + 1) (s + 7) d
    (load supply (d + 1) <| arith .sub (d + 3) (s + 2) <| store supply (d + 4) <| nothing <| nothing <| moved s (d + 7))
    (copy (s + 1) <| load (balance (d + 1)) (d + 2) <| copy (s + 1) <| arith .add (d + 4) (s + 2) <|
      store (balance (d + 5)) (d + 6) <| nothing <| nothing <| moved s (d + 9))

/-- `_transfer` with `update`. The sender stands at `x`. -/
private abbrev moveAct (x : Nat) : Act :=
  notZero x (Fin.ofNat _ transferFromZero) <| notZero (x + 1) (Fin.ofNat _ transferToZero) <| copies x <| copies (x + 5) <| nothing <|
  .letE zero <| isZero (x + 5) (x + 12) (x + 13)
    (load supply (x + 14) <| arith .add (x + 16) (x + 7) <| store supply (x + 17) <| nothing <| nothing <| credit (x + 5) (x + 20))
    (copy (x + 5) <| load (balance (x + 14)) (x + 15) <| enough (x + 17) (x + 7) (Fin.ofNat _ poor) <| copy (x + 5) <|
      arith .sub (x + 17) (x + 7) <| store (balance (x + 19)) (x + 20) <| nothing <| nothing <| credit (x + 5) (x + 23))

/-- `_approve`. The owner stands at `x`. -/
private abbrev allowAct (x : Nat) (next : Act) : Act :=
  notZero x (Fin.ofNat _ approveFromZero) <| notZero (x + 1) (Fin.ofNat _ approveToZero) <| .letE (.tuple [at_ x, at_ (x + 1)]) <|
  copy (x + 2) <| store (allowed (x + 5)) (x + 6) <| nothing <| copies x <| emit (Fin.ofNat _ approvalName) (x + 8) <| nothing next

/-! ## The four entry points -/

/-- `transfer`. -/
def transferAct : Act :=
  address 1 <| amount 2 1 <| copy 0 <| copy 3 <| caller 6 <| copy 7 <| copy 4 <| copy 5 <| moveAct 8

/-- `approve`. -/
def approveAct : Act :=
  address 1 <| amount 2 1 <| copy 0 <| copy 3 <| caller 6 <| copy 7 <| copy 4 <| copy 5 <| allowAct 8 <| nothing <| yes_ 21

/-- `transfer_from` after its arguments. Its own copies of them stand at `x`. -/
private abbrev spendAct (x : Nat) : Act :=
  caller (x + 3) <| copy x <| copy (x + 4) <| copy (x + 2) <| .letE (.tuple [at_ (x + 5), at_ (x + 6)]) <| load (allowed (x + 8)) (x + 9) <|
  .letE (.prim .not [.prim (.eq .u256) [at_ (x + 11), .lit (amountVal (2 ^ 256 - 1))]]) <| .test ⟨x + 12, []⟩
    (enough (x + 11) (x + 7) (Fin.ofNat _ notAllowed) <| copy (x + 5) <| copy (x + 6) <| arith .sub (x + 11) (x + 7) <|
      allowAct (x + 14) <| nothing <| nothing <| copies x <| moveAct (x + 28))
    (nothing <| copies x <| moveAct (x + 14))

private abbrev spendArgs (next : Act) : Act := address 1 <| address 2 <| amount 3 2 <| copy 0 <| copy 1 <| copy 4 next

/-- `transfer_from`. -/
def transferFromAct : Act := spendArgs <| spendAct 5

/-- `transferFrom`. It calls `transfer_from`, so there is one more copy of the arguments. -/
def transferFromCamelAct : Act := spendArgs <| copies 5 <| spendAct 8

/-! ## The source runs the summaries -/

variable {H : Hashes} (hash : Small H) (P : Cairo.Program)

/-- Writes the frame as one list, so that a place is found quickly. -/
local macro "frame" : tactic => `(tactic| try simp only [List.nil_append, List.cons_append])

/-- The copies and constants that come next. -/
local macro "skips" : tactic => `(tactic| (frame; repeat (first | refine .copy rfl ?_ | refine .constant ?_); frame))

/-- `moveAct` runs `move`. The amount is below `2 ^ 256`. -/
local macro "moves" hash:term:max small:term:max : tactic => `(tactic| (
  refine .nonzero rfl (by decide +kernel) fun from_ => ?_; frame
  refine .nonzero rfl (by decide +kernel) fun to_ => ?_
  skips
  refine .pure (.run rfl rfl) ?_; frame
  refine .other rfl rfl from_ rfl ?_
  skips
  refine .readAmount (fun _ => rfl) (hash_val $hash _ _) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ mine less => ?_
  frame
  refine .enough rfl rfl less $small (by decide +kernel) fun le => ?_
  skips
  refine .subtract rfl rfl less le ?_; frame
  refine .writeAmount rfl (hash_val $hash _ _) rfl (Nat.lt_of_le_of_lt (Nat.sub_le ..) less) ?_
  skips
  refine .other rfl rfl to_ rfl ?_
  skips
  refine .readAmount (fun _ => rfl) (hash_val $hash _ _) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ theirs less' => ?_
  skips
  refine .add rfl rfl less' $small (by decide +kernel) fun fits => ?_; frame
  refine .writeAmount rfl (hash_val $hash _ _) rfl fits ?_
  skips
  refine .emitAmount rfl rfl rfl $small ?_
  skips
  exact .yes rfl rfl))

/-- `allowAct` runs `allow`, up to what follows the event. -/
local macro "allows" hash:term:max small:term:max : tactic => `(tactic| (
  refine .nonzero rfl (by decide +kernel) fun _ => ?_; frame
  refine .nonzero rfl (by decide +kernel) fun _ => ?_; frame
  refine .pure (.run rfl rfl) ?_
  skips
  refine .writeAmount rfl (hash_val₂ $hash _ _ _) rfl $small ?_
  skips
  refine .emitAmount rfl rfl rfl $small ?_
  skips))

/-- Both forms of `transfer_from` run `transferFrom`. -/
local macro "spends" hash:term:max : tactic => `(tactic| (
  refine ⟨_, rfl, fun calldata => ?_⟩
  refine .addressParam (by decide +kernel) fun sender rest _ => ?_
  refine .addressParam (by decide +kernel) fun recipient rest _ => ?_
  refine .amountParam (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ amount rest small => ?_
  refine .lastParam (by decide +kernel) ?_
  skips
  refine .caller (fun _ => rfl) fun who _ => ?_
  skips
  refine .pure (.run rfl rfl) ?_; frame
  refine .readAmount (fun _ => rfl) (hash_val₂ $hash _ _ _) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ allowance less => ?_
  frame
  refine .unlimited rfl less (fun _ => rfl) (fun _ => ?_) fun _ => ?_
  · skips
    moves $hash small
  · frame
    refine .enough rfl rfl less small (by decide +kernel) fun le => ?_
    skips
    refine .subtract rfl rfl less le ?_; frame
    allows $hash (Nat.lt_of_le_of_lt (Nat.sub_le ..) less)
    moves $hash small))

include hash

/-- **The source of `transfer` runs its summary.** -/
theorem transfer_meets : Summarizes H P transferAct Calls.Erc20.transfer := by
  refine ⟨_, rfl, fun calldata => ?_⟩
  refine .addressParam (by decide +kernel) fun to rest _ => ?_
  refine .amountParam (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ amount rest small => ?_
  refine .lastParam (by decide +kernel) ?_
  skips
  refine .caller (fun _ => rfl) fun who _ => ?_
  skips
  moves hash small

/-- **The source of `approve` runs its summary.** -/
theorem approve_meets : Summarizes H P approveAct Calls.Erc20.approve := by
  refine ⟨_, rfl, fun calldata => ?_⟩
  refine .addressParam (by decide +kernel) fun spender rest _ => ?_
  refine .amountParam (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ amount rest small => ?_
  refine .lastParam (by decide +kernel) ?_
  skips
  refine .caller (fun _ => rfl) fun who _ => ?_
  skips
  allows hash small
  exact .yes rfl rfl

/-- **The source of `transfer_from` runs its summary.** -/
theorem transferFrom_meets : Summarizes H P transferFromAct Calls.Erc20.transferFrom := by spends hash

/-- **The source of `transferFrom` runs the same summary.** -/
theorem transferFromCamel_meets : Summarizes H P transferFromCamelAct Calls.Erc20.transferFrom := by spends hash

omit hash

/-! ## For compiled classes -/

/-- The summaries. -/
inductive Summary where
  /-- `transfer`. -/
  | transfer
  /-- `approve`. -/
  | approve
  /-- `transfer_from` and `transferFrom`. -/
  | transferFrom

/-- The name for the receipt, and what it names. -/
def Summary.named : Summary → Lean.Name × (Hashes → List Calls.Word → Calls.Behaviour)
  | .transfer => (``Calls.Erc20.transfer, Calls.Erc20.transfer)
  | .approve => (``Calls.Erc20.approve, Calls.Erc20.approve)
  | .transferFrom => (``Calls.Erc20.transferFrom, Calls.Erc20.transferFrom)

/-- A summary that a source is known to run. -/
structure Known (a : Act) where
  /-- The summary, which has its name. -/
  summary : Summary
  /-- The source runs it. -/
  sound : ∀ H, Small H → ∀ P, Summarizes H P a summary.named.2

/-- The name of the summary. -/
def Known.name {a : Act} (k : Known a) : Lean.Name := k.summary.named.1

/-- The summary. -/
def Known.program {a : Act} (k : Known a) : Hashes → List Calls.Word → Calls.Behaviour := k.summary.named.2

private def isKnown (a : Act) {a' : Act} (s : Summary) (sound : ∀ H, Small H → ∀ P, Summarizes H P a' s.named.2) : Option (Known a) :=
  if h : sameAct a a' = true then some ⟨s, eq_of_sameAct h ▸ sound⟩ else none

/-- The summary for this source, if it is one of the four above. The comparison looks at the whole source. -/
def summaryOf (a : Act) : Option (Known a) :=
  isKnown a .transfer (fun _ => transfer_meets) <|> isKnown a .approve (fun _ => approve_meets) <|>
  isKnown a .transferFrom (fun _ => transferFrom_meets) <|> isKnown a .transferFrom fun _ => transferFromCamel_meets

variable {p : V1.Sierra} {c : V1.Starknet.Class Gas.Costs} {b : V1.Starknet.Class V1.Target.Artifact} {P : Cairo.Program} {e : Elab.Entry}

/-- **Every finished call of the CASM runs the summary of the source.** The class can be an optimized one. -/
theorem summarized (l : Link p c b P e) (listed : l.gap = none) {a : Act} (is : e.act = .ok a) (k : Known a) :
    Keeps p b e.make e.selector (Calls.Erc20.Follows k.program) :=
  l.carry listed fun a' is' H hash _ whole allowed => by
    cases is.symm.trans is'
    exact (k.sound H hash P).follows whole allowed

/-- **`transfer` writes nothing but balances**, in every finished call of the CASM, also if it panics later. The property is proved for
the summary of the source (`Calls.Erc20.transfer_writes`), and no proof looks at the class. -/
theorem transfer_only_balances (l : Link p c b P e) (listed : l.gap = none) (is : e.act = .ok transferAct) :
    Keeps p b e.make e.selector fun H call =>
      ∀ x ∈ call.exchanges, ∀ a v, x.request = .write a v → BalanceCell H a :=
  (summarized l listed is ⟨.transfer, fun _ => transfer_meets⟩).mono fun _ _ _ _ runs => transfer_writes runs

end HairyCairoChecker.V1.Contract.OpenZeppelin
