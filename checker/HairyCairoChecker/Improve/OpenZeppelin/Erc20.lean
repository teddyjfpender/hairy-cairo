import HairyCairoSpec.Calls.Erc20
import HairyCairoChecker.Improve.OpenZeppelin.Code
import HairyCairoChecker.Improve.Steps

/-! # `transfer`, `approve` and `transfer_from` of the OpenZeppelin ERC20

`transfer_answers`, `approve_answers` and `transferFrom_answers` are the results. Each says: every accepted run of the CASM of the
class, or of any class that `accept` accepted as its successor, from the entry point with this selector, is a well-formed call that
runs the summary of the same name in `HairyCairoSpec.Calls.Erc20`, if the run satisfies the premises of `Join.EveryRun`. One of these is
not empty for this class: the data behind the answer of `get_execution_info` is assumed to have its declared type. The class is the one in
`conformance/openzeppelin-erc20/`. It also has `transferFrom`, a second selector with a function of its own, and
`transferFromCamel_answers` is about that one.

For each entry point there is an outline, which the kernel compares with all paths of the original Sierra, and a proof that the
outline is the summary. The premises `reads` and `leads` compare the literal in `Code.lean` and the table of entry points with the
files of a pair. They and `accept` run as Lean code outside the kernel: `tools/check_openzeppelin.py`.
-/

namespace HairyCairoChecker.Improve.OpenZeppelin

open HairyCairoChecker.V1 (Sierra Casm Cert)
open HairyCairoChecker.Improve.Paths
open HairyCairoSpec.Calls (Behaviour Property)
open HairyCairoSpec.Calls.Erc20

/-! ## Outlines -/

private def nonzero (n : Num) (word : Nat) (next : Outline) : Outline := .need (.ne n (.lit 0)) word next

private def balanceNum (who : Num) : Num := .base (.hash (.lit balancesName) who)

private def allowanceNum (owner spender : Num) : Num := .base (.hash (.hash (.lit allowancesName) owner) spender)

/-- `move` after `k` system calls. The amount has the halves `lo` and `hi`. -/
private def moveOutline (k : Nat) (sender recipient lo hi : Num) (next : Outline) : Outline :=
  nonzero sender transferFromZero <|
  nonzero recipient transferToZero <|
  .readAmount k (balanceNum sender) <|
  .subtract (.told k 0 0) (.told (k + 1) 0 0) lo hi poor fun lo' hi' =>
  .writeAmount (balanceNum sender) lo' hi' <|
  .readAmount (k + 4) (balanceNum recipient) <|
  .add (.told (k + 4) 0 0) (.told (k + 5) 0 0) lo hi addOverflow fun lo' hi' =>
  .writeAmount (balanceNum recipient) lo' hi' <|
  .ask emitCall [[.lit transferName, sender, recipient], [lo, hi]] next

private def allowOutline (owner spender lo hi : Num) (next : Outline) : Outline :=
  nonzero owner approveFromZero <|
  nonzero spender approveToZero <|
  .writeAmount (allowanceNum owner spender) lo hi <|
  .ask emitCall [[.lit approvalName, owner, spender], [lo, hi]] next

private def yesOutline : Outline := .returns [.lit 1]

private def transferOutline : Outline :=
  .gas <| .param 1 (2 ^ 251) 0 <| .amountParam 2 1 <| .last 3 <| .ask infoCall [] <|
  moveOutline 1 (.told 0 0 2) (.word 0) (.word 1) (.word 2) yesOutline

private def approveOutline : Outline :=
  .gas <| .param 1 (2 ^ 251) 0 <| .amountParam 2 1 <| .last 3 <| .ask infoCall [] <|
  allowOutline (.told 0 0 2) (.word 0) (.word 1) (.word 2) yesOutline

private def transferFromOutline : Outline :=
  .gas <| .param 1 (2 ^ 251) 0 <| .param 2 (2 ^ 251) 1 <| .amountParam 3 2 <| .last 4 <| .ask infoCall [] <|
  .readAmount 1 (allowanceNum (.word 0) (.told 0 0 2)) <|
  .isMax (.told 1 0 0) (.told 2 0 0) (moveOutline 3 (.word 0) (.word 1) (.word 2) (.word 3) yesOutline) <|
  .subtract (.told 1 0 0) (.told 2 0 0) (.word 2) (.word 3) notAllowed fun lo hi =>
  allowOutline (.word 0) (.told 0 0 2) lo hi <|
  moveOutline 6 (.word 0) (.word 1) (.word 2) (.word 3) yesOutline

/-! ## The kernel compares them with all paths -/

/-- Enough steps for the longest path of the three. -/
private def steps : Nat := 6000

private theorem transfer_covers : transferOutline.covers transferCode steps = true := by decide +kernel

private theorem approve_covers : approveOutline.covers approveCode steps = true := by decide +kernel

private theorem transferFrom_covers : transferFromOutline.covers transferFromCode steps = true := by decide +kernel

private theorem transferFromCamel_covers : transferFromOutline.covers transferFromCamelCode steps = true := by
  decide +kernel

/-! ## The outlines are the summaries -/

variable {C : Scene}

private theorem word_of {n : Nat} (small : n < HairyCairoSpec.PRIME) : IsWord C (.lit n) n := .lit small

private theorem balance_cell {n : Num} {w : Nat} (h : IsWord C n w) :
    IsWord C (balanceNum n) (balanceCell (hashes C.air) w) := .base (.hash (word_of (by decide)) h)

private theorem allowance_cell {n m : Num} {w v : Nat} (h : IsWord C n w) (h' : IsWord C m v) :
    IsWord C (allowanceNum n m) (allowanceCell (hashes C.air) w v) := .base (.hash (.hash (word_of (by decide)) h) h')

private theorem matches_yes {k : Nat} : Matches C k yesOutline yes := by
  show yes = _
  rw [words_cons (word_of (n := 1) (by decide)) words_nil]; rfl

private theorem matches_move {k : Nat} {s r lo hi : Num} {sender recipient n : Nat} (is : IsWord C s sender)
    (is' : IsWord C r recipient) (amount : IsAmount C lo hi n) {next : Outline} {goOn : Behaviour}
    (h : Matches C (k + 9) next goOn) :
    Matches C k (moveOutline k s r lo hi next) (move (hashes C.air) sender recipient n goOn) :=
  matches_nonzero is (by decide) <|
  matches_nonzero is' (by decide) <|
  matches_readAmount (balance_cell is) address_room fun _ mine =>
  matches_subtract mine amount (by decide) fun _ _ _ less =>
  matches_writeAmount (balance_cell is) address_room less <|
  matches_readAmount (balance_cell is') address_room fun _ theirs =>
  matches_add theirs amount (by decide) fun _ _ _ more =>
  matches_writeAmount (balance_cell is') address_room more <|
  matches_emit (words_cons (word_of (by decide)) (words_cons is (words_cons is' words_nil)))
    (words_cons amount.low_word (words_cons amount.high_word words_nil)) h

private theorem matches_allow {k : Nat} {o s lo hi : Num} {owner spender n : Nat} (is : IsWord C o owner)
    (is' : IsWord C s spender) (amount : IsAmount C lo hi n) {next : Outline} {goOn : Behaviour}
    (h : Matches C (k + 3) next goOn) :
    Matches C k (allowOutline o s lo hi next) (allow (hashes C.air) owner spender n goOn) :=
  matches_nonzero is (by decide) <|
  matches_nonzero is' (by decide) <|
  matches_writeAmount (allowance_cell is is') address_room amount <|
  matches_emit (words_cons (word_of (by decide)) (words_cons is (words_cons is' words_nil)))
    (words_cons amount.low_word (words_cons amount.high_word words_nil)) h

private theorem transfer_matches (C : Scene) (words : List HairyCairoSpec.Calls.Word) (cd : C.Calldata words) :
    Matches C 0 transferOutline (transfer (hashes C.air) words) :=
  ⟨_, rfl, matches_param cd (j := 0) (by decide) (Nat.zero_le _) fun le _ =>
    matches_amountParam cd (by decide) le fun _ le amount =>
    matches_last cd le <| matches_caller <| matches_move .told .word amount matches_yes⟩

private theorem approve_matches (C : Scene) (words : List HairyCairoSpec.Calls.Word) (cd : C.Calldata words) :
    Matches C 0 approveOutline (approve (hashes C.air) words) :=
  ⟨_, rfl, matches_param cd (j := 0) (by decide) (Nat.zero_le _) fun le _ =>
    matches_amountParam cd (by decide) le fun _ le amount =>
    matches_last cd le <| matches_caller <| matches_allow .told .word amount matches_yes⟩

private theorem transferFrom_matches (C : Scene) (words : List HairyCairoSpec.Calls.Word) (cd : C.Calldata words) :
    Matches C 0 transferFromOutline (transferFrom (hashes C.air) words) :=
  ⟨_, rfl, matches_param cd (j := 0) (by decide) (Nat.zero_le _) fun le _ =>
    matches_param cd (by decide) le fun le _ =>
    matches_amountParam cd (by decide) le fun _ le amount =>
    matches_last cd le <| matches_caller <|
    matches_readAmount (allowance_cell .word .told) address_room fun _ allowance =>
    matches_isMax allowance (matches_move .word .word amount matches_yes) <|
    matches_subtract allowance amount (by decide) fun _ _ _ less =>
    matches_allow .word .told less <| matches_move .word .word amount matches_yes⟩

/-! ## The theorems -/

/-- **Every path of `transfer` of the original Sierra runs the summary.** -/
theorem transfer_original {J : Join} (reads : J.reads transferCode = true) :
    Original J transferCode.entry (Follows transfer) := .of_outline reads transfer_covers transfer_matches

/-- **Every path of `approve` of the original Sierra runs the summary.** -/
theorem approve_original {J : Join} (reads : J.reads approveCode = true) :
    Original J approveCode.entry (Follows approve) := .of_outline reads approve_covers approve_matches

/-- **Every path of `transfer_from` of the original Sierra runs the summary.** -/
theorem transferFrom_original {J : Join} (reads : J.reads transferFromCode = true) :
    Original J transferFromCode.entry (Follows transferFrom) := .of_outline reads transferFrom_covers transferFrom_matches

/-- **Every path of `transferFrom` of the original Sierra runs the summary of `transfer_from`.** -/
theorem transferFromCamel_original {J : Join} (reads : J.reads transferFromCamelCode = true) :
    Original J transferFromCamelCode.entry (Follows transferFrom) :=
  .of_outline reads transferFromCamel_covers transferFrom_matches

/-- `selector!("transfer")`. -/
def transferSelector : Nat := 0x83afd3f4caedc6eebf44246fe54e38c95e3179a5ec9ea81740eca5b482d12e
/-- `selector!("approve")`. -/
def approveSelector : Nat := 0x219209e083275171774dab1df80982e9df2096516f06319c5c6d71ae0a8480c
/-- `selector!("transfer_from")`. -/
def transferFromSelector : Nat := 0x3704ffe8fba161be0e994951751a5033b1462b918ff785c0a636be718dfdb68
/-- `selector!("transferFrom")`. -/
def transferFromCamelSelector : Nat := 0x41b033f4a31df8067c24d1e9b550a2ce75fd4a29e1147af9752174f0e6cb20

variable {x : Optimized} {old new : Sierra} {c : Casm} {cert : Cert} {doors : Doors}

/-- **The CASM of every accepted class does what `Erc20.transfer` says.** `new` is any program that `accept` accepted for the
original, and the original itself is one. Nothing here looks at `new`. -/
theorem transfer_answers (h : x.Valid old new c cert) (reads : x.join.reads transferCode = true)
    (leads : x.leads cert doors transferSelector transferCode.entry = true) :
    x.Answers c cert doors transferSelector (Follows transfer) := h.answers leads (transfer_original reads)

/-- **The CASM of every accepted class does what `Erc20.approve` says.** -/
theorem approve_answers (h : x.Valid old new c cert) (reads : x.join.reads approveCode = true)
    (leads : x.leads cert doors approveSelector approveCode.entry = true) :
    x.Answers c cert doors approveSelector (Follows approve) := h.answers leads (approve_original reads)

/-- **The CASM of every accepted class does what `Erc20.transferFrom` says.** -/
theorem transferFrom_answers (h : x.Valid old new c cert) (reads : x.join.reads transferFromCode = true)
    (leads : x.leads cert doors transferFromSelector transferFromCode.entry = true) :
    x.Answers c cert doors transferFromSelector (Follows transferFrom) := h.answers leads (transferFrom_original reads)

/-- **The same for the selector `transferFrom`.** -/
theorem transferFromCamel_answers (h : x.Valid old new c cert) (reads : x.join.reads transferFromCamelCode = true)
    (leads : x.leads cert doors transferFromCamelSelector transferFromCamelCode.entry = true) :
    x.Answers c cert doors transferFromCamelSelector (Follows transferFrom) :=
  h.answers leads (transferFromCamel_original reads)

/-- **An example of a consequence.** `transfer` writes nothing but balances, in the CASM of every accepted class. The step
from the summary needs nothing from the compiler. -/
theorem transfer_writes_balances (h : x.Valid old new c cert) (reads : x.join.reads transferCode = true)
    (leads : x.leads cert doors transferSelector transferCode.entry = true) :
    x.Answers c cert doors transferSelector fun H call =>
      ∀ e ∈ call.exchanges, ∀ a v, e.request = .write a v → BalanceCell H a :=
  (transfer_answers h reads leads).mono fun _ _ _ => transfer_writes

/-- **An example with a premise about the hash.** `approve` writes no balance of the accounts in `people`, if their cells are
different, and the caller and the spender are among them. -/
theorem approve_spares (h : x.Valid old new c cert) (reads : x.join.reads approveCode = true)
    (leads : x.leads cert doors approveSelector approveCode.entry = true) (people : List HairyCairoSpec.Calls.Word) :
    x.Answers c cert doors approveSelector fun H call => Apart H people → (∀ who, call.caller = some who → who ∈ people) →
      (∀ who rest, call.calldata = who :: rest → who ∈ people) → ∀ e ∈ call.exchanges, ∀ a v, e.request = .write a v →
      ∀ who ∈ people, a ≠ balanceCell H who ∧ a ≠ balanceCell H who + 1 :=
  (approve_answers h reads leads).mono fun _ _ _ => approve_spares_balances

/-! ## The literals and outlines of other classes, for tests -/

/-- Do all paths of these literals run the summaries? `tools/check_openzeppelin.lean` asks this about broken classes. -/
def coveredBy (name : String) (P : Excerpt) : Bool := match name with
  | "transfer" => transferOutline.covers P steps
  | "approve" => approveOutline.covers P steps
  | _ => transferFromOutline.covers P steps

/-- The number of paths, or nothing if there is a path that the explorer cannot follow to its end. -/
def pathsOf (P : Excerpt) : Option Nat := (P.paths steps (entryArgs P.start.2.length)).map (·.length)

end HairyCairoChecker.Improve.OpenZeppelin
