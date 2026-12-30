import HairyCairoSpec.Contract.BytePaths
import HairyCairoSpec.Contract.ByteMetadata

/-!
# The ownership and mint effects of a preset deployment

The owner transfer clears the pending owner, then reads, writes and emits.
The mint wrapper passes a literal zero as the sender and checks that the
recipient is nonzero. This selects the supply arm of the first conditional
in `update` and the recipient arm of the second. Check the bindings, map key
and addition on those arms. The full declarations, including the unused
arms and the empty hooks, are checked independently by `BytePaths`.
-/

namespace HairyCairoSpec.Contract.Metadata.Source

open HairyCairoSpec.Cairo
open HairyCairoSpec.Calls
open HairyCairoSpec.Calls.Behaviour (require write emit readAmount writeAmount)

/-- The fields accessed by the ownership operation. -/
structure Ownership where
  /-- Cleared before looking up the owner. -/
  clear : String
  /-- The field supplying the previous owner for the event. -/
  read : String
  /-- The field that receives the new owner. -/
  write : String
  deriving DecidableEq, Repr

/-- A scalar storage slot or a map entry. -/
structure Location where
  /-- The storage variable. -/
  field : String
  /-- The formal parameter used as map key, when present. -/
  key : Option String
  deriving DecidableEq, Repr

/-- Guarded positive credits of the mint branch. -/
structure Credits where
  /-- Sender branch destination. -/
  first : Location
  /-- Recipient branch destination. -/
  second : Location
  deriving DecidableEq, Repr

/-- The operations found in the two helper paths. -/
structure Effects where
  /-- Where ownership changes. -/
  owner : Ownership
  /-- Where balances change. -/
  credits : Credits
  deriving DecidableEq, Repr

private def statements (p : Elab.Project) (site : Site) : Option (List Stmt) := do
  let .fn _ (some (.read body)) ← actual p site | none
  return body

private def checkedNonzero (name reason : String) : Stmt → Bool
  | .expr (.call ["assert"] [.val (.un "!" (.method (.path [x]) "is_zero" [] false)),
      .val (.path ["Errors", error])] false) true => x == name && error == reason
  | _ => false

private def ownershipOps (p : Elab.Project) : Option Ownership := do
  let [guard_, .expr (.method (.path [x]) "_transfer_ownership" [.path ["owner"]] false) true] ←
    statements p (owner ownerInit) | none
  guard (checkedNonzero "owner" "ZERO_ADDRESS_OWNER" guard_ && x == me)
  let [clear, readStmt, writeStmt, event] ← statements p (owner transferOwner) | none
  let .expr (.method (.field (.path [a]) slot) "write" [.call ["Zero", "zero"] [] false] false) true := clear | none
  let .typed (.bind false previous) (.name "ContractAddress" [] false)
    (.method (.field (.path [b]) source) "read" [] false) := readStmt | none
  let .expr (.method (.field (.path [c]) dest) "write" [.path ["new_owner"]] false) true := writeStmt | none
  let .expr (.method (.path [d]) "emit" [.struct "OwnershipTransferred"
    [.short old, .short "new_owner"] false] false) true := event | none
  guard (a == me && b == me && c == me && d == me && old == previous)
  return ⟨slot, source, dest⟩

private def mapKey : List Ex → Option (Option String)
  | [] => some none
  | [.path [key]] => some (some key)
  | _ => none

private def increment (arg : String) : Ex → Bool
  | .bin "+" (.path [x]) (.path ["amount"]) => x == arg
  | _ => false

private def readCredit (body : List Stmt) : Option Location := do
  let [.bind (.bind false x) (.method (.field (.path [a]) source) "read" args false),
       .expr (.method (.field (.path [b]) dest) "write" values false) true] := body | none
  let key ← mapKey args
  guard (a == me && b == me && source == dest)
  match key, values with
  | none, [v] => guard (increment x v)
  | some k, [.path [y], v] => guard (k == y && increment x v)
  | _, _ => none
  return ⟨source, key⟩

private def arm (who zero : String) (isZero : Bool) (stmt : Stmt) : Option Location := do
  let .expr (.ite (.test (.paren (.bin "==" (.path [x]) (.path [z])))) yes (.block no)) false := stmt | none
  guard (x == who && z == zero)
  readCredit (if isZero then yes else no)

private def callsHook (which : String) : Stmt → Bool
  | .expr (.call ["Hooks", name] [.ref (.path [x]), .val (.path ["from"]), .val (.path ["to"]),
      .val (.path ["amount"])] false) true => x == me && which == name
  | _ => false

private def mintOps (p : Elab.Project) : Option Credits := do
  let [guard_, .expr (.method (.path [x]) "update" [.call ["Zero", "zero"] [] false,
    .path ["recipient"], .path ["amount"]] false) true] ← statements p (token "InternalImpl" mintWrapper) | none
  guard (x == me && checkedNonzero "recipient" "MINT_TO_ZERO" guard_)
  let [before, .bind (.bind false z) (.call ["Zero", "zero"] [] false), sender, destination, event, after] ←
    statements p (token "InternalImpl" update) | none
  guard (callsHook "before_update" before && callsHook "after_update" after)
  let .expr (.method (.path [y]) "emit" [.struct "Transfer" [.short "from", .short "to",
    .full "value" (.path ["amount"])] false] false) true := event | none
  guard (y == me)
  return ⟨← arm "from" z true sender, ← arm "to" z false destination⟩

/-- Extract operations from all four parsed helper methods. -/
def effects (p : Elab.Project) : Option Effects := do
  return ⟨← ownershipOps p, ← mintOps p⟩

private def ownerSlot (f : Layout) : String → Option Felt
  | "Ownable_pending_owner" => some f.pendingOwner
  | "Ownable_owner" => some f.owner
  | _ => none

/-- Ownership operations in source order. -/
def Ownership.eval (h : Ownership) (f : Layout) (p : Args) (next : Behaviour) : Option Behaviour := do
  let clear ← ownerSlot f h.clear
  let read ← ownerSlot f h.read
  let writeTo ← ownerSlot f h.write
  return require (p.owner ≠ 0) (text "New owner is the zero address") <|
    Behaviour.write clear.val 0 <|
    Behaviour.read read.val fun previous =>
      require (previous < 2 ^ 251) (text "Non ContractAddress") <|
      Behaviour.write writeTo.val p.owner.val <|
      emit [f.changed.val, previous, p.owner.val] [] next

private def address (f : Layout) (p : Args) : Location → Option Nat
  | ⟨"ERC20_total_supply", none⟩ => some f.supply.val
  | ⟨"ERC20_balances", some "to"⟩ => some (Erc20.balanceCell f.maps p.recipient.val)
  | _ => none

/-- Read, check overflow and write both limbs for each selected destination.
If the recipient is zero, neither branch is reached. -/
def Credits.eval (h : Credits) (f : Layout) (p : Args) : Option Behaviour := do
  let first ← address f p h.first
  let second ← address f p h.second
  let add := fun dst (next : Behaviour) => readAmount dst fun old =>
    require (old + p.amount < 2 ^ 256) Erc20.addOverflow <| writeAmount dst (old + p.amount) next
  return require (p.recipient ≠ 0) (text "ERC20: mint to 0") <|
    add first <| add second <|
    emit [Erc20.transferName, 0, p.recipient.val] [p.lo.val, p.hi.val] (.stop (.returned []))

/-- The helper operations expected by the model. -/
def standardEffects : Effects :=
  ⟨⟨"Ownable_pending_owner", "Ownable_owner", "Ownable_owner"⟩,
    ⟨⟨"ERC20_total_supply", none⟩, ⟨"ERC20_balances", some "to"⟩⟩⟩

theorem standard_mint (f : Layout) (p : Args) : standardEffects.credits.eval f p = some (Metadata.mint f p) :=
  rfl

theorem standard_owner (f : Layout) (p : Args) :
    standardEffects.owner.eval f p (writeAll (contents f p) (Metadata.mint f p)) = some (Metadata.initialise f p) :=
  rfl

private def sample (op key : String) : List Stmt :=
  [.bind (.bind false "old") (.method (.field (.path [me]) "ERC20_balances") "read" [.path ["to"]] false),
   .expr (.method (.field (.path [me]) "ERC20_balances") "write"
     [.path [key], .bin op (.path ["old"]) (.path ["amount"])] false) true]

#guard (readCredit (sample "+" "to")) == some ⟨"ERC20_balances", some "to"⟩
#guard (readCredit (sample "-" "to")).isNone
#guard (readCredit (sample "+" "from")).isNone

end HairyCairoSpec.Contract.Metadata.Source
