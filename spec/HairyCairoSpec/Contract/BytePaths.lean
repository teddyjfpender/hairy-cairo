import HairyCairoSpec.Contract.Reader

/-!
# Exact source paths used by the metadata model

The preset calls two initializers and mints. Each getter forwards from
the mixin to a field read. Check the tokens of all ten parsed declarations,
plus component, storage, hook, event and error declarations. The reader
keeps the original tokens when it cannot parse a body. Such a body cannot
pass this check.
-/

namespace HairyCairoSpec.Contract.Metadata.Source

open HairyCairoSpec.Cairo

private def simple (ty : String) : TyC := .path [ty] [] false

private def variableArg (name ty : String) : Member := ⟨[], false, .val, name, simple ty⟩

private def state : TyC := .path ["ComponentState"] [simple "TContractState"] false

private def invoke (target name : String) (args : List String) : Stmt :=
  .expr (.method (.field (.path [me]) target) name (args.map fun a => .path [a]) false) true

/-- The signature and three ordered calls of the preset. -/
def constructor : Part :=
  .fn ⟨[⟨["constructor"], [], false⟩], false, "constructor",
    [⟨[], false, .ref, me, simple "ContractState"⟩, variableArg "name" "ByteArray",
     variableArg "symbol" "ByteArray", variableArg "fixed_supply" "u256",
     variableArg "recipient" "ContractAddress", variableArg "owner" "ContractAddress"], true, none⟩
    (some (.read [invoke "ownable" "initializer" ["owner"], invoke "erc20" "initializer" ["name", "symbol"],
      invoke "erc20" "mint" ["recipient", "fixed_supply"]]))

/-- The component writes the two arguments in order. -/
def initialise : Part :=
  .fn ⟨[], false, "initializer", [⟨[], false, .ref, me, state⟩,
    variableArg "name" "ByteArray", variableArg "symbol" "ByteArray"], true, none⟩
    (some (.read [invoke "ERC20_name" "write" ["name"], invoke "ERC20_symbol" "write" ["symbol"]]))

private def getter (name : String) (result : Ex) : Part :=
  .fn ⟨[], false, name, [⟨[], false, .val, me, .snap state⟩], false, some (simple "ByteArray")⟩
    (some (.read [.expr result false]))

/-- The mixin delegates the getter to the metadata implementation. -/
def delegate (name : String) : Part := getter name (.call ["ERC20Metadata", name] [.val (.path [me])] false)

/-- Reading the field corresponding to a particular metadata getter. -/
def fieldRead (name : String) : Part := getter name (.method (.field (.path [me]) ("ERC20_" ++ name)) "read" [] false)

/-- A function is taken from one named impl, or directly from the preset. -/
structure Site where
  /-- Path of the file containing its module. -/
  file : List String
  /-- Parent module. -/
  parent : String
  /-- The impl, absent for the constructor. -/
  impl : Option String
  /-- The expected function. -/
  method : Part

/-- Site of the preset constructor. -/
def preset (method : Part) : Site :=
  ⟨["openzeppelin_presets", "erc20"], "ERC20Upgradeable", none, method⟩

/-- Site within an implementation of the ERC20 component. -/
def token (owner : String) (method : Part) : Site :=
  ⟨["openzeppelin_token", "erc20", "erc20"], "ERC20Component", some owner, method⟩

private def stateArg : Member := ⟨[], false, .ref, me, state⟩

private def varExpr (s : String) : Ex := .path [s]

private def zero : Ex := .call ["Zero", "zero"] [] false

private def checked (who reason : String) : Stmt :=
  .expr (.call ["assert"] [.val (.un "!" (.method (varExpr who) "is_zero" [] false)),
    .val (.path ["Errors", reason])] false) true

private def applyToSelf (method : String) (args : List Ex) : Stmt :=
  .expr (.method (varExpr me) method args false) true

private def storage (name : String) (method : String) (args : List Ex) : Ex :=
  .method (.field (varExpr me) name) method args false

private def internal (name : String) (params : List Member) (trail : Bool) (body : List Stmt) : Part :=
  .fn ⟨[], false, name, stateArg :: params, trail, none⟩ (some (.read body))

/-- Ownership initialization with the nonzero check. -/
def ownerInit : Part :=
  internal "initializer" [variableArg "owner" "ContractAddress"] false
    [checked "owner" "ZERO_ADDRESS_OWNER", applyToSelf "_transfer_ownership" [varExpr "owner"]]

/-- Reset pending ownership, update and emit. -/
def transferOwner : Part :=
  internal "_transfer_ownership" [variableArg "new_owner" "ContractAddress"] true
    [.expr (storage "Ownable_pending_owner" "write" [zero]) true,
     .typed (.bind false "previous_owner") (.name "ContractAddress" [] false) (storage "Ownable_owner" "read" []),
     invoke "Ownable_owner" "write" ["new_owner"],
     applyToSelf "emit" [.struct "OwnershipTransferred" [.short "previous_owner", .short "new_owner"] false]]

/-- The zero-sender update used by minting. -/
def mintWrapper : Part :=
  internal "mint" [variableArg "recipient" "ContractAddress", variableArg "amount" "u256"] true
    [checked "recipient" "MINT_TO_ZERO", applyToSelf "update" [zero, varExpr "recipient", varExpr "amount"]]

private def hook (name : String) : Stmt :=
  .expr (.call ["Hooks", name] [.ref (varExpr me), .val (varExpr "from"), .val (varExpr "to"),
    .val (varExpr "amount")] false) true

private def amount (op what : String) : Ex := .bin op (varExpr what) (varExpr "amount")

private def supply (op : String) : List Stmt :=
  [.bind (.bind false "total_supply") (storage "ERC20_total_supply" "read" []),
   .expr (storage "ERC20_total_supply" "write" [amount op "total_supply"]) true]

private def side (who : String) (yes no : List Stmt) : Stmt :=
  .expr (.ite (.test (.paren (.bin "==" (varExpr who) (varExpr "zero_address")))) yes (.block no)) false

/-- Both branches of both balance changes, with the surrounding hooks. -/
def update : Part :=
  internal "update" [variableArg "from" "ContractAddress", variableArg "to" "ContractAddress",
    variableArg "amount" "u256"] true
    [hook "before_update", .bind (.bind false "zero_address") zero,
     side "from" (supply "+")
       [.bind (.bind false "from_balance") (storage "ERC20_balances" "read" [varExpr "from"]),
        .expr (.call ["assert"] [.val (amount ">=" "from_balance"),
          .val (.path ["Errors", "INSUFFICIENT_BALANCE"])] false) true,
        .expr (storage "ERC20_balances" "write" [varExpr "from", amount "-" "from_balance"]) true],
     side "to" (supply "-")
       [.bind (.bind false "to_balance") (storage "ERC20_balances" "read" [varExpr "to"]),
        .expr (storage "ERC20_balances" "write" [varExpr "to", amount "+" "to_balance"]) true],
     applyToSelf "emit" [.struct "Transfer" [.short "from", .short "to", .full "value" (varExpr "amount")] false],
     hook "after_update"]

/-- Site in the ownership implementation. -/
def owner (method : Part) : Site :=
  ⟨["openzeppelin_access", "ownable", "ownable"], "OwnableComponent", some "InternalImpl", method⟩

/-- The preset, both initializer paths, the mint and the two getter paths. -/
def routes : List Site :=
  [preset constructor, token "InternalImpl" initialise,
    token "ERC20Mixin" (delegate "name"), token "ERC20Mixin" (delegate "symbol"),
    token "ERC20Metadata" (fieldRead "name"), token "ERC20Metadata" (fieldRead "symbol"),
    owner ownerInit, owner transferOwner, token "InternalImpl" mintWrapper, token "InternalImpl" update]

private def moduleBody (p : Elab.Project) (path : List String) (parent : String) : Option FileC := do
  let rows ← p.lookup path
  let found := rows.filterMap fun
    | .mod _ _ x rows => if x = parent then some rows else none
    | _ => none
  let [items] := found | none
  return items

private def member (name : String) (ty : TyC) (tags : List Tag := []) : Member :=
  ⟨tags, true, .val, name, ty⟩

private def component (name storage : String) : ItemC :=
  .component [("path", [name ++ "Component"]), ("storage", [storage]), ("event", [name ++ "Event"])] false

private def aliasOf (name what : String) : ItemC :=
  .alias [] false (name ++ "InternalImpl") (.path [name ++ "Component", what] [simple "ContractState"] false)

private def sub (storage name : String) : Member :=
  member storage (.path [name ++ "Component", "Storage"] [] false) [⟨["substorage"], [["v0"]], false⟩]

private def store (fields : List Member) : ItemC := .struct [⟨["storage"], [], false⟩] true "Storage" fields true

private def presetItems : FileC :=
  [.use [] false (.one ["openzeppelin_access", "ownable", "OwnableComponent"] none),
   .use [] false (.group ["openzeppelin_token", "erc20"]
     [.one ["DefaultConfig"] none, .one ["ERC20Component"] none, .one ["ERC20HooksEmptyImpl"] none] false),
   component "Ownable" "ownable", component "ERC20" "erc20",
   aliasOf "Ownable" "InternalImpl", aliasOf "ERC20" "InternalImpl",
   .alias [⟨["abi"], [["embed_v0"]], false⟩] false "ERC20MixinImpl"
     (.path ["ERC20Component", "ERC20MixinImpl"] [simple "ContractState"] false),
   store [sub "ownable" "Ownable", sub "erc20" "ERC20", sub "upgradeable" "Upgradeable"],
   .enum [⟨["event"], [], false⟩, ⟨["derive"], [["Drop"], ["starknet", "Event"]], false⟩] false "Event"
     (["Ownable", "ERC20", "Upgradeable"].map fun name =>
       ([⟨["flat"], [], false⟩], name ++ "Event", some (.path [name ++ "Component", "Event"] [] false))) true]

private def event (name : String) (keys : List String) (data : List Member) : ItemC :=
  .struct [⟨["derive"], [["Drop"], ["Debug"], ["PartialEq"], ["starknet", "Event"]], false⟩] true name
    ((keys.map fun key => member key (simple "ContractAddress") [⟨["key"], [], false⟩]) ++ data) true

private def ownableItems : FileC :=
  [store [member "Ownable_owner" (simple "ContractAddress"), member "Ownable_pending_owner" (simple "ContractAddress")],
   event "OwnershipTransferred" ["previous_owner", "new_owner"] []]

private def defaults : List Part :=
  ["before_update", "after_update"].map fun name =>
    internal name [variableArg "from" "ContractAddress", variableArg "recipient" "ContractAddress",
      variableArg "amount" "u256"] true []

private def tokenItems : FileC :=
  let addr := simple "ContractAddress"
  let amounts := fun key => TyC.path ["Map"] [key, simple "u256"] false
  [store [member "ERC20_name" (simple "ByteArray"), member "ERC20_symbol" (simple "ByteArray"),
     member "ERC20_total_supply" (simple "u256"), member "ERC20_balances" (amounts addr),
     member "ERC20_allowances" (amounts (.tuple [addr, addr] false))],
   event "Transfer" ["from", "to"] [member "value" (simple "u256")],
   .trait [] true "ERC20HooksTrait" ([.type "TContractState"], false) defaults]

private def emptyHooks : ItemC :=
  .impl [] true "ERC20HooksEmptyImpl" ([.type "TContractState"], false)
    (.path ["ERC20Component", "ERC20HooksTrait"] [simple "TContractState"] false) []

private def reason (name text : String) : ItemC :=
  .const [] true name (simple "felt252") (.chars ("'" ++ text ++ "'"))

private def required (items : FileC) (x : ItemC) : Bool :=
  match x.toks with
  | some ts => (items.filter fun i => i.toks == some ts).length == 1
  | none => false

private def checkItems (p : Elab.Project) (s : Site) (items errors : FileC) : Bool :=
  match moduleBody p s.file s.parent with
  | none => false
  | some found =>
    items.all (required found) && (errors.isEmpty ||
      (moduleBody [(s.file, found)] s.file "Errors").any fun body => errors.all (required body))

/-- Check the literal component declarations, internal aliases, storage,
event layouts, two panic constants, empty hook implementation and defaults. -/
def wired (p : Elab.Project) : Bool :=
  checkItems p (preset constructor) presetItems [] &&
  checkItems p (owner ownerInit) ownableItems [reason "ZERO_ADDRESS_OWNER" "New owner is the zero address"] &&
  checkItems p (token "InternalImpl" mintWrapper) tokenItems [reason "MINT_TO_ZERO" "ERC20: mint to 0"] &&
  (p.lookup (token "InternalImpl" mintWrapper).file).any fun items => required items emptyHooks

private def candidates (p : Elab.Project) (s : Site) : Option (List Part) := do
  let items ← moduleBody p s.file s.parent
  match s.impl with
  | none => return items.filterMap fun
      | .fn h b => some (.fn h (some b))
      | _ => none
  | some name =>
    let found := items.filterMap fun
      | .impl _ _ x _ _ parts => if x = name then some parts else none
      | _ => none
    let [parts] := found | none
    return parts

private def functionName : Part → Option String
  | .fn h _ => some h.name
  | _ => none

/-- A single function with that name, with an actual parsed body. -/
def actual (p : Elab.Project) (s : Site) : Option Part := do
  let parts ← candidates p s
  let [f] := parts.filter (fun f => functionName f == functionName s.method) | none
  match f with
  | .fn _ (some (.read _)) => return f
  | _ => none

/-- Exactly the expected signature and body at this site. -/
def Matches (p : Elab.Project) (s : Site) : Prop :=
  ∃ f ts, actual p s = some f ∧ f.toks = some ts ∧ s.method.toks = some ts

private def matchesAt (p : Elab.Project) (s : Site) : Bool :=
  match actual p s, s.method.toks with
  | some f, some ts => f.toks == some ts
  | _, _ => false

private theorem at_sound {p : Elab.Project} {s : Site} (h : matchesAt p s = true) : Matches p s := by
  unfold matchesAt at h
  split at h
  · next f ts found same => exact ⟨f, ts, found, beq_iff_eq.mp h, same⟩
  · cases h

/-- Every expected method can be located in the syntax trees of the actual files. -/
def Routed (files : List (List String × ByteArray)) (p : Elab.Project) : Prop :=
  (files.map Prod.fst).Nodup ∧ (∃ n, readFiles files = .ok (p, n)) ∧
    wired p = true ∧ ∀ s ∈ routes, Matches p s

/-- Validate every required declaration of the parsed project. -/
def accepts (p : Elab.Project) : Bool := wired p && routes.all (matchesAt p)

/-- Check the source route without consulting the source file hashes. -/
def check (files : List (List String × ByteArray)) : Except String {p : Elab.Project // Routed files p} :=
  match read : readFiles files with
  | .error _ => .error "OBL-BYTE-ROUTE: source syntax"
  | .ok (p, n) =>
    if h : (files.map Prod.fst).Nodup ∧ accepts p = true then
      .ok ⟨p, by
        simp only [accepts, Bool.and_eq_true] at h
        exact ⟨h.1, ⟨n, read⟩, h.2.1, fun s mem => at_sound (List.all_eq_true.mp h.2.2 s mem)⟩⟩
    else .error "OBL-BYTE-ROUTE: constructor or component methods differ"

private def checkConstructor (args : String) : Bool :=
  let body := "#[starknet::contract] pub mod ERC20Upgradeable {
    #[constructor] fn constructor(ref self: ContractState, name: ByteArray, symbol: ByteArray,
      fixed_supply: u256, recipient: ContractAddress, owner: ContractAddress,) {
      self.ownable.initializer(owner);
      self.erc20.initializer(" ++ args ++ ");
      self.erc20.mint(recipient, fixed_supply);
    }
  }"
  let s := preset constructor
  match readFiles [(s.file, body.toUTF8)] with
  | .ok (p, _) => matchesAt p s
  | .error _ => false

#guard checkConstructor "name, symbol"
#guard !checkConstructor "symbol, name"
#guard !checkConstructor "name, name"

end HairyCairoSpec.Contract.Metadata.Source
