import HairyCairoSpec.Contract.BytePaths
import HairyCairoSpec.Contract.ByteMetadata

/-!
# Interpreting the metadata wrappers and storage initializer

Lower each statement of the parsed constructor, initializer and getter paths
to a small instruction set. Each operation is selected by its receiver and
method. ByteArray writes use the actual arguments in the program. The storage
codec, ownership initialization, minting and ABI checks have the semantics
of the reference model. `BytePaths` checks the component declarations and
the text of those helpers separately.

The equality below concerns this fragment of the source. Proving that a
compiler implements it for every execution is a separate obligation.
-/

namespace HairyCairoSpec.Contract.Metadata.Source

open HairyCairoSpec.Cairo
open HairyCairoSpec.Calls
open HairyCairoSpec.Calls.Behaviour (require write emit panic)

/-- Operations of the metadata wrappers and initializer. -/
inductive Step where
  /-- A call to the component or field named by the receiver. -/
  | invoke (target method : String) (args : List String)
  /-- A read in tail position. -/
  | read (field : String)
  /-- The mixin returns the result of a metadata method. -/
  | forward (name : String)
  deriving DecidableEq, Repr

private def argName : Ex → Option String
  | .path [x] => some x
  | _ => none

private def operation : Stmt → Option Step
  | .expr (.method (.field (.path [self]) target) "read" [] false) false =>
    if self = me then some (.read target) else none
  | .expr (.method (.field (.path [self]) target) name args false) true => do
    guard (self = me)
    return .invoke target name (← args.mapM argName)
  | .expr (.call ["ERC20Metadata", name] [.val (.path [self])] false) false =>
    if self = me then some (.forward name) else none
  | _ => none

private def body (p : Elab.Project) (site : Site) : Option (List Step) := do
  let .fn _ (some (.read statements)) ← actual p site | none
  statements.mapM operation

/-- Parsed calls before the two getters are inlined. -/
structure Script where
  /-- The preset constructor. -/
  deploy : List Step
  /-- The ERC20 component initializer. -/
  init : List Step
  /-- Mixin `name`. -/
  mixName : List Step
  /-- Mixin `symbol`. -/
  mixSymbol : List Step
  /-- Component `name`. -/
  readName : List Step
  /-- Component `symbol`. -/
  readSymbol : List Step
  deriving DecidableEq, Repr

/-- A single unsupported operation prevents lowering the entire script. -/
def lower (p : Elab.Project) : Option Script := do
  return ⟨← body p (preset constructor), ← body p (token "InternalImpl" initialise),
    ← body p (token "ERC20Mixin" (delegate "name")), ← body p (token "ERC20Mixin" (delegate "symbol")),
    ← body p (token "ERC20Metadata" (fieldRead "name")), ← body p (token "ERC20Metadata" (fieldRead "symbol"))⟩

/-- The exact operations to which the model comparison applies. -/
def standard : Script :=
  ⟨[.invoke "ownable" "initializer" ["owner"], .invoke "erc20" "initializer" ["name", "symbol"],
    .invoke "erc20" "mint" ["recipient", "fixed_supply"]],
   [.invoke "ERC20_name" "write" ["name"], .invoke "ERC20_symbol" "write" ["symbol"]],
   [.forward "name"], [.forward "symbol"], [.read "ERC20_name"], [.read "ERC20_symbol"]⟩

private def base (f : Layout) : String → Option Felt
  | "ERC20_name" => some f.name
  | "ERC20_symbol" => some f.symbol
  | _ => none

private def argument (name symbol : Bytes.Words) : String → Option Bytes.Words
  | "name" => some name
  | "symbol" => some symbol
  | _ => none

/-- Evaluate initializer writes left-to-right, retaining all cells even
when a later field might overwrite one. -/
def stores (f : Layout) (name symbol : Bytes.Words) : List Step → Option (List Bytes.Cell)
  | [] => some []
  | .invoke target "write" [value] :: rest => do
    let k ← base f target
    let v ← argument name symbol value
    return Bytes.field f.pages k v ++ (← stores f name symbol rest)
  | _ => none

private def ownership (f : Layout) (p : Args) (next : Behaviour) : Behaviour :=
  require (p.owner ≠ 0) (text "New owner is the zero address") <|
  write f.pendingOwner.val 0 <|
  Behaviour.read f.owner.val fun previous =>
    require (previous < 2 ^ 251) (text "Non ContractAddress") <|
    write f.owner.val p.owner.val <|
    emit [f.changed.val, previous, p.owner.val] [] next

private def sequence (f : Layout) (p : Args) (init : List Step) : List Step → Option Behaviour
  | [] => some (.stop (.returned []))
  | .invoke "ownable" "initializer" ["owner"] :: rest =>
    (sequence f p init rest).map (ownership f p)
  | .invoke "erc20" "initializer" [x, y] :: rest => do
    let name ← argument p.name p.symbol x
    let symbol ← argument p.name p.symbol y
    let journal ← stores f name symbol init
    return writeAll journal (← sequence f p init rest)
  | [.invoke "erc20" "mint" ["recipient", "fixed_supply"]] => some (Metadata.mint f p)
  | _ => none

/-- The wrapper decodes first. The body then determines the order and
arguments of the component operations. -/
def Script.install (s : Script) (f : Layout) (input : List Felt) : Option Behaviour :=
  match parse input with
  | .rejected why => some (panic why)
  | .accepted p =>
    if p.name.size < 2 ^ 32 ∧ p.symbol.size < 2 ^ 32 then sequence f p s.init s.deploy
    else none

/-- Resolve both the forwarding call and the returned storage field. -/
def Script.query (s : Script) (name : String) (f : Layout) (m : Bytes.Memory)
    (input : List Felt) : Option Behaviour := do
  let route ← match name with
    | "name" => some s.mixName
    | "symbol" => some s.mixSymbol
    | _ => none
  let [.forward target] := route | none
  let getter ← match target with
    | "name" => some s.readName
    | "symbol" => some s.readSymbol
    | _ => none
  let [.read field] := getter | none
  return Metadata.getter f.pages (← base f field) m input

/-- Exact initialization journal for any two arrays. -/
theorem standard_stores (f : Layout) (p : Args) : stores f p.name p.symbol standard.init = some (contents f p) := by
  change some (Bytes.field f.pages f.name p.name ++ (Bytes.field f.pages f.symbol p.symbol ++ [])) = _
  rw [List.append_nil]
  rfl

/-- The reference behaviour is obtained from the actual statement order,
with the ownership and mint operations interpreted as above. -/
theorem standard_install (f : Layout) (input : List Felt) :
    standard.install f input = Metadata.constructor f input := by
  unfold Script.install Metadata.constructor
  cases parse input with
  | rejected _ => rfl
  | accepted p =>
    dsimp only
    split
    · have h := standard_stores f p
      change Option.map (ownership f p) ((stores f p.name p.symbol standard.init).bind
        (fun journal => some (writeAll journal (Metadata.mint f p)))) = _
      rw [h]
      rfl
    · rfl

/-- The two getter paths return the corresponding field under arbitrary
initial storage, including malformed lengths and payloads. -/
theorem standard_queries (f : Layout) (m : Bytes.Memory) (input : List Felt) :
    standard.query "name" f m input = some (Metadata.getter f.pages f.name m input) ∧
    standard.query "symbol" f m input = some (Metadata.getter f.pages f.symbol m input) :=
  ⟨rfl, rfl⟩

/-- The exact files parse as the expected components and lower to a script. -/
def Derived (files : List (List String × ByteArray)) (s : Script) : Prop :=
  ∃ p, Routed files p ∧ lower p = some s

/-- Equality for all inputs and all initial storage, including every failure
covered by the model. -/
structure Implements (s : Script) : Prop where
  /-- Deployment with arbitrary arguments. -/
  install : ∀ f input, s.install f input = Metadata.constructor f input
  /-- The name path. -/
  name : ∀ f m input, s.query "name" f m input = some (Metadata.getter f.pages f.name m input)
  /-- The symbol path. -/
  symbol : ∀ f m input, s.query "symbol" f m input = some (Metadata.getter f.pages f.symbol m input)

/-- Check both the source declarations and their actual lowering. -/
def derive (files : List (List String × ByteArray)) :
    Except String {s : Script // Derived files s ∧ Implements s} := do
  let ⟨p, routes⟩ ← check files
  match found : lower p with
  | none => throw "OBL-BYTE-ROUTE: unsupported operation"
  | some s =>
    if same : s = standard then
      return ⟨s, ⟨p, routes, found⟩, by
        rw [same]
        exact ⟨standard_install, fun f m input => (standard_queries f m input).1,
          fun f m input => (standard_queries f m input).2⟩⟩
    throw "OBL-BYTE-ROUTE: different operations"

end HairyCairoSpec.Contract.Metadata.Source
