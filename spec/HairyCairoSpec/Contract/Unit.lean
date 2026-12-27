import HairyCairoSpec.Contract.Project

/-!
# From the declarations of a contract to its entry points

`contract` collects what a contract declares: types, constants, storage, events and functions, and the same for each of
its components. A component keeps surroundings of its own, so that a name in its text has the meaning of its module. Its
storage variables have the addresses that they would have in the contract, because `#[substorage(v0)]` adds nothing to
them, and its events have the selector of the variant of the contract in front unless that variant is `#[flat]`.

An impl that a component asks for, as `impl Hooks: HooksTrait<TContractState>`, is the only one for this trait that the
contract has in scope. If there is none or a second one, a use of it is refused.

Every declaration is checked against closed lists before anything is read from it. Trusted specification; see
docs/spec/24-source-to-sierra.md, section 24.8, and docs/adr/0079-components-from-source.md.
-/

namespace HairyCairoSpec.Contract.Elab

open HairyCairoSpec.Cairo hiding M
open HairyCairoSpec.Cairo.Elab

/-- An entry point of the source. -/
structure Entry where
  /-- The name. -/
  name : String
  /-- It is the constructor. -/
  make : Bool
  /-- The selector. -/
  selector : Felt
  /-- What it does, or why the reader does not know. -/
  act : Except Refusal Act

/-- A contract as the reader sees it. -/
structure Contract where
  /-- The name of its module. -/
  name : String
  /-- Its pure functions. -/
  program : Program
  /-- The entry points that its functions and its components give. -/
  entries : List Entry
  /-- Components that the reader does not know, with the reasons. They can add entry points that are not listed. -/
  unread : List (String × Refusal)

/-- Keeps the members that have a result while the others are not there. -/
def prune {α β : Type} (f : List α → α → Except Refusal β) : Nat → List α → List (α × β)
  | 0, _ => []
  | n + 1, xs =>
    let ys := xs.filterMap fun x => match f xs x with | .ok y => some (x, y) | .error _ => none
    if ys.length = xs.length then ys else prune f n (ys.map (·.1))

/-- Attributes of a declared type for the elaborator. Traits that the reader does not need are left out. -/
def derived (as : List Tag) : Except Refusal (List Attr) := do
  unless as.all (·.name = ["derive"]) do throw (.unsupported "an attribute on a type")
  let names := (as.flatMap (·.args)).filter (· ∉ [["Serde"], ["starknet", "Store"], ["Debug"], ["Hash"], ["Destruct"]])
  let plain ← names.mapM fun | [x] => pure x | xs => throw (.unsupported s!"`derive({shown xs})`")
  return [⟨"derive", plain⟩]

/-- A member of a type for the elaborator. -/
def memberType (visible : List String) (g : Globals) (name : String) (tags : List Tag) (isEnum : Bool)
    (members : List (String × Option TyC)) : Except Refusal TypeDecl := do
  let (d, _) ← (do
    let ms ← members.mapM fun (x, t) => return (x, ← t.mapM (plainType visible 60))
    typeDecl g name (← liftM (derived tags)) isEnum ms : M TypeDecl).run {}
  return d

/-! ## Imports -/

/-- Names with a meaning in the fragment that a file has to import, with their paths. No other path can give such a
name, and no contract can declare it. -/
def known : List (List String) :=
  ["Map", "StoragePathEntry", "StoragePointerReadAccess", "StoragePointerWriteAccess", "StorageMapReadAccess",
    "StorageMapWriteAccess"].map (["starknet", "storage", ·]) ++
  ["Zero", "Bounded"].map (["core", "num", "traits", ·]) ++ infoFns.map (["starknet", ·.1])

/-- The names of `known`. -/
def knownNames : List String := known.filterMap (·.getLast?)

/-- An import of the name `x` that the reader can go on with. A name with a meaning in the fragment has to come from its
own path. Any other name has no meaning here, so whoever uses it is refused, or it is a declaration of the project that
the reader looks up. A trait brings methods into scope. It cannot take the place of a method that the reader knows: the
reader asks for the trait of that method in scope too, and Cairo refuses a call that two traits fit. `nearby` are the
names that the file gives to a contract through `super`. -/
def importOk (nearby : List String) (x : String) (path : List String) : Bool :=
  x ∉ reserved && (x ∉ knownNames || path ∈ known) &&
    (x ≠ "ContractAddress" || path ∈ [["starknet", "ContractAddress"], ["core", "starknet", "ContractAddress"]]) &&
    (if path.head? = some "super" then path = ["super", x] && x ∈ nearby else x ∉ nearby)

/-- Imports of the corelib that the elaborator knows. -/
def coreImports (is : List ItemC) : List String := (uses is).flatMap fun (x, path) =>
  if path.getLast? ≠ some x then [] else
  if path ∈ [["core", "num", "traits", "Zero"], ["core", "num", "traits", "Bounded"]] then [x]
  else match (imports [.use path]).run {} with | .ok (xs, _) => xs | .error _ => []

/-! ## Attributes

An attribute can remove a declaration, as `#[cfg(..)]` does, or add others. So each place has a closed list, and
any other attribute there refuses the contract. -/

/-- Which functions of an impl are entry points. -/
inductive Exposure where
  /-- None. -/
  | hidden
  /-- Those with an attribute of their own. -/
  | marked
  /-- All of them. -/
  | all

/-- What the attributes of an impl say. Without `#[abi(..)]` the plugin does not look inside. -/
def exposure (as : List Tag) : Option Exposure :=
  match as.filter (· ≠ ⟨["generate_trait"], [], false⟩) with
  | [] => some .hidden
  | [⟨["abi"], [["per_item"]], false⟩] => some .marked
  | [⟨["abi"], [["embed_v0"]], false⟩] => some .all
  | _ => none

/-- The attributes that make an entry point or change its wrapper. -/
def entryTags : List (List String) := [["constructor"], ["external"], ["l1_handler"], ["raw_output"]]

/-- Refuses an attribute that is not in the list of its place. -/
def onlyTags (known : List (List String)) (as : List Tag) (place : String) : Except Refusal Unit :=
  match as.find? (·.name ∉ known) with
  | some a => throw (.unsupported s!"attribute `{shown a.name}` on {place}")
  | none => pure ()

/-- Refuses a type of a module with an attribute that the reader does not know. The other cases are none of its work. -/
def checkType (i : ItemC) : Except Refusal Unit := do
  let inner (as : List Tag) := onlyTags [["key"], ["substorage"], ["flat"], ["nested"], ["rename"], ["serde"], ["default"]] as
  match i with
  | .struct as _ x ms _ =>
      unless x = "Storage" ∧ as = [⟨["storage"], [], false⟩] do onlyTags [["derive"]] as s!"struct `{x}`"
      for m in ms do inner m.tags s!"member `{m.name}`"
  | .enum as _ x vs _ =>
      onlyTags (if x = "Event" then [["derive"], ["event"]] else [["derive"]]) as s!"enum `{x}`"
      for (as, y, _) in vs do inner as s!"variant `{y}`"
  | _ => pure ()

/-- Refuses a constant, or a module with constants, with an attribute. Nothing else in such a module is ever used. -/
def checkConst : ItemC → Except Refusal Unit
  | .const as _ x _ _ => onlyTags [] as s!"constant `{x}`"
  | .mod as _ x is => do
      onlyTags [] as s!"module `{x}`"
      for i in is do
        if let .const as _ y _ _ := i then onlyTags [] as s!"constant `{x}::{y}`"
  | _ => pure ()

/-- The functions of an impl or a trait. -/
def fnsOf (ps : List Part) : List (Head × Option Body) := ps.filterMap fun | .fn h b => some (h, b) | .const .. => none

/-- The trait of an impl stands in the project. -/
def inProject (p : Project) (m : Home) (t : TyC) : Bool := match t with
  | .path xs _ _ => match p.resolve 40 m xs with | .ok (_, .trait ..) => true | _ => false
  | _ => false

/-- Refuses an impl whose functions the reader could mistake for others. Each has `self` first, except in an impl of a
trait of the project, which can have others that nobody calls here. -/
def checkFns (p : Project) (m : Home) (state : TyC → Bool) (x : String) (t : TyC) (ps : List Part) : Except Refusal Unit := do
  for (h, b) in fnsOf ps do
    if b.isNone then throw (.invalid s!"function `{h.name}` of impl `{x}` without a body")
    unless h.name ≠ "emit" && ((h.params.head?).any (isSelf state) || inProject p m t) do
      throw (.unsupported s!"function `{h.name}` of impl `{x}`")

/-- Refuses an item of a contract that could change what the reader says about the others. -/
def checkItem (p : Project) (m : Home) (i : ItemC) : Except Refusal Unit := do
  match i with
  | .fn h _ => onlyTags (["inline"] :: entryTags) h.tags s!"function `{h.name}`"
  | .impl as _ x gs t ps =>
      for (h, _) in fnsOf ps do onlyTags (["inline"] :: entryTags) h.tags s!"function `{h.name}`"
      match exposure as with
      | none => throw (.unsupported s!"an attribute of impl `{x}`")
      | some .hidden =>
          if (fnsOf ps).any fun (h, _) => h.tags.any (·.name ∈ entryTags) then
            throw (.unsupported s!"an entry point without `#[abi(per_item)]` on its impl `{x}`")
      | some _ => unless gs.1.isEmpty do throw (.unsupported s!"generic impl `{x}` with entry points")
      checkFns p m ownState x t ps
  | .alias as _ x _ =>
      unless as = [] ∨ as = [⟨["abi"], [["embed_v0"]], false⟩] do throw (.unsupported s!"an attribute of impl `{x}`")
  | .use as _ _ => onlyTags [] as "`use`"
  | .trait .. => throw (.unsupported "a trait inside a contract")
  | .file .. => throw (.unsupported "a module inside a contract")
  | .struct .. | .enum .. | .const .. | .mod .. | .component .. => pure ()

/-- `checkItem` for a component. Its impls belong to a trait that the compiler makes, to an interface that a contract
can embed, or to a trait of the project. -/
def checkPart (p : Project) (m : Home) (state : TyC → Bool) (i : ItemC) : Except Refusal Unit := do
  match i with
  | .fn h _ => onlyTags [["inline"]] h.tags s!"function `{h.name}`"
  | .impl as _ x _ t ps =>
      for (h, _) in fnsOf ps do onlyTags [["inline"]] h.tags s!"function `{h.name}`"
      match as with
      | [⟨["generate_trait"], [], false⟩] | [⟨["embeddable_as"], [[_]], false⟩] => pure ()
      | [] => unless inProject p m t do throw (.unsupported s!"the trait of impl `{x}`")
      | _ => throw (.unsupported s!"an attribute of impl `{x}`")
      checkFns p m state x t ps
  | .trait as _ x _ ps =>
      onlyTags [] as s!"trait `{x}`"
      for (h, _) in fnsOf ps do onlyTags [["inline"]] h.tags s!"function `{h.name}`"
  | .use as _ _ => onlyTags [] as "`use`"
  | .alias .. => throw (.unsupported "an impl alias inside a component")
  | .component .. => throw (.unsupported "a component inside a component")
  | .file .. => throw (.unsupported "a module inside a component")
  | .struct .. | .enum .. | .const .. | .mod .. => pure ()

/-- Refuses names of a module that have two meanings, or one that the reader does not know. -/
def checkNames (nearby : List String) (is : List ItemC) : Except Refusal Unit := do
  for (x, path) in uses is do
    unless importOk nearby x path do throw (.unsupported s!"`use {shown path}`")
  unless decide (declaredNames is ++ imported is).Nodup do throw (.invalid "a name declared twice")
  for x in declaredNames is do
    if x ∈ reserved ++ knownNames then throw (.unsupported s!"a declaration of `{x}`")

/-- The checks for what a contract can use of its own file: interfaces, and types that it imports. -/
def checkFile (f : FileC) (is : List ItemC) : Except Refusal Unit := do
  for i in f do
    match i with
    | .trait as _ x _ ps =>
        if as.any (·.name = ["starknet", "interface"]) then
          unless as = [⟨["starknet", "interface"], [], false⟩] do throw (.unsupported s!"an attribute of trait `{x}`")
          for (h, b) in fnsOf ps do
            onlyTags [] h.tags s!"function `{h.name}`"
            if b.isSome then throw (.unsupported "a default implementation in an interface")
    | .struct _ _ x _ _ | .enum _ _ x _ _ => if x ∈ imported is then checkType i
    | _ => pure ()
  unless decide (declaredNames f).Nodup do throw (.invalid "a name declared twice in the file")
  for x in declaredNames f do
    if x ∈ reserved ++ knownNames then throw (.unsupported s!"a declaration of `{x}`")

/-- A function whose own attributes make it an entry point, or a reason against it. -/
def marked (h : Head) (b : Body) : Option (Bool × Option String × Head × Body) :=
  match h.tags with
  | [⟨["constructor"], [], _⟩] => some (true, none, h, b)
  | [⟨["external"], [["v0"]], _⟩] => some (false, none, h, b)
  | as => if as.any (·.name ∈ entryTags) then some (false, some "attributes of this entry point", h, b) else none

/-- The functions of an impl that is embedded as a whole. -/
def embedded (ps : List Part) : List (Bool × Option String × Head × Body) := (fnsOf ps).filterMap fun (h, b) =>
  b.map fun b => (false, if h.tags.isEmpty then none else some "attributes of this entry point", h, b)

/-- The functions of a contract that are entry points: whether it is the constructor, and a reason against it. -/
def entryFunctions (is : List ItemC) : List (Bool × Option String × Head × Body) := is.flatMap fun
  | .fn h b => (marked h b).toList
  | .impl as _ _ _ _ ps => match exposure as with
      | some .all => embedded ps
      | some .marked => (fnsOf ps).filterMap fun (h, b) => b.bind (marked h)
      | some .hidden | none => []
  | _ => []

/-! ## Constants, storage and events -/

/-- The value of a constant: a literal, or another constant. -/
def constant (p : Project) (g : Globals) : Nat → Home → TyC → Ex → Except Refusal (Expr × T)
  | 0, _, _, _ => throw (.unsupported "a constant that is too deep")
  | n + 1, m, t, e => do
      let known ← match e with
        | .num _ | .chars _ | .flag _ | .un "-" (.num _) => pure none
        | .path xs => match ← p.resolve 40 m xs with
            | (m, .const [] _ _ t e) => some <$> constant p g n m t e
            | _ => throw (.unsupported s!"constant `{shown xs}`")
        | _ => throw (.unsupported "a constant that is no literal")
      let read (final : Bool) : M (Expr × T) := do
        let t ← typed g [] t
        let (e, s) ← match known with
          | some r => pure r
          | none => expr 9 { globals := g, final, out := .unit, vars := [], depth := 0 } e
        same s t
        return (e, t)
      let (_, s) ← (read false).run {}
      return (← (read true).run { sub := s.sub }).1

/-- The constants of a module by the paths that its text uses: its own ones, and those of modules inside it. One that
the reader cannot evaluate is left out, so its use is refused. -/
def constsOf (p : Project) (g : Globals) (m : Home) (is : List ItemC) : List (List String × Expr × T) :=
  let own (m : Home) (front : List String) (is : List ItemC) := is.filterMap fun
    | .const _ _ x t e => (constant p g 9 m t e).toOption.map fun (e, t) => (front ++ [x], e, t)
    | _ => none
  own m [] is ++ is.flatMap fun | .mod _ _ x is => own (x :: m) [x] is | _ => []

/-- The types of the keys and of the value of a storage variable. Maps can be nested. -/
def mapped (visible : List String) : Nat → TyC → List TyC × TyC
  | n + 1, .path xs [k, v] trail =>
      if xs = ["starknet", "storage", "Map"] ∨ xs = ["Map"] ∧ "Map" ∈ visible then
        let (ks, t) := mapped visible n v
        (k :: ks, t)
      else ([], .path xs [k, v] trail)
  | _, t => ([], t)

/-- The type that a module names, if the reader knows it. -/
def typeOf (g : Globals) (visible : List String) (t : TyC) : Option T :=
  match (typed g visible t).run {} with | .ok (t, _) => some t | .error _ => none

/-- The members of the storage struct of a module. -/
def storageMembers (is : List ItemC) : Except Refusal (List Member) := do
  let [vars] := is.filterMap fun | .struct as _ _ ms _ => if tagged as ["storage"] then some ms else none | _ => none
    | throw (.unsupported "a module without exactly one storage struct")
  unless decide ((vars.map (·.name)).Nodup) do throw (.invalid "a storage variable twice")
  return vars

/-- Storage variables with the types of their keys and of their value. -/
def storageOf (g : Globals) (visible : List String) (vars : List Member) : List (String × List T × T) :=
  vars.filterMap fun m => do
    guard m.tags.isEmpty
    let (ks, t) := mapped visible 9 m.ty
    return (m.name, ← ks.mapM (typeOf g visible), ← typeOf g visible t)

/-- The variants of the enum of events. -/
def variantsOf (is : List ItemC) : List (List Tag × String × Option TyC) := is.flatMap fun
  | .enum as _ "Event" vs _ => if tagged as ["event"] then vs else []
  | _ => []

/-- The events of a module, behind these variants. The structs stand in `structs`. -/
def eventsOf (g : Globals) (visible : List String) (front : List String) (is structs : List ItemC) : List EventDecl :=
  let structs := structs.filterMap fun
    | .struct as _ x ms _ => if as.any fun a => a.name = ["derive"] && ["starknet", "Event"] ∈ a.args then some (x, ms) else none
    | _ => none
  (variantsOf is).filterMap fun (tags, y, t) => do
    guard tags.isEmpty
    let some (.path [x] [] _) := t | none
    let ms ← structs.lookup x
    let fields ← ms.mapM fun m => do
      guard (m.tags.all (· = ⟨["key"], [], false⟩))
      return (!m.tags.isEmpty, m.name, ← typeOf g visible m.ty)
    guard (decide ((fields.map (·.2.1)).Nodup))
    return ⟨front ++ [y], x, fields⟩

/-- Functions of a module that another one there can call with `self`. The trait of a `#[generate_trait]` impl is always
in scope, and another one if the module imports it. -/
def helpers (home : Nat) (m : Home) (is : List ItemC) : List Helper := is.flatMap fun
  | .fn h b => if h.params.head?.any (·.name = me) then [⟨.path [h.name], m.reverse ++ [h.name], home, h, b⟩] else []
  | .impl as _ x _ (.path xs _ _) ps => (fnsOf ps).flatMap fun (h, b) => match b with
      | none => []
      | some b =>
        let calls := Call.path [x, h.name] ::
          if tagged as ["generate_trait"] ∨ xs.getLast?.any (· ∈ imported is) then [.method none h.name] else []
        if h.params.head?.any (·.name = me) then calls.map (⟨·, m.reverse ++ [x, h.name], home, h, b⟩) else []
  | _ => []

/-! ## Components -/

/-- A component of a contract. -/
structure Component where
  /-- The storage member. -/
  storage : String
  /-- The variants in front of its events. -/
  front : List String
  /-- Its module. -/
  home : Home
  /-- The declarations of the module. -/
  items : List ItemC

/-- The state of a component: `ComponentState<T>`. -/
def partState : TyC → Bool
  | .path ["ComponentState"] [.path [_] [] _] _ => true
  | _ => false

/-- The same for the text of another module. The trait of the impl fixes which component it is. -/
def guestState : TyC → Bool
  | .path xs [.path [_] [] _] _ => xs.getLast? = some "ComponentState"
  | _ => false

/-- The module of a component. -/
def componentAt (p : Project) (m : Home) (path : List String) : Except Refusal (Home × List ItemC) := do
  match ← p.resolve 40 m path with
  | (up, .mod [⟨["starknet", "component"], [], false⟩] _ x is) => return (x :: up, is)
  | _ => throw (.unsupported s!"`{shown path}`, which is no component")

/-- **The component that `component!(path: a, storage: b, event: c);` adds.** The storage of the contract must have it
as `#[substorage(v0)] b: a::Storage`, and the enum of events as `c: a::Event`, with `#[flat]` or without. -/
def component (p : Project) (m : Home) (vars : List Member) (variants : List (List Tag × String × Option TyC)) :
    List (String × List String) → Except Refusal Component
  | [("path", path), ("storage", [s]), ("event", [e])] => do
      let (home, items) ← componentAt p m path
      let is_ (t : TyC) (last : String) : Except Refusal Unit := match t with
        | .path xs [] _ => do
            unless xs.getLast? = some last && (← componentAt p m xs.dropLast).1 = home do
              throw (.unsupported s!"another type than `{shown (path ++ [last])}`")
        | _ => throw (.unsupported "a type of a component")
      let some v := vars.find? (·.name = s) | throw (.invalid s!"no storage member `{s}`")
      unless v.tags = [⟨["substorage"], [["v0"]], false⟩] do throw (.unsupported s!"attributes of member `{s}`")
      is_ v.ty "Storage"
      let some (tags, _, some t) := variants.find? (·.2.1 = e) | throw (.invalid s!"no event `{e}`")
      is_ t "Event"
      let front ← match tags with
        | [] => pure [e]
        | [⟨["flat"], [], false⟩] => pure []
        | _ => throw (.unsupported s!"attributes of variant `{e}`")
      checkNames [] items
      for i in items do checkPart p home partState i; checkType i; checkConst i
      let _ ← storageMembers items
      return ⟨s, front, home, items⟩
  | _ => throw (.unsupported "the arguments of `component!`")

/-- The trait of an impl. -/
def traitOf (p : Project) (m : Home) (t : TyC) : Option (Home × String × List Part) := match t with
  | .path xs _ _ => match p.resolve 40 m xs with
      | .ok (m, .trait [] _ x _ ps) => some (m, x, ps)
      | _ => none
  | _ => none

/-- The impls in the scope of a module: its own ones, and those that it imports or gives another name. -/
def implsIn (p : Project) (m : Home) (is : List ItemC) : List Found :=
  let one (path : List String) : List Found := (p.resolve 40 m path).toOption.toList
  let found := is.flatMap fun
    | i@(.impl ..) => [(m, i)]
    | .use _ _ u => (leavesOf [] u).flatMap (one ·.2)
    | .alias _ _ _ (.path xs _ _) => one xs
    | _ => []
  found.filter (·.2 matches .impl ..)

/-- An impl that a component asks for by a name, and the one that it gets. -/
structure Bound where
  /-- The name in the component. -/
  name : String
  /-- The members of the trait. -/
  asked : List Part
  /-- The module of the impl. -/
  home : Home
  /-- Its members. -/
  given : List Part

/-- **The impls that a component gets from a contract.** Cairo looks for them where the contract names the component. It
refuses a choice between two, so the only one that is found here is the one. The trait has to stand in the component, and
the functions of the impl there or in the contract, because only the names of these two modules are checked. A name that asks
for two traits, and an impl with conditions of its own, are left out. -/
def bounds (p : Project) (m : Home) (is : List ItemC) (c : Component) : List Bound :=
  let asked := c.items.flatMap fun
    | .impl _ _ _ gs _ _ => gs.1.filterMap fun
        | .impl (some x) t => (traitOf p c.home t).map (x, ·)
        | _ => none
    | _ => []
  let names := (asked.map (·.1)).eraseDups.filter (· ∉ declaredNames c.items ++ imported c.items ++ reserved ++ knownNames)
  names.filterMap fun x => do
    let traits : List (Home × String) := (asked.filter (·.1 = x)).map fun a => (a.2.1, a.2.2.1)
    let [key] := traits.eraseDups | none
    guard (key.1 = c.home)
    let (_, _, ps) ← asked.lookup x
    let around := implsIn p m is ++ c.items.filterMap fun | i@(.impl ..) => some (c.home, i) | _ => none
    let fits := around.filter fun
      | (m, .impl _ _ _ _ t _) => (traitOf p m t).any fun a => a.1 = key.1 && a.2.1 = key.2
      | _ => false
    let names : List (Home × String) := (fits.map fun (m, i) => (m, nameOf i)).eraseDups
    let [_] := names | none
    let (home, .impl [] _ _ gs (.path _ ts _) given) ← fits.head? | none
    let types ← gs.1.mapM fun | .type y => some y | .impl .. => none
    guard (ts.all fun | .path [y] [] _ => y ∈ types || y = "ContractState" && home = m | _ => false)
    guard ((fnsOf given).all fun (h, b) => h.tags.all (·.name = ["inline"]) && b.isSome && home ∈ [m, c.home])
    return ⟨x, ps, home, given⟩

/-- The surroundings of a text about the state of a component. It stands in the component if `here`, and else in the
contract `m`. -/
def partEnv (p : Project) (hash : String → Nat) (first : List TypeDecl) (m : Home) (is : List ItemC) (c : Component)
    (here : Bool) (home : Nat) (bound : List (Bound × Nat)) : Env :=
  let scope (m : Home) (is : List ItemC) : Globals × List String :=
    let g : Globals := { types := first, imports := coreImports is }
    ({ g with consts := constsOf p g m is }, imported is ++ declaredNames is)
  let (g, visible) := scope m is
  let (inner, names) := scope c.home c.items
  let given := bound.flatMap fun (b, there) => (fnsOf b.asked).filterMap fun (h, default) =>
    let id (m : Home) := m.reverse ++ [b.name, h.name]
    match (fnsOf b.given).find? (·.1.name = h.name) with
    | some (h, some body) => some ⟨.path [b.name, h.name], id b.home, there, h, body⟩
    | some (_, none) => none
    | none => default.map (⟨.path [b.name, h.name], id c.home, home, h, ·⟩)
  let values := bound.flatMap fun (b, _) => b.asked.filterMap fun
    | .const x t e => do
        let (m, t, e) ← match b.given.findSome? fun | .const y t e => if x = y then some (t, e) else none | _ => none with
          | some (t, some e) => some (b.home, t, e)
          | some (_, none) => none
          | none => e.map (c.home, t, ·)
        let r ← (constant p g 9 m t e).toOption
        return ([b.name, x], r)
    | _ => none
  { own := isSelf (if here then partState else guestState), faces := [], visible, hash, components := [],
    globals := if here then { g with consts := g.consts ++ values } else g,
    storage := storageOf inner names ((storageMembers c.items).toOption.getD []),
    events := if here then eventsOf g visible c.front is is else [],
    helpers := if here then helpers home m is ++ given else [],
    info := infoFns.map (·.1) |>.filter (· ∈ imported is) }

/-- The impl of a component that `impl X = a::Y<ContractState>;` names, with the position of the component. The answer has the name of the impl. `Y` is the
name of the impl, or the one that `#[embeddable_as(Y)]` gives it. -/
def aliased (p : Project) (m : Home) (cs : List Component) (embed : Bool) : TyC → Except Refusal (Nat × String × List Part)
  | .path xs [.path ["ContractState"] [] _] _ => do
      let (home, items) ← componentAt p m xs.dropLast
      let some k := cs.findIdx? (·.home = home) | throw (.unsupported s!"`{shown xs}`, whose component is not known")
      let y := xs.getLastD ""
      let some (x, ps) := items.findSome? fun
          | .impl as _ x _ _ ps =>
              if (if embed then as = [⟨["embeddable_as"], [[y]], false⟩] else x = y ∧ as = [⟨["generate_trait"], [], false⟩])
              then some (x, ps) else none
          | _ => none
        | throw (.unsupported s!"impl `{shown xs}`")
      return (k, x, ps)
  | _ => throw (.unsupported "an impl alias with other arguments than `ContractState`")

/-! ## Contracts -/

/-- **A contract of a project.** Its file is the module `at_`, and `which` names it if there are several. -/
def contract (hash : String → Nat) (p : Project) (at_ : List String) (which : Option String) (fuel : Nat) :
    Except Refusal Contract := do
  let some f := p.lookup at_ | throw (.unsupported "a project without the file of the contract")
  let found := f.filterMap fun
    | .mod as _ x is =>
        if as.any (·.name = ["starknet", "contract"]) && which.getD x = x then some (as, x, is) else none
    | _ => none
  let [(as, name, is)] := found | throw (.unsupported "a file where the contract is not named, or is not there")
  unless as = [⟨["starknet", "contract"], [], false⟩] do throw (.unsupported "attributes of the contract")
  let m : Home := name :: at_.reverse
  checkFile f is
  for i in is do checkItem p m i; checkType i; checkConst i
  checkNames (declaredNames f ++ (faces f).flatMap fun i => [i.name ++ "Dispatcher", i.name ++ "DispatcherTrait"]) is
  let visible := imported is ++ declaredNames is
  let fs := (faces f).filter fun i => i.name ++ "Dispatcher" ∈ visible
  let first := addressDecl :: fs.map fun i => dispatcher i.name
  -- Structs and enums of the module that the pure fragment has.
  let types := is.filterMap fun
    | .struct as _ x ms _ => if tagged as ["storage"] then none
        else some (x, as, false, ms.map fun m => (m.name, some m.ty))
    | .enum as _ x vs _ => if as.any (·.name = ["event"]) then none
        else some (x, as, true, vs.map fun (_, y, t) => (y, t))
    | _ => none
  let imports := coreImports is
  let shells (xs : List (String × List Tag × Bool × List (String × Option TyC))) : Globals :=
    { types := first ++ xs.map fun (x, _, isEnum, _) => ⟨x, isEnum, [], false⟩, imports }
  let types := prune (fun xs (x, as, isEnum, ms) => do
    let d ← memberType visible (shells xs) x as isEnum ms
    -- A type that contains itself has no core type.
    let c : Ctx := { globals := shells xs, final := true, out := .unit, vars := [], depth := 0 }
    for m in d.members do let _ ← (ty c m.2).run {}
    if d.members.any fun m => m.2 matches .user _ then throw (.unsupported "a type inside a type")
    return d) (types.length + 1) types
  let g : Globals := { types := first ++ types.map (·.2), imports }
  let g := { g with consts := constsOf p g m is }
  -- Pure functions of the module.
  let free := is.filterMap fun
    | .fn h (.read b) => if h.tags.all (·.name = ["inline"]) && h.params.all fun m => m.name ≠ me && m.tags.isEmpty then
        some (h, b) else none
    | _ => none
  let signature (h : Head) : Except Refusal FnSig := do
    let (s, _) ← (do
      nameable h.name
      let params ← h.params.mapM fun p => do nameable p.name; return (p.how, p.name, ← typed g visible p.ty)
      unless decide ((h.params.map (·.name)).Nodup) do invalid "a parameter name twice"
      return ⟨h.name, params, ← match h.out with | none => pure T.unit | some t => typed g visible t⟩ : M FnSig).run {}
    return s
  let signed := free.filterMap fun (h, b) => match signature h with | .ok s => some (s, b) | .error _ => none
  let fns := prune (fun xs (s, b) => function { g with fns := xs.map (·.1) } s b fuel) (signed.length + 1) signed
  let ds := fns.map (·.2)
  let program : Program := ds.zipIdx.map fun (d, k) => { d with site := Program.cyclic ds k }
  unless program.check do throw (.mismatch "the core program is ill-typed")
  let g := { g with fns := fns.map (·.1.1) }
  let vars ← storageMembers is
  let structs := is ++ f.filter fun | .struct _ _ x _ _ => x ∈ imported is | _ => false
  -- Components. One that the reader does not know leaves the rest as it is.
  let read := is.filterMap fun
    | .component args _ => some (shown ((args.lookup "path").getD []), component p m vars (variantsOf is) args)
    | _ => none
  let cs := read.filterMap (·.2.toOption)
  unless decide ((cs.map (·.home)).Nodup) do throw (.unsupported "a component twice")
  let aliases := is.filterMap fun | .alias as _ x t => some (x, aliased p m cs (!as.isEmpty) t, !as.isEmpty) | _ => none
  let methods := aliases.flatMap fun
    | (_, .ok (k, x, _), _) => match cs[k]? with
        | some c => (helpers (k + 1) c.home c.items).filterMap fun h =>
            if h.call = .path [x, h.head.name] && h.id = c.home.reverse ++ [x, h.head.name] then
              some { h with call := .method (some c.storage) h.head.name } else none
        | none => []
    | _ => []
  let v : Env := { own := isSelf ownState, globals := g, faces := fs, visible, storage := storageOf g visible vars,
                   events := eventsOf g visible [] is structs, helpers := helpers 0 m is ++ methods,
                   components := cs.map (·.storage), hash, info := infoFns.map (·.1) |>.filter (· ∈ imported is) }
  -- The surroundings: the contract, then the components, then the text of the contract about each component.
  let units := v :: (cs.zipIdx.map fun (c, k) => partEnv p hash [addressDecl] c.home c.items c true (k + 1)
      ((bounds p m is c).map fun b => (b, if b.home = c.home then k + 1 else 1 + cs.length + k))) ++
    cs.map fun c => partEnv p hash [addressDecl] m is c false 0 []
  let own := (entryFunctions is).map (0, ·)
  let others := aliases.flatMap fun | (_, .ok (k, _, ps), true) => (embedded ps).map (k + 1, ·) | _ => []
  let entries : List Entry := (own ++ others).map fun (home, make, bad, h, b) =>
    ({ name := h.name, make, selector := v.word h.name,
       act := match bad, units[home]? with
         | some e, _ => .error (.unsupported e)
         | none, none => .error (.mismatch "no surroundings")
         | none, some u => if make && h.name ≠ "constructor" then .error (.invalid "the name of the constructor")
           else entry units u h b fuel } : Entry)
  let given : List (Bool × String) := entries.map fun e => (e.make, e.name)
  unless decide given.Nodup do throw (.invalid "two entry points with one name")
  let unread := read.filterMap (fun | (x, .error e) => some (x, e) | _ => none) ++
    aliases.filterMap fun | (x, .error e, true) => some (x, e) | _ => none
  return ⟨name, program, entries, unread⟩

end HairyCairoSpec.Contract.Elab
