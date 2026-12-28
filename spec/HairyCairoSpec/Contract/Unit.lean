import HairyCairoSpec.Contract.Elaborate

/-!
# From the declarations of a contract to its entry points

`contract` collects what a contract declares: types, constants, storage, events and functions, and the same for each of
its components. A component keeps surroundings of its own, so that a name in its text has the meaning of its module. Its
storage variables have the addresses that they would have in the contract, because `#[substorage(v0)]` adds nothing to
them, and its events have the selector of the variant of the contract in front unless that variant is `#[flat]`.

An impl that a component asks for, as `impl Hooks: HooksTrait<TContractState>`, has a meaning only if no search can find
another one: the given files have exactly one impl of this trait (`bounds`).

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

/-- The trait is derived. -/
def derives (as : List Tag) (name : List String) : Bool := as.any fun a => a.name = ["derive"] && name ∈ a.args

/-- Refuses a type of a module with an attribute that the reader does not know. The other cases are none of its work. -/
def checkType (i : ItemC) : Except Refusal Unit := do
  let inner (as : List Tag) := onlyTags [["key"], ["substorage"], ["flat"], ["nested"], ["rename"], ["serde"], ["default"]] as
  match i with
  | .struct as _ x ms _ =>
      unless x = "Storage" ∧ as = [⟨["storage"], [], false⟩] do onlyTags [["derive"]] as s!"struct `{x}`"
      for m in ms do inner m.tags s!"member `{m.name}`"
  | .enum as _ x vs _ =>
      if as.any (·.name = ["event"]) && !derives as ["starknet", "Event"] then throw (.invalid "an enum of events without its `derive`")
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

/-- A declaration that the parser cannot read. Nobody can use it, so it only matters whether it can add an entry point or a method. -/
def checkRaw : ItemC → Except Refusal Unit
  | .raw as _ _ kind x _ why => do
      onlyTags (if kind ∈ ["struct", "enum"] then [["derive"]] else if kind = "fn" then [["inline"]] else []) as s!"{kind} `{x}`"
      if kind ∈ ["trait", "impl"] then throw why
  | _ => pure ()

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
  | .raw .. => checkRaw i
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
  | .raw .. => checkRaw i
  | .struct .. | .enum .. | .const .. | .mod .. => pure ()

/-- The checks for the interfaces of a file. -/
def checkFile (f : FileC) : Except Refusal Unit := do
  for i in f do
    match i with
    | .trait as _ x _ ps =>
        if as.any (·.name = ["starknet", "interface"]) then
          unless as = [⟨["starknet", "interface"], [], false⟩] do throw (.unsupported s!"an attribute of trait `{x}`")
          for (h, b) in fnsOf ps do
            onlyTags [] h.tags s!"function `{h.name}`"
            if b.isSome then throw (.unsupported "a default implementation in an interface")
    | _ => pure ()
  unless decide (declaredNames f).Nodup do throw (.invalid "a name declared twice in the file")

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

/-- The value of a constant: a literal, or another constant. Type and value are read in the module where they stand. -/
def constant (p : Project) : Nat → Names → TyC → Ex → Except Refusal (Expr × T)
  | 0, _, _, _ => throw (.unsupported "a constant that is too deep")
  | n + 1, w, t, e => do
      let known ← match e with
        | .num _ | .chars _ | .flag _ | .un "-" (.num _) => pure none
        | .path xs => match ← p.resolve 40 w.scope.home xs with
            | (m, .const [] _ _ t e) => some <$> constant p n ((← p.scope m).names [addressDecl]) t e
            | _ => throw (.unsupported s!"constant `{shown xs}`")
        | _ => throw (.unsupported "a constant that is no literal")
      let read (final : Bool) : M (Expr × T) := do
        let t ← w.typed t
        let (e, s) ← match known with
          | some r => pure r
          | none => w.value { globals := w.globals, final, out := .unit, vars := [], depth := 0 } e
        same s t
        return (e, t)
      let (_, s) ← (read false).run {}
      return (← (read true).run { sub := s.sub }).1

/-- The names of a module with its constants: its own ones, and those of modules inside it, each by the path that its text uses. One that
the reader cannot evaluate stays unknown, so its use is refused. -/
def Names.withConstants (p : Project) (w : Names) : Names :=
  let own (w : Names) (front : List String) := w.scope.items.filterMap fun
    | .const _ _ x t e => (constant p 9 w t e).toOption.map fun (e, t) => (front ++ [x], e, t)
    | _ => none
  let inner := w.scope.items.flatMap fun
    | .mod _ _ x _ => match p.scope (x :: w.scope.home) with
        | .ok s => own (s.names [addressDecl]) [x]
        | .error _ => []
    | _ => []
  { w with globals := { w.globals with consts := own w [] ++ inner } }

/-- The types of the keys and of the value of a storage variable. Maps can be nested. -/
def mapped (w : Names) : Nat → TyC → List TyC × TyC
  | n + 1, .path xs [k, v] trail =>
      if xs = ["starknet", "storage", "Map"] ∨ xs = ["Map"] ∧ "Map" ∈ w.scope.own then
        let (ks, t) := mapped w n v
        (k :: ks, t)
      else ([], .path xs [k, v] trail)
  | _, t => ([], t)

/-- The type that a module names, if the reader knows it. -/
def typeOf (w : Names) (t : TyC) : Option T :=
  match (w.typed t).run {} with | .ok (t, _) => some t | .error _ => none

/-- The members of the storage struct of a module. -/
def storageMembers (is : List ItemC) : Except Refusal (List Member) := do
  let [vars] := is.filterMap fun | .struct as _ _ ms _ => if tagged as ["storage"] then some ms else none | _ => none
    | throw (.unsupported "a module without exactly one storage struct")
  unless decide ((vars.map (·.name)).Nodup) do throw (.invalid "a storage variable twice")
  return vars

/-- Storage variables with the types of their keys and of their value. -/
def storageOf (w : Names) (vars : List Member) : List (String × List T × T) :=
  vars.filterMap fun m => do
    guard m.tags.isEmpty
    let (ks, t) := mapped w 9 m.ty
    return (m.name, ← ks.mapM (typeOf w), ← typeOf w t)

/-- The variants of the enum of events. -/
def variantsOf (is : List ItemC) : List (List Tag × String × Option TyC) := is.flatMap fun
  | .enum as _ "Event" vs _ => if tagged as ["event"] then vs else []
  | _ => []

/-- The events of a module, behind these variants. The types of the fields are read where the struct stands. -/
def eventsOf (p : Project) (w : Names) (front : List String) (types : List TypeDecl) : List EventDecl :=
  (variantsOf w.scope.items).filterMap fun (tags, y, t) => do
    guard tags.isEmpty
    let some (.path [x] [] _) := t | none
    let (m, i) ← (p.resolve 40 w.scope.home [x]).toOption
    let .struct as _ _ ms _ := i | none
    guard (derives as ["starknet", "Event"] && (checkType i).toOption.isSome)
    let s ← (p.scope m).toOption
    let fields ← ms.mapM fun m => do
      guard (m.tags.all (· = ⟨["key"], [], false⟩))
      return (!m.tags.isEmpty, m.name, ← typeOf (s.names types) m.ty)
    guard (decide ((fields.map (·.2.1)).Nodup))
    return ⟨front ++ [y], x, fields⟩

/-- What a body can name besides types, constants and pure functions: events, and functions and impls with `self`. -/
def Names.withOthers (w : Names) (events : List EventDecl) (helpers : List Helper) : Names :=
  { w with others := (if events.isEmpty then [] else ["Event"]) ++ events.map (·.struct) ++
      helpers.filterMap fun h => match h.call with | .path xs => xs.head? | .method .. => none }

/-- The trait that a type names, with its generic parameters and its members. -/
def traitOf (p : Project) (m : Home) (t : TyC) : Option (Home × String × List Generic × List Part) := match t with
  | .path xs _ _ => match p.resolve 40 m xs with
      | .ok (m, .trait [] _ x gs ps) => some (m, x, gs.1, ps)
      | _ => none
  | _ => none

/-- An impl that an impl of a component asks for by a parameter, with a name or without. -/
structure Ask where
  /-- The name. -/
  name : Option String
  /-- The path of the trait, if the parameter has the one shape that is read. -/
  trait : Option (List String)
  /-- The members of the trait. -/
  parts : List Part

/-- **What an impl of a component asks for.** `+HasComponent<T>` says that `T` is the state of the contract. The one other shape that is read
is `X: Trait<T>`, where the trait stands in the component and has the state as its only parameter. Another trait of the
project gets no meaning, so nobody can use its name. A trait of the corelib is refused. -/
def asksOf (p : Project) (m : Home) (gs : List Generic) : Except Refusal (List Ask) := do
  let states := gs.filterMap fun | .impl _ (.path ["HasComponent"] [.path [t] [] _] _) => some t | _ => none
  let found ← gs.mapM fun
    | .type _ | .impl _ (.path ["HasComponent"] [.path [_] [] _] _) => return none
    | .impl x t => match traitOf p m t, t with
        | some (home, y, [.type _], ps), .path _ [.path [s] [] _] _ =>
            return some ⟨x, if home = m && states = [s] then some (home.reverse ++ [y]) else none, ps⟩
        | some (_, _, _, ps), _ => return some ⟨x, none, ps⟩
        | none, _ => throw (.unsupported "an impl with a condition that is not in the project")
  return found.filterMap id

/-- The traits of the impls that an impl asks for. -/
def needsOf (p : Project) (m : Home) (gs : List Generic) : Except Refusal (List (List String)) :=
  return (← asksOf p m gs).filterMap (·.trait)

/-- Functions of a module that another one there can call with `self`. The trait of a `#[generate_trait]` impl is always
in scope, and another one if the module imports it. -/
def helpers (p : Project) (home : Nat) (m : Home) (is : List ItemC) : List Helper := is.flatMap fun
  | .fn h b => if h.params.head?.any (·.name = me) then
      [{ call := .path [h.name], id := m.reverse ++ [h.name], home, head := h, body := b }] else []
  | .impl as _ x gs (.path xs _ _) ps =>
    let needs := if home = 0 && !gs.1.isEmpty then throw (.unsupported s!"generic impl `{x}` of a contract") else needsOf p m gs.1
    (fnsOf ps).flatMap fun (h, b) => match b with
      | none => []
      | some b =>
        let calls := Call.path [x, h.name] ::
          if tagged as ["generate_trait"] ∨ xs.getLast?.any (· ∈ imported is) then [.method none h.name] else []
        if h.params.head?.any (·.name = me) then
          calls.map (⟨·, m.reverse ++ [x, h.name], home, h, b, needs, needs.toOption.getD []⟩) else []
  | _ => []

/-! ## Components -/

/-- A component of a contract. -/
structure Component where
  /-- The storage member. -/
  storage : String
  /-- The variants in front of its events. -/
  front : List String
  /-- Its module. -/
  scope : Scope

/-- The path of its module. -/
abbrev Component.home (c : Component) : Home := c.scope.home

/-- The declarations of its module. -/
abbrev Component.items (c : Component) : List ItemC := c.scope.items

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
      for i in items do checkPart p home partState i; checkType i; checkConst i
      let _ ← storageMembers items
      return ⟨s, front, ← p.scope home⟩
  | _ => throw (.unsupported "the arguments of `component!`")

/-- The impls in the scope of a module: its own ones, and those that it imports or gives another name. -/
def implsIn (p : Project) (m : Home) (is : List ItemC) : List Found :=
  let one (path : List String) : List Found := (p.resolve 40 m path).toOption.toList
  let found := is.flatMap fun
    | i@(.impl ..) => [(m, i)]
    | .use _ _ u => (leavesOf [] u).flatMap (one ·.2)
    | .alias _ _ _ (.path xs _ _) => one xs
    | _ => []
  found.filter (·.2 matches .impl ..)

mutual
/-- A declaration and everything inside it, with the modules where they stand. -/
def within (m : Home) : ItemC → List Found
  | .mod as e x is => (m, .mod as e x is) :: withinAll (x :: m) is
  | i => [(m, i)]
/-- `within` for each of them. -/
def withinAll (m : Home) : List ItemC → List Found
  | [] => []
  | i :: is => within m i ++ withinAll m is
end

/-- Every declaration of the given files. -/
def Project.all (p : Project) : List Found := p.flatMap fun (path, f) => withinAll path.reverse f

/-- An impl that a component asks for, and the one that it gets. -/
structure Bound where
  /-- The path of the trait. -/
  trait : List String
  /-- The names in the component. -/
  names : List String
  /-- The members of the trait. -/
  asked : List Part
  /-- The module of the impl. -/
  home : Home
  /-- Its members. -/
  given : List Part

/-- **The impls that a component gets from a contract**, for the traits that its impls ask for (`asksOf`). Cairo searches again at each call: the parameters
of the caller, the impls of its module and those that it imports, the module of the trait, and the modules of the types among its
arguments. We do not repeat this search. An impl is accepted only if **the given files have no other impl of the trait in any
module**, not even one whose trait cannot be resolved but has the same name, and no other name for it by an alias. Then every
search that finds one finds this one. The contract must have it in scope, or it stands in the component. It has no conditions of its own, and its functions stand in the
component or in the contract, because only these two modules have surroundings. -/
def bounds (p : Project) (m : Home) (is : List ItemC) (c : Component) : List Bound :=
  let asked := c.items.flatMap fun
    | .impl _ _ _ gs _ _ => ((asksOf p c.home gs.1).toOption.getD [])
    | _ => []
  let known := p.all
  (asked.filterMap (·.trait)).eraseDups.filterMap fun key => do
    let ask ← asked.find? (·.trait = some key)
    let fits := known.filter fun
      | (m, .impl _ _ _ _ t _) => match traitOf p m t, t with
          | some (home, x, _), _ => home.reverse ++ [x] = key
          | none, .path xs _ _ => xs.getLast? = key.getLast?
          | none, _ => true
      | _ => false
    let [(home, .impl [] _ y gs (.path _ [.path [t] [] _] _) given)] := fits | none
    guard <| !known.any fun
      | (m, .alias _ _ _ (.path xs _ _)) => match p.resolve 40 m xs with
          | .ok (m, i) => m = home && nameOf i = y
          | .error _ => false
      | _ => false
    guard (home = c.home || (implsIn p m is).any fun (m, i) => m = home && nameOf i = y)
    match gs.1 with
      | [] => guard (t = "ContractState" && home = m)
      | [.type x] => guard (t = x)
      | _ => none
    guard ((fnsOf given).all fun (h, b) => h.tags.all (·.name = ["inline"]) && b.isSome && home ∈ [m, c.home])
    -- A name that asks for something else in another impl of the component is not read.
    let names := (asked.filterMap (·.name)).eraseDups.filter fun x => (asked.filter (·.name = some x)).all (·.trait = some key)
    return ⟨key, names, ask.parts, home, given⟩

/-- The surroundings of a text about the state of a component. It stands in the component if `here`, and else in the
contract. `s` is the scope of that module. -/
def partEnv (p : Project) (hash : String → Nat) (s : Scope) (c : Component) (here : Bool) (home : Nat)
    (bound : List (Bound × Nat)) (grants : List (List String)) : Env :=
  let w := (s.names [addressDecl]).withConstants p
  let given := bound.flatMap fun (b, there) => b.names.flatMap fun name => (fnsOf b.asked).filterMap fun (h, default) =>
    let id (m : Home) := m.reverse ++ [b.trait.getLastD "", h.name]
    match (fnsOf b.given).find? (·.1.name = h.name) with
    | some (h, some body) => some { call := .path [name, h.name], id := id b.home, home := there, head := h, body, needs := .ok [b.trait] }
    | some (_, none) => none
    | none => default.map ({ call := .path [name, h.name], id := id c.home, home, head := h, body := ·, needs := .ok [b.trait] })
  let values := bound.flatMap fun (b, _) => b.names.flatMap fun name => b.asked.filterMap fun
    | .const x t e => do
        let (m, t, e) ← match b.given.findSome? fun | .const y t e => if x = y then some (t, e) else none | _ => none with
          | some (t, some e) => some (b.home, t, e)
          | some (_, none) => none
          | none => e.map (c.home, t, ·)
        let s ← (p.scope m).toOption
        let r ← (constant p 9 (s.names [addressDecl]) t e).toOption
        return ([name, x], r)
    | _ => none
  let events := if here then eventsOf p w c.front [addressDecl] else []
  let helpers := if here then helpers p home s.home s.items ++ given else []
  let w := if here then { w with globals := { w.globals with consts := w.globals.consts ++ values } } else w
  { own := isSelf (if here then partState else guestState), names := w.withOthers events helpers, faces := [], grants,
    outside := throw (.unsupported "an interface in a component"), hash, components := [], events, helpers,
    storage := storageOf (c.scope.names [addressDecl]) ((storageMembers c.items).toOption.getD []) }

/-- The impl of a component that `impl X = a::Y<ContractState>;` names, with the position of the component. The answer has the name of the impl and its parameters. `Y` is the
name of the impl, or the one that `#[embeddable_as(Y)]` gives it. -/
def aliased (p : Project) (m : Home) (cs : List Component) (embed : Bool) : TyC → Except Refusal (Nat × String × List Generic × List Part)
  | .path xs [.path ["ContractState"] [] _] _ => do
      let (home, items) ← componentAt p m xs.dropLast
      let some k := cs.findIdx? (·.home = home) | throw (.unsupported s!"`{shown xs}`, whose component is not known")
      let y := xs.getLastD ""
      let some (x, gs, ps) := items.findSome? fun
          | .impl as _ x gs _ ps =>
              if (if embed then as = [⟨["embeddable_as"], [[y]], false⟩] else x = y ∧ as = [⟨["generate_trait"], [], false⟩])
              then some (x, gs.1, ps) else none
          | _ => none
        | throw (.unsupported s!"impl `{shown xs}`")
      return (k, x, gs, ps)
  | _ => throw (.unsupported "an impl alias with other arguments than `ContractState`")

/-! ## Contracts -/

/-- **A contract of a project.** Its file is the module `at_`, and `which` names it if there are several. -/
def contract (hash : String → Nat) (p : Project) (at_ : List String) (which : Option String) (fuel : Nat) :
    Except Refusal Contract := do
  let some f := p.lookup at_ | throw (.unsupported "a project without the file of the contract")
  if let some why := f.findSome? fun
      | .raw _ _ _ "mod" x _ why => if which.getD x = x then some why else none
      | _ => none then throw why
  let found := f.filterMap fun
    | .mod as _ x is =>
        if as.any (·.name = ["starknet", "contract"]) && which.getD x = x then some (as, x, is) else none
    | _ => none
  let [(as, name, is)] := found | throw (.unsupported "a file where the contract is not named, or is not there")
  unless as = [⟨["starknet", "contract"], [], false⟩] do throw (.unsupported "attributes of the contract")
  p.placed at_
  for (path, _) in p do
    if path.headD "" ∈ meanings then throw (.unsupported s!"a file for package `{path.headD ""}`")
  let m : Home := name :: at_.reverse
  checkFile f
  for i in is do checkItem p m i; checkType i; checkConst i
  let scope ← p.scope m
  -- Cairo looks for an impl of `Hash`, `Store` or `Serde` for a dispatcher also in the module of its interface. If this module
  -- has a declaration that the reader does not know, as an impl of a trait of the corelib, no dispatcher has a meaning.
  let outside := p.scope at_.reverse
  let fs := if outside.toOption.isNone then [] else
    (faces f).filter fun i => (i.name ++ "Dispatcher", ["super", i.name ++ "Dispatcher"]) ∈ uses is
  let first := addressDecl :: fs.map fun i => dispatcher i.name
  -- Structs and enums of the module that the pure fragment has.
  let types := is.filterMap fun
    | .struct as _ x ms _ => if tagged as ["storage"] then none
        else some (x, as, false, ms.map fun m => (m.name, some m.ty))
    | .enum as _ x vs _ => if as.any (·.name = ["event"]) then none
        else some (x, as, true, vs.map fun (_, y, t) => (y, t))
    | _ => none
  let shells (xs : List (String × List Tag × Bool × List (String × Option TyC))) : Names :=
    scope.names (first ++ xs.map fun (x, _, isEnum, _) => ⟨x, isEnum, [], false⟩)
  let types := prune (fun xs (x, as, isEnum, ms) => do
    let (d, _) ← ((shells xs).declare x (← derived as) isEnum ms).run {}
    -- A type that contains itself has no core type.
    let c : Ctx := { globals := (shells xs).globals, final := true, out := .unit, vars := [], depth := 0 }
    for m in d.members do let _ ← (ty c m.2).run {}
    if d.members.any fun m => m.2 matches .user _ then throw (.unsupported "a type inside a type")
    return d) (types.length + 1) types
  let w := (scope.names (first ++ types.map (·.2))).withConstants p
  -- Pure functions of the module.
  let free := is.filterMap fun
    | .fn h b => if h.tags.all (·.name = ["inline"]) && h.params.all fun m => m.name ≠ me && m.tags.isEmpty then
        some (h, b) else none
    | _ => none
  let signature (h : Head) : Except Refusal FnSig := do
    let (s, _) ← (do
      nameable h.name
      let params ← h.params.mapM fun p => do w.variable p.name; return (p.how, p.name, ← w.typed p.ty)
      unless decide ((h.params.map (·.name)).Nodup) do invalid "a parameter name twice"
      return ⟨h.name, params, ← match h.out with | none => pure T.unit | some t => w.typed t⟩ : M FnSig).run {}
    return s
  let signed := free.filterMap fun (h, b) => match signature h with | .ok s => some (s, b) | .error _ => none
  let calling (fns : List FnSig) : Names := { w with globals := { w.globals with fns } }
  let fns := prune (fun xs (s, b) => do
    let w := calling (xs.map (·.1))
    let (b, _) ← (w.body s.name b).run {}
    function w.globals s b fuel) (signed.length + 1) signed
  let ds := fns.map (·.2)
  let program : Program := ds.zipIdx.map fun (d, k) => { d with site := Program.cyclic ds k }
  unless program.check do throw (.mismatch "the core program is ill-typed")
  let w := calling (fns.map (·.1.1))
  let vars ← storageMembers is
  -- Components. One that the reader does not know leaves the rest as it is.
  let read := is.filterMap fun
    | .component args _ => some (shown ((args.lookup "path").getD []), component p m vars (variantsOf is) args)
    | _ => none
  let cs := read.filterMap (·.2.toOption)
  unless decide ((cs.map (·.home)).Nodup) do throw (.unsupported "a component twice")
  let aliases := is.filterMap fun | .alias as _ x t => some (x, aliased p m cs (!as.isEmpty) t, !as.isEmpty) | _ => none
  let methods := aliases.flatMap fun
    | (_, .ok (k, x, _, _), _) => match cs[k]? with
        | some c => (helpers p (k + 1) c.home c.items).filterMap fun h =>
            if h.call = .path [x, h.head.name] && h.id = c.home.reverse ++ [x, h.head.name] then
              some { h with call := .method (some c.storage) h.head.name } else none
        | none => []
    | _ => []
  let events := eventsOf p w [] first
  let helpers := helpers p 0 m is ++ methods
  let bound := cs.map (bounds p m is)
  let grants := bound.flatMap (·.map (·.trait))
  let v : Env := { own := isSelf ownState, names := w.withOthers events helpers, faces := fs,
                   outside := outside.map (·.names first), storage := storageOf w vars, events, helpers,
                   components := cs.map (·.storage), grants, hash }
  -- The surroundings: the contract, then the components, then the text of the contract about each component.
  let units := v :: (cs.zipIdx.map fun (c, k) => partEnv p hash c.scope c true (k + 1)
      ((bound.getD k []).map fun b => (b, if b.home = c.home then k + 1 else 1 + cs.length + k)) []) ++
    cs.map fun c => partEnv p hash scope c false 0 [] grants
  let own := (entryFunctions is).map fun e => (0, (pure [] : Except Refusal (List (List String))), e)
  let others := aliases.flatMap fun
    | (_, .ok (k, _, gs, ps), true) =>
        let needs := (cs[k]?.map fun c => needsOf p c.home gs).getD (throw (.mismatch "no component"))
        (embedded ps).map (k + 1, needs, ·)
    | _ => []
  let entries : List Entry := (own ++ others).map fun (home, needs, make, bad, h, b) =>
    ({ name := h.name, make, selector := v.word h.name,
       act := match bad, units[home]? with
         | some e, _ => .error (.unsupported e)
         | none, none => .error (.mismatch "no surroundings")
         | none, some u => if make && h.name ≠ "constructor" then .error (.invalid "the name of the constructor")
           else do
             let gets ← needs
             if let some x := gets.find? (· ∉ grants) then
               throw (.unsupported s!"an impl of `{shown x}`, which is not there or not the only one")
             entry units u gets h b fuel } : Entry)
  let given : List (Bool × String) := entries.map fun e => (e.make, e.name)
  unless decide given.Nodup do throw (.invalid "two entry points with one name")
  let unread := read.filterMap (fun | (x, .error e) => some (x, e) | _ => none) ++
    aliases.filterMap fun | (x, .error e, true) => some (x, e) | _ => none
  return ⟨name, program, entries, unread⟩

end HairyCairoSpec.Contract.Elab
