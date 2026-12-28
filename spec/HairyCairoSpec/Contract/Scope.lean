import HairyCairoSpec.Cairo.Elaborate
import HairyCairoSpec.Contract.Corelib
import HairyCairoSpec.Contract.Project

/-!
# What a name means in a module

One rule for every name in a type, an expression, a pattern, a constant, an event and an interface: **it is looked up in the
module where its text stands.** The elaborator gives some names a meaning of their own, such as `u128`, `None`, `assert` or
`get_caller_address`. A name has this meaning only if the module does not bind it, or imports it from exactly its own
path. A name that the module binds in another way has the meaning that the reader took from this declaration, and if the
reader took none, whoever uses the name is refused.

`Project.scope` is the only way to get a `Scope`, since its constructor is private, and a scope holds the proof of the
first half. `Names.typed`, `Names.body` and `Names.value` are the only ways from a text to something that the elaborator
reads, and each of them asks `Names.reads` first. `Scope.one_meaning` and `Names.reads_sound` say what follows. Trusted specification; see
docs/spec/24-source-to-sierra.md, section 24.8, and docs/adr/0079-components-from-source.md.
-/

namespace HairyCairoSpec.Contract.Elab

open HairyCairoSpec.Cairo
open HairyCairoSpec.Cairo.Elab

/-! ## Names with a meaning -/

/-- Functions of `starknet` that read the information about the execution: the list of the reply and the
position in it. Each of them gives an address. The host is trusted for its range, as in the corelib. -/
def infoFns : List (String × Nat × Nat) := [("get_caller_address", 10, 0), ("get_contract_address", 10, 1)]

/-- The paths from which a name can be imported with its meaning. The name is the last step. -/
def ownPaths : List (List String) :=
  ["Map", "StoragePathEntry", "StoragePointerReadAccess", "StoragePointerWriteAccess", "StorageMapReadAccess",
    "StorageMapWriteAccess"].map (["starknet", "storage", ·]) ++
  (["Zero", "Bounded"] ++ traits).map (["core", "num", "traits", ·]) ++ infoFns.map (["starknet", ·.1]) ++
  [["starknet", "ContractAddress"], ["core", "starknet", "ContractAddress"], ["core", "integer", "u512"]] ++ corelib.map (·.1)

/-- The path is the one of the name `x` itself. So `use a::b as x` never is. -/
def isOwn (x : String) (path : List String) : Bool := path ∈ ownPaths && path.getLast? = some x

/-- **The names with a meaning of their own**, here or in the elaborator. No module can give them another one. Some are
in the prelude, some are made by the compiler, and `array`, `panic` and `assert` are also macros. -/
def meanings : List String := taken ++ ownPaths.filterMap (·.getLast?) ++
  ["Some", "None", "Ok", "Err", "array", "starknet", "ContractState", "ComponentState", "HasComponent", "selector", "Serde",
    "Store", "Into", "TryInto", "Copy", "Drop", "PartialEq", "Array", "Span", "never", "bytes31"]

/-- Methods that the reader knows without a declaration in the project. -/
def methods : List String := ["read", "write", "entry", "emit", "into", "try_into", "is_zero", "is_non_zero", "unwrap", "expect",
  "unwrap_or", "is_some", "is_none", "overflowing_add", "overflowing_sub", "overflowing_mul", "wrapping_add", "wrapping_sub",
  "wrapping_mul", "wide_mul", "sqrt"]

/-- The names of the generic parameters of a declaration. -/
def genericNames : ItemC → List String
  | .trait _ _ _ gs _ | .impl _ _ _ gs _ _ => gs.1.filterMap fun | .type x | .impl (some x) _ => some x | .impl none _ => none
  | _ => []

/-- An import that gives a name a meaning which the reader could mistake for the one that the name has on its own. -/
def mistaken (x : String) (path : List String) : Bool :=
  x ∈ meanings && !isOwn x path

/-- No declaration, import or generic parameter of the module changes the meaning of a name. -/
def clean (is : List ItemC) : Bool :=
  (uses is).all (fun (x, path) => !mistaken x path) && (declaredNames is).all (· ∉ meanings) &&
    (is.flatMap genericNames).all (fun x => x ∉ meanings && x ∉ boundNames is)

/-! ## Scopes -/

/-- A trait in scope: its module, its name and the names of its functions. -/
structure Offer where
  /-- The module. -/
  home : Home
  /-- The name. -/
  name : String
  /-- The functions. -/
  fns : List String
  deriving DecidableEq

/-- A module whose names have the meanings that the reader gives them. -/
structure Scope where
  private mk ::
  /-- The path of the module. -/
  home : Home
  /-- Its declarations. -/
  items : List ItemC
  /-- The traits whose methods its text can call: those that it declares or imports, and those of its impls. The ones of the
  corelib are not listed. -/
  offers : List Offer
  /-- No name with a meaning has another one. -/
  clean : clean items = true

/-- The trait that an impl belongs to. It has to stand in the project: an impl of a trait of the corelib can change what an
operator, a conversion or an access to storage does. -/
def implOffer (p : Project) (m : Home) (i : ItemC) : Except Refusal Offer := match i with
  | .impl as _ x _ (.path ys _ _) ps => do
      if tagged as ["generate_trait"] then return ⟨m, ys.getLastD "", (fnsOf ps).map (·.1.name)⟩
      match p.resolve 40 m ys with
      | .ok (m, .trait _ _ y _ ps) => return ⟨m, y, (fnsOf ps).map (·.1.name)⟩
      | .ok (m, .raw _ _ _ "trait" y ts _) => return ⟨m, y, fnWords ts⟩
      | .ok _ => throw (.invalid s!"`{shown ys}` as the trait of impl `{x}`")
      | .error _ => throw (.unsupported s!"the trait `{shown ys}` of impl `{x}`, which is not in the project")
  | i => throw (.unsupported s!"impl `{nameOf i}`")

/-- The traits that a declaration brings into scope. -/
def offersOf (p : Project) (m : Home) : ItemC → Except Refusal (List Offer)
  | .trait _ _ x _ ps => return [⟨m, x, (fnsOf ps).map (·.1.name)⟩]
  | .raw _ _ _ "trait" x ts _ => return [⟨m, x, fnWords ts⟩]
  | .raw _ _ _ "impl" x _ _ => throw (.unsupported s!"impl `{x}`, which the parser cannot read")
  | i@(.impl ..) => return [← implOffer p m i]
  | .alias _ _ _ (.path ys _ _) => do
      let (m, i) ← p.resolve 40 m ys
      return [← implOffer p m i]
  | .alias _ _ x _ => throw (.unsupported s!"impl `{x}`")
  | _ => return []

/-- **The scope of a module**, or a reason why its text cannot be read. Every import has to come from the corelib or lead to a declaration
in the given files. Otherwise nobody knows which methods it brings. -/
def Project.scope (p : Project) (m : Home) : Except Refusal Scope := do
  let is ← p.items m
  for i in is do
    if let .use (a :: _) _ _ := i then throw (.unsupported s!"attribute `{shown a.name}` on `use`")
  for (x, path) in uses is do
    if mistaken x path then throw (.unsupported s!"`use {shown path}` for the name `{x}`")
  for x in declaredNames is ++ is.flatMap genericNames do
    if x ∈ meanings then throw (.unsupported s!"a declaration of `{x}`")
  unless decide ((boundNames is).filter (· ≠ "_")).Nodup do throw (.invalid s!"a name declared twice in `{shown m.reverse}`")
  let own ← is.mapM (offersOf p m)
  let others ← (uses is).mapM fun (x, path) => do
    if path.length > 1 && path.head? ∈ [some "core", some "starknet"] then return []
    match p.resolve 40 m path with
    | .ok (m, i) => match i with
      | .trait .. | .raw .. | .impl .. | .alias .. => offersOf p m i
      | _ => return []
    | .error (.unsupported why) => throw (.unsupported s!"`use {shown path}` for the name `{x}`: {why}")
    | .error e => throw e
  if h : clean is = true then return ⟨m, is, (own.flatten ++ others.flatten).eraseDups, h⟩
  else throw (.unsupported s!"a generic parameter with the name of a declaration in `{shown m.reverse}`")

/-- The names that the module binds. -/
def Scope.bound (s : Scope) : List String := boundNames s.items

/-- The names that it imports. -/
def Scope.imported (s : Scope) : List String := Elab.imported s.items

/-- The traits in scope with this function. -/
def Scope.offering (s : Scope) (f : String) : List Offer := s.offers.filter (f ∈ ·.fns)

/-- An import from the corelib that the reader knows to be a type without methods for the storage. -/
def plain : List (List String) := ["ClassHash", "ContractAddress", "EthAddress"].map (["starknet", ·])

/-- **A function of a component is the only method of this name that a call `self.x.f()` can mean.** The storage of a component leads to
its state through `Deref`, so a method for the storage itself would win without an error. -/
def Scope.behind (s : Scope) (f : String) : Except Refusal Unit := do
  for (x, path) in uses s.items do
    if path.head? ∈ [some "core", some "starknet"] && !isOwn x path && path ∉ plain &&
        (corelibTraits.lookup (path.getLastD "")).isNone then
      throw (.unsupported s!"a method of a component next to `use {shown path}`")
  let there := (uses s.items).filterMap fun (_, path) => path.getLast?
  if corelibTraits.any fun (x, prelude, fs) => (prelude || x ∈ there) && f ∈ fs then
    throw (.unsupported s!"method `{f}` of a component, which the corelib has too")
  unless (s.offering f).length ≤ 1 do throw (.unsupported s!"method `{f}` of a component, which two traits have")

/-- The names that the module imports from their own paths. -/
def Scope.own (s : Scope) : List String := (uses s.items).filterMap fun (x, path) => if isOwn x path then some x else none

/-- **A name with a meaning has no other one in this module.** The module does not declare it, no generic parameter has it, and an import of it
comes from its own path. This is about the text of one module. That every text is read in the scope of its own module is not said here. -/
theorem Scope.one_meaning (s : Scope) {x : String} (h : x ∈ meanings) :
    x ∉ declaredNames s.items ∧ x ∉ s.items.flatMap genericNames ∧
      ∀ path, (x, path) ∈ uses s.items → path ∈ ownPaths ∧ path.getLast? = some x := by
  have c := s.clean
  simp only [Elab.clean, Bool.and_eq_true, List.all_eq_true] at c
  refine ⟨fun m => ?_, fun m => ?_, fun path m => ?_⟩
  · simpa [h] using c.1.2 x m
  · simpa [h] using c.2 x m
  · have := c.1.1 (x, path) m
    simpa [mistaken, isOwn, h] using this

/-! ## Texts -/

/-- The names of a text that are looked up in a module. A name behind `.` or `::` is a member of something. -/
def freeNames : List Token → List String
  | .sym "." :: .word _ :: ts | .sym "::" :: .word _ :: ts => freeNames ts
  | .word x :: ts => x :: freeNames ts
  | _ :: ts => freeNames ts
  | [] => []

/-- The methods that a text calls. -/
def methodNames : List Token → List String
  | .sym "." :: .word x :: .sym "(" :: ts => x :: methodNames ts
  | _ :: ts => methodNames ts
  | [] => []

/-- A module with what the reader took from its declarations. -/
structure Names where
  /-- The module. -/
  scope : Scope
  /-- Types, functions, imports and constants for the pure part. -/
  globals : Globals
  /-- Other declarations with a meaning: events, and functions and impls with `self`. -/
  others : List String := []

/-- The surroundings of a module that declares these types. -/
def Scope.names (s : Scope) (types : List TypeDecl) : Names :=
  ⟨s, { types, imports := s.own, bound := s.bound ++ meanings }, []⟩

/-- The reader knows what the module means by the name. -/
def Names.knows (w : Names) (x : String) : Bool :=
  x ∈ w.scope.own || x ∈ w.others || x ∈ w.globals.types.map (·.name) || x ∈ w.globals.fns.map (·.name) ||
    w.globals.consts.any (·.1.head? = some x)

/-- **The one gate for texts.** A name that the module binds must be one that the reader knows. A method that the reader
knows must not also come from a trait of the project. -/
def Names.reads (w : Names) (text : Toks) : Except Refusal Unit :=
  match text with
  | none => throw (.mismatch "a tree without a text")
  | some ts =>
    match (freeNames ts).find? fun x => x ∈ w.scope.bound && !w.knows x with
    | some x => throw (.unsupported s!"`{x}`, whose declaration the reader does not know")
    | none =>
      match (methodNames ts).find? fun f => f ∈ methods && !(w.scope.offering f).isEmpty with
      | some f => throw (.unsupported s!"method `{f}`, which a trait of the project has too")
      | none => .ok ()

/-- **What the gate says.** Each name of an accepted text is bound by nothing in the module, or `Names.knows` it: it is imported from its own path, or it is
in one of the lists that `w` was made with. That these lists have the declarations of this module, with their meaning, is not said here. For other
modules than the one of the contract, `Unit` makes them from `addressDecl` alone and adds what it reads in that module. -/
theorem Names.reads_sound {w : Names} {text : Toks} (h : w.reads text = .ok ()) : ∃ ts, text = some ts ∧
    (∀ x ∈ freeNames ts, x ∉ w.scope.bound ∨ w.knows x = true) ∧
      ∀ f ∈ methodNames ts, f ∈ methods → w.scope.offering f = [] := by
  unfold reads at h
  split at h
  · cases h
  · next ts =>
    split at h
    · cases h
    · next a =>
      split at h
      · cases h
      · next b =>
        rw [List.find?_eq_none] at a b
        refine ⟨ts, rfl, fun x m => ?_, fun f m k => ?_⟩
        · have := a x m
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and, Bool.not_eq_false] at this
          exact Decidable.or_iff_not_imp_left.mpr fun n => this (Decidable.not_not.mp n)
        · have := b f m
          simpa [k] using this

/-- A type of a contract as a type of the elaborator. -/
private def plainType (s : Scope) : Nat → TyC → M TyS
  | 0, _ => unsupported "a type that is too deep"
  | n + 1, t => match t with
    | .snap _ => unsupported "a snapshot type here"
    | .tuple ts trail => do return .tuple (← ts.mapM (plainType s n)) trail
    | .path xs ts trail => do
        let x ← match xs with
          | ["starknet", "ContractAddress"] => pure "ContractAddress"
          | ["ContractAddress"] =>
              if "ContractAddress" ∈ s.own then pure "ContractAddress" else invalid "`ContractAddress` without `use`"
          | [x] => pure x
          | _ => unsupported s!"type `{shown xs}`"
        return .name x (← ts.mapM (plainType s n)) trail

/-- The type that a module names. -/
def Names.typed (w : Names) (t : TyC) : M T := do
  liftM (w.reads t.toks)
  annotation w.globals (← plainType w.scope 60 t)

/-- The declaration of a type with these members. -/
def Names.declare (w : Names) (name : String) (attrs : List Attr) (isEnum : Bool) (members : List (String × Option TyC)) :
    M TypeDecl := do
  let ms ← members.mapM fun (x, t) => do
    if let some t := t then liftM (w.reads t.toks)
    return (x, ← t.mapM (plainType w.scope 60))
  typeDecl w.globals name attrs isEnum ms

/-- The statements of a body, if the parser could read them. -/
def Names.body (w : Names) (x : String) : Body → M (List Stmt)
  | .read b => do liftM (w.reads (Stmt.all b)); return b
  | .text _ (.unsupported why) => unsupported s!"{why} in the body of `{x}`"
  | .text _ (.invalid why) | .text _ (.mismatch why) => invalid s!"{why} in the body of `{x}`"

/-- The value of a constant. -/
def Names.value (w : Names) (c : Ctx) (e : Ex) : M (Expr × T) := do
  liftM (w.reads e.toks)
  expr 9 { c with globals := w.globals } e

/-- The name of a variable or a parameter. It must not be one that the module binds. -/
def Names.variable (w : Names) (x : String) : M Unit := do
  nameable x
  if x ∈ w.globals.bound then unsupported s!"the variable `{x}` with the name of a declaration"

/-! ## The elaborator gives no other name a meaning

Without a declaration of the module, a name for which the elaborator has a type, a variant or a function of the corelib is in `meanings`. -/

/-- The enums that need no declaration. -/
theorem enumOf_known {g : Globals} {x : String} {xs : List String} (h : x ∉ meanings)
    (free : ∀ d ∈ g.types, d.name ≠ x) (s : State) : enumOf g (x :: xs) s = .ok (none, s) := by
  have ne : ∀ y ∈ meanings, x ≠ y := fun y m e => h (e ▸ m)
  have a := ne "Some" (by decide +kernel); have b := ne "None" (by decide +kernel); have c := ne "Option" (by decide +kernel)
  have d := ne "Ok" (by decide +kernel); have e := ne "Err" (by decide +kernel); have f := ne "Result" (by decide +kernel)
  have none_ : (g.types.findIdx? fun d => d.isEnum && d.name = x) = none := by
    rw [List.findIdx?_eq_none_iff]; intro d m; simp [free d m]
  match xs with
  | [] => simp [enumOf, a, b, d, e]; rfl
  | [y] => simp [enumOf, none_]; rfl
  | y :: z :: xs => simp [enumOf]; rfl

/-- The structs that need no declaration. -/
theorem structNamed_known {g : Globals} {x : String} (h : x ∉ meanings) (free : ∀ d ∈ g.types, d.name ≠ x) :
    structNamed g x = none := by
  have ne : ∀ y ∈ meanings, x ≠ y := fun y m e => h (e ▸ m)
  have a := ne "u256" (by decide +kernel); have b := ne "u512" (by decide +kernel)
  have none_ : (g.types.findIdx? fun d => d.name = x) = none := by
    rw [List.findIdx?_eq_none_iff]; intro d m; simp [free d m]
  simp [structNamed, a, b, none_]

/-- The functions of the corelib. -/
theorem coreFn_known {g : Globals} {x : String} (h : x ∉ meanings) : coreFn g [x] = none := by
  have ne : ∀ y ∈ meanings, x ≠ y := fun y m e => h (e ▸ m)
  have a := ne "felt252_div" (by decide +kernel); have b := ne "u512_safe_div_rem_by_u256" (by decide +kernel)
  have c := ne "u256_mul_mod_n" (by decide +kernel); have d := ne "u256_inv_mod" (by decide +kernel)
  have e := ne "u256_div_mod_n" (by decide +kernel)
  simp [coreFn, corelib, List.find?, a.symm, b.symm, c.symm, d.symm, e.symm]

/-- The integer types. -/
theorem integer_known : ∀ t ∈ IntTy.all, t.name ∈ meanings := by decide +kernel

end HairyCairoSpec.Contract.Elab
