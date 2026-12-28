import HairyCairoSpec.Contract.Reader

/-!
# Declarations that are written in another way before they are read

`contract` in `Unit.lean` refuses some declarations whose meaning does not need more than it knows. `rewritten` writes four of them in a
way that it reads, and leaves every other text as it is:

* **A condition `+Drop<S>` on the state of the contract** goes away (`undropped`). `Drop` has no functions, so no run depends on the impl.
* **A trait of constants without arguments** gets the state as its argument (`stated`). Then `bounds` decides which impl a component gets,
  with the rule for hooks: the given files have exactly one.
* **A function of a component with the name of an entry point** (`renamed`), such as `upgrade`, gets a second name, and a statement
  `self.a.upgrade(..);` uses it, if the given files leave one meaning for this call.
* **`ClassHash` and `replace_class_syscall(x).unwrap_syscall()`** (`classed`). A class hash has the cell, the range and the functions of a
  `ContractAddress`. The call becomes a write to a storage variable that no program can name, and `restored` turns the request to write
  into the request to replace the class.

A rewriting happens only under conditions that are checked here. Otherwise the old text stays, and `contract` refuses who uses it. Trusted
specification; see docs/spec/24-source-to-sierra.md, section 24.8.3, and docs/adr/0079-components-from-source.md.
-/

namespace HairyCairoSpec.Contract.Elab

open HairyCairoSpec.Cairo hiding M

mutual
/-- Writes each declaration in another way, with the module where it stands. The declarations of a module come first. -/
def ItemC.mapped (f : Home → List ItemC → List ItemC) (m : Home) : ItemC → ItemC
  | .mod as e x is => .mod as e x (f (x :: m) (mappedAll f (x :: m) is))
  | i => i
/-- `ItemC.mapped` for each of them. -/
def mappedAll (f : Home → List ItemC → List ItemC) (m : Home) : List ItemC → List ItemC
  | [] => []
  | i :: is => ItemC.mapped f m i :: mappedAll f m is
end

/-- The project with other declarations in each module. -/
def Project.mapped (p : Project) (f : Home → List ItemC → List ItemC) : Project :=
  p.map fun (path, is) => (path, f path.reverse (mappedAll f path.reverse is))

/-- The states of an impl of a component: the `S` of each `+HasComponent<S>`. -/
def statesOf (gs : List Generic) : List String :=
  gs.filterMap fun | .impl _ (.path ["HasComponent"] [.path [s] [] _] _) => some s | _ => none

/-! ## Conditions on `Drop` -/

/-- The traits that decide what happens when a value goes out of scope. -/
def droppers : List String := ["Drop", "Destruct", "PanicDestruct"]

/-- The declaration is no impl of one of `droppers`, and gives none of them another name. The text of an impl of such a trait has the name of the
trait, unless an import gives it another one. A text that the parser cannot read is searched for the names. -/
def harmless (p : Project) (m : Home) : ItemC → Bool
  | i@(.use ..) => (uses [i]).all fun (_, path) => path.all (· ∉ droppers)
  | .impl _ _ _ _ (.path xs _ _) _ => xs.all (· ∉ droppers)
  | .impl .. => false
  | .alias _ _ _ (.path xs _ _) => match p.resolve 40 m xs with | .ok (_, .impl ..) => true | _ => false
  | .alias .. => false
  | .raw _ _ _ _ _ ts _ => droppers.all fun x => !ts.contains (.word x)
  | _ => true

/-- **The only impl of `Drop` for the state is the one that the compiler makes.** No declaration of the given files can be another one, or an
impl of `Destruct`, which would run code. -/
def Project.dropsState (p : Project) : Bool := p.all.all fun (m, i) => harmless p m i

/-- An impl of a component without its conditions `+Drop<S>` on the state. The name `Drop` has its meaning there, because
`Project.scope` refuses a module that binds it. A condition with a name, one on another type and one on another trait stay. -/
def undropped : ItemC → ItemC
  | .impl as e x (gs, trail) t ps => match statesOf gs with
      | [s] => .impl as e x (gs.filter (fun | .impl none (.path ["Drop"] [.path [s'] [] _] _) => s' ≠ s | _ => true), trail) t ps
      | _ => .impl as e x (gs, trail) t ps
  | i => i

/-! ## Traits of constants -/

/-- The members are constants, and there is one. -/
def onlyConstants (ps : List Part) : Bool := !ps.isEmpty && ps.all fun | .const .. => true | .fn .. => false

/-- A path that leads to no declaration of the given files, as `p.resolve` says, starts at the corelib or is a name that the module does not bind, as those of
the prelude. The parser reads no import with `*`, so a module that it can read shows all names that it binds. -/
def Project.foreign (p : Project) (m : Home) : TyC → Bool
  | .path (x :: xs) _ _ =>
      let corelib := ["core", "starknet"]
      match p.items m with
      | .error _ => false
      | .ok is => match (uses is).lookup x with
          | some path => path.head?.any fun y => y ∈ corelib && y ∉ boundNames is
          | none => x ∉ boundNames is && (xs.isEmpty || x ∈ corelib)
  | _ => false

/-- **The given files have exactly one impl of this trait**, without parameters and attributes and without a second name. Every other impl belongs to a trait that
the reader finds, or to none of the project (`foreign`). An impl that the parser cannot read, also one inside a module that it cannot read,
could be of any trait. Without all this the trait stays as it is, and only who uses its constants is refused. -/
def Project.once (p : Project) (home : Home) (x : String) : Bool :=
  let ours := p.all.filter fun
    | (m, .impl _ _ _ _ t _) => (traitOf p m t).any fun (m, y, _) => m = home && y = x
    | _ => false
  match ours with
  | [(at_, .impl [] _ y ([], _) _ _)] => p.all.all fun (m, i) => match i with
      | .impl _ _ _ _ t@(.path xs _ _) _ => (p.resolve 40 m xs).toOption.isSome || p.foreign m t && xs.getLast? ≠ some x
      | .impl .. => false
      | .alias _ _ _ t@(.path xs _ _) => match p.resolve 40 m xs with
          | .ok (m, i) => m ≠ at_ || nameOf i ≠ y
          | .error _ => p.foreign m t
      | .alias .. => false
      | .raw _ _ _ kind _ ts _ => kind ≠ "impl" && (kind ≠ "mod" || !ts.contains (.word "impl"))
      | _ => true
  | _ => false

/-- The type names a trait of the project that has only constants and no parameter, and one impl. -/
def isConfig (p : Project) (m : Home) : TyC → Bool
  | t@(.path _ [] _) => match traitOf p m t with | some (home, x, [], ps) => onlyConstants ps && p.once home x | _ => false
  | _ => false

/-- The name of the new parameter. No program can write it. -/
def stateName : String := "state$"

/-- The trait with this argument. -/
def withState (s : String) : TyC → TyC
  | .path xs [] _ => .path xs [.path [s] [] false] false
  | t => t

/-- **A trait of constants gets the state as its argument**: in its declaration, in each impl of it that has no parameter, and where an impl of a
component asks for it. Nothing in the trait can depend on the new argument. An impl with parameters or attributes stays, and then `bounds` finds that
it does not fit. `p` has the old declarations. -/
def stated (p : Project) (m : Home) : ItemC → ItemC
  | .trait [] e x ([], trail) ps => .trait [] e x (if onlyConstants ps && p.once m x then [.type stateName] else [], trail) ps
  | .impl as e x (gs, trail) t ps =>
      if as.isEmpty && gs.isEmpty && isConfig p m t then .impl as e x ([.type stateName], trail) (withState stateName t) ps
      else match statesOf gs with
        | [s] => .impl as e x (gs.map (fun | .impl n t => .impl n (if isConfig p m t then withState s t else t) | g => g), trail) t ps
        | _ => .impl as e x (gs, trail) t ps
  | i => i

/-! ## A method of a component with the name of an entry point -/

/-- The second name of a function of a component that a contract has too. No program can write it. -/
def apart (f : String) : String := f ++ "$"

/-- The impl gives its trait to the state of a contract and to no other type, and `self` of its function `f` is this state. So `f` is no method of
another type. A trait for the state can also have a function whose `self` is the storage or the state of a component. -/
def forContract (gs : List Generic × Bool) (t : TyC) (ps : List Part) (f : String) : Bool := match gs, t with
  | ([], _), .path _ [.path ["ContractState"] [] _] _ => (fnsOf ps).all fun (h, _) => h.name ≠ f || h.params.head?.any (isSelf ownState)
  | _, _ => false

/-- **In the given files `f` has two meanings: the function of the impl `x` in the module `home`, and one for the state of a contract alone.** Then
`self.a.f()` for a component `a` is the first one. The compiler gives `self.a` the type `ComponentState<ContractState>` and first looks for methods of this
type. Only if there is none does it go on to the storage of the component, by `Deref`. The function of `x` is such a method, because the
reader asks for `impl X = a::x<ContractState>;`, and a second one there is an error of the compiler. The condition here is stronger: no other function `f`
has a `self` of another type than the state of a contract. A trait with a body for `f`, or
a text with this word that the parser cannot read, leaves the question open. -/
def Project.two (p : Project) (home : Home) (x f : String) : Bool := p.all.all fun (m, i) => match i with
  | .impl _ _ y gs t ps => !(fnsOf ps).any (·.1.name = f) || (m = home && y = x) || forContract gs t ps f
  | .trait _ _ _ _ ps => (fnsOf ps).all fun (h, b) => h.name ≠ f || b.isNone
  | .raw _ _ _ kind _ ts _ => kind ∉ ["impl", "trait", "mod"] || !ts.contains (.word f)
  | _ => true

/-- The body of each function of a declaration. -/
def bodiesOf : ItemC → List Body
  | .fn _ b => [b]
  | .impl _ _ _ _ _ ps => (fnsOf ps).filterMap (·.2)
  | _ => []

/-- The statements `self.a.f(..);` of the bodies themselves: `a` and `f`. -/
def calledIn (is : List ItemC) : List (String × String) := (is.flatMap bodiesOf).flatMap fun
  | .read ss => ss.filterMap fun
      | .expr (.method (.field (.path [s]) a) f _ _) _ => if s = me then some (a, f) else none
      | _ => none
  | .text .. => []

/-- The functions of a component with the name of a function of the contract that the contract calls in a statement: the module of the component, the storage
member and the name. The corelib has no method of this name. -/
def namesakes (p : Project) (m : Home) (is : List ItemC) : List (Home × String × String) := is.flatMap fun
  | .component [("path", path), ("storage", [s]), _] _ => match componentAt p m path with
      | .error _ => []
      | .ok (home, inner) =>
        let own := is.flatMap fun | .impl _ _ _ _ _ ps => (fnsOf ps).map (·.1.name) | _ => []
        let calls := calledIn is
        inner.flatMap fun
          | .impl as _ x _ _ ps => if !tagged as ["generate_trait"] then [] else (fnsOf ps).filterMap fun (h, _) =>
              if (s, h.name) ∈ calls && h.name ∈ own && h.name ∉ methods && corelibTraits.all (h.name ∉ ·.2.2) && p.two home x h.name then
                some (home, s, h.name) else none
          | _ => []
  | _ => []

/-- The body with `self.a.f(..);` written as a call of `apart f`, if `(a, f)` is in the list. Only the statements of the body itself are looked at. A call
at another place keeps its name, which has two meanings in the contract, and is refused. -/
def renamedBody (calls : List (String × String)) : Body → Body
  | .read ss => .read (ss.map fun
      | .expr (.method (.field (.path [s]) a) f args trail) semi =>
          .expr (.method (.field (.path [s]) a) (if s = me && (a, f) ∈ calls then apart f else f) args trail) semi
      | s => s)
  | b => b

/-- The declarations of a module with the second names. In the module of the component each function of the list is there twice, with the old name and with the
second one, so its own text, as `self.f(..)` in another function, keeps its meaning and all checks. In the module of the contract the calls change. `all` has
the modules of the contracts with their `namesakes`. -/
def renamed (all : List (Home × Home × String × String)) (m : Home) : ItemC → ItemC
  | .impl as e x gs t ps =>
      let fs := (all.filter (·.2.1 = m)).map (·.2.2.2)
      let calls := (all.filter (·.1 = m)).map (·.2.2)
      .impl as e x gs t (ps.flatMap fun
        | .fn h b =>
            let b := b.map (renamedBody calls)
            .fn h b :: if tagged as ["generate_trait"] && h.name ∈ fs then [.fn { h with name := apart h.name } b] else []
        | part => [part])
  | .fn h b => .fn h (renamedBody ((all.filter (·.1 = m)).map (·.2.2)) b)
  | i => i

/-! ## Class hashes -/

/-- The storage variable that stands for the class of the contract. No program can write its name. -/
def className : String := "class$"

/-- `ContractAddress` by its whole path. -/
def addressPath : TyC := .path ["starknet", "ContractAddress"] [] false

/-- The type is `ClassHash` of the corelib, in a module with these declarations. -/
def isClassHash (is : List ItemC) : TyC → Bool
  | .path ["starknet", "ClassHash"] [] _ => true
  | .path ["ClassHash"] [] _ => ("ClassHash", ["starknet", "ClassHash"]) ∈ uses is
  | _ => false

/-- A parameter or a field with an address for a class hash. -/
def Member.classed (is : List ItemC) (m : Member) : Member := if isClassHash is m.ty then { m with ty := addressPath } else m

/-- The path of `replace_class_syscall`. -/
def replacePath : List String := ["starknet", "syscalls", "replace_class_syscall"]

/-- The argument of `replace_class_syscall(x).unwrap_syscall()`. -/
def replacing (is : List ItemC) : Ex → Option Ex
  | .method (.call f [.val e] _) "unwrap_syscall" [] _ =>
      if f = replacePath ∨ f = ["replace_class_syscall"] ∧ ("replace_class_syscall", replacePath) ∈ uses is then some e else none
  | _ => none

/-- A statement of a body. -/
def Stmt.classed (is : List ItemC) : Stmt → Stmt
  | .expr e semi => .expr (match replacing is e with | some x => .method (.field (.path [me]) className) "write" [x] false | none => e) semi
  | s => s

/-- A function with `self`. Only the statements of its body itself are looked at, and not those of a block inside it. -/
def fnClassed (is : List ItemC) (h : Head) (b : Body) : Head × Body :=
  let h := { h with params := h.params.map (Member.classed is) }
  match b with
  | .read ss => if h.params.head?.any (·.name = me) && ("SyscallResultTrait", ["starknet", "SyscallResultTrait"]) ∈ uses is then
      (h, .read (ss.map (Stmt.classed is))) else (h, b)
  | .text .. => (h, b)

/-- Whether the body replaces the class. -/
def replaces (is : List ItemC) : Body → Bool
  | .read ss => ss.any fun | .expr e _ => (replacing is e).isSome | _ => false
  | .text .. => false

/-- **Class hashes as addresses, and the replacement of the class as a write**, in the parameters and bodies of functions and in the fields of events.
A stored class hash, one in a result and one in an interface stay, since a failed read of it has another text. -/
def classed (is : List ItemC) : List ItemC :=
  let new := is.map fun
    | .fn h b => let (h, b) := fnClassed is h b; .fn h b
    | .impl as e x gs t ps => .impl as e x gs t (ps.map fun
        | .fn h (some b) => let (h, b) := fnClassed is h b; .fn h (some b)
        | part => part)
    | .struct as e x ms trail =>
        if derives as ["starknet", "Event"] then .struct as e x (ms.map (Member.classed is)) trail
        else .struct as e x ms trail
    | i => i
  if !is.any fun i => (bodiesOf i).any (replaces is) then new else
    let name := "StoragePointerWriteAccess"
    let new := new.map fun
      | .struct as e x ms trail => .struct as e x (if tagged as ["storage"] then ms ++ [⟨[], false, .val, className, addressPath⟩] else ms) trail
      | i => i
    if name ∈ boundNames is then new else .use [] false (.one ["starknet", "storage", name] none) :: new

/-- No declaration of the given files has a function with the name of the two that `replacing` looks for. -/
def Project.replacesClass (p : Project) : Bool := p.all.all fun
  | (_, .impl _ _ _ _ _ ps) | (_, .trait _ _ _ _ ps) => (fnsOf ps).all fun (h, _) => h.name ≠ "unwrap_syscall"
  | (_, .raw _ _ _ _ _ ts _) => !ts.contains (.word "unwrap_syscall")
  | _ => true

/-! ## All of them -/

/-- **The project as it is read.** -/
def Project.rewritten (p : Project) : Project :=
  let drops := p.dropsState
  let class_ := p.replacesClass
  let all := p.all.flatMap fun
    | (m, .mod _ _ x is) => (namesakes p (x :: m) is).map ((x :: m), ·)
    | _ => []
  p.mapped fun m is =>
    let is := is.map fun i => stated p m (renamed all m (if drops then undropped i else i))
    if class_ then classed is else is

/-- The request to replace the class. -/
def replaceClass : Sierra.SystemCall := ⟨"ReplaceClass", [1], []⟩

/-- It is one of the host. -/
example : replaceClass ∈ Starknet.calls := by decide +kernel

/-- A write of one cell to the address `w` is the request to replace the class. Everything else stays. -/
def restored (w : Felt) : Act → Act
  | .take k why next => .take k why (restored w next)
  | .over why next => .over why (restored w next)
  | .letE e next => .letE e (restored w next)
  | .ask op args part next => match args with
      | [[.word d], [.word a], [x]] =>
          if op.name = "StorageWrite" ∧ d = 0 ∧ a = w then .ask replaceClass [[x]] part (restored w next) else .ask op args part (restored w next)
      | _ => .ask op args part (restored w next)
  | .test p yes no => .test p (restored w yes) (restored w no)
  | .ret out => .ret out

/-- The names of the storage variables of the given files. -/
def Project.variables (p : Project) : List String := p.all.flatMap fun
  | (_, .struct as _ _ ms _) => if tagged as ["storage"] then ms.map (·.name) else []
  | _ => []

/-- The reason without the character `$`, which only names of the reader have (`apart`, `className`, `stateName`, `me`). -/
def plainly : Refusal → Refusal
  | .unsupported why => .unsupported (strip why)
  | .invalid why => .invalid (strip why)
  | .mismatch why => .mismatch (strip why)
where strip (why : String) : String := String.ofList (why.toList.filter (· ≠ '$'))

/-- `contract` for the rewritten project. A hash that gives a variable of the source the address of the class is refused. A variable has at most two cells. -/
def contractOf (hash : String → Nat) (p : Project) (at_ : List String) (which : Option String) (fuel : Nat) : Except Refusal Contract := do
  let c ← (contract hash p.rewritten at_ which fuel).mapError plainly
  let word (x : String) : Felt := Felt.ofNat' (hash x)
  if p.variables.any fun x => word x = word className ∨ word x + 1 = word className then
    throw (.unsupported "a storage variable at the address that stands for the class")
  return { c with
    entries := c.entries.map fun e => { e with act := (e.act.map (restored (word className))).mapError plainly }
    unread := c.unread.map fun (x, why) => (x, plainly why) }

end HairyCairoSpec.Contract.Elab

namespace HairyCairoSpec.Contract

open HairyCairoSpec.Cairo

/-- **Reads a contract**, as `readContract` does, with the declarations that `Project.rewritten` knows. -/
def readSource (hash : String → Nat) (which : Option String) (files : List (List String × ByteArray)) : Except Refusal Elab.Contract :=
  if (files.map (·.1)).Nodup then
    match readFiles files with
    | .error e => .error e
    | .ok (p, n) => Elab.contractOf hash p ((files.map (·.1)).headD []) which (4 * n + 8)
  else .error (.invalid "two files for one module")

/-- **An accepted contract is that of trees whose texts are the files**, as for `readContract`. -/
theorem readSource_sound {hash : String → Nat} {which : Option String} {files : List (List String × ByteArray)}
    {c : Elab.Contract} (h : readSource hash which files = .ok c) : ∃ (p : Elab.Project) (n : Nat),
      (files.map (·.1)).Nodup ∧
      files.length = p.length ∧ (∀ x ∈ files.zip p, x.1.1 = x.2.1 ∧ ∃ ts, tokenize (letters x.1.2) = .ok ts ∧
        x.2.2.toks = some (ts.map mark)) ∧
      Elab.contractOf hash p ((files.map (·.1)).headD []) which n = .ok c := by
  unfold readSource at h
  split at h
  · next distinct =>
    split at h
    · cases h
    · next p n read => exact ⟨p, _, distinct, (readFiles_sound read).1, (readFiles_sound read).2, h⟩
  · cases h

end HairyCairoSpec.Contract
