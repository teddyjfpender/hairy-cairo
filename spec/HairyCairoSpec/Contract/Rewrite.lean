import HairyCairoSpec.Contract.Reader

/-!
# Declarations that are written in another way before they are read

`contract` in `Unit.lean` refuses some declarations whose meaning does not need more than it knows. `rewritten` writes five of them in a
way that it reads, and leaves every other text as it is:

* **A leading wildcard import of a module of public numeric literals** adds the same typed constants to the contract scope.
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

/-- Scoped visibility leaves an impl as text. For the uniqueness test only, parse it without `pub(crate)`.
Its tree must reproduce all the remaining tokens and its trait must resolve to a different declaration in the project.
The original declaration stays opaque, including to callers that want to use its methods. -/
def Project.otherTrait (p : Project) (m home : Home) (x name : String) (ts : List Token) : Bool :=
  let tokens := Token.word "impl" :: .word name :: ts
  match HairyCairoSpec.Contract.Parser.parse tokens with
  | .ok [i@(.impl [] false _ _ t _)] =>
      i.toks = some tokens && (traitOf p m t).any fun (u, y, _) => u ≠ home || y ≠ x
  | _ => false

/-- The complete marked token sequence after the impl name. The general
parser leaves a `nopanic` method opaque. Accept only this empty destructor
when excluding an unrelated impl from the constant-trait count. -/
def emptyDestructor (param target : String) : List Token :=
  [.sym "<", .word param, .sym ">", .word "of", .word target, .sym "<", .word param,
   .sym ">", .sym "{", .word "fn", .word "destruct", .sym "(", .word "self$", .sym ":",
   .word param, .sym ")", .word "nopanic", .sym "{", .sym "}", .sym "}"]

/-- Require one unshadowed core import in this very module. This exception
does not apply to the test for erasing a `Drop` condition. -/
def Project.externalDestructor (p : Project) (m : Home) (x : String) (ts : List Token) : Bool :=
  match p.items m, ts[1]?, ts[4]? with
  | .ok is, some (Token.word param), some (Token.word target) =>
    decide (ts = emptyDestructor param target ∧ target ≠ x ∧ x ≠ "Destruct" ∧
      param ≠ target ∧ param ≠ "core" ∧ target ≠ "_" ∧ "core" ∉ boundNames is ∧
      (boundNames is).count target = 1 ∧
      (uses is).lookup target = some ["core", "traits", "Destruct"]) &&
      is.all fun
        | ItemC.use (_ :: _) .. | ItemC.raw _ _ _ "use" .. => false
        | _ => true
  | _, _, _ => false

theorem Project.externalDestructor_sound {p : Project} {m : Home} {x : String} {ts : List Token}
    (h : p.externalDestructor m x ts = true) :
    ∃ is param target, p.items m = .ok is ∧ ts = emptyDestructor param target ∧ target ≠ x ∧
      x ≠ "Destruct" ∧ param ≠ target ∧ param ≠ "core" ∧ target ≠ "_" ∧ "core" ∉ boundNames is ∧
      (boundNames is).count target = 1 ∧ (uses is).lookup target = some ["core", "traits", "Destruct"] := by
  unfold Project.externalDestructor at h
  split at h
  · next is param target eq _ _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨is, param, target, eq, h.1⟩
  · contradiction

/-- **The given files have exactly one impl of this trait**, without parameters and attributes and without a second name.
Every other impl belongs to a trait that the reader finds, or to none of the project (`foreign`). An unreadable impl,
including one inside an unreadable module, could be of any trait. In that case only users of the constants are refused. -/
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
      | .raw as inner e kind name ts _ =>
          (kind ≠ "impl" || (as.isEmpty && !e &&
            (if inner then p.otherTrait m home x name ts else p.externalDestructor m x ts))) &&
          (kind ≠ "mod" || !ts.contains (.word "impl"))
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

/-- A competing impl has a trait for the contract state, or a trait generated in the calling contract itself with no type
arguments. In both cases every function named `f` takes the contract state as `self`. A trait argument alone would not
rule out a method whose receiver is the state or storage of a component. -/
def forContract (generatedHere : Bool) (gs : List Generic × Bool) (t : TyC) (ps : List Part) (f : String) : Bool :=
  let shape := match gs, t with
    | ([], _), .path _ [.path ["ContractState"] [] _] _ => true
    | ([], _), .path [_] [] _ => generatedHere
    | _, _ => false
  shape && (fnsOf ps).all fun (h, _) => h.name ≠ f || h.params.head?.any (isSelf ownState)

/-- **In the given files `f` has two meanings: the function of the impl `x` in the module `home`, and one for the state of a contract alone.** Then
`self.a.f()` for a component `a` is the first one. The compiler gives `self.a` the type `ComponentState<ContractState>` and first looks for methods of this
type. Only if there is none does it go on to the storage of the component, by `Deref`. The function of `x` is such a method, because the
reader asks for `impl X = a::x<ContractState>;`, and a second one there is an error of the compiler. The condition here is stronger: no other function `f`
has a `self` of another type than the state of a contract. A trait with a body for `f`, or
a text with this word that the parser cannot read, leaves the question open. -/
def Project.two (p : Project) (caller home : Home) (x f : String) : Bool := p.all.all fun (m, i) => match i with
  | .impl as _ y gs t ps => !(fnsOf ps).any (·.1.name = f) || (m = home && y = x) ||
      forContract (m = caller && tagged as ["generate_trait"]) gs t ps f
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
              if (s, h.name) ∈ calls && h.name ∈ own && h.name ∉ methods && corelibTraits.all (h.name ∉ ·.2.2) && p.two m home x h.name then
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

/-! ## A wildcard over public literal constants -/

/-- An unsigned decimal literal which is independent of anything else in the module.
The narrower bound on felts also keeps every accepted number below the field modulus. -/
def independentLiteral : ItemC → Bool
  | .const [] true x (.path [t] [] false) (.num s) =>
      let width := [("u8", 8), ("u16", 16), ("u32", 32), ("u64", 64),
                    ("u128", 128), ("felt252", 128)].lookup t
      x.toList.head?.any Char.isUpper &&
        (width.any fun n => s.toNat?.any fun v => v < 2 ^ n)
  | _ => false

/-- A glob adds the same constants to the scope. It does not re-export them. -/
def localLiteral : ItemC → ItemC
  | .const [] true x t e => .const [] false x t e
  | i => i

/-- Re-read precisely the tokens following the import, including a check of the closing
brace. Do not accept a partial parse, an opaque declaration or a second glob. -/
def readAfterGlob (ts : List Token) : Option FileC := do
  let body ← (HairyCairoSpec.Contract.Parser.parse ts.dropLast).toOption
  guard (body.toks = some ts.dropLast ∧ ts = ts.dropLast ++ [.sym "}"])
  guard (body.all fun | .raw .. | .component .. => false | _ => true)
  return body

/-- Look in the immediate parent. Exactly one binding is permitted and it has to be a
plain inline module, without an alternative file, conditional attributes or re-exports. -/
def Project.literals (p : Project) (up : Home) (file : FileC) (x : String) : Option FileC := do
  let [.mod [] true _ items] := file.filter (x ∈ boundNames [·]) | none
  if (p.lookup (x :: up).reverse).isNone && !items.isEmpty && items.all independentLiteral then some items else none

/-- No local declaration, explicit import, generated name, generic parameter or core
name can shadow an imported literal. -/
def globScope (items body : FileC) : Option FileC :=
  let scope := items.map localLiteral ++ body
  if (boundNames scope).Nodup ∧ clean scope = true then some scope else none

/-- The raw syntax is only replaced when the *entire* expansion has checked. -/
def Project.expandGlob (p : Project) (up : Home) (file : FileC) : ItemC → Option ItemC
  | .raw as false e "mod" x (.sym "{" :: .word "use" :: .word "super" :: .sym "::" ::
      .word y :: .sym "::" :: .sym "*" :: .sym ";" :: ts) _ => do
    guard (as = [⟨["starknet", "contract"], [], false⟩])
    let items ← p.literals up file y
    let body ← readAfterGlob ts
    return .mod as e x (← globScope items body)
  | _ => none

/-- Keep the original tree, including its original refusal, on every other input. -/
def Project.expanded (p : Project) : Project :=
  p.map fun (path, file) => (path, file.map fun i => (p.expandGlob path.reverse file i).getD i)

/-- Every binding copied by the rewrite has an exact public definition in the
original module, with the same type and the same literal token. -/
theorem Project.literals_sound {p : Project} {up : Home} {file items : FileC} {x : String}
    (h : p.literals up file x = some items) :
    file.filter (x ∈ boundNames [·]) = [.mod [] true x items] ∧
    (p.lookup (x :: up).reverse).isNone = true ∧
    ∀ i ∈ items, independentLiteral i = true := by
  unfold literals at h
  split at h
  · rename_i y is found
    split at h
    · rename_i passed
      obtain rfl := Option.some.inj h
      have member : ItemC.mod [] true y is ∈ file.filter (x ∈ boundNames [·]) := by
        rw [found]
        exact .head _
      have name := (List.mem_filter.mp member).2
      have eq : x = y := by simpa [boundNames, declaredNames, namesOf, imported, uses] using name
      simp only [Bool.and_eq_true, List.all_eq_true] at passed
      exact ⟨by rw [found, eq], passed.1.1, passed.2⟩
    · contradiction
  · contradiction

/-- Re-parsing accounts for every token between the semicolon and the closing brace. -/
theorem readAfterGlob_sound {ts : List Token} {body : FileC} (h : readAfterGlob ts = some body) :
    body.toks = some ts.dropLast ∧ ts = ts.dropLast ++ [.sym "}"] := by
  unfold readAfterGlob at h
  simp [guard, Option.bind_eq_some_iff] at h
  grind

/-- An accepted scope retains the complete body. Its visible names are unique. -/
theorem globScope_sound {items body scope : FileC} (h : globScope items body = some scope) :
    scope = items.map localLiteral ++ body ∧ (boundNames scope).Nodup ∧ clean scope = true := by
  simp only [globScope] at h
  split at h
  · rename_i yes
    exact ⟨(Option.some.inj h).symm, by rw [← Option.some.inj h]; exact yes⟩
  · contradiction

/-- The original public literals and the newly bound private literals agree in both
directions, including the spelling of each type and numeric token. -/
theorem literal_bindings {items : FileC} (ok : ∀ i ∈ items, independentLiteral i = true)
    {name ty digits : String} :
    ItemC.const [] false name (.path [ty] [] false) (.num digits) ∈ items.map localLiteral ↔
    ItemC.const [] true name (.path [ty] [] false) (.num digits) ∈ items := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, eq⟩
    have := ok i hi
    unfold independentLiteral at this
    split at this
    · simp only [localLiteral, ItemC.const.injEq, TyC.path.injEq, List.cons.injEq, Ex.num.injEq] at eq
      grind
    · contradiction
  · exact fun h => ⟨_, h, rfl⟩

/-- A successful expansion identifies its sole supplying declaration and preserves
the entire remaining contract. All imported bindings are independent literals. -/
theorem Project.expandGlob_sound {p : Project} {up : Home} {file : FileC} {as : List Tag}
    {e : Bool} {x y : String} {ts : List Token} {why : Refusal} {out : ItemC}
    (h : p.expandGlob up file (.raw as false e "mod" x (.sym "{" :: .word "use" :: .word "super" ::
      .sym "::" :: .word y :: .sym "::" :: .sym "*" :: .sym ";" :: ts) why) = some out) :
    as = [⟨["starknet", "contract"], [], false⟩] ∧
    ∃ items body : FileC, file.filter (y ∈ boundNames [·]) = [.mod [] true y items] ∧
      (p.lookup (y :: up).reverse).isNone = true ∧ (∀ i ∈ items, independentLiteral i = true) ∧
      body.toks = some ts.dropLast ∧ ts = ts.dropLast ++ [.sym "}"] ∧
      (boundNames (items.map localLiteral ++ body)).Nodup ∧ clean (items.map localLiteral ++ body) = true ∧
      out = .mod as e x (items.map localLiteral ++ body) := by
  simp [Project.expandGlob, guard, Option.bind_eq_some_iff] at h
  obtain ⟨tag, items, origin, body, text, scope, accepted, rfl⟩ := h
  obtain ⟨unique, inline, literals⟩ := Project.literals_sound origin
  obtain ⟨tokens, close⟩ := readAfterGlob_sound text
  obtain ⟨rfl, distinct, safe⟩ := globScope_sound accepted
  exact ⟨tag, items, body, unique, inline, literals, tokens, close, distinct, safe, rfl⟩

/-! ## All of them -/

/-- **The project as it is read.** -/
def Project.rewritten (p : Project) : Project :=
  let p := p.expanded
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
def Project.variables (p : Project) : List String := p.expanded.all.flatMap fun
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

/-! ## Conditions on the declarations and the report -/

/-- A constant can only be supplied by one plain impl with no generic parameters. The test counts the
resolved trait, including imports under other names, across the whole project. -/
theorem Project.once_witness {p : Project} {home : Home} {x : String} (h : p.once home x = true) :
    ∃ (m : Home) (pub_ : Bool) (name : String) (trail : Bool) (t : TyC) (ps : List Part),
      (p.all.filter fun
        | (at_, .impl _ _ _ _ ty _) => (traitOf p at_ ty).any fun (u, y, _) => u = home && y = x
        | _ => false) = [(m, .impl [] pub_ name ([], trail) t ps)] := by
  unfold Project.once at h
  dsimp only at h
  split at h
  · exact ⟨_, _, _, _, _, _, by assumption⟩
  · contradiction

/-- A scoped impl excluded from the count has a checked tree for its exact text after visibility and resolves to a
different trait. The second parse introduces no trust in the parser. -/
theorem Project.otherTrait_sound {p : Project} {m home : Home} {x name : String} {ts : List Token}
    (h : p.otherTrait m home x name ts = true) :
    ∃ y gs t ps u z args parts,
      (ItemC.impl [] false y gs t ps).toks = some (.word "impl" :: .word name :: ts) ∧
      traitOf p m t = some (u, z, args, parts) ∧ (u ≠ home ∨ z ≠ x) := by
  unfold Project.otherTrait at h
  dsimp only at h
  split at h
  · next y gs t ps _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨text, other⟩ := h
    cases resolved : traitOf p m t with
    | none => simp [resolved] at other
    | some row =>
      obtain ⟨u, z, args, parts⟩ := row
      exact ⟨_, _, _, _, _, _, _, _, text, resolved, by simpa [resolved] using other⟩
  · contradiction

/-- An impl left as text must pass the test for a distinct trait. An unreadable module may contain no impl,
even when an import of everything hides the name of its trait. -/
theorem Project.once_no_hidden {p : Project} {home : Home} {x : String} (h : p.once home x = true)
    {m : Home} {as : List Tag} {inner pub_ : Bool} {kind name : String} {ts : List Token} {why : Refusal}
    (raw : (m, ItemC.raw as inner pub_ kind name ts why) ∈ p.all) :
    (kind = "impl" → as = [] ∧ pub_ = false ∧
      (if inner then p.otherTrait m home x name ts else p.externalDestructor m x ts) = true) ∧
    (kind = "mod" → Token.word "impl" ∉ ts) := by
  unfold Project.once at h
  dsimp only at h
  split at h
  · have checked := List.all_eq_true.mp h _ raw
    constructor
    · rintro rfl
      simpa [and_assoc] using checked
    · rintro rfl
      simpa using checked
  · contradiction

/-- Outside the distinguished component impl, every function with this name takes the state of a
contract as its receiver. Having the state as a trait parameter alone does not suffice. -/
theorem Project.two_receiver {p : Project} {caller home m : Home} {x y f : String} (h : p.two caller home x f = true)
    {as : List Tag} {e : Bool} {gs : List Generic × Bool} {t : TyC} {ps : List Part}
    (decl : (m, ItemC.impl as e y gs t ps) ∈ p.all) (other : ¬(m = home ∧ y = x))
    {head : Head} {b : Option Body} (fn : (head, b) ∈ fnsOf ps) (name : head.name = f) :
    head.params.head?.any (isSelf ownState) = true := by
  have ok := List.all_eq_true.mp h _ decl
  have has : (fnsOf ps).any (·.1.name = f) = true :=
    List.any_eq_true.mpr ⟨(head, b), fn, by simp [name]⟩
  have state : forContract (m = caller && tagged as ["generate_trait"]) gs t ps f = true := by simpa [has, other] using ok
  simp only [forContract, Bool.and_eq_true] at state
  simpa [name] using List.all_eq_true.mp state.2 (head, b) fn

/-- Every new spelling is justified by a direct call of this exact storage member, a method
with the same name in the contract and the project-wide receiver check. -/
theorem namesakes_called {p : Project} {m home : Home} {is : List ItemC} {s f : String}
    (h : (home, s, f) ∈ namesakes p m is) :
    (s, f) ∈ calledIn is ∧
    f ∈ (is.flatMap fun | .impl _ _ _ _ _ ps => (fnsOf ps).map (·.1.name) | _ => []) ∧
    f ∉ methods ∧ corelibTraits.all (f ∉ ·.2.2) = true ∧ ∃ x, p.two m home x f = true := by
  obtain ⟨i, _, included⟩ := List.mem_flatMap.mp h
  split at included
  · split at included
    · contradiction
    · dsimp only at included
      obtain ⟨j, _, has⟩ := List.mem_flatMap.mp included
      split at has
      · split at has
        · contradiction
        · obtain ⟨⟨head, b⟩, _, tag⟩ := List.mem_filterMap.mp has
          dsimp only at tag
          split at tag
          · next rule =>
            simp only [Option.some.injEq, Prod.mk.injEq] at tag
            obtain ⟨rfl, rfl, rfl⟩ := tag
            simp only [Bool.and_eq_true, decide_eq_true_eq] at rule
            exact ⟨rule.1.1.1.1, rule.1.1.1.2, rule.1.1.2, rule.1.2, _, rule.2⟩
          · contradiction
      · contradiction
  · contradiction

/-- The second spelling never replaces the original method. Both have exactly the same
parameters and the same body, including its absence. -/
theorem renamed_keeps_both (all : List (Home × Home × String × String)) (m : Home)
    (as : List Tag) (e : Bool) (x : String) (gs : List Generic × Bool) (t : TyC) (ps : List Part)
    (head : Head) (b : Option Body) (mem : Part.fn head b ∈ ps)
    (gen : tagged as ["generate_trait"] = true)
    (chosen : head.name ∈ (all.filter (·.2.1 = m)).map (·.2.2.2)) :
    match renamed all m (.impl as e x gs t ps) with
    | .impl _ _ _ _ _ parts =>
      let body := b.map (renamedBody ((all.filter (·.1 = m)).map (·.2.2)))
      Part.fn head body ∈ parts ∧ Part.fn { head with name := apart head.name } body ∈ parts
    | _ => False := by
  simp only [renamed]
  constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨.fn head b, mem, ?_⟩ <;> simp [gen, chosen]

/-- No name in the reason has the internal marker used by the rewriter. -/
def MarkerFree (r : Refusal) : Prop :=
  '$' ∉ (match r with | .unsupported s | .invalid s | .mismatch s => s).toList

/-- The readable diagnostic contains no internal marker. -/
theorem plainly_clean (r : Refusal) : MarkerFree (plainly r) := by
  cases r <;> simp [MarkerFree, plainly, plainly.strip]

/-- The rewritten project never exposes an internal name in a refusal, for the contract as a whole, a single
entry point or a component. -/
theorem contractOf_clean (hash : String → Nat) (p : Project) (at_ : List String) (which : Option String) (fuel : Nat) :
    match contractOf hash p at_ which fuel with
    | .error r => MarkerFree r
    | .ok c => (∀ e ∈ c.entries, ∀ r, e.act = .error r → MarkerFree r) ∧ ∀ a ∈ c.unread, MarkerFree a.2 := by
  unfold contractOf
  cases contract hash p.rewritten at_ which fuel with
  | error r => exact plainly_clean r
  | ok c =>
    simp only [Except.mapError, bind, Except.bind]
    let word (x : String) : Felt := Felt.ofNat' (hash x)
    by_cases clash : (p.variables.any fun x => word x = word className ∨ word x + 1 = word className) = true
    · rw [ite_eq_left clash]
      change MarkerFree (.unsupported "a storage variable at the address that stands for the class")
      unfold MarkerFree
      decide
    · rw [ite_eq_right clash]
      constructor
      · intro e mem r err
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
        cases eq : a.act with
        | ok _ => simp [eq, Except.map] at err
        | error reason =>
          simp [eq, Except.map] at err
          exact err ▸ plainly_clean reason
      · intro a mem
        obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp mem
        exact plainly_clean r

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
