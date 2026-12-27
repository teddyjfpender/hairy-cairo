import HairyCairoSpec.Contract.Surface

/-!
# The files of a contract

A contract can use modules of other files and packages. A project gives each file the path of its module, such as
`openzeppelin_token::erc20::erc20`. `Project.step` is the only way from a module to a module inside it. It refuses a name that several
declarations have, and a module with an attribute, because `#[cfg(..)]` can remove it. `items` goes that way from the root of the package to a
module, and everything that asks for the declarations of a module asks `items`: also `placed`, which accepts a file only where its
parent says `mod x;`, and `find` and `resolve`, which follow a path to the declaration that it names, through `mod`, `use`, `pub use`, `super` and
`as`. A path that leaves the given files is refused.
Trusted specification; see docs/spec/24-source-to-sierra.md, section 24.8, and docs/adr/0079-components-from-source.md.
-/

namespace HairyCairoSpec.Contract.Elab

open HairyCairoSpec.Cairo

/-- A path as text. -/
def shown (xs : List String) : String := "::".intercalate xs

/-- The attribute is there. -/
def tagged (as : List Tag) (name : List String) (args : List (List String) := []) : Bool :=
  as.any fun a => a.name = name && a.args = args

mutual
/-- What a `use` brings into scope: each name with its whole path. -/
def leavesOf (front : List String) : Use → List (String × List String)
  | .one path as_ => [(as_.getD (path.getLastD ""), front ++ path)]
  | .group path us _ => leavesOfAll (front ++ path) us
/-- `leavesOf` for each of them. -/
def leavesOfAll (front : List String) : List Use → List (String × List String)
  | [] => []
  | u :: us => leavesOf front u ++ leavesOfAll front us
end

/-- The names that a list of declarations imports, with their paths. -/
def uses (f : List ItemC) : List (String × List String) := f.flatMap fun
  | .use _ _ u => leavesOf [] u
  | _ => []

/-- The names that a list of declarations imports. -/
def imported (f : List ItemC) : List String := (uses f).map (·.1)

/-- The names of the types and traits that the compiler makes for the interface `x`. -/
def generated (x : String) : List String :=
  ["Dispatcher", "DispatcherTrait", "SafeDispatcher", "SafeDispatcherTrait", "LibraryDispatcher", "SafeLibraryDispatcher"].map (x ++ ·)

/-- The names that a declaration gives to something, with those that the compiler adds for its attributes. -/
def namesOf : ItemC → List String
  | .struct _ _ x _ _ | .enum _ _ x _ _ | .alias _ _ x _ | .mod _ _ x _ | .file _ _ x | .const _ _ x _ _ => [x]
  | .trait as _ x _ _ | .raw as _ _ _ x _ _ => x :: if as.any (·.name = ["starknet", "interface"]) then generated x else []
  | .impl as _ x _ t _ => x :: as.flatMap fun a => match a, t with
      | ⟨["generate_trait"], _, _⟩, .path [y] _ _ => [y]
      | ⟨["embeddable_as"], [[y]], _⟩, _ => [y]
      | _, _ => []
  | .fn h _ => [h.name]
  | .use .. | .component .. => []

/-- The names that a list of declarations gives to something. -/
def declaredNames (f : List ItemC) : List String := f.flatMap namesOf

/-- The names that a module binds: its own and the imported ones. -/
def boundNames (f : List ItemC) : List String := declaredNames f ++ imported f

/-- Files with the paths of their modules. -/
abbrev Project := List (List String × FileC)

/-- The path of a module, from the inside outwards: the last step comes first. -/
abbrev Home := List String

/-- A declaration and the module where it stands. -/
abbrev Found := Home × ItemC

/-- The name of a declaration, without those that the compiler adds. -/
def nameOf (i : ItemC) : String := (namesOf i).headD ""

/-- A module that a path can go through: it has no attribute except the one of a component or a contract. -/
def passable : ItemC → Bool
  | .mod as _ _ _ => as.all (· ∈ [⟨["starknet", "component"], [], false⟩, ⟨["starknet", "contract"], [], false⟩])
  | .file as _ _ => as.isEmpty
  | _ => false

/-- **The only step from a module to a module inside it.** `is` are the declarations of the module `up`. Exactly one of them may bind the
name, it must be a module, and it has no attribute that could remove it. A module that is written in its parent has no file, and
one that is not has one. -/
def Project.step (p : Project) (up : Home) (is : List ItemC) (x : String) : Except Refusal (List ItemC) :=
  let name := shown (x :: up).reverse
  match is.filter (x ∈ boundNames [·]), p.lookup (x :: up).reverse with
  | [], _ => throw (.unsupported s!"module `{name}`, which its parent does not declare as `mod {x};`")
  | [i], f => if !passable i then throw (.unsupported s!"module `{name}` with an attribute, or `{x}` is no module") else
      match i, f with
      | .mod _ _ _ inner, none => return inner
      | .file .., some f => return f
      | .file .., none => throw (.unsupported s!"module `{name}`, which is in no given file")
      | _, _ => throw (.unsupported s!"a file for module `{name}`, which its parent does not declare as `mod {x};`")
  | _, _ => throw (.unsupported s!"`{x}` twice in module `{shown up.reverse}`")

/-- The declarations of a module. Its path is followed from the root of its package, with `Project.step`. Only if the root is not given
does a file stand for itself: `placed` allows that for the file of the contract alone. -/
def Project.items (p : Project) : Home → Except Refusal (List ItemC)
  | [] => throw (.unsupported "the parent of a package")
  | x :: up =>
      let alone := (p.lookup ((x :: up).getLast?.toList)).isNone
      match p.lookup (x :: up).reverse, up with
      | some f, [] => return f
      | none, [] => throw (.unsupported s!"package `{x}`, whose root is in no given file")
      | some f, _ => if alone then return f else do p.step up (← p.items up) x
      | none, _ => do p.step up (← p.items up) x

/-- **Every file stands where the project has a place for it.** `Project.step` leads to it from the root of its package: at every step
exactly one declaration has the name, without an attribute that could remove it, and the last one is `mod x;`. So no file can take the place of a
module that is written in its parent.
The file of the contract, at `at_`, can stand alone if no other file of its package is given. The root of any other package must be
used by another file. -/
def Project.placed (p : Project) (at_ : List String) : Except Refusal Unit := do
  let root (x : String) := (p.lookup [x]).isSome
  for (m, _) in p do
    match m.reverse with
    | [] => throw (.invalid "a file without a module")
    | [x] =>
        if at_.head? ≠ some x then
          unless p.any fun (m', f) => m' ≠ m && ((FileC.toks f).getD []).contains (.word x) do
            throw (.unsupported s!"package `{x}`, which no file uses")
    | home =>
        if m = at_ && !root (m.headD "") then
          if p.any fun (m', _) => m' ≠ m && m'.head? = m.head? then
            throw (.unsupported s!"a package without its root `{m.headD ""}`")
        else
          unless root (m.headD "") do throw (.unsupported s!"a package without its root `{m.headD ""}`")
          let _ ← p.items home

/-- The functions of an impl or a trait. -/
def fnsOf (ps : List Part) : List (Head × Option Body) := ps.filterMap fun | .fn h b => some (h, b) | .const .. => none

/-- The names of the functions in a text. -/
def fnWords : List Token → List String
  | .word "fn" :: .word x :: ts => x :: fnWords ts
  | _ :: ts => fnWords ts
  | [] => []

/-- What the name `x` of a declaration stands for. Of what the compiler adds, only the names and the functions are known. -/
def called (x : String) (i : ItemC) : ItemC :=
  let made (k : String) (fs : List String) : ItemC :=
    .raw [] false true k x (fs.flatMap fun f => [.word "fn", .word f]) (.unsupported s!"`{x}`, which the compiler makes")
  if x = nameOf i then i else match i with
    | .trait _ _ y _ ps => made (if x ∈ [y ++ "DispatcherTrait", y ++ "SafeDispatcherTrait"] then "trait" else "struct")
        ((fnsOf ps).map (·.1.name))
    | .raw _ _ _ _ y ts _ => made (if x ∈ [y ++ "DispatcherTrait", y ++ "SafeDispatcherTrait"] then "trait" else "struct") (fnWords ts)
    | .impl as _ _ _ _ ps => if tagged as ["generate_trait"] then made "trait" ((fnsOf ps).map (·.1.name)) else i
    | _ => i

mutual
/-- The declaration that the name `x` has in a module. -/
def Project.find (p : Project) (n : Nat) (m : Home) (x : String) : Except Refusal Found :=
  match n with
  | 0 => throw (.unsupported "a path that is too long")
  | n + 1 => do
      let is ← p.items m
      let here := is.filter (x ∈ namesOf ·)
      let there := is.flatMap fun
        | .use as _ u => (leavesOf [] u).filterMap fun (y, path) => if x = y then some (as.isEmpty, path) else none
        | _ => []
      match here, there with
      | [i], [] => return (m, called x i)
      | [], [(true, path)] => p.resolve n m path
      | [], [(false, _)] => throw (.unsupported s!"an attribute on the `use` of `{x}`")
      | [], [] => throw (.unsupported s!"`{x}` in module `{shown m.reverse}`")
      | _, _ => throw (.invalid s!"`{x}` twice in module `{shown m.reverse}`")
/-- The declaration that a path names in a module. A name of the module comes before a package, and one that is both is refused. -/
def Project.resolve (p : Project) (n : Nat) (m : Home) (path : List String) : Except Refusal Found :=
  match n with
  | 0 => throw (.unsupported "a path that is too long")
  | n + 1 => match path with
    | [] => throw (.unsupported "an empty path")
    | "crate" :: rest => p.follow n (m.getLast?.toList) rest
    | "super" :: rest => p.follow n (m.drop 1) rest
    | x :: rest => do
        let package := (p.lookup [x]).isSome
        if x ∈ boundNames (← p.items m) then
          if package then throw (.unsupported s!"`{x}`, which is also a package")
          let (m, i) ← p.find n m x
          match rest with
          | [] => return (m, i)
          | _ => p.follow n (nameOf i :: m) rest
        else if package then p.follow n [x] rest
        else throw (.unsupported s!"`{shown path}`, which is in no given file")
/-- The declaration that a path names below a module. -/
def Project.follow (p : Project) (n : Nat) (m : Home) (path : List String) : Except Refusal Found :=
  match n with
  | 0 => throw (.unsupported "a path that is too long")
  | n + 1 => match path with
    | [] => throw (.unsupported "a path that ends at a package")
    | [x] => p.find n m x
    | x :: rest => do
        let (m, i) ← p.find n m x
        p.follow n (nameOf i :: m) rest
end

end HairyCairoSpec.Contract.Elab
