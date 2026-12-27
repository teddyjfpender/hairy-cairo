import HairyCairoSpec.Contract.Elaborate

/-!
# The files of a contract

A contract can use modules of other files and packages. A project gives each file the path of its module, such as
`openzeppelin_token::erc20::erc20`. `find` follows a path from a module to the declaration that it names, through
`mod`, `use`, `pub use` and `as`. A path that leaves the given files is refused, and so is a step through a declaration
with an attribute, because `#[cfg(..)]` can remove it. Trusted specification; see docs/spec/24-source-to-sierra.md,
section 24.8, and docs/adr/0079-components-from-source.md.
-/

namespace HairyCairoSpec.Contract.Elab

open HairyCairoSpec.Cairo hiding M

/-- Files with the paths of their modules. -/
abbrev Project := List (List String × FileC)

/-- The path of a module, from the inside outwards: the last step comes first. -/
abbrev Home := List String

/-- A declaration and the module where it stands. -/
abbrev Found := Home × ItemC

/-- The declarations of a module. -/
def Project.items (p : Project) : Home → Option (List ItemC)
  | [] => none
  | x :: up => match p.lookup (x :: up).reverse with
    | some f => some f
    | none => do (← p.items up).findSome? fun | .mod _ _ y is => if x = y then some is else none | _ => none

/-- The name of a declaration, without functions inside impls. -/
def nameOf : ItemC → String
  | .struct _ _ x _ _ | .enum _ _ x _ _ | .trait _ _ x _ _ | .impl _ _ x _ _ _ | .alias _ _ x _ | .mod _ _ x _
  | .file _ _ x | .const _ _ x _ _ => x
  | .fn h _ => h.name
  | .use .. | .component .. => ""

/-- A module that a path can go through: it has no attribute except the one of a component or a contract. -/
def passable : ItemC → Bool
  | .mod as _ _ _ => as.all (· ∈ [⟨["starknet", "component"], [], false⟩, ⟨["starknet", "contract"], [], false⟩])
  | .file as _ _ => as.isEmpty
  | _ => false

mutual
/-- The declaration that the name `x` has in a module. -/
def Project.find (p : Project) (n : Nat) (m : Home) (x : String) : Except Refusal Found :=
  match n with
  | 0 => throw (.unsupported "a path that is too long")
  | n + 1 => do
      let some is := p.items m | throw (.unsupported s!"module `{shown m.reverse}`, which is in no given file")
      let here := is.filter (nameOf · = x)
      let there := is.flatMap fun
        | .use as _ u => (leavesOf [] u).filterMap fun (y, path) => if x = y then some (as.isEmpty, path) else none
        | _ => []
      match here, there with
      | [i], [] => return (m, i)
      | [], [(true, path)] => p.resolve n m path
      | [], [(false, _)] => throw (.unsupported s!"an attribute on the `use` of `{x}`")
      | [], [] => throw (.unsupported s!"`{x}` in module `{shown m.reverse}`")
      | _, _ => throw (.invalid s!"`{x}` twice in module `{shown m.reverse}`")
/-- The declaration that a path names in a module. -/
def Project.resolve (p : Project) (n : Nat) (m : Home) (path : List String) : Except Refusal Found :=
  match n with
  | 0 => throw (.unsupported "a path that is too long")
  | n + 1 => match path with
    | [] => throw (.unsupported "an empty path")
    | "crate" :: rest => p.follow n (m.getLast?.toList) rest
    | "super" :: rest => p.follow n (m.drop 1) rest
    | x :: rest => do
        let is := (p.items m).getD []
        if x ∈ declaredNames is ++ imported is then
          let (m, i) ← p.find n m x
          match rest with
          | [] => return (m, i)
          | _ => if passable i then p.follow n (nameOf i :: m) rest else throw (.unsupported s!"`{shown path}`")
        else if (p.lookup [x]).isSome then p.follow n [x] rest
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
        if passable i then p.follow n (nameOf i :: m) rest else throw (.unsupported s!"`{shown path}`")
end

end HairyCairoSpec.Contract.Elab
