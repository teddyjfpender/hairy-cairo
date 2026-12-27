import HairyCairoSpec.Cairo.Elaborate
import HairyCairoSpec.Contract.Action
import HairyCairoSpec.Contract.Surface

/-!
# From contract files to entry points

What the Starknet plugin of the compiler generates is written here again from the source: the wrapper of an
entry point with its calldata, the addresses and typed access of storage variables, events with their
selectors, and calls through a dispatcher. No output of the compiler is read. Pure expressions go to the
elaborator of `Cairo/Elaborate.lean`. This module has the bodies; `Contract/Unit.lean` collects the declarations.

A system call inside an expression becomes a step of its own, in the order in which Cairo evaluates the
operands. A call of a function with `self` is replaced by the body of the function. Everything outside the fragment is refused with a reason: an entry point alone if the rest does not
depend on it, or else the whole contract. The selector function `hash` is a parameter, because the
specification has no Keccak. Trusted specification; see docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoSpec.Contract.Elab

open HairyCairoSpec.Cairo hiding M
open HairyCairoSpec.Cairo.Elab
open HairyCairoSpec.Sierra (SystemCall)

/-! ## Names -/

/-- The text of a panic, as a felt. -/
def why (s : String) : Felt := Felt.ofNat' (s.toList.foldl (fun n c => n * 256 + c.toNat) 0)

/-- A path as text. -/
def shown (xs : List String) : String := "::".intercalate xs

/-- The attribute is there. -/
def tagged (as : List Tag) (name : List String) (args : List (List String) := []) : Bool :=
  as.any fun a => a.name = name && a.args = args

/-- An interface of the file. -/
structure Face where
  /-- The name of its trait. -/
  name : String
  /-- Its functions. -/
  fns : List Head

/-- The interfaces of a file. -/
def faces (f : FileC) : List Face := f.filterMap fun
  | .trait as _ x _ ps => if tagged as ["starknet", "interface"] then
      some ⟨x, ps.filterMap fun | .fn h _ => some h | .const .. => none⟩ else none
  | _ => none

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

/-- The names that a list of declarations gives to something. -/
def declaredNames (f : List ItemC) : List String := f.flatMap fun
  | .struct _ _ x _ _ | .enum _ _ x _ _ | .trait _ _ x _ _ | .impl _ _ x _ _ _ | .alias _ _ x _ | .mod _ _ x _
  | .file _ _ x | .const _ _ x _ _ => [x]
  | .fn h _ => [h.name]
  | .use .. | .component .. => []

/-- Names with a meaning of their own in this file. A contract cannot give them another one. -/
def reserved : List String := taken ++ ["starknet", "ContractState", "ComponentState", "HasComponent", "selector", "Serde", "Store", "Into", "TryInto",
  "Copy", "Drop", "Array", "Span", "never", "bytes31"]

/-! ## Types -/

/-- A type of a contract as a type of the elaborator. `visible` are the names in scope. -/
def plainType (visible : List String) : Nat → TyC → M TyS
  | 0, _ => unsupported "a type that is too deep"
  | n + 1, t => match t with
    | .snap _ => unsupported "a snapshot type here"
    | .tuple ts trail => do return .tuple (← ts.mapM (plainType visible n)) trail
    | .path xs ts trail => do
        let x ← match xs with
          | ["starknet", "ContractAddress"] => pure "ContractAddress"
          | ["ContractAddress"] =>
              if "ContractAddress" ∈ visible then pure "ContractAddress" else invalid "`ContractAddress` without `use`"
          | [x] => pure x
          | _ => unsupported s!"type `{shown xs}`"
        return .name x (← ts.mapM (plainType visible n)) trail

/-- The type that a contract names. -/
def typed (g : Globals) (visible : List String) (t : TyC) : M T := do annotation g (← plainType visible 60 t)

/-- The position of `ContractAddress` among the declared types. -/
abbrev addressType : T := .user 0

/-- The declaration that stands for `ContractAddress`. No program can write the name of its field. -/
def addressDecl : TypeDecl := ⟨"ContractAddress", false, [("felt$", .felt)], true⟩

/-- The struct that the compiler makes for an interface. -/
def dispatcher (x : String) : TypeDecl := ⟨x ++ "Dispatcher", false, [("contract_address", addressType)], false⟩

/-- The cells of a value of this type, in the order of `Serde` and of `Store`: fields with their kinds. The
number of dispatchers says which of the declared types they are. -/
def leaves (dispatchers : Nat) (t : T) : M (List (List Nat × Kind)) := do
  match ← head t with
  | .tup [] => return []
  | .felt => return [([], .felt)]
  | .bool => return [([], .bool)]
  | .int i => if i.signed then unsupported "a signed integer in calldata, storage or an event" else return [([], .int i)]
  | .u256 => return [([0], .int u128), ([1], .int u128)]
  | .user 0 => return [([], .address)]
  | .user (k + 1) =>
      if k < dispatchers then return [([0], .address)] else unsupported "a declared type in calldata, storage or an event"
  | .var _ => return []
  | _ => unsupported "this type in calldata, storage or an event"

/-- The value whose cells are in the slots from `k` on. -/
def rebuilt (ls : List (List Nat × Kind)) (k : Nat) : Option Expr :=
  if ls.all (·.1.isEmpty) then none
  else some (.struct (ls.zipIdx.map fun ((path, _), j) => (path.headD 0, .place ⟨k + j, []⟩)))

/-- The cells of the value at a place. -/
def cellsAt (ls : List (List Nat × Kind)) (p : Place) : List Arg :=
  ls.map fun (path, k) => .at { p with path := p.path ++ path } k

/-- How `Store` of the corelib names a cell that is no value of its type. -/
def storeWhy : Kind → Felt
  | .int t => why s!"StoreU{t.width.bits} - non u{t.width.bits}"
  | .address => why "Non ContractAddress"
  | .felt | .bool => 0

/-! ## The surroundings of a body -/

/-- An event that `emit` accepts by its struct. -/
structure EventDecl where
  /-- The variants around the struct, from the enum of the contract inwards. Their selectors are the first keys. A
  variant with `#[flat]` has none and is left out. -/
  variants : List String
  /-- The struct. -/
  struct : String
  /-- Fields: whether each one is a key, its name and its type. -/
  fields : List (Bool × String × T)

/-- How a body names a function with `self`. -/
inductive Call where
  /-- `self.f(..)`, or `self.x.f(..)` for the component behind the storage member `x`. -/
  | method (on : Option String) (name : String)
  /-- `f(ref self, ..)` or `X::f(ref self, ..)`. -/
  | path (xs : List String)
  deriving DecidableEq

/-- A call as text. -/
def Call.shown : Call → String
  | .method none f => s!"`self.{f}`"
  | .method (some x) f => s!"`self.{x}.{f}`"
  | .path xs => s!"function `{Elab.shown xs}`"

/-- A function that another one can call with `self`. -/
structure Helper where
  /-- How it is called. -/
  call : Call
  /-- Module, impl and name. No two functions share them. -/
  id : List String
  /-- The position of the surroundings in which its body is read. -/
  home : Nat
  /-- The head. -/
  head : Head
  /-- The body. -/
  body : Body

/-- What a body can use. A contract has one for its own functions and one for each component: the names are those of
the module where the text stands, and the storage and the events are those of `self` there. The declared types of
every other one are the first types of the contract, so a type keeps its position. -/
structure Env where
  /-- A parameter is `self`, by reference or as a snapshot. -/
  own : Member → Bool
  /-- Types, functions and imports for the pure part. -/
  globals : Globals
  /-- The number of dispatchers. They are the types behind `ContractAddress`. -/
  faces : List Face
  /-- The names in scope. -/
  visible : List String
  /-- Storage variables: the types of the keys, and the type of the value. A plain variable has no key. -/
  storage : List (String × List T × T)
  /-- Events. -/
  events : List EventDecl
  /-- Functions with `self`. -/
  helpers : List Helper
  /-- Storage members that are components. -/
  components : List String
  /-- Imported functions that ask the host. -/
  info : List String
  /-- The low 250 bits of the Keccak hash of a name. -/
  hash : String → Nat

/-- The hash of a name as a felt. -/
def Env.word (v : Env) (x : String) : Felt := Felt.ofNat' (v.hash x)

/-- Functions of `starknet` that read the information about the execution: the list of the reply and the
position in it. Each of them gives an address. The host is trusted for its range, as in the corelib. -/
def infoFns : List (String × Nat × Nat) := [("get_caller_address", 10, 0), ("get_contract_address", 10, 1)]

/-- Words that can stand for a request to the host or for a jump out of the function. The text of an expression
without them has neither. -/
def Env.words (v : Env) : List String :=
  me :: "return" :: infoFns.map (·.1) ++ v.faces.flatMap fun f => f.fns.map (·.name)

/-- The text of these statements may ask the host or return. -/
def Env.asks (v : Env) (b : List Stmt) : Bool :=
  match Stmt.all b with
  | some ts => ts.any fun | .word x => x ∈ v.words | _ => false
  | none => true

/-- A system call of the host model. -/
def syscall (name : String) : M SystemCall :=
  match Starknet.calls.find? (·.name = name) with
  | some op => return op
  | none => unsupported s!"system call `{name}`"

/-- The statements of a body, if the parser could read them. -/
def stmtsOf (x : String) : Body → M (List Stmt)
  | .read b => return b
  | .text _ (.unsupported why) => unsupported s!"{why} in the body of `{x}`"
  | .text _ (.invalid why) | .text _ (.mismatch why) => invalid s!"{why} in the body of `{x}`"

/-- What happens before the rest. -/
abbrev Pre := Act → Act

/-- Reads cells of the input into slots and puts the value together. -/
def taken' (c : Ctx) (ls : List (List Nat × Kind)) (why : Kind → Felt) : Pre × Ctx × Expr :=
  let pre : Pre := fun k => ls.foldr (fun l k => .take l.2 (why l.2) k) k
  let c' := { c with depth := c.depth + ls.length }
  (pre, c', (rebuilt ls c.depth).getD (if ls.isEmpty then .lit .unit else .place ⟨c.depth, []⟩))

/-! ## Expressions with system calls

What follows an expression is a function of its value, so that each branch of a choice can go on with a frame of its
own. A call of a function with `self` puts the body of the function at its place. -/

/-- What follows a value: from the number of slots in the frame, the value, and its type. -/
abbrev Rest := Nat → Expr → T → M Act

/-- What follows a value that needs a slot of its own. Nothing follows a value that never exists. -/
def kept (k : Nat → T → M Act) : Rest := fun d e t => do
  if let .never ← head t then return .letE e (.ret [])
  return .letE e (← k (d + 1) t)

/-- The place of a function in the text. -/
structure Site where
  /-- What `return` does. -/
  back : Rest
  /-- The functions with `self` around it. -/
  inside : List (List String)
  /-- All surroundings of the contract. `Helper.home` counts them. -/
  units : List Env

/-- One more slot with a name that no program can write. -/
def hidden (c : Ctx) (t : T) : Ctx × Ex :=
  let x := s!"v${c.depth}"
  (c.enter [⟨x, t, ⟨c.depth, []⟩, false⟩], .path [x])

/-- A storage variable with the keys behind it: `self.x.entry(a).entry(b)`. -/
def entryOf : Ex → Option (String × List Ex)
  | .field (.path ["self$"]) x => some (x, [])
  | .method r "entry" [k] _ => (entryOf r).map fun (x, ks) => (x, ks ++ [k])
  | _ => none

/-- An access to storage: whether it writes, the variable, the keys, and the new value. -/
def accessOf (r : Ex) (m : String) (args : List Ex) : Option (String × List Ex × Option Ex) := do
  let (x, ks) ← entryOf r
  match m, args with
  | "read", [] => some (x, ks, none)
  | "read", [k] => some (x, ks ++ [k], none)
  | "write", [a] => some (x, ks, some a)
  | "write", [k, a] => some (x, ks ++ [k], some a)
  | _, _ => none

/-- The traits of `starknet::storage` that this access needs in scope: the one of the method, and the one of `entry`. -/
def accessTraits (r : Ex) (m : String) (args : List Ex) : List String :=
  let plain := args.length = if m = "read" then 0 else 1
  (if m = "read" then (if plain then "StoragePointerReadAccess" else "StorageMapReadAccess")
    else if plain then "StoragePointerWriteAccess" else "StorageMapWriteAccess") ::
    match r with | .method .. => ["StoragePathEntry"] | _ => []

/-- The cells of a key, in the order in which `Hash` of the corelib adds them to the hash state. -/
def keyLeaves (dispatchers : Nat) : Nat → T → M (List (List Nat × Kind))
  | 0, _ => unsupported "a key that is too deep"
  | n + 1, t => do
    match ← head t with
    | .tup (t :: ts) =>
        let parts ← ((t :: ts).zipIdx).mapM fun (t, i) => do
          return (← keyLeaves dispatchers n t).map fun l => (i :: l.1, l.2)
        return parts.flatten
    | t => leaves dispatchers t

/-- The addresses of the cells of a storage variable, for keys in these slots. -/
def Env.address (v : Env) (x : String) (keys : List (Nat × T)) : M (Nat → Arg) := do
  let parts ← keys.mapM fun (slot, t) => do
    return (← keyLeaves v.faces.length 9 t).map fun (path, k) => ((⟨slot, path⟩ : Place), k)
  return fun j => if keys.isEmpty then .word (v.word x + Felt.ofNat' j) else .slot (v.word x) parts.flatten j

/-- A variable whose type the text gives only later, as in `let zero = Zero::zero();`. Such a value never has a type by
default, so it has the one that its uses ask for, or none. -/
def lateBound : Pat → Ex → Option (String × Bool)
  | .bind m x, .call ["Zero", "zero"] [] _ => some (x, m)
  | _, _ => none

/-- The argument that stands for `self`. -/
def isMe : Cairo.Arg → Bool
  | .ref (.path ["self$"]) | .val (.path ["self$"]) => true
  | _ => false

mutual
/-- An expression, the steps before it, and what follows. -/
def full (n : Nat) (v : Env) (s : Site) (c : Ctx) (e : Ex) (k : Rest) : M Act :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let last (c : Ctx) (e : Ex) : M Act := do
        let (e, t) ← expr n c e
        k c.depth e t
      if !v.asks [.expr e true] then return ← last c e
      match e with
      | .paren e => full n v s c e k
      | .block b => act n v s c b k
      | .when (.test q) b => full n v s c q fun d q t => do
          same t .bool
          let c := { c with depth := d + 1 }
          return .letE q (.test ⟨d, []⟩
            (← act n v s c b fun d e t => do conform t .unit; k d e t) (← k (d + 1) (.lit .unit) .unit))
      | .ite (.test q) b e => full n v s c q fun d q t => do
          same t .bool
          let c := { c with depth := d + 1 }
          return .letE q (.test ⟨d, []⟩ (← act n v s c b k) (← full n v s c e k))
      | .when .. | .ite .. | .mat .. | .loop _ | .while .. =>
          unsupported "a system call or `return` inside `match`, `if let` or a loop"
      | .method (.path ["self$"]) "emit" [a] _ =>
          let (x, fs, only) ← match a with
            | .struct x fs _ => pure (x, fs, none)
            | .call ["Event", y] [.val (.struct x fs _)] _ => pure (x, fs, some y)
            | _ => unsupported "`emit` of something that is not written as a struct"
          let some d := v.events.find? fun d => d.struct = x && (only.isNone || only = d.variants.getLast?)
            | unsupported s!"event `{x}`"
          unless only.isSome ∨ (v.events.filter (·.struct = x)).length = 1 do
            unsupported s!"`{x}` in two variants of the enum of events"
          let parts ← fs.mapM fun
            | .short y => return (y, Ex.path [y])
            | .full y e => return (y, e)
            | .rest _ => unsupported "`..` in an event"
          unless decide ((parts.map (·.1)).Nodup) && parts.length = d.fields.length do invalid s!"the fields of `{x}`"
          let given ← parts.mapM fun (y, e) => do
            let some (_, _, t) := d.fields.find? (·.2.1 = y) | invalid s!"`{x}` has no field `{y}`"
            return (e, t)
          slots n v s c given fun depth places => do
            let at_ := (parts.map (·.1)).zip places
            let cells (key : Bool) : M (List Arg) := do
              let found ← d.fields.mapM fun (k, y, t) => do
                if k = key then return cellsAt (← leaves v.faces.length t) ⟨(at_.lookup y).getD 0, []⟩ else return []
              return found.flatten
            return .ask (← syscall "EmitEvent") [d.variants.map (.word <| v.word ·) ++ (← cells true), ← cells false] none
              (← k depth (.lit .unit) .unit)
      | .method (.path ["self$"]) m args _ => inline n v s c (.method none m) args k
      | .method r m args _ =>
          if let .field (.path ["self$"]) x := r then if x ∈ v.components then
            return ← inline n v s c (.method (some x) m) args k
          if let some (x, ks, new) := accessOf r m args then
            let some (kts, t) := v.storage.lookup x | unsupported s!"storage variable `{x}`"
            unless ks.length = kts.length do unsupported s!"`{x}` with another number of keys"
            for t in accessTraits r m args do unless t ∈ v.visible do unsupported s!"`{m}` of `{x}` without `use` of `{t}`"
            let ls ← leaves v.faces.length t
            match new with
            | none => return ← slots n v s c (ks.zip kts) fun d places => do
                let address ← v.address x (places.zip kts)
                let op ← syscall "StorageRead"
                let (_, c, e) := taken' { c with depth := d } ls storeWhy
                return ls.zipIdx.foldr (fun (l, j) k => .ask op [[.word 0], [address j]] none (.take l.2 (storeWhy l.2) k))
                  (← k c.depth e t)
            | some a => return ← slots n v s c (ks.zip kts ++ [(a, t)]) fun d places => do
                let address ← v.address x (places.zip kts)
                let op ← syscall "StorageWrite"
                return (cellsAt ls ⟨d - 1, []⟩).zipIdx.foldr (fun (a, j) k => .ask op [[.word 0], [address j], [a]] none k)
                  (← k d (.lit .unit) .unit)
          operands n v s c (r :: args) fun c es => do
          let r :: args := es | unsupported "a method without a receiver"
          -- The type of the receiver says whether this is a call of another contract.
          let (_, t) ← expr n c r
          match ← head t with
          | .user (i + 1) =>
              let some f := v.faces[i]? | last c (.method r m args false)
              let some h := f.fns.find? (·.name = m) | unsupported s!"method `{m}` of a dispatcher"
              unless f.name ++ "DispatcherTrait" ∈ v.visible do invalid s!"`{f.name}DispatcherTrait` without `use`"
              let params := h.params.drop 1
              unless args.length = params.length do invalid s!"another number of arguments for `{m}`"
              let ts ← params.mapM fun p => typed v.globals v.visible p.ty
              let out ← match h.out with | none => pure T.unit | some t => typed v.globals v.visible t
              slots n v s c ((r, t) :: args.zip ts) fun d places => do
                let cells ← ((places.drop 1).zip ts).mapM fun (x, t) => return cellsAt (← leaves v.faces.length t) ⟨x, []⟩
                let (post, c, e) := taken' { c with depth := d } (← leaves v.faces.length out) fun _ =>
                  why "Returned data too short"
                return .ask (← syscall "CallContract")
                  [[.at ⟨places.headD 0, [0]⟩ .address], [.word (v.word m)], cells.flatten] none (post (← k c.depth e out))
          | _ => last c (.method r m args false)
      | .un op a => operands n v s c [a] fun c es => last c (.un op (es.headD a))
      | .field a x => operands n v s c [a] fun c es => last c (.field (es.headD a) x)
      | .bin op a b =>
          if op ∈ ["=", "+=", "-=", "*=", "/=", "%="] then operands n v s c [b] fun c es => last c (.bin op a (es.headD b))
          else if op = "&&" then full n v s c (.ite (.test a) [.expr b false] (.flag false)) k
          else if op = "||" then full n v s c (.ite (.test a) [.expr (.flag true) false] b) k
          else operands n v s c [a, b] fun c es => match es with
            | [a, b] => last c (.bin op a b)
            | _ => unsupported "an operator"
      | .call f args trail =>
          if let some x := f.getLast? then if let some (list, i) := infoFns.lookup x then
            if f = ["starknet", x] ∨ f = [x] ∧ x ∈ v.info then
              unless args.isEmpty do invalid s!"arguments for `{x}`"
              let next ← k (c.depth + i + 1) (.struct [(0, .place ⟨c.depth + i, []⟩)]) addressType
              return .ask (← syscall "GetExecutionInfo") [] (some list) ((List.range (i + 1)).foldr (fun _ k => .take .felt 0 k) next)
          if args.head?.any isMe then
            let es ← (args.drop 1).mapM fun | .val e => return e | .ref _ => unsupported "a second `ref` argument"
            return ← inline n v s c (.path f) es k
          let es ← args.mapM fun | .val e => return e | .ref _ => unsupported "`ref` next to a system call"
          operands n v s c es fun c es => last c (.call f (es.map .val) trail)
      | .struct x fs trail =>
          let parts ← fs.mapM fun
            | .short y => return (y, Ex.path [y]) | .full y e => return (y, e)
            | .rest _ => unsupported "`..` next to a system call"
          operands n v s c (parts.map (·.2)) fun c es => last c (.struct x ((parts.map (·.1)).zipWith Init.full es) trail)
      | .tuple es trail => operands n v s c es fun c es => last c (.tuple es trail)
      | _ => unsupported "a system call at this place"
/-- Operands from left to right. The ones up to the last system call get slots of their own, because Cairo
reads each operand before it evaluates the next one. -/
def operands (n : Nat) (v : Env) (s : Site) (c : Ctx) (es : List Ex) (k : Ctx → List Ex → M Act) : M Act :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      if !v.asks (es.map (.expr · true)) then return ← k c es
      match es with
      | [] => k c []
      | e :: es => full n v s c e fun d e t => do
          if let .never ← head t then unsupported "a jump next to a system call"
          let (c, x) := hidden { c with depth := d } t
          return .letE e (← operands n v s c es fun c xs => k c (x :: xs))
/-- Values of these types from left to right, each in a slot of its own. -/
def slots (n : Nat) (v : Env) (s : Site) (c : Ctx) (es : List (Ex × T)) (k : Nat → List Nat → M Act) : M Act :=
  match n with
  | 0 => unsupported "a list that is too long"
  | n + 1 => match es with
    | [] => k c.depth []
    | (e, t) :: es => full n v s c e fun d e t' => do
        conform t' t
        kept (fun d _ => slots n v s { c with depth := d } es fun d' xs => k d' ((d - 1) :: xs)) d e t'
/-- The body of a function with `self` at the place of its call. Its variables are only its parameters, and its names
have the meaning that they have at its own place. -/
def inline (n : Nat) (v : Env) (s : Site) (c : Ctx) (f : Call) (args : List Ex) (k : Rest) : M Act :=
  match n with
  | 0 => unsupported "calls that are too deep"
  | n + 1 => do
      let text := f.shown
      let [⟨_, id, home, h, b⟩] := v.helpers.filter (·.call = f) | unsupported text
      let some u := s.units[home]? | unsupported text
      if id ∈ s.inside then unsupported s!"{text}, which calls itself"
      unless (h.params.head?).any u.own do unsupported s!"the type of `self` in {text}"
      let params := h.params.drop 1
      unless args.length = params.length do invalid s!"another number of arguments for {text}"
      unless decide ((params.map (·.name)).Nodup) do invalid "a parameter name twice"
      let ts ← params.mapM fun p => do
        nameable p.name
        unless p.tags.isEmpty && !p.exported do unsupported "an attribute on a parameter"
        if p.how = .ref then unsupported "a `ref` parameter next to `self`"
        typed u.globals u.visible p.ty
      let out ← match h.out with | none => pure T.unit | some t => typed u.globals u.visible t
      let b ← stmtsOf h.name b
      let back : Rest := fun d e t => do
        conform t out
        if let .never ← head t then return .letE e (.ret [])
        k d e out
      slots n v s c (args.zip ts) fun d places =>
        let vars := (params.zip (ts.zip places)).map fun (p, t, x) => (⟨p.name, t, ⟨x, []⟩, p.how = .mut⟩ : Var)
        act n u { s with back, inside := id :: s.inside } { c with globals := u.globals, vars := vars.reverse, depth := d, out } b back
/-- A block and what follows it. -/
def act (n : Nat) (v : Env) (s : Site) (c : Ctx) (b : List Stmt) (k : Rest) : M Act :=
  match n with
  | 0 => unsupported "a block that is too long"
  | n + 1 => do
      let binding (p : Pat) (t : Option T) (e : Ex) (rest : List Stmt) : M Act :=
        full n v s c e fun d e' s' => do
          if let .never ← head s' then unsupported "`let` with a value that never exists"
          if let some t := t then same s' t
          let c := { c with depth := d }
          let vs ← match t, lateBound p e with
            | none, some (x, m) => do nameable x; pure [⟨x, s', ⟨d, []⟩, m⟩]
            | _, _ => binders c false p (t.getD s') ⟨d, []⟩
          return .letE e' (← act n v s (c.enter vs) rest k)
      match b with
      | [] => k c.depth (.lit .unit) .unit
      | [.expr e false] => full n v s c e k
      | .expr e semi :: rest =>
          if !semi && !e.blockLike then invalid "a statement without a semicolon"
          full n v s c e (kept fun d t => do
            unless semi do unless (← head t) matches .tup [] do unsupported "a block whose value is not used"
            act n v s { c with depth := d } rest k)
      | .bind p e :: rest => binding p none e rest
      | .typed p t e :: rest => binding p (some (← typed v.globals v.visible (named t))) e rest
      | [.ret] => s.back c.depth (.lit .unit) .unit
      | [.retVal e] => full n v s c e s.back
      | _ => unsupported "a jump at this place"
/-- A type inside a body, which has no paths. -/
def named : TyS → TyC
  | .name x ts trail => .path [x] (names ts) trail
  | .tuple ts trail => .tuple (names ts) trail
/-- `named` for each type. -/
def names : List TyS → List TyC
  | [] => []
  | t :: ts => named t :: names ts
end

/-! ## Entry points -/

/-- The parameter is `self`, with a type that passes the test or a snapshot of it. -/
def isSelf (state : TyC → Bool) (m : Member) : Bool :=
  m.name = me && m.tags.isEmpty && !m.exported && match m.how, m.ty with
    | .ref, .snap _ => false
    | .ref, t | .val, .snap t => state t
    | _, _ => false

/-- The state of the contract. -/
def ownState : TyC → Bool
  | .path ["ContractState"] [] _ => true
  | _ => false

/-- One run over an entry point, as in the wrapper of the compiler: each parameter is read from the calldata,
the calldata must be used up, and then the body runs. Its result is the returned data. The wrapper first
withdraws gas, and panics with `'Out of gas'` if that fails; `Shows` leaves this case to the claim. -/
def entryBody (units : List Env) (v : Env) (final : Bool) (h : Head) (b : Body) (fuel : Nat) : M Act := do
  let b ← stmtsOf h.name b
  let first :: params := h.params | invalid "an entry point without `self`"
  unless v.own first do unsupported "the type of `self`"
  unless decide ((params.map (·.name)).Nodup) do invalid "a parameter name twice"
  let out ← match h.out with | none => pure T.unit | some t => typed v.globals v.visible t
  let mut c : Ctx := { globals := v.globals, final, out, vars := [], depth := 0 }
  let mut pre : Pre := id
  let mut j := 1
  for p in params do
    nameable p.name
    unless p.tags.isEmpty && !p.exported do unsupported "an attribute on a parameter"
    if p.how = .ref then unsupported "a `ref` parameter of an entry point"
    let t ← typed v.globals v.visible p.ty
    let ls ← leaves v.faces.length t
    let message := why s!"Failed to deserialize param #{j}"
    let (read, c', e) := taken' c ls fun _ => message
    let old := pre
    let x (slot : Nat) : Var := ⟨p.name, t, ⟨slot, []⟩, p.how = .mut⟩
    if ls.length = 1 && (rebuilt ls 0).isNone then
      pre := fun k => old (read k)
      c := { c' with vars := x c.depth :: c.vars }
    else
      pre := fun k => old (read (.letE e k))
      c := c'.enter [x c'.depth]
    j := j + 1
  let back : Rest := fun d e t => do
    conform t out
    kept (fun d _ => return .ret (cellsAt (← leaves v.faces.length out) ⟨d - 1, []⟩)) d e t
  let body ← act fuel v ⟨back, [], units⟩ c b back
  return pre (.over (why "Input too long for arguments") body)

/-- Solves the types and then elaborates with the solution, as `Elab.function` does. -/
def entry (units : List Env) (v : Env) (h : Head) (b : Body) (fuel : Nat) : Except Refusal Act := do
  let solution : M Unit := do
    let _ ← entryBody units v false h b fuel
    for t in (← get).conversions do
      let t ← match ← head t with | .nonzero t => head t | t => pure t
      if let .var _ := t then unsupported "a conversion between types that are not known"
    for t in (← get).lits do
      if let .var k ← head t then solve k .felt
  let (_, s) ← solution.run {}
  let (a, _) ← (entryBody units v true h b fuel).run { sub := s.sub }
  return a

end HairyCairoSpec.Contract.Elab
