import HairyCairoSpec.Contract.Action
import HairyCairoSpec.Contract.Scope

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

/-! ## Types -/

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
  /-- The impls that the caller must have, or a reason why the function is not read. An impl is named by its trait. -/
  needs : Except Refusal (List (List String)) := .ok []
  /-- The impls that the body has from the parameters of its own impl. -/
  gets : List (List String) := []

/-- What a body can use. A contract has one for its own functions and one for each component: the names are those of
the module where the text stands, and the storage and the events are those of `self` there. The declared types of
every other one are the first types of the contract, so a type keeps its position. -/
structure Env where
  /-- A parameter is `self`, by reference or as a snapshot. -/
  own : Member → Bool
  /-- The names of its module. -/
  names : Names
  /-- The number of dispatchers. They are the types behind `ContractAddress`. -/
  faces : List Face
  /-- The names of the module where the interfaces stand. -/
  outside : Except Refusal Names
  /-- Storage variables: the types of the keys, and the type of the value. A plain variable has no key. -/
  storage : List (String × List T × T)
  /-- Events. -/
  events : List EventDecl
  /-- Functions with `self`. -/
  helpers : List Helper
  /-- Storage members that are components. -/
  components : List String
  /-- The impls that every text here has without a parameter. Only the text of the contract has some. -/
  grants : List (List String) := []
  /-- The low 250 bits of the Keccak hash of a name. -/
  hash : String → Nat

/-- The hash of a name as a felt. -/
def Env.word (v : Env) (x : String) : Felt := Felt.ofNat' (v.hash x)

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

/-- What happens before the rest. -/
abbrev Pre := Act → Act

/-- Reads cells of the input into slots and puts the value together. -/
def taken' (c : Ctx) (ls : List (List Nat × Kind)) (why : Kind → Felt) : Pre × Ctx × Expr :=
  let pre : Pre := fun k => ls.foldr (fun l k => .take l.2 (why l.2) k) k
  let c' := { c with depth := c.depth + ls.length }
  (pre, c', (rebuilt ls c.depth).getD (if ls.isEmpty then .lit .unit else .place ⟨c.depth, []⟩))

/-! ## Expressions with system calls

What follows an expression is a function of its value, so that each branch of a choice can go on with a frame of its
own. A call of a function with `self` puts the body of the function at its place.

**What follows a choice is read once for each branch, but Cairo reads it once.** So each reading must get the same type, and it must not
be the type of its own branch: in `let x = if a { self.b.read() } else { 3 };` the number has the type of `self.b`, and no equation of its own
branch says so. `joined` is the only way from a branch to what follows. All other text stands behind an equation of the
elaborator of chapter 20, or behind a declared type: arguments, results, fields and stored values.

**What follows is read even if no run gets there**, because Cairo takes types from such text too: in
`let x = 200; let y = x + 100; if a { return y; } else { return 0; } self.b.write(x);` the last statement gives `x` its type. `unreached` reads it
and drops the program. -/

/-- What follows a value: from the number of slots in the frame, the value, and its type. -/
abbrev Rest := Nat → Expr → T → M Act

/-- The value `e` never exists. What follows it gives equations between types and nothing else. -/
def unreached (e : Expr) (rest : M Act) : M Act := do
  let _ ← rest
  return .letE e (.ret [])

/-- What follows a value that needs a slot of its own. -/
def kept (k : Nat → T → M Act) : Rest := fun d e t => do
  if let .never ← head t then return ← unreached e (k (d + 1) t)
  return .letE e (← k (d + 1) t)

/-- What follows one of several branches with the common type `j`. The type of the branch is made equal to `j`, and what follows
gets `j`. A branch that never ends has no type to join. -/
def joined (k : Rest) (j : T) : Rest := fun d e t => do
  match ← head t with
  | .never => unreached e (k d e j)
  | _ => do same t j; k d e j

/-- **What follows a branch is always read, and with the common type**, whatever type the branch has. -/
theorem joined_reads {k : Rest} {j t : T} {d : Nat} {e : Expr} {s : State} {r : Act × State}
    (h : (joined k j d e t).run s = .ok r) : ∃ s' a, (k d e j).run s' = .ok (a, r.2) := by
  have through {α β : Type} {x : M α} {f : α → M β} {s : State} {r : β × State} (h : (x >>= f).run s = .ok r) :
      ∃ a s', x.run s = .ok (a, s') ∧ (f a).run s' = .ok r := by
    rw [StateT.run_bind] at h
    cases c : x.run s with
    | error e => rw [c] at h; cases h
    | ok q => rw [c] at h; exact ⟨q.1, q.2, rfl, h⟩
  unfold joined at h
  obtain ⟨_, s', _, h⟩ := through h
  split at h
  · obtain ⟨a, s'', read, h⟩ := through h
    cases h
    exact ⟨s', a, read⟩
  · obtain ⟨_, s'', _, h⟩ := through h
    exact ⟨s'', r.1, h⟩

/-- `joined` for the branch of an `if` without `else`, whose value is `()`. The other path always reads what follows with this type, so a branch
that never ends does not read it again. Otherwise a function with many early returns takes exponential time. -/
def guarded (k : Rest) : Rest := fun d e t => do
  match ← head t with
  | .never => return .letE e (.ret [])
  | _ => do same t .unit; k d e .unit

/-- The place of a function in the text. -/
structure Site where
  /-- What `return` does. -/
  back : Rest
  /-- The functions with `self` around it. -/
  inside : List (List String)
  /-- The impls that the text can give to a function that asks for one. -/
  has : List (List String)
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

/-- The words of these expressions. -/
def wordsOf (es : List Ex) : M (List String) :=
  match Stmt.all (es.map (.expr · true)) with
  | some ts => return ts.filterMap fun | .word x => some x | _ => none
  | none => throw (.mismatch "a tree without a text")

/-- A variable that an element of a tuple names and that a later element may change. A place inside a tuple is read when the
tuple is used (`Opd` in `Cairo/Eval.lean`), so the order of such a tuple is not that of its text. A text can change only a
variable that it names. -/
def disputed (c : Ctx) : List Ex → M (Option String)
  | [] => return none
  | e :: es => do
      let (here, later) := (← wordsOf [e], ← wordsOf es)
      match c.vars.find? fun x => x.mutable && x.name ∈ here && x.name ∈ later with
      | some x => return some x.name
      | none => disputed c es

/-- Refuses a `return` in a field in front of another one. The reader does not say in which order the fields then end. -/
def leaving (fields : List Ex) : M Unit := do
  if "return" ∈ (← wordsOf fields.dropLast) then unsupported "`return` in a field of a struct in front of another field"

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
            (← act n v s c b (guarded k)) (← k (d + 1) (.lit .unit) .unit))
      | .ite (.test q) b e => full n v s c q fun d q t => do
          same t .bool
          let c := { c with depth := d + 1 }
          let k := joined k (← fresh)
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
          leaving (parts.map (·.2))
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
      | .method (.path ["self$"]) m args _ =>
          unless (v.names.scope.offering m).length ≤ 1 do unsupported s!"method `{m}`, which two traits have"
          inline n v s c (.method none m) args k
      | .method r m args _ =>
          if let .field (.path ["self$"]) x := r then if x ∈ v.components then
            liftM (v.names.scope.behind m)
            return ← inline n v s c (.method (some x) m) args k
          if let some (x, ks, new) := accessOf r m args then
            let some (kts, t) := v.storage.lookup x | unsupported s!"storage variable `{x}`"
            unless ks.length = kts.length do unsupported s!"`{x}` with another number of keys"
            for t in accessTraits r m args do unless t ∈ v.names.scope.own do unsupported s!"`{m}` of `{x}` without `use` of `{t}`"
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
              let made := f.name ++ "DispatcherTrait"
              unless (made, ["super", made]) ∈ uses v.names.scope.items do invalid s!"`{f.name}DispatcherTrait` without `use`"
              let params := h.params.drop 1
              unless args.length = params.length do invalid s!"another number of arguments for `{m}`"
              let w ← liftM v.outside
              let ts ← params.mapM fun p => w.typed p.ty
              let out ← match h.out with | none => pure T.unit | some t => w.typed t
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
            if f = ["starknet", x] ∨ f = [x] ∧ x ∈ v.names.scope.own then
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
          leaving (parts.map (·.2))
          operands n v s c (parts.map (·.2)) fun c es => last c (.struct x ((parts.map (·.1)).zipWith Init.full es) trail)
      | .tuple es trail =>
          if let some x ← disputed c es then unsupported s!"a tuple next to a system call, with `{x}` in two elements"
          operands n v s c es fun c es => last c (.tuple es trail)
      | _ => unsupported "a system call at this place"
/-- Operands from left to right. The ones up to the last system call get slots of their own, because Cairo
reads each operand of a call, an operator and a struct before it evaluates the next one. That is the rule of `Cairo/Eval.lean`. The
elements of a tuple are not read at once, so `full` asks `disputed` first. -/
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
      let [⟨_, id, home, h, b, needs, gets⟩] := v.helpers.filter (·.call = f) | unsupported text
      if let some x := (← liftM needs).find? (· ∉ s.has) then
        unsupported s!"{text}, which needs an impl of `{Elab.shown x}` that is not the only one, or that its caller does not ask for"
      let some u := s.units[home]? | unsupported text
      if id ∈ s.inside then unsupported s!"{text}, which calls itself"
      unless (h.params.head?).any u.own do unsupported s!"the type of `self` in {text}"
      let params := h.params.drop 1
      unless args.length = params.length do invalid s!"another number of arguments for {text}"
      unless decide ((params.map (·.name)).Nodup) do invalid "a parameter name twice"
      let ts ← params.mapM fun p => do
        u.names.variable p.name
        unless p.tags.isEmpty && !p.exported do unsupported "an attribute on a parameter"
        if p.how = .ref then unsupported "a `ref` parameter next to `self`"
        u.names.typed p.ty
      let out ← match h.out with | none => pure T.unit | some t => u.names.typed t
      let b ← u.names.body h.name b
      let back : Rest := fun d e t => do
        conform t out
        if let .never ← head t then return ← unreached e (k d e out)
        k d e out
      slots n v s c (args.zip ts) fun d places =>
        let vars := (params.zip (ts.zip places)).map fun (p, t, x) => (⟨p.name, t, ⟨x, []⟩, p.how = .mut⟩ : Var)
        act n u { s with back, inside := id :: s.inside, has := u.grants ++ gets } { c with globals := u.names.globals, vars := vars.reverse, depth := d, out } b back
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
            | none, some (x, m) => do v.names.variable x; pure [⟨x, s', ⟨d, []⟩, m⟩]
            | _, _ => binders c false p (t.getD s') ⟨d, []⟩
          return .letE e' (← act n v s (c.enter vs) rest k)
      match b with
      | [] => k c.depth (.lit .unit) .unit
      | [.expr e false] => full n v s c e k
      | .expr e semi :: rest =>
          if !semi && !e.blockLike then invalid "a statement without a semicolon"
          full n v s c e (kept fun d t => do
            unless semi do unless (← head t) matches .tup [] | .never do unsupported "a block whose value is not used"
            act n v s { c with depth := d } rest k)
      | .bind p e :: rest => binding p none e rest
      | .typed p t e :: rest => binding p (some (← v.names.typed (named t))) e rest
      | [.ret] => do
          let _ ← k c.depth (.lit .unit) .never
          s.back c.depth (.lit .unit) .unit
      | [.retVal e] => do
          let _ ← k c.depth (.lit .unit) .never
          full n v s c e s.back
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
the calldata must be used up, and then the body runs. `gets` are the impls that its own impl asks for. Its result is the returned data. The wrapper first
withdraws gas, and panics with `'Out of gas'` if that fails; `Shows` leaves this case to the claim. -/
def entryBody (units : List Env) (v : Env) (gets : List (List String)) (final : Bool) (h : Head) (b : Body) (fuel : Nat) : M Act := do
  let b ← v.names.body h.name b
  let first :: params := h.params | invalid "an entry point without `self`"
  unless v.own first do unsupported "the type of `self`"
  unless decide ((params.map (·.name)).Nodup) do invalid "a parameter name twice"
  let out ← match h.out with | none => pure T.unit | some t => v.names.typed t
  let mut c : Ctx := { globals := v.names.globals, final, out, vars := [], depth := 0 }
  let mut pre : Pre := id
  let mut j := 1
  for p in params do
    v.names.variable p.name
    unless p.tags.isEmpty && !p.exported do unsupported "an attribute on a parameter"
    if p.how = .ref then unsupported "a `ref` parameter of an entry point"
    let t ← v.names.typed p.ty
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
  let body ← act fuel v ⟨back, [], v.grants ++ gets, units⟩ c b back
  return pre (.over (why "Input too long for arguments") body)

/-- Solves the types and then elaborates with the solution, as `Elab.function` does. -/
def entry (units : List Env) (v : Env) (gets : List (List String)) (h : Head) (b : Body) (fuel : Nat) : Except Refusal Act := do
  let solution : M Unit := do
    let _ ← entryBody units v gets false h b fuel
    for t in (← get).conversions do
      let t ← match ← head t with | .nonzero t => head t | t => pure t
      if let .var _ := t then unsupported "a conversion between types that are not known"
    for t in (← get).lits do
      if let .var k ← head t then solve k .felt
  let (_, s) ← solution.run {}
  let (a, s') ← (entryBody units v gets true h b fuel).run { sub := s.sub }
  -- The solution names its types by the order in which the first run made them.
  unless s'.next = s.next do throw (.mismatch "the second run has other types than the first")
  return a

end HairyCairoSpec.Contract.Elab
