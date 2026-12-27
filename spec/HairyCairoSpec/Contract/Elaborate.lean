import HairyCairoSpec.Cairo.Elaborate
import HairyCairoSpec.Contract.Action
import HairyCairoSpec.Contract.Surface

/-!
# From contract files to entry points

What the Starknet plugin of the compiler generates is written here again from the source: the wrapper of an
entry point with its calldata, the addresses and typed access of storage variables, events with their
selectors, and calls through a dispatcher. No output of the compiler is read. Pure expressions go to the
elaborator of `Cairo/Elaborate.lean`.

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
  | .trait as _ x _ fs => if tagged as ["starknet", "interface"] then some ⟨x, fs⟩ else none
  | _ => none

/-- The names that a list of declarations imports. -/
def imported (f : List ItemC) : List String := f.flatMap fun
  | .use _ path none => path.getLast?.toList
  | .use _ _ (some (xs, _)) => xs
  | _ => []

/-- The names that a list of declarations gives to something. -/
def declaredNames (f : List ItemC) : List String := f.flatMap fun
  | .struct _ _ x _ _ | .enum _ _ x _ _ | .trait _ _ x _ _ | .impl _ _ x _ _ | .alias _ _ x _ | .mod _ _ x _ => [x]
  | .fn h _ => [h.name]
  | .use .. | .component .. => []

/-- Names with a meaning of their own in this file. A contract cannot give them another one. -/
def reserved : List String := taken ++ ["starknet", "ContractState", "selector", "Serde", "Store", "Into", "TryInto",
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
  /-- The variant of the enum of events. Its selector is the first key. -/
  variant : String
  /-- The struct. -/
  struct : String
  /-- Fields: whether each one is a key, its name and its type. -/
  fields : List (Bool × String × T)

/-- What the body of an entry point can use. -/
structure Env where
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
  /-- Functions of the contract with `self`: whether they are called as a method, and their text. -/
  helpers : List (Bool × Head × List Stmt)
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
  inside : List String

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
          let some d := v.events.find? fun d => d.struct = x && (only.getD d.variant) = d.variant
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
            return .ask (← syscall "EmitEvent") [.word (v.word d.variant) :: (← cells true), ← cells false] none
              (← k depth (.lit .unit) .unit)
      | .method (.path ["self$"]) m args _ => inline n v s c true m args k
      | .method r m args _ =>
          if let some (x, ks, new) := accessOf r m args then
            let some (kts, t) := v.storage.lookup x | unsupported s!"storage variable `{x}`"
            unless ks.length = kts.length do unsupported s!"`{x}` with another number of keys"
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
            let [x] := f | unsupported s!"function `{shown f}`"
            let es ← (args.drop 1).mapM fun | .val e => return e | .ref _ => unsupported "a second `ref` argument"
            return ← inline n v s c false x es k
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
/-- The body of a function with `self` at the place of its call. Its variables are only its parameters. -/
def inline (n : Nat) (v : Env) (s : Site) (c : Ctx) (method : Bool) (f : String) (args : List Ex) (k : Rest) : M Act :=
  match n with
  | 0 => unsupported "calls that are too deep"
  | n + 1 => do
      let text := if method then s!"`self.{f}`" else s!"function `{f}`"
      let [(_, h, b)] := v.helpers.filter fun x => x.1 = method && x.2.1.name = f | unsupported text
      if f ∈ s.inside then unsupported s!"{text}, which calls itself"
      let params := h.params.drop 1
      unless args.length = params.length do invalid s!"another number of arguments for {text}"
      unless decide ((params.map (·.name)).Nodup) do invalid "a parameter name twice"
      let ts ← params.mapM fun p => do
        nameable p.name
        unless p.tags.isEmpty && !p.exported do unsupported "an attribute on a parameter"
        if p.how = .ref then unsupported "a `ref` parameter next to `self`"
        typed v.globals v.visible p.ty
      let out ← match h.out with | none => pure T.unit | some t => typed v.globals v.visible t
      let back : Rest := fun d e t => do
        conform t out
        if let .never ← head t then return .letE e (.ret [])
        k d e out
      slots n v s c (args.zip ts) fun d places =>
        let vars := (params.zip (ts.zip places)).map fun (p, t, x) => (⟨p.name, t, ⟨x, []⟩, p.how = .mut⟩ : Var)
        act n v ⟨back, f :: s.inside⟩ { c with vars := vars.reverse, depth := d, out } b back
/-- A block and what follows it. -/
def act (n : Nat) (v : Env) (s : Site) (c : Ctx) (b : List Stmt) (k : Rest) : M Act :=
  match n with
  | 0 => unsupported "a block that is too long"
  | n + 1 => do
      let binding (p : Pat) (t : Option T) (e : Ex) (rest : List Stmt) : M Act :=
        full n v s c e fun d e s' => do
          if let .never ← head s' then unsupported "`let` with a value that never exists"
          if let some t := t then same s' t
          let c := { c with depth := d }
          let vs ← binders c false p (t.getD s') ⟨d, []⟩
          return .letE e (← act n v s (c.enter vs) rest k)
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

/-- The parameter is `self`, with this type or a snapshot of it. -/
def isSelf (m : Member) : Bool := m.name = me && m.tags.isEmpty && !m.exported && match m.how, m.ty with
  | .ref, .path ["ContractState"] [] _ => true
  | .val, .snap (.path ["ContractState"] [] _) => true
  | _, _ => false

/-- One run over an entry point, as in the wrapper of the compiler: each parameter is read from the calldata,
the calldata must be used up, and then the body runs. Its result is the returned data. The wrapper first
withdraws gas, and panics with `'Out of gas'` if that fails; `Shows` leaves this case to the claim. -/
def entryBody (v : Env) (final : Bool) (h : Head) (b : List Stmt) (fuel : Nat) : M Act := do
  let first :: params := h.params | invalid "an entry point without `self`"
  unless isSelf first do unsupported "the type of `self`"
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
  let body ← act fuel v ⟨back, []⟩ c b back
  return pre (.over (why "Input too long for arguments") body)

/-- Solves the types and then elaborates with the solution, as `Elab.function` does. -/
def entry (v : Env) (h : Head) (b : List Stmt) (fuel : Nat) : Except Refusal Act := do
  let solution : M Unit := do
    let _ ← entryBody v false h b fuel
    for t in (← get).conversions do
      let t ← match ← head t with | .nonzero t => head t | t => pure t
      if let .var _ := t then unsupported "a conversion between types that are not known"
    for t in (← get).lits do
      if let .var k ← head t then solve k .felt
  let (_, s) ← solution.run {}
  let (a, _) ← (entryBody v true h b fuel).run { sub := s.sub }
  return a

/-! ## Contracts -/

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
  /-- The entry points that its own functions give. A component can add others, which are not listed. -/
  entries : List Entry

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

/-- Names that a contract imports for the reader, which has their meaning: maps, `Zero`, and functions that ask the
host. A contract cannot declare them. -/
def known : List (List String × String) := (["starknet", "storage"], "Map") :: (["core", "num", "traits"], "Zero") ::
  infoFns.map fun f => (["starknet"], f.1)

/-- An import that cannot change the meaning of the fragment. A trait of the corelib only adds names of
methods, and the elaborator knows no method that is not its own. -/
def importOk (f : FileC) (path : List String) (x : String) : Bool :=
  x ∉ reserved && (x ∉ known.map (·.2) || (path, x) ∈ known) && match path with
  | "core" :: _ | "starknet" :: _ => true
  | ["super"] => (faces f).any (fun i => x ∈ [i.name, i.name ++ "Dispatcher", i.name ++ "DispatcherTrait"]) ||
      f.any fun | .struct _ _ y _ _ | .enum _ _ y _ _ => x = y | _ => false
  | _ => false

/-- Imports of the corelib that the elaborator knows. -/
def coreImports (is : List ItemC) : List String :=
  let one (path : List String) (x : String) : List String :=
    if (path, x) = (["core", "num", "traits"], "Zero") then ["Zero"] else match (imports [.use (path ++ [x])]).run {} with | .ok (xs, _) => xs | .error _ => []
  is.flatMap fun
    | .use _ path none => one path.dropLast (path.getLastD "")
    | .use _ path (some (xs, _)) => xs.flatMap (one path)
    | _ => []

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

/-- Refuses a declaration of a contract with an attribute that the reader does not know. -/
def checkTags (i : ItemC) : Except Refusal Unit := do
  let inner (as : List Tag) := onlyTags [["key"], ["substorage"], ["flat"], ["nested"], ["rename"], ["serde"], ["default"]] as
  match i with
  | .fn h _ => onlyTags (["inline"] :: entryTags) h.tags s!"function `{h.name}`"
  | .impl as _ x _ fs =>
      for (h, _) in fs do onlyTags (["inline"] :: entryTags) h.tags s!"function `{h.name}`"
      match exposure as with
      | none => throw (.unsupported s!"an attribute of impl `{x}`")
      | some .hidden =>
          if fs.any fun (h, _) => h.tags.any (·.name ∈ entryTags) then
            throw (.unsupported s!"an entry point without `#[abi(per_item)]` on its impl `{x}`")
      | some _ => pure ()
  | .alias as _ x _ =>
      unless as = [] ∨ as = [⟨["abi"], [["embed_v0"]], false⟩] do throw (.unsupported s!"an attribute of impl `{x}`")
  | .struct as _ x ms _ =>
      unless x = "Storage" ∧ as = [⟨["storage"], [], false⟩] do onlyTags [["derive"]] as s!"struct `{x}`"
      for m in ms do inner m.tags s!"member `{m.name}`"
  | .enum as _ x vs _ =>
      onlyTags (if x = "Event" then [["derive"], ["event"]] else [["derive"]]) as s!"enum `{x}`"
      for (as, y, _) in vs do inner as s!"variant `{y}`"
  | .use .. | .trait .. | .component .. | .mod .. => pure ()

/-- `checkTags` for what the contract can use of its file: interfaces, and types that it imports. -/
def checkFile (f : FileC) (is : List ItemC) : Except Refusal Unit := do
  for i in f do
    match i with
    | .trait as _ x _ hs =>
        if as.any (·.name = ["starknet", "interface"]) then
          unless as = [⟨["starknet", "interface"], [], false⟩] do throw (.unsupported s!"an attribute of trait `{x}`")
          for h in hs do onlyTags [] h.tags s!"function `{h.name}`"
    | .struct _ _ x _ _ | .enum _ _ x _ _ => if x ∈ imported is then checkTags i
    | _ => pure ()
  unless decide (declaredNames f).Nodup do throw (.invalid "a name declared twice in the file")

/-- Refuses a contract with a declaration that could change what the reader says about the others. -/
def checkItems (f : FileC) (is : List ItemC) : Except Refusal Unit := do
  checkFile f is
  for i in is do checkTags i
  for i in is do
    match i with
    | .use _ path names =>
        let (path, xs) := match names with | none => (path.dropLast, path.getLast?.toList) | some (xs, _) => (path, xs)
        for x in xs do unless importOk f path x do throw (.unsupported s!"`use {shown (path ++ [x])}`")
    | .trait .. => throw (.unsupported "a trait inside a contract")
    | .mod .. => throw (.unsupported "a module inside a contract")
    | .impl _ _ x _ fs =>
        for (h, _) in fs do
          unless (h.params.head?).any isSelf && h.name ∉ ["emit"] do
            throw (.unsupported s!"function `{h.name}` of impl `{x}`")
    | .component .. | .alias .. | .struct .. | .enum .. | .fn .. => pure ()
  let names := declaredNames is ++ imported is
  unless decide names.Nodup do throw (.invalid "a name declared twice")
  for x in declaredNames is ++ declaredNames f do
    if x ∈ reserved ++ known.map (·.2) then throw (.unsupported s!"a declaration of `{x}`")

/-- A function whose own attributes make it an external entry point, or a reason against it. -/
def external (h : Head) (b : List Stmt) : Option (Bool × Option String × Head × List Stmt) :=
  match h.tags with
  | [⟨["external"], [["v0"]], _⟩] => some (false, none, h, b)
  | as => if as.any (·.name ∈ entryTags) then some (false, some "attributes of this entry point", h, b) else none

/-- The functions of a contract that are entry points: whether it is the constructor, and a reason against it. -/
def entryFunctions (is : List ItemC) : List (Bool × Option String × Head × List Stmt) := is.flatMap fun
  | .fn h b => match h.tags with
      | [⟨["constructor"], [], _⟩] => [(true, none, h, b)]
      | _ => (external h b).toList
  | .impl as _ _ _ fs => match exposure as with
      | some .all => fs.map fun (h, b) =>
          (false, if h.tags.isEmpty then none else some "attributes of this entry point", h, b)
      | some .marked => fs.filterMap fun (h, b) => external h b
      | some .hidden | none => []
  | _ => []

/-- The types of the keys and of the value of a storage variable. Maps can be nested. -/
def mapped (visible : List String) : Nat → TyC → List TyC × TyC
  | n + 1, .path xs [k, v] trail =>
      if xs = ["starknet", "storage", "Map"] ∨ xs = ["Map"] ∧ "Map" ∈ visible then
        let (ks, t) := mapped visible n v
        (k :: ks, t)
      else ([], .path xs [k, v] trail)
  | _, t => ([], t)

/-- Functions that the body of another one can call with `self`. The trait of a `#[generate_trait]` impl is always
in scope, and another one if the contract imports it. -/
def helpers (is : List ItemC) : List (Bool × Head × List Stmt) := is.flatMap fun
  | .fn h b => if (h.params.head?).any isSelf then [(false, h, b)] else []
  | .impl as _ _ (.path xs _ _) fs =>
      if tagged as ["generate_trait"] ∨ xs.getLast?.any (· ∈ imported is) then fs.map (true, ·) else []
  | _ => []

/-- **A contract of a file.** `which` names it if there are several. -/
def contract (hash : String → Nat) (f : FileC) (which : Option String) (fuel : Nat) : Except Refusal Contract := do
  let found := f.filterMap fun
    | .mod as _ x is =>
        if as.any (·.name = ["starknet", "contract"]) && which.getD x = x then some (as, x, is) else none
    | _ => none
  let [(as, name, is)] := found | throw (.unsupported "a file where the contract is not named, or is not there")
  unless as = [⟨["starknet", "contract"], [], false⟩] do throw (.unsupported "attributes of the contract")
  checkItems f is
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
  -- Pure functions of the module.
  let free := is.filterMap fun
    | .fn h b => if h.tags.all (·.name = ["inline"]) && h.params.all fun m => m.name ≠ me && m.tags.isEmpty then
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
  let typeOf (t : TyC) : Option T := match (typed g visible t).run {} with | .ok (t, _) => some t | .error _ => none
  -- Storage.
  let [vars] := is.filterMap fun | .struct as _ _ ms _ => if tagged as ["storage"] then some ms else none | _ => none
    | throw (.unsupported "a contract without exactly one storage struct")
  unless decide ((vars.map (·.name)).Nodup) do throw (.invalid "a storage variable twice")
  let storage := vars.filterMap fun m => do
    guard m.tags.isEmpty
    let (ks, t) := mapped visible 9 m.ty
    return (m.name, ← ks.mapM typeOf, ← typeOf t)
  -- Events. The struct may stand in the module or, imported, in the file.
  let structs := (is ++ f.filter fun | .struct _ _ x _ _ => x ∈ imported is | _ => false).filterMap fun
    | .struct as _ x ms _ => if as.any fun a => a.name = ["derive"] && ["starknet", "Event"] ∈ a.args then some (x, ms) else none
    | _ => none
  let events := is.flatMap fun
    | .enum as _ "Event" vs _ => if !tagged as ["event"] then [] else vs.filterMap fun (tags, y, t) => do
        guard tags.isEmpty
        let some (.path [x] [] _) := t | none
        let ms ← structs.lookup x
        let fields ← ms.mapM fun m => do
          guard (m.tags.all (· = ⟨["key"], [], false⟩))
          return (!m.tags.isEmpty, m.name, ← typeOf m.ty)
        guard (decide ((fields.map (·.2.1)).Nodup))
        return ⟨y, x, fields⟩
    | _ => []
  let v : Env := { globals := g, faces := fs, visible, storage, events, helpers := helpers is, hash,
                   info := infoFns.map (·.1) |>.filter (· ∈ imported is) }
  let entries : List Entry := (entryFunctions is).map fun (make, bad, h, b) =>
    ({ name := h.name, make, selector := v.word h.name,
       act := match bad with
         | some e => .error (.unsupported e)
         | none => if make && h.name ≠ "constructor" then .error (.invalid "the name of the constructor")
           else entry v h b fuel } : Entry)
  let given : List (Bool × String) := entries.map fun e => (e.make, e.name)
  unless decide given.Nodup do throw (.invalid "two entry points with one name")
  return ⟨name, program, entries⟩

end HairyCairoSpec.Contract.Elab
