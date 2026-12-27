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
operands. Everything outside the fragment is refused with a reason: an entry point alone if the rest does not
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
  /-- Storage variables. -/
  storage : List (String × T)
  /-- Events. -/
  events : List EventDecl
  /-- The low 250 bits of the Keccak hash of a name. -/
  hash : String → Nat

/-- The hash of a name as a felt. -/
def Env.word (v : Env) (x : String) : Felt := Felt.ofNat' (v.hash x)

/-- Words that can stand for a request to the host. The text of an expression without them has none. -/
def Env.words (v : Env) : List String := me :: v.faces.flatMap fun f => f.fns.map (·.name)

/-- The text of these statements may ask the host. -/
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

/-- One more slot with a name that no program can write. -/
def hidden (c : Ctx) (t : T) : Ctx × Ex :=
  let x := s!"v${c.depth}"
  (c.enter [⟨x, t, ⟨c.depth, []⟩, false⟩], .path [x])

/-- Reads cells of the input into slots and puts the value together. -/
def taken' (c : Ctx) (ls : List (List Nat × Kind)) (why : Kind → Felt) : Pre × Ctx × Expr :=
  let pre : Pre := fun k => ls.foldr (fun l k => .take l.2 (why l.2) k) k
  let c' := { c with depth := c.depth + ls.length }
  (pre, c', (rebuilt ls c.depth).getD (if ls.isEmpty then .lit .unit else .place ⟨c.depth, []⟩))

/-! ## Expressions with system calls -/

mutual
/-- An expression, with the steps before it and the frame after them. -/
def full (n : Nat) (v : Env) (c : Ctx) (e : Ex) : M (Pre × Ctx × Expr × T) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let last (c : Ctx) (pre : Pre) (e : Ex) : M (Pre × Ctx × Expr × T) := do
        let (e, t) ← expr n c e
        return (pre, c, e, t)
      if !v.asks [.expr e true] then return ← last c id e
      match e with
      | .paren e => full n v c e
      | .method (.field (.path ["self$"]) x) "read" [] _ =>
          let some t := v.storage.lookup x | unsupported s!"storage variable `{x}`"
          let ls ← leaves v.faces.length t
          let op ← syscall "StorageRead"
          let pre : Pre := fun k => ls.zipIdx.foldr (fun (l, j) k =>
            .ask op [[.word 0], [.word (v.word x + Felt.ofNat' j)]] (.take l.2 (storeWhy l.2) k)) k
          let (_, c, e) := taken' c ls storeWhy
          return (pre, c, e, t)
      | .method (.field (.path ["self$"]) x) "write" [a] _ =>
          let some t := v.storage.lookup x | unsupported s!"storage variable `{x}`"
          let (pre, c, a, s) ← full n v c a
          conform s t
          let ls ← leaves v.faces.length t
          let op ← syscall "StorageWrite"
          let all := cellsAt ls ⟨c.depth, []⟩
          let post : Pre := fun k => all.zipIdx.foldr (fun (a, j) k =>
            .ask op [[.word 0], [.word (v.word x + Felt.ofNat' j)], [a]] k) k
          return (fun k => pre (.letE a (post k)), c.enter [], .lit .unit, .unit)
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
          let mut pre : Pre := id
          let mut now := c
          let mut slots : List (String × Nat) := []
          for (y, e) in parts do
            let some (_, _, t) := d.fields.find? (·.2.1 = y) | invalid s!"`{x}` has no field `{y}`"
            let (p, c', e, s) ← full n v now e
            conform s t
            let old := pre
            pre := fun k => old (p (.letE e k))
            slots := (y, c'.depth) :: slots
            now := c'.enter []
          let cells (key : Bool) : M (List Arg) := do
            let found ← d.fields.mapM fun (k, y, t) => do
              if k = key then return cellsAt (← leaves v.faces.length t) ⟨(slots.lookup y).getD 0, []⟩ else return []
            return found.flatten
          let keys ← cells true
          let data ← cells false
          let op ← syscall "EmitEvent"
          let (done, c) := (pre, now)
          return (fun k => done (.ask op [.word (v.word d.variant) :: keys, data] k), c, .lit .unit, .unit)
      | .method (.path ["self$"]) m _ _ => unsupported s!"`self.{m}`"
      | .method r m args _ =>
          let (pre, c, es) ← operands n v c (r :: args)
          let r :: args := es | unsupported "a method without a receiver"
          -- The type of the receiver says whether this is a call of another contract.
          let (r', t) ← expr n c r
          match ← head t with
          | .user (k + 1) =>
              let some f := v.faces[k]? | last c pre (.method r m args false)
              let some h := f.fns.find? (·.name = m) | unsupported s!"method `{m}` of a dispatcher"
              unless f.name ++ "DispatcherTrait" ∈ v.visible do invalid s!"`{f.name}DispatcherTrait` without `use`"
              let params := h.params.drop 1
              unless args.length = params.length do invalid s!"another number of arguments for `{m}`"
              let to := c.depth
              let mut steps : Pre := fun k => pre (.letE r' k)
              let mut now := c.enter []
              let mut cells : List Arg := []
              for (a, p) in args.zip params do
                let t ← typed v.globals v.visible p.ty
                let (a, s) ← expr n now a
                conform s t
                cells := cells ++ cellsAt (← leaves v.faces.length t) ⟨now.depth, []⟩
                let old := steps
                steps := fun k => old (.letE a k)
                now := now.enter []
              let out ← match h.out with | none => pure T.unit | some t => typed v.globals v.visible t
              let ls ← leaves v.faces.length out
              let op ← syscall "CallContract"
              let (post, c, e) := taken' now ls fun _ => why "Returned data too short"
              let (done, all) := (steps, cells)
              return (fun k => done (.ask op [[.at ⟨to, [0]⟩ .address], [.word (v.word m)], all] (post k)), c, e, out)
          | _ => last c pre (.method r m args false)
      | .un op a =>
          let (pre, c, es) ← operands n v c [a]
          last c pre (.un op (es.headD a))
      | .field a x =>
          let (pre, c, es) ← operands n v c [a]
          last c pre (.field (es.headD a) x)
      | .bin op a b =>
          if op ∈ ["=", "+=", "-=", "*=", "/=", "%="] then
            let (pre, c, es) ← operands n v c [b]
            last c pre (.bin op a (es.headD b))
          else if op = "&&" ∨ op = "||" then
            let (pre, c, es) ← operands n v c [a]
            last c pre (.bin op (es.headD a) b)
          else
            let (pre, c, es) ← operands n v c [a, b]
            match es with
            | [a, b] => last c pre (.bin op a b)
            | _ => unsupported "an operator"
      | .call f args trail =>
          let es ← args.mapM fun | .val e => return e | .ref _ => unsupported "`ref` next to a system call"
          let (pre, c, es) ← operands n v c es
          last c pre (.call f (es.map .val) trail)
      | .struct x fs trail =>
          let parts ← fs.mapM fun
            | .short y => return (y, Ex.path [y]) | .full y e => return (y, e)
            | .rest _ => unsupported "`..` next to a system call"
          let (pre, c, es) ← operands n v c (parts.map (·.2))
          last c pre (.struct x ((parts.map (·.1)).zipWith Init.full es) trail)
      | _ => unsupported "a system call at this place"
/-- Operands from left to right. The ones up to the last system call get slots of their own, because Cairo
reads each operand before it evaluates the next one. -/
def operands (n : Nat) (v : Env) (c : Ctx) (es : List Ex) : M (Pre × Ctx × List Ex) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      if !v.asks (es.map (.expr · true)) then return (id, c, es)
      match es with
      | [] => return (id, c, [])
      | e :: es =>
          let (pre, c, e, t) ← full n v c e
          if let .never ← head t then unsupported "a jump next to a system call"
          let (c, x) := hidden c t
          let (more, c, xs) ← operands n v c es
          return (fun k => pre (.letE e (more k)), c, x :: xs)
end

/-! ## Statements -/

/-- What follows the end of a block. -/
inductive After where
  /-- The value of the block is the result of the entry point. -/
  | done
  /-- The value is `()`, and these statements follow with these variables. -/
  | more (vars : List Var) (rest : List Stmt) (then_ : After)

mutual
/-- A block with its continuation. -/
def act (n : Nat) (v : Env) (c : Ctx) (b : List Stmt) (a : After) : M Act :=
  match n with
  | 0 => unsupported "a block that is too long"
  | n + 1 => do
      let binding (p : Pat) (t : Option T) (e : Ex) (rest : List Stmt) : M Act := do
        let (pre, c, e, s) ← full n v c e
        if let .never ← head s then unsupported "`let` with a value that never exists"
        if let some t := t then same s t
        let vs ← binders c false p (t.getD s) ⟨c.depth, []⟩
        return pre (.letE e (← act n v (c.enter vs) rest a))
      match b with
      | [] => finish n v c (.lit .unit) .unit a
      | [.expr e false] => value n v c e a
      | .expr e semi :: rest =>
          if e.blockLike && v.asks [.expr e true] then return ← value n v c e (.more c.vars rest a)
          let (pre, c, e, t) ← full n v c e
          if let .never ← head t then
            unless rest.isEmpty do unsupported "code that is never reached"
            return pre (.letE e (.ret []))
          unless semi do unless (← head t) matches .tup [] do unsupported "a block whose value is not used"
          return pre (.letE e (← act n v (c.enter []) rest a))
      | .bind p e :: rest => binding p none e rest
      | .typed p t e :: rest => binding p (some (← typed v.globals v.visible (named t))) e rest
      | [.ret] => finish n v c (.lit .unit) .unit .done
      | [.retVal e] => value n v c e .done
      | _ => unsupported "a jump at this place"
/-- The last expression of a block. -/
def value (n : Nat) (v : Env) (c : Ctx) (e : Ex) (a : After) : M Act :=
  match n with
  | 0 => unsupported "a block that is too long"
  | n + 1 => do
      let test (q : Ex) : M (Pre × Ctx × Place) := do
        let (pre, c, q, t) ← full n v c q
        same t .bool
        return (fun k => pre (.letE q k), c.enter [], ⟨c.depth, []⟩)
      if !v.asks [.expr e true] then
        let (e, t) ← expr n c e
        return ← finish n v c e t a
      match e with
      | .block b => act n v c b a
      | .when (.test q) b =>
          let (pre, c, p) ← test q
          return pre (.test p (← act n v c b a) (← finish n v c (.lit .unit) .unit a))
      | .ite (.test q) b e =>
          let (pre, c, p) ← test q
          return pre (.test p (← act n v c b a) (← value n v c e a))
      | .when .. | .ite .. | .mat .. | .loop _ | .while .. => unsupported "a system call inside `match`, `if let` or a loop"
      | _ =>
          let (pre, c, e, t) ← full n v c e
          return pre (← finish n v c e t a)
/-- The end of a block with this value. -/
def finish (n : Nat) (v : Env) (c : Ctx) (e : Expr) (t : T) (a : After) : M Act :=
  match n with
  | 0 => unsupported "a block that is too long"
  | n + 1 => do
      match a with
      | .done =>
          conform t c.out
          if let .never ← head t then return .letE e (.ret [])
          return .letE e (.ret (cellsAt (← leaves v.faces.length c.out) ⟨c.depth, []⟩))
      | .more vars rest a =>
          conform t .unit
          if let .never ← head t then return .letE e (.ret [])
          return .letE e (← act n v { c.enter [] with vars } rest a)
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
  let body ← act fuel v c b .done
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

/-- An import that cannot change the meaning of the fragment. A trait of the corelib only adds names of
methods, and the elaborator knows no method that is not its own. -/
def importOk (f : FileC) (path : List String) (x : String) : Bool :=
  x ∉ reserved && match path with
  | "core" :: _ | "starknet" :: _ => true
  | ["super"] => (faces f).any (fun i => x ∈ [i.name, i.name ++ "Dispatcher", i.name ++ "DispatcherTrait"]) ||
      f.any fun | .struct _ _ y _ _ | .enum _ _ y _ _ => x = y | _ => false
  | _ => false

/-- Imports of the corelib that the elaborator knows. -/
def coreImports (is : List ItemC) : List String :=
  let one (path : List String) (x : String) : List String :=
    match (imports [.use (path ++ [x])]).run {} with | .ok (xs, _) => xs | .error _ => []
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
    if x ∈ reserved then throw (.unsupported s!"a declaration of `{x}`")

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
  let known := free.filterMap fun (h, b) => match signature h with | .ok s => some (s, b) | .error _ => none
  let fns := prune (fun xs (s, b) => function { g with fns := xs.map (·.1) } s b fuel) (known.length + 1) known
  let ds := fns.map (·.2)
  let program : Program := ds.zipIdx.map fun (d, k) => { d with site := Program.cyclic ds k }
  unless program.check do throw (.mismatch "the core program is ill-typed")
  let g := { g with fns := fns.map (·.1.1) }
  let known (t : TyC) : Option T := match (typed g visible t).run {} with | .ok (t, _) => some t | .error _ => none
  -- Storage.
  let [vars] := is.filterMap fun | .struct as _ _ ms _ => if tagged as ["storage"] then some ms else none | _ => none
    | throw (.unsupported "a contract without exactly one storage struct")
  unless decide ((vars.map (·.name)).Nodup) do throw (.invalid "a storage variable twice")
  let storage := vars.filterMap fun m => if m.tags.isEmpty then (known m.ty).map (m.name, ·) else none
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
          return (!m.tags.isEmpty, m.name, ← known m.ty)
        guard (decide ((fields.map (·.2.1)).Nodup))
        return ⟨y, x, fields⟩
    | _ => []
  let v : Env := { globals := g, faces := fs, visible, storage, events, hash }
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
