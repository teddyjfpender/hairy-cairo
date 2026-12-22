import HairyCairoSpec.Cairo.Core

/-!
# Evaluation of the core

`eval` is a fuel-indexed interpreter around one open-recursive layer, `step`. Running out of fuel
is `Res.timeout`, which is not an observation: `Meaning.lean` defines behaviours without fuel.

The evaluation order follows `lower/mod.rs` and `lower/context.rs` of `cairo-lang-lowering`
2.22.0. A place inside a tuple is read when the tuple is needed (`Opd`), so with `x = 1` the
expression `(x, { x = 7; x })` is `(7, 7)`. Operands of calls, operations and structs are read
at once. Trusted specification; see docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-! ## Places -/

/-- The field at a path. -/
def Val.get : Val → List Nat → Option Val
  | v, [] => some v
  | .tup vs, k :: ks => vs[k]?.bind (·.get ks)
  | _, _ :: _ => none

/-- Replaces the field at a path. -/
def Val.set : Val → List Nat → Val → Option Val
  | _, [], w => some w
  | .tup vs, k :: ks, w => do
      let v ← vs[k]?
      let v' ← v.set ks w
      some (.tup (vs.set k v'))
  | _, _ :: _, _ => none

/-- The value at a place. -/
def Place.read (env : List Val) (p : Place) : Option Val := env[p.slot]?.bind (·.get p.path)

/-- The values at several places. -/
def Place.readAll (env : List Val) : List Place → Option (List Val)
  | [] => some []
  | p :: ps => do some ((← p.read env) :: (← readAll env ps))

/-- The result of an expression before it is needed. -/
inductive Opd where
  /-- A value. -/
  | val (v : Val)
  /-- A place that has not been read. -/
  | place (p : Place)
  /-- A tuple of such results. -/
  | tup (os : List Opd)

mutual
/-- Reads the places in an operand, now. -/
def Opd.force (env : List Val) : Opd → Option Val
  | .val v => some v
  | .place p => p.read env
  | .tup os => (Opd.forceAll env os).map .tup
/-- `Opd.force` for each operand, from left to right. -/
def Opd.forceAll (env : List Val) : List Opd → Option (List Val)
  | [] => some []
  | o :: os => do some ((← o.force env) :: (← Opd.forceAll env os))
end

mutual
/-- Reads the places whose slot is at or above `base`, because those slots leave scope. -/
def Opd.close (env : List Val) (base : Nat) : Opd → Option Opd
  | .val v => some (.val v)
  | .place p => if p.slot < base then some (.place p) else (p.read env).map .val
  | .tup os => (Opd.closeAll env base os).map .tup
/-- `Opd.close` for each operand. -/
def Opd.closeAll (env : List Val) (base : Nat) : List Opd → Option (List Opd)
  | [] => some []
  | o :: os => do some ((← o.close env base) :: (← Opd.closeAll env base os))
end

/-! ## Computations -/

/-- Why a run stopped before the end of its function. -/
inductive Halt where
  /-- A panic with exactly this data. -/
  | panic (data : List Felt)
  /-- An automatic gas withdrawal failed. A program can also panic with the data upstream uses
  for this; that is `panic`. -/
  | outOfGas
  deriving DecidableEq

/-- A jump on its way to the enclosing loop or function. -/
inductive Jump where
  /-- `break` with a value. -/
  | brk (v : Val)
  /-- `continue`. -/
  | cont
  /-- `return` with a value. -/
  | ret (v : Val)
  deriving DecidableEq

/-- The state of the running function. -/
structure St where
  /-- The frame, bottom slot first. -/
  env : List Val
  /-- Gas sites passed since the start of the whole run. -/
  visits : Nat := 0
  deriving DecidableEq

/-- The result of a computation. -/
inductive Res (α : Type) where
  /-- The fuel was too small. This says nothing about the program. -/
  | timeout
  /-- No rule applies: the program or its input is ill-typed. -/
  | stuck
  /-- The whole run stopped, after this many gas sites. -/
  | halt (h : Halt) (visits : Nat)
  /-- A jump. -/
  | jump (j : Jump) (s : St)
  /-- A result. -/
  | ok (a : α) (s : St)
  deriving DecidableEq

/-- A computation on the running frame. -/
abbrev M (α : Type) := St → Res α

/-- What the next computation can see of the previous one. -/
inductive Flow (α : Type) where
  /-- It gave a result. -/
  | val (a : α)
  /-- It jumped. -/
  | jump (j : Jump)

variable {α β : Type}

/-- The only way to run one computation after another. Nothing can catch a timeout, a stuck
state or a halt. -/
def M.seq (m : M α) (k : Flow α → M β) : M β := fun s =>
  match m s with
  | .timeout => .timeout
  | .stuck => .stuck
  | .halt h n => .halt h n
  | .jump j s' => k (.jump j) s'
  | .ok a s' => k (.val a) s'

/-- Jumps. -/
def M.jump (j : Jump) : M α := fun s => .jump j s

instance : Monad M where
  pure a := fun s => .ok a s
  bind m k := M.seq m fun | .val a => k a | .jump j => M.jump j

/-- No rule applies. -/
def stuck : M α := fun _ => .stuck
/-- Panics. -/
def panic (d : List Felt) : M α := fun s => .halt (.panic d) s.visits
/-- The frame. -/
def getEnv : M (List Val) := fun s => .ok s.env s
/-- Replaces the frame. -/
def setEnv (e : List Val) : M Unit := fun s => .ok () { s with env := e }
/-- Stuck on `none`. -/
def lift : Option α → M α
  | some a => pure a
  | none => stuck
/-- Stuck unless the test holds. -/
def require (b : Bool) : M Unit := if b then pure () else stuck
/-- The result of a corelib operation. -/
def reply : Reply → M Val
  | .value v => pure v
  | .panic d => panic d
  | .stuck => stuck

/-! ## One layer -/

/-- Reads an operand now. -/
def force (o : Opd) : M Val := do lift (o.force (← getEnv))

/-- Runs an expression and reads its result at once. -/
def value (m : M Opd) : M Val := m >>= force

/-- Runs and reads one expression after the other. -/
def values (ev : Expr → M Opd) : List Expr → M (List Val)
  | [] => pure []
  | e :: es => do let v ← value (ev e); let vs ← values ev es; pure (v :: vs)

/-- Runs one expression after the other without reading places. -/
def operands (ev : Expr → M Opd) : List Expr → M (List Opd)
  | [] => pure []
  | e :: es => do let v ← ev e; let vs ← operands ev es; pure (v :: vs)

/-- Runs and reads struct fields in written order. -/
def fieldValues (ev : Expr → M Opd) : List (Nat × Expr) → M (List (Nat × Val))
  | [] => pure []
  | (k, e) :: es => do let v ← value (ev e); let vs ← fieldValues ev es; pure ((k, v) :: vs)

/-- Puts `n` field values into declaration order. A missing field gives `none`. -/
def inOrder (n : Nat) (fs : List (Nat × Val)) : Option (List Val) :=
  (List.range n).mapM fun k => (fs.find? (·.1 = k)).map (·.2)

/-- Writes one place. -/
def writePlace (p : Place) (v : Val) : M Unit := do
  let env ← getEnv
  let old ← lift env[p.slot]?
  let new ← lift (old.set p.path v)
  setEnv (env.set p.slot new)

/-- Writes several places in order, so with aliases the last one wins. -/
def writeAll : List (Place × Val) → M Unit
  | [] => pure ()
  | (p, v) :: r => do writePlace p v; writeAll r

/-- What follows a scope that started above `base` slots: reads what refers to the scope, and
then drops its slots. -/
def leaveScope (base : Nat) : Flow Opd → M Opd
  | .val o => do
      let env ← getEnv
      let o ← lift (o.close env base)
      setEnv (env.take base)
      pure o
  | .jump j => do
      let env ← getEnv
      setEnv (env.take base)
      M.jump j

/-- Runs `m` with one more slot. -/
def inScope (v : Val) (m : M Opd) : M Opd := do
  let env ← getEnv
  setEnv (env ++ [v])
  M.seq m (leaveScope env.length)

/-- The gas site at the start of a function on a call cycle. -/
def enter (visit : M Unit) (site : Bool) : M Unit := if site then visit else pure ()

/-- What a function body gives to its caller. A stray `break` or `continue` is stuck. -/
def returned : Flow Val → M Val
  | .val v => pure v
  | .jump (.ret v) => pure v
  | .jump _ => stuck

/-- What follows a function body: checks the results, restores the caller's frame, and then
writes the `ref` places. -/
def leaveCall (d : Decl) (caller : List Val) (refs : List Place) (out : Val) : M Opd := do
  let env ← getEnv
  let results := env.drop d.args.length
  require (d.out.has out && Ty.hasAll d.refs results)
  setEnv caller
  writeAll (refs.zip results)
  pure (.val out)

/-- One layer of the language. `ev` runs subexpressions and bodies, and `visit` is a gas site. -/
def step (P : Program) (visit : M Unit) (ev : Expr → M Opd) : Expr → M Opd
  | .lit v => pure (.val v)
  | .place p => pure (.place p)
  | .tuple es => do pure (.tup (← operands ev es))
  | .struct fs => do pure (.val (.tup (← lift (inOrder fs.length (← fieldValues ev fs)))))
  | .prim p es => do pure (.val (← reply (p.eval (← values ev es))))
  | .call f as rs => do
      let d ← lift P[f]?
      let vs ← values ev as
      let caller ← getEnv
      let ws ← lift (Place.readAll caller rs)
      require (Ty.hasAll d.args vs && Ty.hasAll d.refs ws)
      enter visit d.site
      setEnv (vs ++ ws)
      let out ← M.seq (value (ev d.body)) returned
      leaveCall d caller rs out
  | .mat _ e arms => do
      match ← value (ev e) with
      | .enm k v => do pure (.val (← value (inScope v (ev (← lift arms[k]?)))))
      | _ => stuck
  | .letE _ e b => do inScope (← value (ev e)) (ev b)
  | .seq _ a b => do let _ ← ev a; ev b
  | .assign p e => do writePlace p (← value (ev e)); pure (.val .unit)
  | .loop t b => do
      visit
      M.seq (ev b) fun
        | .val _ | .jump .cont => ev (.loop t b)
        | .jump (.brk v) => pure (.val v)
        | .jump (.ret v) => M.jump (.ret v)
  | .brk e => do M.jump (.brk (← value (ev e)))
  | .cont => M.jump .cont
  | .ret e => do M.jump (.ret (← value (ev e)))

/-- A gas site. With `cut = some k` the withdrawal after `k` successful ones fails. -/
def visit (cut : Option Nat) : M Unit := fun s =>
  if cut = some s.visits then .halt .outOfGas s.visits
  else .ok () { s with visits := s.visits + 1 }

/-- The interpreter. The first number is fuel, which bounds the nesting depth of `step`. -/
def eval (P : Program) (cut : Option Nat) : Nat → Expr → M Opd
  | 0, _ => fun _ => .timeout
  | n + 1, e => step P (visit cut) (eval P cut n) e

end HairyCairoSpec.Cairo
