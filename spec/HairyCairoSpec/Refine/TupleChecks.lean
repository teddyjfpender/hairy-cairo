import HairyCairoSpec.Refine.Chain
import HairyCairoSpec.Sierra.Libfuncs.Locals

/-! # Verifying a pair of pending multiplication guarantees across tuple helpers

A helper may flatten and rebuild structs, verify a product, and call another such
helper. Track the two *original* four-cell values through each operation, including
the return values of nested calls. A successful replay proves both the verifications
on a returning path and absence of an ill-typed escape before those verifications.
No function names, type names or prover-supplied summaries are trusted.
-/

namespace HairyCairoSpec.Refine.TupleChecks

open HairyCairoSpec.Sierra

/-- The range-check argument is opaque. A tuple holds whole four-cell products,
identified by position in the original pair, or no cells for the unit type. -/
inductive Packet where
  /-- An opaque range-check value. -/
  | ptr
  /-- A flattened tuple. -/
  | group (labels : List Bool)
  deriving DecidableEq, Repr

/-- Select a producer result, independent of the contents of its cells. -/
def token (x y : Value) (label : Bool) := if label then y else x

/-- Concrete cells represented by a tuple of product labels. -/
def cells (x y : Value) : List Bool → Value
  | [] => []
  | l :: ls => token x y l ++ cells x y ls

/-- Interpretation of a single symbolic value. -/
def Fits (x y : Value) : Packet → Value → Prop
  | .ptr, _ => True
  | .group ls, v => v = cells x y ls

/-- Pointwise interpretation of arguments and return values. -/
inductive FitList (x y : Value) : List Packet → List Value → Prop
  /-- The empty value sequence. -/
  | nil : FitList x y [] []
  /-- Prepend a matching pair. -/
  | cons {p ps v vs} : Fits x y p v → FitList x y ps vs → FitList x y (p :: ps) (v :: vs)

/-- Every tracked variable has the represented value. -/
def Tracks (x y : Value) (M : Env Packet) (V : Env Value) : Prop :=
  ∀ z p, M.find? z = some p → ∃ v, V.find? z = some v ∧ Fits x y p v

variable {x y : Value} {M : Env Packet} {V : Env Value} {ps : List Packet} {vs : List Value}

theorem Tracks.get (h : Tracks x y M V) :
    ∀ {args ps}, M.get args = some ps → ∃ vs, V.get args = some vs ∧ FitList x y ps vs
  | [], ps, read => by cases read; exact ⟨[], rfl, .nil⟩
  | a :: args, ps, read => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at read
    obtain ⟨p, hp, rest, hr, rfl⟩ := read
    obtain ⟨v, hv, matchV⟩ := h a p hp
    obtain ⟨ws, hw, matchW⟩ := Tracks.get h (args := args) hr
    simp only [Env.get] at hw
    exact ⟨v :: ws, by simp [Env.get, List.mapM_cons, hv, hw], .cons matchV matchW⟩

theorem Tracks.drop (h : Tracks x y M V) (args : List Nat) :
    Tracks x y (M.drop args) (V.drop args) := by
  intro z p hp
  rw [Env.find?_drop] at hp ⊢
  split at hp
  · cases hp
  · rename_i absent
    simp only [absent]
    exact h z p hp

theorem Tracks.setAll (h : Tracks x y M V) (fits : FitList x y ps vs) (args : List Nat) :
    Tracks x y (M.setAll args ps) (V.setAll args vs) := by
  induction fits generalizing M V args with
  | nil => cases args <;> exact h
  | @cons p ps v vs head _ ih =>
    cases args with
    | nil => exact h
    | cons a args =>
      apply ih (M := M.set a p) (V := V.set a v) (args := args)
      intro z s lookup
      rw [Env.find?_set] at lookup ⊢
      split at lookup
      · rename_i same
        cases lookup
        exact ⟨v, ite_eq_left same, head⟩
      · rename_i other
        simp only [other, ite_false]
        exact h z s lookup

theorem FitList.ofList (fits : FitList x y ps vs) (args : List Nat) :
    Tracks x y (Env.ofList args ps) (Env.ofList args vs) :=
  Tracks.setAll (M := []) (V := []) (by intro z p h; cases h) fits args

/-- Concatenate the members, refusing to mix a pointer with product cells. -/
def pack : List Packet → Option (List Bool)
  | [] => some []
  | .ptr :: _ => none
  | .group ls :: rest => (pack rest).map (ls ++ ·)

/-- Only boundaries between whole products may be used. Empty fields are allowed. -/
def unpack : List Nat → List Bool → Option (List Packet)
  | [], ls => if ls.isEmpty then some [] else none
  | n :: ns, ls =>
    match n, ls with
    | 0, gs => (unpack ns gs).map (.group [] :: ·)
    | 4, l :: gs => (unpack ns gs).map (.group [l] :: ·)
    | _, _ => none

theorem cells_append (x y : Value) (a b : List Bool) :
    cells x y (a ++ b) = cells x y a ++ cells x y b := by
  induction a <;> simp_all [cells]

theorem pack_sound (fits : FitList x y ps vs) {ls} (ok : pack ps = some ls) :
    vs.flatten = cells x y ls := by
  induction fits generalizing ls with
  | nil => cases ok; rfl
  | @cons p ps v vs head _ ih =>
    cases p with
    | ptr => cases ok
    | group gs =>
      obtain ⟨_, tailOk, rfl⟩ := Option.map_eq_some_iff.mp ok
      change v = cells x y gs at head
      rw [List.flatten_cons, ih tailOk, head, cells_append]

/-- The local inversion proof gives the input bounds of both products. -/
def Ready (x y : Value) := ∀ l, TokenKind.product.Ready (token x y l)

theorem unpack_sound (ready : Ready x y) {sizes : List Nat} {ls : List Bool}
    (ok : unpack sizes ls = some ps) :
    (cells x y ls).length = sizes.sum ∧ FitList x y ps (splitBy sizes (cells x y ls)) := by
  induction sizes generalizing ps ls with
  | nil =>
    cases ls with
    | nil => cases ok; exact ⟨rfl, .nil⟩
    | cons => cases ok
  | cons n ns ih =>
    unfold unpack at ok
    split at ok
    · rename_i ls
      obtain ⟨_, tailOk, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len, rest⟩ := ih tailOk
      simp only [List.sum_cons, Nat.zero_add, len, splitBy, List.take_zero, List.drop_zero]
      exact ⟨trivial, .cons rfl rest⟩
    · rename_i l ls
      obtain ⟨_, tailOk, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len, rest⟩ := ih tailOk
      obtain ⟨a,b,c,d,eq,_,_⟩ := ready l
      simp only [cells, eq, List.cons_append, List.nil_append,
        List.length_cons, List.sum_cons, len, splitBy]
      exact ⟨by omega, .cons (by simp [Fits, cells, eq]) rest⟩
    · cases ok

/-- Only transport, unit drop and the actual multiplication verifier are admitted. -/
inductive Op where
  /-- Store a value without changing its cells. -/
  | save
  /-- Flatten a list of tuple members. -/
  | construct
  /-- Split a tuple along known boundaries. -/
  | deconstruct (sizes : List Nat)
  /-- Discard only the zero-sized unit. -/
  | drop
  /-- Consume one four-cell multiplication guarantee. -/
  | verify (short : Bool)

/-- The concrete Sierra semantics for every admitted operation. -/
def Op.sem : Op → LibfuncSem
  | .save => identity
  | .construct => structConstruct
  | .deconstruct sizes => structDeconstruct sizes
  | .drop => dropValue
  | .verify short => compactVerifyMulSem short

/-- Exact returned arguments and the ordered trace of consumed products. -/
structure Evidence where
  /-- Result values carried to the caller. -/
  outs : List Packet
  /-- The consumed product labels, in order. -/
  checks : List Bool

/-- All labels in the trace have the strong multiplication relation. -/
def Checked (x y : Value) (labels : List Bool) :=
  ∀ l ∈ labels, TokenKind.product.Valid (token x y l)

/-- Symbolic replay of an individual operation. -/
def Op.eval : Op → List Packet → Option Evidence
  | .save, [p] => some ⟨[p], []⟩
  | .construct, ps => (pack ps).map fun labels => ⟨[.group labels], []⟩
  | .deconstruct sizes, [.group labels] =>
      (unpack sizes labels).map fun groups => ⟨groups, []⟩
  | .drop, [.group []] => some ⟨[], []⟩
  | .verify _, [.ptr, .group [l]] => some ⟨[.ptr], [l]⟩
  | _, _ => none

theorem Op.sound {op : Op} {result : Evidence} (ready : Ready x y)
    (fits : FitList x y ps vs) (ok : op.eval ps = some result) :
    op.sem.pre vs ∧ ∀ b ws, op.sem.rel b vs ws →
      FitList x y result.outs ws ∧ Checked x y result.checks := by
  unfold eval at ok
  split at ok
  · cases ok
    cases fits; rename_i head tail; cases tail
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro b ws ⟨_, _, eq, rfl⟩
    cases eq
    exact ⟨.cons head .nil, by simp [Checked]⟩
  · obtain ⟨labels, packOk, rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨trivial, ?_⟩
    rintro b ws ⟨_, rfl⟩
    exact ⟨.cons (pack_sound fits packOk) .nil, by simp [Checked]⟩
  · rename_i ns labels
    obtain ⟨groups, unpackOk, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨len, out⟩ := unpack_sound ready unpackOk
    cases fits with | @cons _ _ v _ head tail =>
      cases tail
      change v = cells x y labels at head
      subst v
      refine ⟨⟨_, rfl, len⟩, ?_⟩
      rintro b ws ⟨_, _, eq, rfl⟩
      cases eq
      exact ⟨out, by simp [Checked]⟩
  · cases ok
    cases fits; rename_i tail; cases tail
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro b ws ⟨_, _, rfl⟩
    exact ⟨.nil, by simp [Checked]⟩
  · rename_i short l
    cases ok
    cases fits with | cons _ tail =>
      cases tail with | @cons _ _ v _ head tail =>
        cases tail
        simp only [Fits, cells, List.append_nil] at head
        subst v
        refine ⟨TokenKind.pre short (ready l) _, ?_⟩
        intro b ws rel
        obtain ⟨checked, _, rfl⟩ := TokenKind.post (k := .product) (short := short) rel
        exact ⟨.cons trivial .nil, by simpa [Checked]⟩
  · cases ok

/-- Source commands the checker can independently reconstruct. -/
inductive Command where
  /-- An invocation with one fallthrough. -/
  | step (op : Op) (args outs : List Nat)
  /-- A direct call with the callee's declared entry and parameters. -/
  | call (entry : Nat) (params args outs : List Nat)
  /-- End of this helper. -/
  | ret (args : List Nat)

/-- The exact source statement, including its successor. -/
def Command.stmt (i : Nat) : Command → PStmt
  | .step op args outs => .invoke (fun _ => op.sem) args [(i+1, outs)]
  | .call entry params args outs => .call entry params args outs
  | .ret args => .ret args

/-- Checks performed before the continuation may be appended to its trace. -/
def Evidence.thenDo (a b : Evidence) : Evidence := ⟨b.outs, a.checks ++ b.checks⟩

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {a b : Evidence}
  {args outs params : List Nat} {entry : Nat}

/-- A successful replay prevents ill-typed exits and ensures every concrete return
provides the promised values and fulfills every recorded product check. -/
structure Good (x y : Value) (P : Nat → Option PStmt) (H : RunContext)
    (i : Nat) (V : Env Value) (a : Evidence) : Prop where
  /-- No invalid typing premise can bypass a verifier. -/
  safe : ¬ IllTyped P H i V
  /-- Every recorded verification has executed before this return. -/
  post : ∀ ret, Returns P H i V ret → FitList x y a.outs ret ∧ Checked x y a.checks

theorem Checked.append {ls ts} (h : Checked x y ls) (k : Checked x y ts) :
    Checked x y (ls ++ ts) := by
  intro l hl
  exact (List.mem_append.mp hl).elim (h l) (k l)

theorem Good.ret (stmt : P i = some (.ret args)) (read : V.get args = some vs)
    (fits : FitList x y ps vs) : Good x y P H i V ⟨ps, []⟩ := by
  constructor
  · intro bad
    cases bad with
    | here h _ _ | invoke h _ _ _ _ _ _ | callIn h _ _ | callRet h _ _ _ _ =>
      rw [stmt] at h; cases h
  · intro ret run
    cases run with
    | ret h vals =>
      rw [stmt] at h; cases h
      rw [read] at vals; cases vals
      exact ⟨fits, by simp [Checked]⟩
    | invoke h _ _ _ _ _ _ | call h _ _ _ _ => rw [stmt] at h; cases h

theorem Good.step {sem : LibfuncSem}
    (stmt : P i = some (.invoke (fun _ => sem) args [(i+1, outs)]))
    (read : V.get args = some vs) (typed : sem.pre vs)
    (next : ∀ branch ws, sem.rel branch vs ws → Checked x y a.checks ∧
      Good x y P H (i+1) ((V.drop args).setAll outs ws) b) :
    Good x y P H i V (a.thenDo b) := by
  have only : ∀ (branch : Nat) t ys, [(i+1, outs)][branch]? = some (t,ys) →
      t = i+1 ∧ ys = outs := by
    intro branch t ys target
    cases branch <;> simp at target
    exact ⟨target.1.symm, target.2.symm⟩
  constructor
  · intro bad
    cases bad with
    | here h vals ne =>
      rw [stmt] at h; cases h
      rw [read] at vals; cases vals
      exact ne typed
    | invoke h vals _ rel target _ rest =>
      rw [stmt] at h; cases h
      rw [read] at vals; cases vals
      obtain ⟨rfl, rfl⟩ := only _ _ _ target
      exact (next _ _ rel).2.safe rest
    | callIn h _ _ | callRet h _ _ _ _ => rw [stmt] at h; cases h
  · intro ret run
    cases run with
    | invoke h vals _ rel target _ rest =>
      rw [stmt] at h; cases h
      rw [read] at vals; cases vals
      obtain ⟨rfl, rfl⟩ := only _ _ _ target
      obtain ⟨first, tail⟩ := next _ _ rel
      obtain ⟨fits, later⟩ := tail.post ret rest
      exact ⟨fits, first.append later⟩
    | ret h _ | call h _ _ _ _ => rw [stmt] at h; cases h

theorem Good.call (stmt : P i = some (.call entry params args outs))
    (read : V.get args = some vs) (callee : Good x y P H entry (Env.ofList params vs) a)
    (next : ∀ ws, FitList x y a.outs ws →
      Good x y P H (i+1) ((V.drop args).setAll outs ws) b) :
    Good x y P H i V (a.thenDo b) := by
  constructor
  · intro bad
    cases bad with
    | callIn h vals bad =>
      rw [stmt] at h; cases h
      rw [read] at vals; cases vals
      exact callee.safe bad
    | callRet h vals run _ rest =>
      rw [stmt] at h; cases h
      rw [read] at vals; cases vals
      exact (next _ (callee.post _ run).1).safe rest
    | here h _ _ | invoke h _ _ _ _ _ _ => rw [stmt] at h; cases h
  · intro ret run
    cases run with
    | call h vals inner _ rest =>
      rw [stmt] at h; cases h
      rw [read] at vals; cases vals
      obtain ⟨returned, first⟩ := callee.post _ inner
      obtain ⟨fits, later⟩ := (next _ returned).post _ rest
      exact ⟨fits, first.append later⟩
    | ret h _ | invoke h _ _ _ _ _ _ => rw [stmt] at h; cases h

/-- Reads cannot alias linear arguments. -/
def arguments (M : Env Packet) (args : List Nat) :=
  if args.Nodup then M.get args else none

theorem Tracks.arguments (h : Tracks x y M V) (read : arguments M args = some ps) :
    ∃ vs, V.get args = some vs ∧ FitList x y ps vs := by
  unfold TupleChecks.arguments at read
  split at read
  · exact h.get read
  · cases read

/-- Replay with both a recursion limit and a total instruction budget. Nested calls
consume their share of the latter before replay resumes at the caller's successor. -/
def run (src : Nat → Option Command) : Nat → Nat → Nat → Env Packet → Option (Evidence × Nat)
  | d+1, k+1, i, M => do
    match ← src i with
    | .ret args => return (⟨← arguments M args, []⟩, k)
    | .step op args outs =>
      let a ← op.eval (← arguments M args)
      guard (outs.Nodup ∧ outs.length = a.outs.length)
      let (b, rem) ← run src d k (i+1) ((M.drop args).setAll outs a.outs)
      return (a.thenDo b, rem)
    | .call entry params args outs =>
      let ps ← arguments M args
      guard (params.Nodup ∧ params.length = ps.length)
      let (a, left) ← run src d k entry (Env.ofList params ps)
      guard (outs.Nodup ∧ outs.length = a.outs.length)
      let (b, rem) ← run src d left (i+1) ((M.drop args).setAll outs a.outs)
      return (a.thenDo b, rem)
  | _, _, _, _ => none

theorem run_sound {src : Nat → Option Command}
    (source : ∀ i cmd, src i = some cmd → P i = some (cmd.stmt i))
    (ready : Ready x y) (tracked : Tracks x y M V) {d k rem : Nat}
    (ok : run src d k i M = some (a, rem)) : Good x y P H i V a := by
  induction d generalizing k i M V a rem with
  | zero => cases ok
  | succ d ih =>
    cases k with
    | zero => cases ok
    | succ k =>
      unfold run at ok
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨cmd, found, ok⟩ := ok
      have stmt := source i cmd found
      cases cmd with
      | ret args =>
        simp only [Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, read, rfl, _⟩ := ok
        obtain ⟨_, readV, fits⟩ := tracked.arguments read
        exact Good.ret stmt readV fits
      | step op args outs =>
        simp only [Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, read, a, eval, _, _, ⟨b, left⟩, later, rfl, _⟩ := ok
        obtain ⟨_, readV, fits⟩ := tracked.arguments read
        obtain ⟨typed, post⟩ := op.sound ready fits eval
        apply Good.step (sem := op.sem) stmt readV typed
        intro branch ws rel
        obtain ⟨carried, checks⟩ := post branch ws rel
        exact ⟨checks, ih ((tracked.drop args).setAll carried outs) later⟩
      | call entry params args outs =>
        simp only [Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, read, _, _, ⟨a, left⟩, inner, _, _, ⟨b, remaining⟩, later, rfl, _⟩ := ok
        obtain ⟨_, readV, fits⟩ := tracked.arguments read
        apply Good.call stmt readV (ih (fits.ofList params) inner)
        exact fun ws carried => ih ((tracked.drop args).setAll carried outs) later

/-- A bounded replay of the complete tuple helper. Both original values must be
consumed once, in either order, and only the range-check value may return. -/
def verified (src : Nat → Option Command) (entry : Nat) (params : List Nat) : Bool :=
  let M := Env.ofList params [.ptr, .group [false,true]]
  match run src 64 64 entry M with
  | some (result, _) =>
    decide (result.outs = [.ptr]) &&
      decide (result.checks = [false,true] ∨ result.checks = [true,false])
  | none => false

/-- Consequence of accepting the helper, independent of the caller. -/
theorem verified_sound {src : Nat → Option Command}
    (source : ∀ i cmd, src i = some cmd → P i = some (cmd.stmt i))
    (ok : verified src entry params = true) (ready : Ready x y)
    (H : RunContext) (r : Value) :
    let W := Env.ofList params [r, x ++ y]
    (¬ IllTyped P H entry W) ∧
      (∀ ret, Returns P H entry W ret → TokenKind.product.Valid x ∧ TokenKind.product.Valid y) := by
  simp only [verified] at ok
  split at ok
  case h_2 => cases ok
  rename_i a left replay
  have fits : FitList x y [.ptr, .group [false,true]] [r,x ++ y] :=
    .cons trivial (.cons (by simp [Fits, cells, token]) .nil)
  have good := run_sound (H := H) source ready (fits.ofList params) replay
  refine ⟨good.safe, ?_⟩
  intro ret ran
  have checks := (good.post ret ran).2
  have order := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2
  constructor
  · exact checks false (by rcases order with f | f <;> simp [f])
  · exact checks true (by rcases order with f | f <;> simp [f])

/-- The caller packs both pending products, stores the pointer and tuple on the
stack and calls a helper verified from the actual source. -/
def Bundle (P : Nat → Option PStmt) (xs : List Nat) (i : Nat) : Prop :=
  ∃ a b g r w entry params src, xs = [a,b] ∧
    P i = some (.invoke (fun _ => structConstruct) [a,b] [(i+1, [g])]) ∧
    P (i+1) = some (.invoke (fun _ => identity) [r] [(i+2, [r])]) ∧
    P (i+2) = some (.invoke (fun _ => identity) [g] [(i+3, [g])]) ∧
    P (i+3) = some (.call entry params [r,g] [w]) ∧
    (∀ j cmd, src j = some cmd → P j = some (cmd.stmt j)) ∧ verified src entry params = true

theorem store {z g : Nat} {v : Value} (tail : Continues P H i V)
    (stmt : P i = some (.invoke (fun _ => identity) [z] [(i+1,[z])]))
    (get : V.get [g] = some [v]) :
    ∃ W, Continues P H (i+1) W ∧ W.get [g] = some [v] := by
  obtain ⟨_, _, _, read, ⟨_, _, rfl, rfl⟩, rest⟩ := tail.next stmt Chain.identity_typed
  exact ⟨_, rest, (Chain.restored read [g]).trans get⟩

theorem Bundle.valid {xs : List Nat} {ys : List Value} (plan : Bundle P xs i)
    (tail : Continues P H i V) (get : V.get xs = some ys)
    (ready : ∀ t ∈ ys, TokenKind.product.Ready t) :
    ∀ t ∈ ys, TokenKind.product.Valid t := by
  obtain ⟨a, b, g, r, w, entry, params, src, rfl, packStmt, saveR, saveG, call, source, ok⟩ := plan
  obtain ⟨_, _, _, read, ⟨_, rfl⟩, after⟩ := tail.next packStmt (fun _ _ => trivial)
  rw [get] at read; cases read
  simp only [Env.get, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at get
  obtain ⟨x, _, _, ⟨y, _, _, rfl, rfl⟩, rfl⟩ := get
  have typed : Ready x y := by
    intro l
    cases l <;> exact ready _ (by simp [token])
  obtain ⟨_, after, getG⟩ := store (g := g) (v := x ++ y) after saveR
    (by simp [Env.get, Env.setAll, Env.find?_set])
  obtain ⟨W, after, getG⟩ := store after saveG getG
  have shape : ∀ vs, W.get [r,g] = some vs → ∃ ptr, vs = [ptr,x ++ y] := by
    intro vs read
    simp only [Env.get] at getG
    rw [Env.get, List.mapM_cons] at read
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at read
    obtain ⟨ptr, _, _, args, rfl⟩ := read
    rw [getG] at args; cases args
    exact ⟨ptr, rfl⟩
  obtain ⟨_, ret, read, ran, _⟩ := after.call call (by
    intro vs read
    obtain ⟨ptr, rfl⟩ := shape vs read
    exact (verified_sound source ok typed H ptr).1)
  obtain ⟨ptr, rfl⟩ := shape _ read
  obtain ⟨first, second⟩ := (verified_sound source ok typed H ptr).2 ret ran
  simpa using And.intro first second

end HairyCairoSpec.Refine.TupleChecks
