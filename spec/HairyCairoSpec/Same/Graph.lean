import HairyCairoSpec.Same.Expressions

/-!
# The checker for the same behaviour

An untrusted producer supplies a graph. Each node pairs a statement of one program with one of the
other. It gives the value of each variable on both sides as an expression over the same atoms, and what
the branches that were taken say. System calls, withdrawals of gas and operations that leave
the prover a choice happen in both programs together. Everything else may happen in one program
alone, at any time: functions of known values, their branches, jumps, refunds, and calls and returns of
functions that the other program does not call.

Nothing is said about gas.
-/

namespace HairyCairoSpec.Same

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Improve (Val Slot Opened Shift stays)
open HairyCairoSpec.Simulation (Row Listing)

/-! ## The witness -/

/-- Variables of one program and their values. -/
abbrev Places := List (Slot × Ex)

/-- A node and what its atoms stand for. -/
structure Go where
  /-- The node. -/
  to : Nat
  /-- The expression for each atom of the node. Without it, atoms keep their meaning. -/
  sub : Option (Array Ex)
deriving Repr, Inhabited

/-- What to put for an atom. -/
def Go.ex (g : Go) (c : Nat) : Ex :=
  match g.sub with
  | some es => (es[c]?).getD .nil
  | none => .atom c

/-- An expression of the node over the atoms before the move. -/
def Go.put (g : Go) (e : Ex) : Ex :=
  match g.sub with
  | some _ => (e.sub g.ex).1
  | none => e

/-- One way in which a pair of functions returns: the results of both, over the same atoms. -/
structure Deal where
  /-- Results of the old function. -/
  old : List Ex
  /-- Results of the new function. -/
  new : List Ex
  /-- What is known. -/
  known : Known
deriving Repr, Inhabited

/-- The proposed move, with the nodes that follow. -/
inductive Tag where
  /-- The same operation in both, with a node for each branch. -/
  | op (next : List Go)
  /-- A call in both, with a node for each way in which the functions return. -/
  | call (enter : Go) (resumes : List Go)
  /-- Both return, in this way. The expressions stand for its atoms. -/
  | ret (way : Go)
  /-- The old program moves alone, with a node for each branch that is possible. -/
  | left (next : List Go)
  /-- The new program moves alone. -/
  | right (next : List Go)
deriving Repr, Inhabited

/-- One pair of places. -/
structure Node where
  /-- Statement of the old program. -/
  src : Nat
  /-- Statement of the new program. -/
  tgt : Nat
  /-- Variables of the old program. -/
  old : Places
  /-- Variables of the new program. -/
  new : Places
  /-- Calls that only the old program has opened. -/
  held : Opened
  /-- Calls that only the new program has opened. -/
  held' : Opened
  /-- What is known. -/
  known : Known
  /-- What happens next. -/
  tag : Tag
  /-- Bounds the moves of the old program alone. -/
  rank : Nat
  /-- Bounds the moves of the new program alone. -/
  rank' : Nat
  /-- The ways in which the running functions return, by position. -/
  post : Nat
deriving Repr, Inhabited

/-! ## The checks -/

/-- The places after the program binds results to `xs`. -/
def Places.bind (ps : Places) (args xs : List Nat) (rs : List Ex) : Places :=
  (xs.zip rs).map (fun x => ((0, x.1), x.2)) ++ ps.filter fun p => stays args xs p.1

/-- The values of operands. -/
def Places.reads (ps : Places) (args : List Nat) : Option (List Ex) :=
  args.mapM fun x => ps.lookup (0, x)

/-- All places after a call or a return. -/
def Places.shift (ps : Places) (s : Shift) : Places :=
  ps.filterMap fun p => (s.slot p.1).map (·, p.2)

/-- One outcome of a move of one program alone. -/
structure Alone where
  /-- Next statement. -/
  to : Nat
  /-- Its places afterwards. -/
  places : Places
  /-- What the branch says. -/
  known : Known
  /-- The open calls afterwards. -/
  held : Opened
deriving Inhabited

/-- Branch `b` of a function. -/
def branched (ks : Known) (cursors hidden : Nat) (f : Fn) (es : List Ex) (args : List Nat)
    (ps : Places) (held : Opened) (b : Nat) (br : Nat × List Nat) : Alone :=
  let new := learned (.make (.index f) (es.drop hidden)) b
  ⟨br.1, ps.bind args br.2 (es.take cursors ++ (List.range (br.2.length - cursors)).map fun j =>
      Known.close (new :: ks) (.make (.result f j) (es.drop hidden))), [new], held⟩

/-- The outcomes of a move of `p` alone at statement `i`. -/
def alone (decl : Nat → Option Decl) (p : Listing) (i : Nat) (held : Opened) (ps : Places)
    (ks : Known) : Option (List Alone) :=
  match p.rows[i]? with
  | some (.skip t) => some [⟨t, ps, [], held⟩]
  | some (.op lib _ args brs) => do
    let es ← ps.reads args
    match decl lib with
    | some (.sure k f h) =>
      let es := es.map ks.settled
      if brs.map (·.2.length) = f.widths.map (k + ·) ∧ k ≤ args.length ∧ f.widths ≠ [] ∧
          brs.all (·.2.Nodup) then
        match ks.decide (.make (.index f) (es.drop h)) with
        | some b => (brs[b]?).map fun br => [branched ks k h f es args ps held b br]
        | none => some (brs.zipIdx.map fun x => branched ks k h f es args ps held x.2 x.1)
      else none
    | some .refund => match brs with
      | [(t, xs)] =>
        if args.length = xs.length ∧ xs.Nodup then some [⟨t, ps.bind args xs es, [], held⟩] else none
      | _ => none
    | _ => none
  | some (.call entry params args xs) =>
    if args.length = params.length ∧ params.Nodup ∧ (ps.reads args).isSome
    then some [⟨entry, ps.shift (.enter args params), [], (i + 1, xs) :: held⟩] else none
  | some (.ret args) => match held with
    | (pc, xs) :: held => if args.length = xs.length ∧ xs.Nodup ∧ (ps.reads args).isSome
        then some [⟨pc, ps.shift (.leave args xs), [], held⟩] else none
    | [] => none
  | _ => none

/-- Every claim about a variable is right, if the atoms stand for the expressions of `g`. -/
def Places.claims (ks : Known) (g : Go) (ps : Places) (claimed : Places) : Bool :=
  (g.sub.isNone && claimed.isSublist ps) || claimed.all fun t => match ps.lookup t.1 with
    | some e => ks.equal e (g.put t.2)
    | none => false

/-- Everything that is claimed to be known is known. -/
def Known.claims (ks : Known) (g : Go) (claimed : Known) : Bool :=
  (g.sub.isNone && claimed.isSublist ks) || claimed.all fun t => ks.decide (g.put t.1) = some t.2

/-- The node of `g` is right in this state. -/
def fits (nodes : Array Node) (g : Go) (i j : Nat) (old new : Places) (held held' : Opened)
    (ks : Known) : Bool :=
  match nodes[g.to]? with
  | some m => m.src = i ∧ m.tgt = j ∧ m.held = held ∧ m.held' = held' ∧ old.claims ks g m.old ∧
      new.claims ks g m.new ∧ ks.claims g m.known
  | none => false

/-- The ways in which the functions of a node return. -/
def deals (posts : Array (List Deal)) (nodes : Array Node) (c : Nat) : List Deal :=
  ((nodes[c]?).bind (posts[·.post]?)).getD []

/-- The node belongs to functions that return in the same ways. -/
def stay (nodes : Array Node) (g : Go) (post : Nat) : Bool :=
  (nodes[g.to]?).any (·.post = post)

/-- One more than the largest atom of a node. -/
def Node.fresh (x : Node) : Nat :=
  let places (ps : Places) (m : Nat) := ps.foldl (fun m p => max m p.2.top) m
  x.known.foldl (fun m e => max m e.1.top) (places x.new (places x.old 0))

/-- No atom of the node is as large as `n`. -/
def Node.below (x : Node) (n : Nat) : Bool :=
  x.old.all (·.2.top ≤ n) ∧ x.new.all (·.2.top ≤ n) ∧ x.known.all (·.1.top ≤ n)

/-- New atoms for `n` results. -/
def news (fresh n : Nat) : List Ex := (List.range n).map fun j => .atom (fresh + j)

/-- The results of an operation that both programs run, if it is one that they must run together. -/
def Decl.binds (es : List Ex) (fresh n : Nat) : Decl → Option (List Ex)
  | .other k => if k ≤ es.length then
      some (es.take k ++ (List.range (n - k)).map fun j => .atom (fresh + (k + j))) else none
  | .syscall _ | .squash => some (news fresh n)
  | .withdraw => some (es.take 2)
  | .refund => some es
  | .sure .. => none

/-- `Act.Ready`. -/
def Decl.ready (args : List Nat) (brs : List (Nat × List Nat)) : Decl → Bool
  | .withdraw => match brs with
    | (_, xs) :: (_, ys) :: _ => min 2 args.length = xs.length ∧ min 2 args.length = ys.length
    | _ => false
  | .syscall widths => brs.map (·.2.length) = widths
  | _ => true

/-- The same operands. -/
def Known.equals (ks : Known) : List Ex → List Ex → Bool
  | [], [] => true
  | a :: as, b :: bs => ks.equal a b && equals ks as bs
  | _, _ => false

/-- Expressions over other atoms. -/
def Go.all (g : Go) (es : List Ex) : List Ex := es.map g.put

/-- The atoms of a way to return, after those of the caller. -/
def aside (fresh : Nat) (c : Nat) : Ex := .atom (fresh + c)

/-- The places at the start of a function. -/
def params (ps : List Nat) (es : List Ex) : Places := (ps.zip es).map fun x => ((0, x.1), x.2)

section Check

variable (decl : Nat → Option Decl) (p q : Listing) (posts : Array (List Deal)) (nodes : Array Node)

/-- One branch of a common operation. -/
def Node.branch (n : Node) (d : Decl) (args args' : List Nat) (es : List Ex)
    (br br' : Nat × List Nat) (g : Go) : Bool :=
  match d.binds es n.fresh br.2.length with
  | some rs => br.2.length = br'.2.length ∧ br.2.Nodup ∧ br'.2.Nodup ∧ stay nodes g n.post ∧
      fits nodes g br.1 br'.1 (n.old.bind args br.2 rs) (n.new.bind args' br'.2 rs) n.held n.held' n.known
  | none => false

/-- The callers go on after the functions have returned in the way `d`. -/
def Node.resumes (n : Node) (args args' xs xs' : List Nat) (d : Deal) (g : Go) : Bool :=
  let f := aside n.fresh
  d.old.length = xs.length ∧ d.new.length = xs'.length ∧ stay nodes g n.post ∧
    fits nodes g (n.src + 1) (n.tgt + 1) (n.old.bind args xs (d.old.map fun e => (e.sub f).1))
      (n.new.bind args' xs' (d.new.map fun e => (e.sub f).1)) n.held n.held'
      (d.known.map (fun x => ((x.1.sub f).1, x.2)) ++ n.known)

/-- One node. -/
def Node.ok (n : Node) : Bool :=
  match n.tag with
  | .op next => match p.rows[n.src]?, q.rows[n.tgt]? with
    | some (.op lib _ args brs), some (.op lib' _ args' brs') =>
      match decl lib, n.old.reads args, n.new.reads args' with
      | some d, some es, some es' => (lib = lib' ∨ (d = .withdraw ∧ decl lib' = some .withdraw)) ∧
          n.known.equals es es' ∧ n.below n.fresh ∧ brs.length = brs'.length ∧ next.length = brs.length ∧
          d.ready args brs ∧ d.ready args' brs' ∧
          (brs.zip (brs'.zip next)).all fun x => n.branch nodes d args args' es x.1 x.2.1 x.2.2
      | _, _, _ => false
    | _, _ => false
  | .call enter resumes => match p.rows[n.src]?, q.rows[n.tgt]? with
    | some (.call entry ps args xs), some (.call entry' ps' args' xs') =>
      match n.old.reads args, n.new.reads args' with
      | some es, some es' => n.below n.fresh ∧ ps.length = args.length ∧ ps'.length = args'.length ∧ ps.Nodup ∧ ps'.Nodup ∧
          xs.Nodup ∧ xs'.Nodup ∧
          fits nodes enter entry entry' (params ps es) (params ps' es') [] [] n.known ∧
          let ds := deals posts nodes enter.to
          resumes.length = ds.length ∧
            (ds.zip resumes).all fun x => n.resumes nodes args args' xs xs' x.1 x.2
      | _, _ => false
    | _, _ => false
  | .ret way => match p.rows[n.src]?, q.rows[n.tgt]? with
    | some (.ret args), some (.ret args') =>
      match n.old.reads args, n.new.reads args', (posts[n.post]?).bind (·[way.to]?) with
      | some es, some es', some d => n.held = [] ∧ n.held' = [] ∧ n.known.equals es (way.all d.old) ∧
          n.known.equals es' (way.all d.new) ∧ n.known.claims way d.known
      | _, _, _ => false
    | _, _ => false
  | .left next => match alone decl p n.src n.held n.old n.known with
    | some as => next.length = as.length ∧ (as.zip next).all fun x => stay nodes x.2 n.post ∧
        (nodes[x.2.to]?).any (·.rank < n.rank) ∧
        fits nodes x.2 x.1.to n.tgt x.1.places n.new x.1.held n.held' (x.1.known ++ n.known)
    | none => false
  | .right next => match alone decl q n.tgt n.held' n.new n.known with
    | some as => next.length = as.length ∧ (as.zip next).all fun x => stay nodes x.2 n.post ∧
        (nodes[x.2.to]?).any (·.rank' < n.rank') ∧
        fits nodes x.2 n.src x.1.to n.old x.1.places n.held x.1.held (x.1.known ++ n.known)
    | none => false

/-- Both results are the same. If the call is `quiet`, the data of a panic may differ. -/
def Deal.same (quiet : Bool) (d : Deal) : Bool :=
  if quiet then lastly Ex.hush d.old = lastly Ex.hush d.new else d.old = d.new

/-- The node of a pair of entry points. Their arguments are the same and nothing is known about them, and they
return the same. -/
def entryOk (first : Nat) (f f' : Nat × List Nat) (quiet : Bool := false) : Bool :=
  let es := news 0 f.2.length
  f.2.length = f'.2.length ∧ f.2.Nodup ∧ f'.2.Nodup ∧
    fits nodes ⟨first, some es.toArray⟩ f.1 f'.1 (params f.2 es) (params f'.2 es) [] [] [] ∧
    (deals posts nodes first).all (Deal.same quiet)

/-- All nodes. One graph serves many entry points. -/
def nodesOk : Bool := nodes.all (Node.ok decl p q posts nodes)

/-- **The checker** for a pair of entry points. -/
def accepts (first : Nat) (f f' : Nat × List Nat) (quiet : Bool := false) : Bool :=
  entryOk posts nodes first f f' quiet ∧ nodesOk decl p q posts nodes

end Check

end HairyCairoSpec.Same
