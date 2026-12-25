import HairyCairoChecker.Same.Domain
import HairyCairoChecker.Same.Renumber

/-! # The verdict on two programs that should do the same

`Ready.accepts` checks a graph for one pair of functions with `HairyCairoSpec.Same.accepts`, and
`same_sound` is the theorem behind it. The graph comes from `Same/Build.lean`, which is not
trusted. The theorem is about the two Sierra programs as they were read, on values
(`HairyCairoSpec.Improve.Values`), with the declarations as `Same/Meaning.lean` describes them. It
says nothing about CASM. -/

namespace HairyCairoChecker.Same

open HairyCairoChecker.V1
open HairyCairoSpec.Improve (Val Entry Model Alike Mode values_renumber Listing.renumber)
open HairyCairoSpec.Same (Node Deal)
open HairyCairoSpec.EndToEnd (Ending)
open HairyCairoSpec.Simulation (Listing)

/-- What a claim leaves out. Without a word, nothing. -/
structure Scope where
  /-- How system calls that only read count. -/
  reads : Reads := .calls
  /-- The data of a panic may differ. -/
  quiet : Bool := false

/-- Two programs, prepared once for all their functions. -/
structure Ready (p q : Sierra) where
  /-- What the claim leaves out. -/
  scope : Scope
  /-- Common numbers. -/
  merged : Merged
  /-- They are right. -/
  right : merge p q = .ok merged
  /-- What the numbers do, as an array. -/
  table : Array (Option HairyCairoSpec.Same.Decl) := merged.table.terms.mapIdx (classify scope.reads)
  /-- It is the table of the numbers. -/
  tabled : table = merged.table.terms.mapIdx (classify scope.reads) := by rfl
  /-- The first program with common numbers. -/
  old : Listing := Listing.renumber (merged.lib merged.old) (Matching.listing p)
  /-- It is that program. -/
  olds : old = Listing.renumber (merged.lib merged.old) (Matching.listing p) := by rfl
  /-- The second program with common numbers. -/
  new : Listing := Listing.renumber (merged.lib merged.new) (Matching.listing q)
  /-- It is that program. -/
  news : new = Listing.renumber (merged.lib merged.new) (Matching.listing q) := by rfl

/-- Prepare two programs. -/
def ready (scope : Scope) (p q : Sierra) : Except String (Ready p q) :=
  match h : merge p q with
  | .ok m => .ok { scope, merged := m, right := h }
  | .error e => .error e

variable {p q : Sierra}

/-- What a number does. -/
def Ready.decl (x : Ready p q) (k : Nat) : Option HairyCairoSpec.Same.Decl := (x.table[k]?).join

/-- A graph for many pairs of functions. -/
structure Graph where
  /-- The nodes. -/
  nodes : Array Node
  /-- The ways in which pairs of functions return. -/
  posts : Array (List Deal)
deriving Inhabited

/-- Every node of the graph is right. -/
def Ready.nodesOk (x : Ready p q) (g : Graph) : Bool :=
  HairyCairoSpec.Same.nodesOk x.decl x.old x.new g.posts g.nodes

/-- The last result of the function is a panic result: variant 1 of it is a panic, whose data are felts. This is
the signature that Starknet asks of an entry point. -/
def panics (p : Sierra) (f : SFunc) : Bool :=
  match f.rets.getLast? >>= spellTypes (fun _ => none) (ordered p.types) with
  | some (.decl "Enum" [.user, _, .decl "Struct" [.user, .decl "Struct" [.user], .decl "Array" [.decl "felt252" []]]]) => true
  | _ => false

/-- If reads are steady, a storage read of `f` whose address domain is not known to be 0. -/
def Ready.foreign (x : Ready p q) (l : Listing) (f : SFunc) : Option Nat :=
  if x.scope.reads matches .steady then foreignRead x.decl l f.entry (f.params.map (·.1)) else none

/-- The checker accepts the graph with this first node for the functions `f` and `f'`. Only a function that
returns a panic result can have panic data that differ. Steady reads are in address domain 0. -/
def Ready.entryOk (x : Ready p q) (g : Graph) (f f' : SFunc) (first : Nat) : Bool :=
  ((!x.scope.quiet || (panics p f && panics q f')) &&
      (x.foreign x.old f).isNone && (x.foreign x.new f').isNone) &&
    HairyCairoSpec.Same.entryOk g.posts g.nodes first (f.entry, f.params.map (·.1)) (f'.entry, f'.params.map (·.1)) x.scope.quiet

private theorem lts_eq {reads : Reads} {w : World} {r : Sierra} {f : SFunc} {number : Nat → Nat} {name : Nat → Option Term}
    (h : ∀ lib, spelled r lib = name (number lib)) (decode : List Val → Ending) (m : Mode)
    (host : HairyCairoSpec.EndToEnd.Env HairyCairoSpec.EndToEnd.Request HairyCairoSpec.EndToEnd.Reply)
    (price : Nat → Nat) : (entry reads w r f).lts decode m host price =
      (⟨w.model reads name, Listing.renumber number (Matching.listing r), f.entry,
        f.params.map (·.1)⟩ : Entry Val).lts decode m host price :=
  values_renumber (M := w.model reads (spelled r)) (M' := w.model reads name) (f := number)
    (fun lib => World.model_eq (h lib)) rfl

/-- **Functions with an accepted graph do the same.** In every world `w`, on all arguments, against
every host, at all prices and budgets, and for honest and dishonest provers: what one of them can
show, the other can show with the same system calls, replies, ending and data (`Alike`). A run that
fails a withdrawal of gas has a counterpart that fails the matching one.

With `Reads.steady` the system calls that only read are no part of this: the theorem is about a model in
which their answers are functions of the state. See `Reads` for this premise.

With `quiet` it is about a reader who does not look at the data of a panic: a panic is still a panic, after the
same system calls. -/
theorem same_sound (x : Ready p q) {f f' : SFunc} {g : Graph} {first : Nat}
    (nodes : x.nodesOk g = true) (entry_ : x.entryOk g f f' first = true) {w : World} (shaped : w.Shaped x.scope.reads)
    (decode : List Val → Ending) (reader : x.scope.quiet = true → HairyCairoSpec.Same.Quiet decode) :
    Alike decode (entry x.scope.reads w p f) (entry x.scope.reads w q f') := by
  have decl : x.decl = fun k => x.merged.name k >>= classify x.scope.reads k := by
    funext k
    simp only [Ready.decl, x.tabled, Array.getElem?_mapIdx, Merged.name]
    cases x.merged.table.terms[k]? <;> rfl
  unfold Ready.nodesOk at nodes
  rw [decl, x.olds, x.news] at nodes
  have base := HairyCairoSpec.Same.accepted (o := w.through x.merged.name)
    (h := by simp only [HairyCairoSpec.Same.accepts, decide_eq_true_eq]; exact ⟨(Bool.and_eq_true .. |>.mp entry_).2, nodes⟩)
    (w.through_shaped shaped x.merged.name) decode reader
  exact base.carry rfl rfl (lts_eq (fun lib => (merge_sound x.right lib).1) decode) rfl rfl
    (lts_eq (fun lib => (merge_sound x.right lib).2) decode)

end HairyCairoChecker.Same
