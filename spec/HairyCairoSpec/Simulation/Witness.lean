/-! # Matching witnesses

A witness is untrusted data from a producer: a finite control-flow graph whose nodes are pairs of
program points, one of each program. The checks here concern the graph alone. They hold for any
two languages and need one pass over the graph. What a node says about variables, frames and
resources is the payload `A`, which each pass defines and checks itself.
See docs/spec/22-simulation.md section 22.7 for the serialized form.
-/

namespace HairyCairoSpec.Simulation

/-- The two programs of a pass. -/
inductive Side where
  /-- The program being translated. -/
  | source
  /-- The result of the pass. -/
  | target
deriving DecidableEq, Repr

/-- The opposite program. -/
def Side.other : Side → Side
  | .source => .target
  | .target => .source

/-- What an edge does to the stack of suspended calls of the matching. This stack is part of the
proof only. Either program may keep its own frames differently or not at all. -/
inductive Control where
  /-- Stay in the same activation. -/
  | jump (to : Nat)
  /-- Suspend this activation at `resume` and enter a new one at `to`. -/
  | call (to resume : Nat)
  /-- End this activation and continue at the resume node of the one below. No node is named,
  since it depends on the caller. -/
  | ret
deriving DecidableEq, Repr

/-- One matched block of moves. A flag is a claim that the side makes at least one move. -/
structure Edge where
  /-- Where the block leads. -/
  control : Control
  /-- The source moves. -/
  source : Bool
  /-- The target moves. -/
  target : Bool
deriving DecidableEq, Repr

/-- The claim for one side. -/
def Edge.moves (e : Edge) : Side → Bool
  | .source => e.source
  | .target => e.target

/-- A pair of program points. The two ranks justify edges on which one side stands still. -/
structure Node (A : Type) where
  /-- Decreases along an edge without a source move. -/
  sourceRank : Nat
  /-- Decreases along an edge without a target move. -/
  targetRank : Nat
  /-- All ways to leave. -/
  edges : List Edge
  /-- The pass's description of related states. -/
  data : A
deriving DecidableEq, Repr

/-- The rank for one side. -/
def Node.rank {A : Type} (n : Node A) : Side → Nat
  | .source => n.sourceRank
  | .target => n.targetRank

/-- The whole witness. Node numbers are positions in `nodes`. -/
structure Witness (A : Type) where
  /-- The exact name and version of the format, which also fixes `A`. -/
  format : String
  /-- Nodes at which an invocation may begin. -/
  entries : List Nat
  /-- The graph. -/
  nodes : Array (Node A)
deriving Repr

/-- What a refusal is about. -/
inductive Obligation where
  /-- Unknown format or version. -/
  | format
  /-- An entry node does not exist. -/
  | entry
  /-- An edge leads to a node that does not exist. -/
  | target
  /-- A call resumes at a node that does not exist. -/
  | resume
  /-- An edge without a move of this side does not lower its rank, or a return claims no move. -/
  | rank (side : Side)
  /-- A check of the pass, with its name. -/
  | pass (name : String)
deriving DecidableEq, Repr

/-- Stable identifiers for reports. -/
def Obligation.id : Obligation → String
  | .format => "OBL-SIM-FORMAT"
  | .entry => "OBL-SIM-ENTRY"
  | .target => "OBL-SIM-TARGET"
  | .resume => "OBL-SIM-RESUME"
  | .rank .source => "OBL-SIM-RANK-SOURCE"
  | .rank .target => "OBL-SIM-RANK-TARGET"
  | .pass name => name

/-- One failed check and its place. -/
structure Refusal where
  /-- The node, unless the check concerns the whole witness. -/
  node : Option Nat
  /-- The position of the edge in its node, if the check concerns one edge. -/
  edge : Option Nat
  /-- What failed. -/
  obligation : Obligation
deriving DecidableEq, Repr

/-- Nothing if the condition holds, otherwise the refusal. -/
def require {R : Type} (c : Prop) [Decidable c] (r : R) : List R := if c then [] else [r]

theorem require_nil {R : Type} {c : Prop} [Decidable c] {r : R} : require c r = [] ↔ c := by
  by_cases h : c <;> simp [require, h]

namespace Witness

variable {A : Type} (w : Witness A)

/-- The rank of a node. Nodes that do not exist are refused separately. -/
def rank (s : Side) (k : Nat) : Nat := (w.nodes[k]?.map (·.rank s)).getD 0

/-- Leaving `n` by this control lowers the rank of side `s`. The node after a return is unknown,
so a return cannot be justified this way. -/
def Lowers (n : Node A) (s : Side) : Control → Prop
  | .jump k => w.rank s k < n.rank s
  | .call k _ => w.rank s k < n.rank s
  | .ret => False

instance (n : Node A) (s : Side) (c : Control) : Decidable (w.Lowers n s c) := by
  cases c <;> unfold Lowers <;> infer_instance

/-- Every node named by the control exists. -/
def Closed : Control → Prop
  | .jump k => k < w.nodes.size
  | .call k r => k < w.nodes.size ∧ r < w.nodes.size
  | .ret => True

/-- Graph checks for one edge. -/
def edgeFaults (n : Node A) (e : Edge) : List Obligation :=
  (match e.control with
    | .jump k => require (k < w.nodes.size) .target
    | .call k r => require (k < w.nodes.size) .target ++ require (r < w.nodes.size) .resume
    | .ret => []) ++
  (require (e.source = true ∨ w.Lowers n .source e.control) (.rank .source) ++
    require (e.target = true ∨ w.Lowers n .target e.control) (.rank .target))

/-- All graph checks. -/
def faults : List Refusal :=
  (w.entries.flatMap fun k => require (k < w.nodes.size) ⟨some k, none, .entry⟩) ++
  w.nodes.toList.zipIdx.flatMap fun (n, k) => n.edges.zipIdx.flatMap fun (e, j) =>
    (w.edgeFaults n e).map (⟨some k, some j, ·⟩)

variable {w}

theorem edge_checked {n : Node A} {e : Edge} (h : w.edgeFaults n e = []) :
    w.Closed e.control ∧ ∀ s, e.moves s = true ∨ w.Lowers n s e.control := by
  obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp h
  obtain ⟨b, c⟩ := List.append_eq_nil_iff.mp b
  refine ⟨?_, fun s => ?_⟩
  · cases h : e.control <;> simp only [h, List.append_eq_nil_iff, require_nil] at a <;>
      simp only [Closed] <;> exact a
  · cases s
    · exact require_nil.mp b
    · exact require_nil.mp c

theorem entry_checked (h : w.faults = []) {k : Nat} (hk : k ∈ w.entries) : k < w.nodes.size :=
  require_nil.mp (List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 k hk)

/-- What an accepted graph guarantees about each edge. -/
theorem checked (h : w.faults = []) {k : Nat} {n : Node A} (hn : w.nodes[k]? = some n) {e : Edge}
    (he : e ∈ n.edges) : w.Closed e.control ∧ ∀ s, e.moves s = true ∨ w.Lowers n s e.control := by
  have h := (List.append_eq_nil_iff.mp h).2
  have hk : (n, k) ∈ w.nodes.toList.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hn
  obtain ⟨j, hj⟩ := List.getElem?_of_mem he
  have hj : (e, j) ∈ n.edges.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
  exact edge_checked (List.map_eq_nil_iff.mp
    (List.flatMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h _ hk) _ hj))

/-- The order used for one side. -/
theorem rank_wf (w : Witness A) (s : Side) : WellFounded fun k' k => w.rank s k' < w.rank s k :=
  InvImage.wf (w.rank s) Nat.lt_wfRel.wf

theorem rank_of {k : Nat} {n : Node A} (h : w.nodes[k]? = some n) (s : Side) :
    w.rank s k = n.rank s := by simp [rank, h]

/-! ## Reference encoding -/

/-- Canonical JSON array. -/
def jsonArray (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

/-- Encoding of a control. -/
def _root_.HairyCairoSpec.Simulation.Control.render : Control → String
  | .jump k => "{\"jump\":" ++ toString k ++ "}"
  | .call k r => "{\"call\":{\"resume\":" ++ toString r ++ ",\"to\":" ++ toString k ++ "}}"
  | .ret => "\"return\""

/-- Encoding of an edge. -/
def _root_.HairyCairoSpec.Simulation.Edge.render (e : Edge) : String :=
  "{\"control\":" ++ e.control.render ++ ",\"source_moves\":" ++ toString e.source ++
    ",\"target_moves\":" ++ toString e.target ++ "}"

/-- The exact bytes that every producer has to emit, given the encoding of the payload. The format
name contains no character that needs an escape. -/
def render (payload : A → String) (w : Witness A) : String :=
  "{\"entries\":" ++ jsonArray (w.entries.map toString) ++ ",\"format\":\"" ++ w.format ++
  "\",\"nodes\":" ++ jsonArray (w.nodes.toList.map fun n =>
    "{\"data\":" ++ payload n.data ++ ",\"edges\":" ++ jsonArray (n.edges.map Edge.render) ++
    ",\"source_rank\":" ++ toString n.sourceRank ++ ",\"target_rank\":" ++
    toString n.targetRank ++ "}") ++ "}"

end Witness

end HairyCairoSpec.Simulation
