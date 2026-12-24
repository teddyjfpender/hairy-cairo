import HairyCairoChecker.Same.Renumber

/-! # The verdict on two programs that should do the same

`Ready.accepts` checks a graph for one pair of functions with `HairyCairoSpec.Improve.accepts`, and
`same_sound` is the theorem behind it. The graph comes from `Same/Build.lean`, which is not
trusted. The theorem is about the two Sierra programs as they were read, on values
(`HairyCairoSpec.Improve.Values`), with the declarations as `Same/Meaning.lean` describes them. It
says nothing about CASM. -/

namespace HairyCairoChecker.Same

open HairyCairoChecker.V1
open HairyCairoSpec.Improve
open HairyCairoSpec.EndToEnd (Ending)
open HairyCairoSpec.Simulation (Listing)

/-- Two programs, prepared once for all their functions. -/
structure Ready (p q : Sierra) where
  /-- Common numbers. -/
  merged : Merged
  /-- They are right. -/
  right : merge p q = .ok merged
  /-- What the numbers do, as an array. -/
  table : Array (Option HairyCairoSpec.Improve.Decl) := merged.table.terms.map classify
  /-- It is the table of the numbers. -/
  tabled : table = merged.table.terms.map classify := by rfl
  /-- The first program with common numbers. -/
  old : Listing := Listing.renumber (merged.lib merged.old) (Matching.listing p)
  /-- It is that program. -/
  olds : old = Listing.renumber (merged.lib merged.old) (Matching.listing p) := by rfl
  /-- The second program with common numbers. -/
  new : Listing := Listing.renumber (merged.lib merged.new) (Matching.listing q)
  /-- It is that program. -/
  news : new = Listing.renumber (merged.lib merged.new) (Matching.listing q) := by rfl

/-- Prepare two programs. -/
def ready (p q : Sierra) : Except String (Ready p q) :=
  match h : merge p q with
  | .ok m => .ok { merged := m, right := h }
  | .error e => .error e

variable {p q : Sierra}

/-- What a number does. -/
def Ready.decl (x : Ready p q) (k : Nat) : Option HairyCairoSpec.Improve.Decl := (x.table[k]?).join

/-- A program with one entry point. Its other functions count only where they are called. -/
def only (l : Listing) (f : SFunc) : Listing := { l with funcs := #[(f.entry, f.params.map (·.1))] }

/-- The checker accepts the graph with this first node for the functions `f` and `f'`. -/
def Ready.accepts (x : Ready p q) (f f' : SFunc) (nodes : Array Node) (first : Nat) : Bool :=
  HairyCairoSpec.Improve.accepts x.decl (only x.old f) (only x.new f') .none .none #[] #[] nodes 0
    [first]

private theorem lts_eq {w : World} {r : Sierra} {f : SFunc} {number : Nat → Nat} {name : Nat → Option Term}
    (h : ∀ lib, spelled r lib = name (number lib)) (decode : List Val → Ending) (m : Mode)
    (host : HairyCairoSpec.EndToEnd.Env HairyCairoSpec.EndToEnd.Request HairyCairoSpec.EndToEnd.Reply)
    (price : Nat → Nat) : (entry w r f).lts decode m host price =
      (⟨w.model name, only (Listing.renumber number (Matching.listing r)) f, f.entry,
        f.params.map (·.1)⟩ : Entry Val).lts decode m host price :=
  values_renumber (M := w.model (spelled r)) (M' := w.model name) (f := number)
    (fun lib => World.model_eq (h lib)) rfl

/-- **Functions with an accepted graph do the same.** In every world `w`, on all arguments, against
every host, at all prices and budgets, and for honest and dishonest provers: what one of them can
show, the other can show with the same system calls, replies, ending and data (`Alike`). A run that
fails a withdrawal of gas has a counterpart that fails the matching one. -/
theorem same_sound (x : Ready p q) {f f' : SFunc} {nodes : Array Node} {first : Nat}
    (h : x.accepts f f' nodes first = true) {w : World} (shaped : w.Shaped)
    (decode : List Val → Ending) : Alike decode (entry w p f) (entry w q f') := by
  have decl : x.decl = fun k => x.merged.name k >>= classify := by
    funext k
    simp only [Ready.decl, x.tabled, Array.getElem?_map, Merged.name]
    cases x.merged.table.terms[k]? <;> rfl
  unfold Ready.accepts at h
  rw [decl, x.olds, x.news] at h
  have base := accepted_alike h (w.through_shaped shaped x.merged.name) decode (j := 0)
    (f := (f.entry, f.params.map (·.1))) (f' := (f'.entry, f'.params.map (·.1))) rfl rfl
  exact base.carry rfl rfl (lts_eq (fun lib => (merge_sound x.right lib).1) decode) rfl rfl
    (lts_eq (fun lib => (merge_sound x.right lib).2) decode)

end HairyCairoChecker.Same
