import HairyCairoChecker.Math.NarrowSource

/-! # Incoming-edge index for nominal source checks

One immutable index is shared across a complete program. Its identity
is a proof obligation. No caller-supplied subset of edges is trusted.
-/

namespace HairyCairoChecker.Math.Composite

open V1 NarrowSource

private abbrev Table := Std.HashMap Nat (List Edge)

private def edges (p : V1.Sierra) : List (Nat × Edge) :=
  (List.range p.stmts.size).flatMap fun (i : Nat) =>
    match p.stmts[i]? with
    | some (.invoke lf xs bs) =>
      (List.range bs.length).filterMap fun (n : Nat) => do
        let b ← bs[n]?
        return (b.target.getD (i+1), ⟨i,lf,xs,bs,n,b.results⟩)
    | _ => []

private def group (es : List (Nat × Edge)) : Table :=
  es.foldr (fun (j,e) t => t.insert j (e :: t[j]?.getD [])) {}

private theorem contains {j : Nat} {e : Edge} {es : List (Nat × Edge)} :
    (j,e) ∈ es → e ∈ (group es)[j]?.getD [] := by
  induction es with
  | nil => simp
  | cons a es ih =>
    obtain ⟨k,d⟩ := a
    intro h
    change e ∈ ((group es).insert k (d :: (group es)[k]?.getD []))[j]?.getD []
    simp only [Std.HashMap.getElem?_insert,beq_iff_eq]
    rcases List.mem_cons.mp h with hit|prior
    · cases hit
      simp
    · split
      · subst k
        exact List.mem_cons_of_mem _ (ih prior)
      · exact ih prior

/-- A complete, immutable index for one Sierra program. -/
abbrev Graph (p : V1.Sierra) := {t : Table // t = group (edges p)}

/-- No hints or certificate entries influence this index. -/
def graph (p : V1.Sierra) : Graph p := ⟨_,rfl⟩

/-- All incoming edges at the given statement. -/
def incoming {p : V1.Sierra} (g : Graph p) (j : Nat) : List Edge := g.val[j]?.getD []

theorem included {p : V1.Sierra} (g : Graph p) {i j lf n : Nat}
    {xs : List Nat} {bs : List SBranch} {b : SBranch} (inv : p.stmts[i]? = some (.invoke lf xs bs))
    (arm : bs[n]? = some b) (dst : b.target.getD (i+1) = j) :
    ⟨i,lf,xs,bs,n,b.results⟩ ∈ incoming g j := by
  rw [incoming,g.property]
  apply contains
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Array.getElem?_eq_some_iff.mp inv).choose,?_⟩
  simp only [inv]
  refine List.mem_filterMap.mpr ⟨n,List.mem_range.mpr (List.getElem?_eq_some_iff.mp arm).choose,?_⟩
  simp [arm,dst]

end HairyCairoChecker.Math.Composite
