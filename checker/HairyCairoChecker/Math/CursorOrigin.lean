import HairyCairoChecker.Math.CursorSignature

/-! # Recovering a cursor's nominal origin on every incoming edge

Propagate a candidate variable backwards through the containing function.
The independent validation pass checks *every* branch targeting a marked
statement, including predecessors omitted by the search. A marked position
must have an earlier incoming edge or be a typed entry. The resulting
derivation terminates at the actual matching function parameter.
-/

namespace HairyCairoChecker.Math.StoreCursor.Origin

open HairyCairoSpec HairyCairoSpec.Refine V1

/-- The same statement, metadata, receipt and cursor used by the store. -/
structure Scope where
  /-- Original Sierra program. -/
  p : V1.Sierra
  /-- Actual store in its code and certificate. -/
  s : Site
  /-- Metadata supplied to dispatch. -/
  md : Meta
  /-- The verified environment table. -/
  r : Report
  /-- The concrete cursor we trace. -/
  q : Instance

/-- A role can only come from the original declaration at this position. -/
def producer (u : Scope) (i lf : Nat) : Option Role :=
  (u.p.libfuncs.lookup lf).bind (role u.p u.s.cert.upstream
    (implCtx u.md u.s.image u.s.cert i) u.q)

/-- Names of the prospective live input, indexed by statement. -/
abbrev Marks := Array (Option Nat)

/-- Out-of-range lookups give no demand. -/
def mark (w : Marks) (i : Nat) : Option Nat := w[i]?.join

/-- Search only. Conflicting assignments or missing producers cannot
silence an edge in the subsequent all-predecessor check. -/
def candidate (u : Scope) : Marks := Id.run do
  let mut w := (Array.replicate u.p.stmts.size none).setIfInBounds u.s.index (some u.q.input)
  for i in (List.range (min u.s.index u.p.stmts.size)).reverse do
    let some (.invoke lf xs bs) := u.p.stmts[i]? | continue
    for b in bs do
      let some y := mark w (b.target.getD (i+1)) | continue
      let x := if b.results.contains y then
          (producer u i lf).bind fun k => xs[k.input]?
        else some y
      w := w.setIfInBounds i x
  return w

/-- A single matching declaration in the function's parameters. Bind the
name to its physical parameter reference in the certificate as well. -/
def Parameter (u : Scope) (i x : Nat) (f : SFunc) (rs : List RefExpr) : Prop :=
  f.entry = i ∧ Messages.owner u.p i = i ∧
    f.params.filter (fun (v,t) => v == x || t == u.q.ty) = [(x,u.q.ty)] ∧
    rs.length = f.params.length ∧
    rs[(f.params.map Prod.fst).idxOf x]? = LocalStore.binding u.r i x

instance (u : Scope) (i x : Nat) (f : SFunc) (rs : List RefExpr) :
    Decidable (Parameter u i x f rs) := by
  unfold Parameter
  infer_instance

private def entry (u : Scope) (i x : Nat) : Bool :=
  (u.p.funcs.filter (·.entry == i)).length == 1 &&
    (u.p.funcs.zip u.s.cert.params).any (fun (f,rs) => decide (Parameter u i x f rs))

private def incoming (p : V1.Sierra) (i j : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.invoke _ _ bs) => bs.any (fun b => b.target.getD (i+1) == j)
  | _ => false

private def live (u : Scope) (w : Marks) (i : Nat) : Bool :=
  match mark w i with
  | none => true
  | some x =>
    (LocalStore.binding u.r i x).any (fun ref => ref.length == 1) &&
      (if Messages.owner u.p i == i then entry u i x
       else incoming u.p (i-1) i || (List.range i).any (fun k => incoming u.p k i))

/-- The precise source branch, in source order. -/
def arm (u : Scope) (i n : Nat) : Option CBranch :=
  (u.s.cert.stmts[i]?).bind (fun st => st.branches[n]?)

/-- A known AP change determines the exact reference shift. Unknown
changes retain only identical expressions that do not depend on AP. -/
def carry (delta : Option Nat) (ref : RefExpr) : Option RefExpr :=
  match delta with
  | some n => some (ref.shift n)
  | none => if ref.noAp then some ref else none

theorem carry_value {delta : Option Nat} {a b : RefExpr} {s t : Casm.Registers} (m : Casm.Memory)
    (ok : carry delta a = some b) (fp : t.fp = s.fp)
    (ap : ∀ n, delta = some n → t.ap = s.ap + n) : b.eval m t = a.eval m s := by
  cases delta with
  | some n =>
    cases Option.some.inj ok
    exact RefExpr.eval_shift (ap n rfl) fp a
  | none =>
    simp only [carry] at ok
    split at ok <;> try contradiction
    next stable =>
      cases ok
      exact RefExpr.eval_noAp fp stable

/-- A non-consuming step must preserve the name and actual shifted reference. -/
def Pass (u : Scope) (i j n x y : Nat) (args : List Nat) (b : SBranch) : Prop :=
  x = y ∧ x ∉ args ∧ x ∉ b.results ∧
    (arm u i n).bind (fun edge =>
      (LocalStore.binding u.r i x).bind (carry edge.apChange)) = LocalStore.binding u.r j y

instance (u : Scope) (i j n x y : Nat) (args : List Nat) (b : SBranch) :
    Decidable (Pass u i j n x y args b) := by
  unfold Pass
  infer_instance

/-- A producing step must place the replacement in the selected actual
output, and use exactly the right input, each with multiplicity one. -/
def Transfer (u : Scope) (i j n x y : Nat) (args : List Nat) (bs : List SBranch)
    (b : SBranch) (k : Role) : Prop :=
  Connects k args bs b x y ∧
    ((arm u i n).bind (fun br => br.refsOut[k.output]?)) = LocalStore.binding u.r j y

instance (u : Scope) (i j n x y : Nat) (args : List Nat) (bs : List SBranch) (b : SBranch)
    (k : Role) : Decidable (Transfer u i j n x y args bs b k) := by
  unfold Transfer
  infer_instance

/-- The cursor must cross a forward edge in this function, either as an
untouched variable or as an actual replacement at a known cursor slot. -/
def Link (u : Scope) (i j lf n x y : Nat) (args : List Nat) (bs : List SBranch)
    (b : SBranch) : Prop :=
  i < j ∧ Messages.owner u.p i = Messages.owner u.p j ∧
    (Pass u i j n x y args b ∨
      (producer u i lf).any (fun k => decide (Transfer u i j n x y args bs b k)))

instance (u : Scope) (i j lf n x y : Nat) (args : List Nat) (bs : List SBranch) (b : SBranch) :
    Decidable (Link u i j lf n x y args bs b) := by
  unfold Link
  infer_instance

private def edges (u : Scope) (w : Marks) (i : Nat) : Bool :=
  match u.p.stmts[i]? with
  | some (.invoke lf args bs) =>
    (List.range bs.length).all fun n =>
      match bs[n]? with
      | some b =>
        let j := b.target.getD (i+1)
        match mark w j with
        | none => true
        | some y => (mark w i).any (fun x => decide (Link u i j lf n x y args bs b))
      | none => false
  | _ => true

/-- The store is marked and no incoming edge to any marked variable
escapes checking, regardless of how the marks were produced. -/
def Verified (u : Scope) (w : Marks) : Prop :=
  u.s.index < u.p.stmts.size ∧ mark w u.s.index = some u.q.input ∧
    (List.range u.p.stmts.size).all (fun i => live u w i && edges u w i)

instance (u : Scope) (w : Marks) : Decidable (Verified u w) := by
  unfold Verified
  infer_instance

variable {u : Scope} {w : Marks} {i j x y lf n : Nat}
  {args : List Nat} {bs : List SBranch} {b : SBranch}

private theorem row (h : Verified u w) (hi : i < u.p.stmts.size) :
    live u w i ∧ edges u w i := by
  have ok := List.all_eq_true.mp h.2.2 i (List.mem_range.mpr hi)
  simpa only [Bool.and_eq_true] using ok

/-- Universal predecessor theorem, applied at every branch and at joins. -/
theorem before (h : Verified u w) (inv : u.p.stmts[i]? = some (.invoke lf args bs))
    (br : bs[n]? = some b) (dst : b.target.getD (i+1) = j) (demand : mark w j = some y) :
    ∃ x, mark w i = some x ∧ Link u i j lf n x y args bs b := by
  have ok := (row h (Array.getElem?_eq_some_iff.mp inv).choose).2
  simp only [edges, inv] at ok
  have hit := List.all_eq_true.mp ok n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp br).choose)
  simpa only [br, dst, demand, Option.any_eq_true, decide_eq_true_eq] using hit

theorem oneCell (h : Verified u w) (hi : i < u.p.stmts.size) (demand : mark w i = some x) :
    ∃ ref, LocalStore.binding u.r i x = some [ref] := by
  have ok := (row h hi).1
  simp only [live, demand, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at ok
  obtain ⟨ref, found, width⟩ := ok.1
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp width
  exact ⟨e, found⟩

/-- A finite derivation from an actual parameter to the current variable. -/
inductive FromEntry (u : Scope) : Nat → Nat → Prop where
  /-- The token is the unique named parameter of this type. -/
  | parameter {i x : Nat} {f : SFunc} {rs : List RefExpr}
      (atEntry : (f,rs) ∈ u.p.funcs.zip u.s.cert.params)
      (typed : Parameter u i x f rs)
      (cell : ∃ e, LocalStore.binding u.r i x = some [e]) : FromEntry u i x
  /-- The previous token was live before this exact incoming edge. -/
  | next {i j x y lf n : Nat} {args : List Nat} {bs : List SBranch} {b : SBranch}
      (prior : FromEntry u i x) (inv : u.p.stmts[i]? = some (.invoke lf args bs))
      (br : bs[n]? = some b) (dst : b.target.getD (i+1) = j)
      (use : Link u i j lf n x y args bs b) : FromEntry u j y

private theorem predecessor (edge : incoming u.p i j) :
    ∃ lf args bs, ∃ (b : SBranch) (n : Nat), u.p.stmts[i]? = some (.invoke lf args bs) ∧ bs[n]? = some b ∧
      b.target.getD (i+1) = j := by
  unfold incoming at edge
  split at edge <;> try contradiction
  next lf xs bs found =>
    obtain ⟨b, mem, dst⟩ := List.any_eq_true.mp edge
    obtain ⟨n, pos⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨lf,xs,bs,b,n,found,pos,eq_of_beq dst⟩

/-- Strictly decreasing indices make every valid backward trace finite.
An unbound start or a cycle cannot give a vacuous provenance proof. -/
theorem rooted (h : Verified u w) (hj : j < u.p.stmts.size) (demand : mark w j = some y) :
    FromEntry u j y := by
  induction j using Nat.strongRecOn generalizing y with
  | ind j ih =>
    have ready := (row h hj).1
    simp only [live, demand, Bool.and_eq_true] at ready
    have origin := ready.2
    split at origin
    · simp only [entry, Bool.and_eq_true, List.any_eq_true] at origin
      obtain ⟨⟨f,refs⟩, present, typed⟩ := origin.2
      exact .parameter present (of_decide_eq_true typed) (oneCell h hj demand)
    · have incomingEdge : ∃ i, incoming u.p i j = true := by
        simp only [Bool.or_eq_true, List.any_eq_true] at origin
        rcases origin with immediate | ⟨i,_,edge⟩
        · exact ⟨_, immediate⟩
        · exact ⟨i, edge⟩
      obtain ⟨i, edge⟩ := incomingEdge
      obtain ⟨_, _, _, _, _, inv, br, dst⟩ := predecessor edge
      obtain ⟨x, prev, proper⟩ := before h inv br dst demand
      exact .next (ih i proper.1 (Nat.lt_trans proper.1 hj) prev) inv br dst proper

theorem parameter_unique {f : SFunc} {rs : List RefExpr} (h : Parameter u i x f rs) :
    f.entry = i ∧ (x,u.q.ty) ∈ f.params ∧
    (∀ v t, (v,t) ∈ f.params → (v = x ∨ t = u.q.ty) → (v,t) = (x,u.q.ty)) ∧
    rs[(f.params.map Prod.fst).idxOf x]? = LocalStore.binding u.r i x := by
  obtain ⟨atEntry, _, only, _, ref⟩ := h
  refine ⟨atEntry, ?_, ?_, ref⟩
  · have hit : (x,u.q.ty) ∈ f.params.filter (fun (v,t) => v == x || t == u.q.ty) := by
      rw [only]
      simp
    exact (List.mem_filter.mp hit).1
  · intro v t mem matchSlot
    have hit : (v,t) ∈ f.params.filter (fun (v,t) => v == x || t == u.q.ty) := by
      exact List.mem_filter.mpr ⟨mem, by simpa using matchSlot⟩
    rw [only] at hit
    exact List.mem_singleton.mp hit

/-- Every marked use has an actual parameter of the cursor's nominal
type at its own entry, with the same concrete certificate reference. -/
theorem parameter {y : Nat} (h : FromEntry u j y) :
    ∃ f rs x e, (f,rs) ∈ u.p.funcs.zip u.s.cert.params ∧ f.entry = Messages.owner u.p j ∧
      (x,u.q.ty) ∈ f.params ∧ rs[(f.params.map Prod.fst).idxOf x]? = some [e] ∧
      LocalStore.binding u.r f.entry x = some [e] := by
  induction h with
  | parameter atEntry typed cell =>
    obtain ⟨eq, mem, _, ref⟩ := parameter_unique typed
    obtain ⟨e, stored⟩ := cell
    exact ⟨_, _, _, e, atEntry, eq.trans typed.2.1.symm, mem, ref.trans stored,
      by rw [eq]; exact stored⟩
  | next _ _ _ _ link ih =>
    rw [← link.2.1]
    exact ih

/-- On each actual incoming edge, recover the previous rooted variable,
both live references and the source branch of the certificate. The branch
must supply either the exact shifted expression or the typed output slot. -/
theorem incoming_refs (h : Verified u w) (hj : j < u.p.stmts.size) (demand : mark w j = some y)
    (inv : u.p.stmts[i]? = some (.invoke lf args bs))
    (br : bs[n]? = some b) (dst : b.target.getD (i+1) = j) :
    ∃ x first last edge, FromEntry u i x ∧ mark w i = some x ∧
      LocalStore.binding u.r i x = some [first] ∧ LocalStore.binding u.r j y = some [last] ∧
      arm u i n = some edge ∧ i < j ∧ Messages.owner u.p i = Messages.owner u.p j ∧
      ((x = y ∧ x ∉ args ∧ x ∉ b.results ∧ carry edge.apChange [first] = some [last]) ∨
       ∃ k, producer u i lf = some k ∧ args.length = k.argc ∧
         bs.map (·.results.length) = k.arities ∧
         args[k.input]? = some x ∧ args.count x = 1 ∧
         b.results[k.output]? = some y ∧ b.results.count y = 1 ∧
         edge.refsOut[k.output]? = some [last]) := by
  obtain ⟨x, prev, lt, own, origin⟩ := before h inv br dst demand
  have hi := Nat.lt_trans lt hj
  obtain ⟨first, src⟩ := oneCell h hi prev
  obtain ⟨last, out⟩ := oneCell h hj demand
  have root := rooted h hi prev
  rcases origin with ⟨eq, fresh, kept, shift⟩ | changed
  · rw [src, out] at shift
    obtain ⟨edge, cert, moves⟩ := Option.bind_eq_some_iff.mp shift
    exact ⟨x, first, last, edge, root, prev, src, out, cert, lt, own, .inl ⟨eq,fresh,kept,moves⟩⟩
  · simp only [Option.any_eq_true, decide_eq_true_eq] at changed
    obtain ⟨k, chosen, valid⟩ := changed
    obtain ⟨slots, atResult⟩ := valid
    rw [out] at atResult
    obtain ⟨edge, cert, result⟩ := Option.bind_eq_some_iff.mp atResult
    obtain ⟨argc, arities, input, used, output, fresh⟩ := slots
    exact ⟨x, first, last, edge, root, prev, src, out, cert, lt, own,
      .inr ⟨k,chosen,argc,arities,input,used,output,fresh,result⟩⟩

end HairyCairoChecker.Math.StoreCursor.Origin
