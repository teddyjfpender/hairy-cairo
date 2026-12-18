import HairyCairoChecker.SierraCasm.Guarantees
import HairyCairoSpec.Refine.Boxed.Settlement

/-! # Checking deferred word groups across a Sierra call

The source alone selects which tokens require a later check and the
frames that may export them. Branch closure, every call site, transport
to the returned box, and consumption at the message operand are checked
independently of the compiler's certificate and the CASM layout.
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

namespace Messages

/-- Containing function according to the source layout. The proof
separately checks closure under all branch targets and return edges. -/
def owner (p : Sierra) (i : Nat) : Nat :=
  p.funcs.foldl (fun n f => if f.entry ≤ i then max f.entry n else n) 0

/-- Entry points with a pending group. Materialize once per program so each
edge and call can reuse the same source-derived list. -/
def exportingEntries (p : Sierra) (md : Meta) : List Nat :=
  ((List.range p.stmts.size).filter (exportsAt p md)).map (owner p)

/-- Query whether a statement belongs to one of the exporting functions. -/
def trackedIn (p : Sierra) (entries : List Nat) (i : Nat) : Bool :=
  !entries.isEmpty && entries.contains (owner p i)

/-- Functions with a pending group. -/
def tracked (p : Sierra) (md : Meta) : Nat → Bool :=
  trackedIn p (exportingEntries p md)

/-- A standalone declaration with no actual consumer cannot justify an export. -/
def hasCaller (p : Sierra) (md : Meta) (entry : Nat) : Bool :=
  (List.range p.stmts.size).any fun i =>
    match meaning p md i with
    | some (.call t _ _ _) => t == entry
    | _ => false

/-- Require the original ordered group at one of four aligned offsets. -/
def position (xs args : List Nat) : Bool :=
  args.length == 16 && decide args.Nodup &&
    [0,4,8,12].any (fun k => args == args.take k ++ xs ++ args.drop (k+4))

/-- Trace the tuple through its local binding and its returned box. -/
def packAt (p : Sierra) (md : Meta) (i : Nat) (xs : List Nat) : Bool :=
  match sourceAt p md i, sourceAt p md (i+1), sourceAt p md (i+2),
      sourceAt p md (i+3), p.stmts[i+4]? with
  | some (.structConstruct, args, [⟨none, [a]⟩]),
      some (.storeLocal, [_, a'], [⟨none, [b]⟩]),
      some (.localBox _ 16, [b'], [⟨none, [c]⟩]),
      some (.storeTemp, [c'], [⟨none, [d]⟩]),
      some (.ret [d']) =>
    position xs args && a == a' && b == b' && c == c' && d == d'
  | _, _, _, _, _ => false

/-- Only other splits and duplications can separate a group from the
tuple constructor. No input or fresh variable can shadow a pending cell. -/
def transferAt (p : Sierra) (md : Meta) (xs : List Nat) : Nat → Nat → Bool
  | 0, i => packAt p md i xs
  | n+1, i =>
    match sourceAt p md i with
    | some (op, args, [⟨none, ys⟩]) =>
      if op == .structConstruct then packAt p md i xs else
        (op == .dup || op == .wordWitness) &&
        (args ++ ys).all (fun x => !xs.contains x) && transferAt p md xs n (i+1)
    | _ => false

/-- The actual generic name must accept guarantee words. -/
def acceptsTokens (p : Sierra) (i : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.invoke id _ _) => (p.libfuncs.lookup id).any fun d =>
    d.generic == "blake2s_compress_guarantees" || d.generic == "blake2s_finalize_guarantees"
  | _ => false

/-- Permitted preparations of a state or counter before the consumer. -/
def prepares : Impl → Bool
  | .const _ | .staticBox _ _ _ | .storeTemp => true
  | _ => false

/-- The message must be the returned pointer. -/
def consumerAt (p : Sierra) (md : Meta) (token : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, i =>
    match sourceAt p md i with
    | some (.blake _, [_, _, msg], [⟨none, [_]⟩]) => msg == token && acceptsTokens p i
    | some (op, args, [⟨none, ys⟩]) =>
      prepares op && !(args ++ ys).contains token && consumerAt p md token n (i+1)
    | _ => false

/-- Every exported group is itself proved and has a recipient. -/
def exportAt (p : Sierra) (md : Meta) (track : Nat → Bool) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.wordWitness, _, [⟨none, xs⟩]) =>
    track i && xs.length == 4 && decide xs.Nodup &&
      transferAt p md xs 6 (i+1) && hasCaller p md (owner p i)
  | _ => false

/-- Check every edge, including edges entering a region from a different
declared function and calls with multiple results. -/
def edgesAt (p : Sierra) (md : Meta) (track : Nat → Bool) (i : Nat) : Bool :=
  match strictMeaning p md i with
  | some (.invoke _ _ brs) => track i || brs.all (fun t => !track t.1)
  | some (.call entry _ _ xs) =>
    (track i || !track (i+1)) &&
      (!track entry || match xs with
        | [token] => consumerAt p md token 8 (i+1)
        | _ => false)
  | _ => true

/-- Run the interprocedural checks at every in-bounds invocation. -/
def linked (p : Sierra) (md : Meta) : Bool :=
  let entries := exportingEntries p md
  let track := trackedIn p entries
  (List.range p.stmts.size).all fun i =>
    (pairedAt p md i || exportAt p md track i) && edgesAt p md track i

variable {p : Sierra} {md : Meta} {i : Nat} {xs : List Nat}

private theorem step_shape (ok : Strengthens (meaning p md) (strictMeaning p md))
    {op : Impl} {args ys : List Nat}
    (source : sourceAt p md i = some (op, args, [⟨none, ys⟩])) :
    ∃ sem, strictMeaning p md i = some (.invoke sem args [(i+1, ys)]) := by
  have stmt := meaning_of_sourceAt source
  rcases ok i with same | ⟨weak, strong, _, _, hw, hs, _⟩
  · exact ⟨_, same.symm.trans stmt⟩
  rw [stmt] at hw
  cases hw
  exact ⟨_, hs⟩

private theorem pack_sound (h : packAt p md i xs = true) :
    Boxed.Transfer (strictMeaning p md) xs i := by
  unfold packAt at h
  split at h
  case h_2 => cases h
  rename_i args a u a' b k b' c c' d d' build store box save done
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨pos, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  simp only [position, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at pos
  obtain ⟨n, _, parts⟩ := pos.2
  suffices Boxed.Pack (strictMeaning p md) i args by
    rw [parts] at this
    exact .pack this
  refine ⟨u, a, b, c, d, ?_, ?_, ?_, ?_, strictRet done⟩
  · simp only [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, build,
      Bool.false_eq_true, ↓reduceIte]
    exact meaning_of_sourceAt build
  · simp only [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, store,
      Bool.false_eq_true, ↓reduceIte]
    exact meaning_of_sourceAt store
  · simp only [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, box,
      Bool.false_eq_true, ↓reduceIte]
    exact meaning_of_sourceAt box
  · simp only [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, save,
      Bool.false_eq_true, ↓reduceIte]
    exact meaning_of_sourceAt save

private theorem transfer_sound {n : Nat}
    (ok : Strengthens (meaning p md) (strictMeaning p md))
    (h : transferAt p md xs n i = true) : Boxed.Transfer (strictMeaning p md) xs i := by
  induction n generalizing i with
  | zero => exact pack_sound h
  | succ n ih =>
    rw [transferAt] at h
    split at h
    case h_2 => cases h
    rename_i op args ys src
    split at h
    · exact pack_sound h
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, step⟩ := step_shape ok src
    exact .step step (by intro x hx; simpa using List.all_eq_true.mp h.1.2 x hx) (ih h.2)

private theorem consumer_sound {n token : Nat}
    (ok : Strengthens (meaning p md) (strictMeaning p md))
    (h : consumerAt p md token n i = true) : Boxed.Consumer (strictMeaning p md) token i := by
  induction n generalizing i with
  | zero => cases h
  | succ n ih =>
    rw [consumerAt] at h
    split at h
    · rename_i last a b msg r src
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, _⟩ := h
      apply Boxed.Consumer.blake (last := last) (a := a) (b := b) (ys := [r])
      simp only [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, src,
        Bool.false_eq_true, ↓reduceIte]
      exact meaning_of_sourceAt src
    · rename_i op args ys _ src
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨_, step⟩ := step_shape ok src
      refine .step step ?_ (ih h.2)
      intro x hx eq
      simp only [List.mem_singleton] at eq
      subst x
      have no : token ∉ args ++ ys := by simpa using h.1.2
      exact no hx
    · cases h

private theorem all_links (h : linked p md = true) (j : Nat) :
    (pairedAt p md j = true ∨ exportAt p md (tracked p md) j = true) ∧
     edgesAt p md (tracked p md) j = true := by
  by_cases small : j < p.stmts.size
  · simp only [linked, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true] at h
    exact h j small
  have absent : p.stmts[j]? = none := Array.getElem?_eq_none (by omega)
  simp [edgesAt, strictMeaning, arithmeticMeaning, exportsAt, pairedAt, pairedMarked,
    inversionMarked, deferredAt, withInversion, sourceAt, meaning, absent]

private theorem site (h : exportAt p md (tracked p md) i = true) :
    ∃ args xs, sourceAt p md i = some (.wordWitness, args, [⟨none, xs⟩]) ∧
      tracked p md i = true ∧ xs.Nodup ∧ transferAt p md xs 6 (i+1) = true := by
  unfold exportAt at h
  split at h
  case h_2 => cases h
  rename_i args xs src
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨args, xs, src, h.1.1.1.1, h.1.1.2, h.1.2⟩

/-- Existing checks are discharged on all paths, including paths to an
ill-typed operation. Only tracked exports retain token semantics. -/
theorem strengthens (h : linked p md = true) : Strengthens (meaning p md) (strictMeaning p md) := by
  intro i
  by_cases yes : pairedAt p md i = true
  · exact strictOfPaired yes
  obtain ⟨_, _, src, _⟩ := site (((all_links h i).1).resolve_left yes)
  exact Or.inl (by simp [strictMeaning, exportsAt, src, yes])

/-- The checker enforces every condition of the interprocedural theorem. -/
theorem links (h : linked p md = true) :
    Boxed.Links (strictMeaning p md) (arithmeticMeaning p md) (tracked p md) := by
  have ok := strengthens h
  constructor
  · intro i
    by_cases yes : pairedAt p md i = true
    · have no : exportsAt p md i = false := by
        unfold exportsAt
        split <;> simp [yes]
      exact Or.inl (by simp [strictMeaning, no])
    obtain ⟨args, xs, src, tag, fresh, transfer⟩ := site (((all_links h i).1).resolve_left yes)
    refine Or.inr ⟨args, xs, tag, fresh, ?_, ?_, transfer_sound ok transfer⟩
    · simp [strictMeaning, exportsAt, src, yes]
      exact meaning_of_sourceAt src
    · simp only [arithmeticMeaning, deferredAt, src]
      rfl
  · intro i sem args brs inv b t ys get tag
    have edges := (all_links h i).2
    simp only [edgesAt, inv, Bool.or_eq_true, List.all_eq_true] at edges
    exact edges.resolve_right (fun off => by
      have opposite := off _ (List.mem_of_getElem? get)
      simp [tag] at opposite)
  · intro i entry ps args ys inv tag
    have edges := (all_links h i).2
    simp [edgesAt, inv, tag] at edges
    exact edges.1
  · intro i entry ps args ys inv tag
    have edges := (all_links h i).2
    simp only [edgesAt, inv, tag, Bool.not_true, Bool.false_or, Bool.and_eq_true] at edges
    have plan := edges.2
    split at plan
    · exact ⟨_, rfl, consumer_sound ok plan⟩
    · cases plan

end Messages

end HairyCairoChecker.V1
