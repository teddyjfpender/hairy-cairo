import HairyCairoChecker.SierraCasm.Glue

/-! # Source semantics and immediately discharged guarantees

An arithmetic statement can be justified by checks in its own body or
the following statements. Returned BLAKE blocks are handled separately
by Messages.lean because the consumer lies in the caller's continuation.
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- Branch targets and results as the semantics takes them. -/
def branchTargets (i : Nat) (brs : List SBranch) : List (Nat × List Nat) :=
  brs.map fun b => (b.target.getD (i + 1), b.results)

/-- **The Sierra meaning of statement `i`.** A return; the relation of the registry
implementation the declaration derives (`Sierra.implFor`, `Impl.sem`); or, for
a call declaration with its single fall-through branch, a call of `f` (its entry statement and
parameter variables, from the program). It depends on the program and on upstream's metadata
`md` only (the gas amounts, `metaCtx`): nothing the compiler under check writes, code or
certificate, can change what a statement means. `none` for anything else. -/
def meaning (p : Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  match p.stmts[i]? with
  | some (.ret args) => some (.ret args)
  | some (.invoke lf args brs) =>
    match p.libfuncs.lookup lf with
    | some decl =>
      match p.implFor decl (metaCtx md i) with
      | some impl => some (.invoke impl.sem args (branchTargets i brs))
      | none =>
        match calleeOf p decl, brs with
        | some f, [⟨none, xs⟩] => some (.call f.entry (f.params.map (·.1)) args xs)
        | _, _ => none
    | none => none
  | none => none

/-- Replace the witness relation only when the source is an inversion. -/
def withInversion (p : Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  match sourceAt p md i with
  | some (.inverse, args, brs) =>
    some (.invoke (fun _ => Sierra.guaranteedInverse) args (branchTargets i brs))
  | _ => meaning p md i

/-- The final Sierra relation includes the arithmetic result at every
producer, even when its local proof requires deferred verifiers. -/
def arithmeticMeaning (p : Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  match deferredAt p md i with
  | some (d, args, brs) =>
    some (.invoke (fun _ => d.strong) args (branchTargets i brs))
  | none => withInversion p md i

theorem meaning_of_sourceAt {p : Sierra} {md : Meta} {i : Nat}
    {impl : Impl} {args : List Nat} {brs : List SBranch}
    (h : sourceAt p md i = some (impl, args, brs)) :
    meaning p md i = some (.invoke impl.sem args (branchTargets i brs)) := by
  unfold sourceAt at h
  obtain ⟨stmt, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases stmt with
  | ret => cases h
  | invoke lf xs bs =>
    obtain ⟨decl, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨imp, hi, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    simp only [meaning, hs, hd, hi]

theorem meaning_of_deferredAt {p : Sierra} {md : Meta} {i : Nat}
    {d : Deferred} {args : List Nat} {brs : List SBranch}
    (h : deferredAt p md i = some (d, args, brs)) :
    meaning p md i = some (.invoke (fun _ => d.weak) args (branchTargets i brs)) := by
  unfold deferredAt at h
  split at h
  all_goals first | cases h; done | rename_i _ _ actual; cases h; exact meaning_of_sourceAt actual

theorem consumerFor_sem (short : Bool) (k : TokenKind) :
    (consumerFor short k).sem = fun _ => k.verifier short := by cases k <;> cases short <;> rfl

theorem meaning_of_directCallAt {p : Sierra} {md : Meta} {i : Nat} {f : SFunc}
    {args xs : List Nat} (h : directCallAt p md i = some (f, args, xs)) :
    meaning p md i = some (.call f.entry (f.params.map (·.1)) args xs) := by
  unfold directCallAt at h
  split at h
  case h_2 => cases h
  rename_i lf as bs stmt
  split at h
  case h_2 => cases h
  rename_i decl lookup
  split at h
  case isFalse => cases h
  rename_i ok
  have empty := (Bool.and_eq_true _ _ |>.mp ok).2
  simp only [Option.isNone_iff_eq_none] at empty
  cases target : calleeOf p decl with
  | none => rw [target] at h; cases h
  | some targetFunc =>
    rw [target] at h
    cases h
    simp only [meaning, stmt, lookup, empty, target]

theorem productBody_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool} {f : SFunc}
    (h : productBody p md mark f = true) :
    ∃ r t, f.params.map (·.1) = [r,t] ∧
      Chain.VerifyBody (meaning p md) .product f.entry r t := by
  unfold productBody at h
  split at h
  case h_2 => cases h
  rename_i r rc t tok out verifier u v x a b z params _ verify store done
  have shape := (Bool.and_eq_true _ _ |>.mp h).1
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at shape
  obtain ⟨⟨⟨⟨⟨diff, rfl⟩, rfl⟩, rfl⟩, rfl⟩, same⟩ := shape
  have actual := meaning_of_sourceAt verify
  rw [same, consumerFor_sem] at actual
  refine ⟨_, _, by rw [params]; rfl, diff, p.compactProducts, _, _, actual,
    meaning_of_sourceAt store, ?_⟩
  simp only [meaning, done]

theorem consumerAt_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {k : TokenKind} {i r t w : Nat} (h : consumerAt p md mark k i = some (r,t,w)) :
    Chain.Consumer (meaning p md) k i r t w := by
  unfold consumerAt at h
  split at h
  · rename_i op _ _ _ src
    split at h
    case isFalse => cases h
    rename_i yes
    cases h
    have same : op = consumerFor p.compactProducts k := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp yes).1
    have actual := meaning_of_sourceAt src
    rw [same, consumerFor_sem] at actual
    exact .inl ⟨p.compactProducts, actual⟩
  · split at h
    case h_2 => cases h
    rename_i f _ _ _ call
    split at h
    case isFalse => cases h
    rename_i ok
    cases h
    obtain ⟨u, v, params, body⟩ := productBody_sound ok
    have actual := meaning_of_directCallAt call
    rw [params] at actual
    exact .inr ⟨_, _, _, actual, body⟩

theorem skipStore_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {k : TokenKind} {i : Nat} {ts : List Nat}
    (h : Chain.Checks (meaning p md) k (skipStore p md mark k i) ts) :
    Chain.Checks (meaning p md) k i ts := by
  unfold skipStore at h
  split at h
  · rename_i x y src
    split at h
    · rename_i yes
      have eq : x = y := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp yes).2
      subst y
      exact .save (meaning_of_sourceAt src) h
    · exact h
  · exact h

theorem chainAt_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {k : TokenKind} {i : Nat} {ts : List Nat}
    (h : chainAt p md mark k i ts = true) : Chain.Checks (meaning p md) k i ts := by
  induction ts generalizing i with
  | nil => exact .done _
  | cons t rest ih =>
    simp only [chainAt] at h
    split at h
    case h_2 => cases h
    rename_i r arg w src
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, fresh⟩, tail⟩ := h
    apply skipStore_sound (mark := mark)
    apply skipStore_sound (mark := mark)
    exact .step (consumerAt_sound src) (by simpa [List.all_eq_true] using fresh) (ih tail)

theorem checkResults_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {k : TokenKind} {ts ordinary : List Nat} {n i : Nat}
    (h : checkResults p md mark k ts n i ordinary = true) :
    Chain.Checks (meaning p md) k i ts := by
  induction n generalizing i ordinary with
  | zero => exact chainAt_sound h
  | succ n ih =>
    rw [checkResults] at h
    split at h
    · rename_i x src
      simp only [Bool.and_eq_true] at h
      exact .discard (by simpa using h.1.1.1) (meaning_of_sourceAt src) (ih h.2)
    · exact chainAt_sound h

theorem tupleOp_sound {impl : Impl} {op : TupleChecks.Op}
    (h : tupleOp impl = some op) : impl.sem = (fun _ => op.sem) := by
  unfold tupleOp at h
  split at h <;> cases h <;> rfl

theorem tupleSource_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    (i : Nat) (cmd : TupleChecks.Command) (h : tupleSource p md mark i = some cmd) :
    meaning p md i = some (cmd.stmt i) := by
  unfold tupleSource at h
  split at h
  · rename_i impl args xs src
    split at h
    case isFalse => cases h
    obtain ⟨op, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have actual := meaning_of_sourceAt src
    rw [tupleOp_sound found] at actual
    exact actual
  · split at h
    · rename_i f args xs src
      cases h
      exact meaning_of_directCallAt src
    · split at h
      · rename_i args src
        cases h
        simp only [meaning, src, TupleChecks.Command.stmt]
      · cases h

theorem tupleAt_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {i : Nat} {xs : List Nat} (h : tupleAt p md mark xs i = true) :
    TupleChecks.Bundle (meaning p md) xs i := by
  unfold tupleAt at h
  split at h
  case h_2 => cases h
  rename_i a b g r u y v f s t w pack saveR saveG call
  obtain ⟨prior, verified⟩ := (Bool.and_eq_true _ _ |>.mp h)
  have shape := (Bool.and_eq_true _ _ |>.mp prior).1
  simp only [Bool.and_eq_true, beq_iff_eq] at shape
  obtain ⟨⟨⟨⟨⟨hxs, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := shape
  exact ⟨_, _, _, _, _, _, _, _, hxs, meaning_of_sourceAt pack, meaning_of_sourceAt saveR,
    meaning_of_sourceAt saveG, meaning_of_directCallAt call, tupleSource_sound, verified⟩

theorem afterDrops_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {i n : Nat} {xs : List Nat} (h : afterDrops p md mark xs n i = true) :
    Chain.AfterDrops (meaning p md) xs i := by
  induction n generalizing i with
  | zero => exact .now (chainAt_sound h)
  | succ n ih =>
    rw [afterDrops] at h
    split at h
    · exact .bundle (tupleAt_sound h)
    · rename_i x src
      simp only [Bool.and_eq_true] at h
      exact .drop (by simpa using h.1.1) (meaning_of_sourceAt src) (ih h.2)
    · rename_i x y src
      split at h
      · exact .now (chainAt_sound h)
      simp only [Bool.and_eq_true] at h
      refine .unary ?_ ?_ ?_ (meaning_of_sourceAt src) (ih h.2)
      · simpa using h.1.1.1
      · simpa using h.1.1.2
      · exact fun _ v => ⟨v, rfl⟩
    all_goals first
      | exact .now (chainAt_sound h)
      | rename_i src
        simp only [Bool.and_eq_true] at h
        refine .unary ?_ ?_ ?_ (meaning_of_sourceAt src) (ih h.2)
        · simpa using h.1.1.1
        · simpa using h.1.1.2
        · exact fun _ v => ⟨v, rfl⟩

theorem alignedAt_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool}
    {i n count : Nat} {xs : List Nat}
    (h : alignedAt p md mark i xs n count = true) :
    Chain.AlignedProducts (meaning p md) i xs n := by
  unfold alignedAt at h
  split at h
  case h_2 => cases h
  rename_i k source
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, meaning_of_sourceAt source,
    (Bool.or_eq_true _ _ |>.mp h.2).imp afterDrops_sound afterDrops_sound⟩

theorem inversionMarked_sound {p : Sierra} {md : Meta} {mark : Nat → Impl → Bool} {i : Nat}
    (base : deferredAt p md i = none)
    (h : inversionMarked p md mark i = true) :
    StrengthensAt (meaning p md) (arithmeticMeaning p md) i := by
  unfold inversionMarked at h
  split at h
  · rename_i args xs j ys src
    obtain ⟨yes, no⟩ := Bool.and_eq_true _ _ |>.mp h
    apply Chain.strengthen_inverse (args := args) (j := j) (xs := xs) (ys := ys)
      (meaning_of_sourceAt src) (alignedAt_sound yes) (alignedAt_sound no)
    simp only [arithmeticMeaning, base, withInversion, src]
    rfl
  · cases h
  · rename_i other
    refine Or.inl ?_
    simp only [arithmeticMeaning, base, withInversion]

theorem pairedAt_sound {p : Sierra} {md : Meta} {i : Nat}
    (h : pairedAt p md i = true) :
    StrengthensAt (meaning p md) (arithmeticMeaning p md) i := by
  unfold pairedAt pairedMarked at h
  split at h
  · rename_i pair
    exact inversionMarked_sound pair h
  · rename_i d args xs pair
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    apply Chain.strengthen (d := d) (xs := xs) (args := args)
      (meaning_of_deferredAt pair) h.1.2
    · rcases h.2 with direct | ⟨rev, reverse⟩
      · exact Or.inl (checkResults_sound direct)
      · exact Or.inr ⟨rev, checkResults_sound reverse⟩
    · simp only [arithmeticMeaning, pair]; rfl
  · cases h

/-- The only token eligible for export is a four-word split without an
immediate verifier sequence. This tag alone grants no claim. -/
def exportsAt (p : Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.wordWitness, _, _) => !pairedAt p md i
  | _ => false

/-- Keep the original token relation precisely for a word group leaving
its producing frame. Message settlement recovers arithmeticMeaning on
every successful caller and conditionally on the standalone export. -/
def strictMeaning (p : Sierra) (md : Meta) (i : Nat) : Option PStmt :=
  if exportsAt p md i then meaning p md i else arithmeticMeaning p md i

/-- An immediate consumer still establishes the full arithmetic relation. -/
theorem strictOfPaired {p : Sierra} {md : Meta} {i : Nat} (h : pairedAt p md i = true) :
    StrengthensAt (meaning p md) (strictMeaning p md) i := by
  by_cases e : exportsAt p md i = true
  · exact Or.inl (by simp only [strictMeaning, e, ↓reduceIte])
  have same := pairedAt_sound h
  rcases same with same | ⟨weak, strong, a, b, u, v, r⟩
  · exact Or.inl (by rw [strictMeaning, ite_eq_right e, same])
  exact Or.inr ⟨weak, strong, a, b, u, by rw [strictMeaning, ite_eq_right e, v], r⟩

/-- Return statements belong to neither class of witness. -/
theorem strictRet {p : Sierra} {md : Meta} {i : Nat} {xs : List Nat}
    (h : p.stmts[i]? = some (.ret xs)) : strictMeaning p md i = some (.ret xs) := by
  simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, meaning, sourceAt, h]

end HairyCairoChecker.V1
