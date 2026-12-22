import HairyCairoChecker.Source.IntFrames
import HairyCairoChecker.Source.Composite
import HairyCairoChecker.Source.Derived
import HairyCairoSpec.Source.Core.IntProgram

/-! # Generic metered proofs for integer-core programs (`derived-int/v1`)

Any unit the integer reader accepts is a candidate. Declaration `j` is the
`j`-th Sierra function. `classify` covers a declaration in one of two ways:

* `paths`: a declaration with parameters whose body `IntPaths.paths` evaluates.
  The body may be any composition of the operations of `IntPaths.sym`, each of
  which has its own soundness proof. The machine frame of every listed path is
  found by `IntFrames.frame`, rechecked and replayed;
* `closed`: a declaration without parameters. Its frame is proposed by
  `Composite.compose` from the frames of the other declarations and replayed in
  full; its result must equal the integer-core evaluation of the source.

No source body, literal, statement index or range count is fixed here. The
permitted range sites (`required`) are computed from the Sierra statements of
covered declarations and the names of the range-checked libfuncs that the
operations of the body use.
-/

namespace HairyCairoChecker.Source.IntDerived

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic HairyCairoSpec.Source
open HairyCairoSpec.Source.SignedOps HairyCairoSpec.Math.Signed
open HairyCairoChecker.V1 ProgramProof SymbolicTrace
open HairyCairoSpec.Refine.TypedFlow (scalar Cell)
open IntPaths (Path valuation)

/-- The integer core. -/
abbrev I := Core.Int.Function

/-- How one declaration is covered. -/
inductive Law where
  /-- Parameter types, return type and all symbolic paths of the body. -/
  | paths (ts : List Core.Int.Ty) (ret : Core.Int.Ty) (ps : List Path)
  /-- No parameters; `n` result cells after the range pointer. -/
  | closed (n : Nat)

/-- Range-checked libfuncs used by the operations of the body. Every other
statement of a covered declaration must have no range obligation. -/
def Law.table : Law → List String
  | .paths _ _ ps => (ps.flatMap (·.state.libs)).eraseDups
  | .closed _ => []

/-- Number of flat cells of a return type. -/
def width : Core.Int.Ty → Nat
  | .felt | .int _ => 1
  | .tuple ts => ts.toList.length
  | _ => 0

/-- Select the law from the resolved declaration only. -/
def classify (d : I) : Option Law :=
  if !d.ranged then none else
  if d.params = [] then some (.closed (width d.ret)) else
  (IntPaths.paths d).map (.paths d.params d.ret)

theorem classify_paths {d : I} {ts : List Core.Int.Ty} {ret : Core.Int.Ty} {ps : List Path}
    (h : classify d = some (.paths ts ret ps)) :
    d.ranged = true ∧ d.params = ts ∧ d.ret = ret ∧ IntPaths.paths d = some ps := by
  unfold classify at h
  split at h
  · cases h
  · next r =>
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff, Law.paths.injEq] at h
      obtain ⟨qs, hq, rfl, rfl, rfl⟩ := h
      exact ⟨by simpa using r, rfl, rfl, hq⟩

theorem classify_closed {d : I} {n : Nat} (h : classify d = some (.closed n)) :
    d.ranged = true ∧ d.params = [] ∧ n = width d.ret := by
  unfold classify at h
  split at h
  · cases h
  · next r =>
    split at h
    · next hp => cases h; exact ⟨by simpa using r, hp, rfl⟩
    · simp at h

/-- Law of declaration `j` of a unit. -/
def lawAt (src : ByteArray) (j : Nat) : Option Law :=
  match Core.Int.read src with
  | .ok ds => (ds[j]?).bind fun d => classify d.2
  | .error _ => none

/-- Certified offset of declaration `j`. -/
def offsetAt (p : V1.Sierra) (cert : Cert) (j : Nat) : Nat :=
  Derived.offset p cert (p.funcs.getD j Derived.missing)

private def met (e : Valuation) : Fact → Bool
  | .same x y => x.eval e = y.eval e
  | .nonzero x => x.eval e ≠ 0
  | .small x => (x.eval e).val < 2^128

private theorem met_iff (e : Valuation) (f : Fact) : met e f = true ↔ f.Holds e := by
  cases f <;> simp [met, Fact.Holds]

/-- The first path whose conditions hold and whose claim is the source observation. -/
def chosen (ps : List Path) (rc : Nat) (e : Valuation) (want : List Sierra.Value) : Option Path :=
  ps.find? fun q => q.state.facts.all (met e) && decide (IntFrames.claim rc q e = want)

private theorem chosen_some {ps : List Path} {rc : Nat} {e : Valuation} {want : List Sierra.Value} {q : Path}
    (mem : q ∈ ps) (valid : Valid q.state.facts e) (claims : IntFrames.claim rc q e = want) :
    ∃ q', chosen ps rc e want = some q' ∧ q' ∈ ps ∧ Valid q'.state.facts e ∧ IntFrames.claim rc q' e = want := by
  have ok : (q.state.facts.all (met e) && decide (IntFrames.claim rc q e = want)) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun f hf => (met_iff e f).mpr (valid f hf), claims⟩
  cases h : chosen ps rc e want with
  | none => exact absurd ok (List.find?_eq_none.mp h q mem)
  | some q' =>
    have good := List.find?_some h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
    exact ⟨q', rfl, List.mem_of_find?_eq_some h, fun f hf => (met_iff e f).mp (good.1 f hf), good.2⟩

/-- Decode field cells as arguments of flat signed types, if in range. -/
def decode : List Core.Int.Ty → List Felt → Option (List Core.Int.Val)
  | [], [] => some []
  | .felt :: ts, x :: xs => (decode ts xs).map (.felt x :: ·)
  | .int (.i w) :: ts, x :: xs =>
    if fits w x then (decode ts xs).map (.int (.i w) (centered x) :: ·) else none
  | _, _ => none

/-- An open declaration as a callee of the composer. -/
def callee (ds : Core.Int.Program) (c : V1.Casm) (j o : Nat) (ts : List Core.Int.Ty) (ps : List Path) :
    Composite.Callee := ⟨o, ts.length + 1, fun xs => do
  let rc :: xs := xs | none
  let (v, k) ← (← (Core.Int.Program.fns ds)[j]?) (← decode ts xs)
  let e := valuation xs
  let path ← chosen ps rc.val e [[Felt.ofNat' (rc.val + k)], v.cells]
  let q ← IntFrames.frame c o rc.val ts.length path
  return (q.frame.map (Term.eval e), q.columns.map (Term.eval e), path.state.used, q.steps)⟩

/-- Callee laws of every covered open declaration. -/
def callees (ds : Core.Int.Program) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) : List Composite.Callee :=
  (List.range ds.length).filterMap fun j => match (ds[j]?).bind (classify ·.2) with
    | some (.paths ts _ ps) => some (callee ds c j (offsetAt p cert j) ts ps)
    | _ => none

/-- Untrusted proposal of a closed declaration's plan and its calls. -/
def composed (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (j : Nat) :
    Option (Plan × List (Nat × List Felt)) :=
  match Core.Int.read src, lawAt src j with
  | .ok ds, some (.closed n) =>
    Composite.compose c (offsetAt p cert j) Core.Int.cursor [Felt.ofNat' Core.Int.cursor] [1, n]
      (callees ds p c cert)
  | _, _ => none

/-- The plan of a closed declaration. -/
def closedPlan (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (j : Nat) : Option Plan :=
  (composed src p c cert j).map Prod.fst

/-- The plan and the valuation of one input. -/
def planOf (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (i : Core.Int.Input src) :
    Option (Plan × Valuation) :=
  match lawAt src i.entry with
  | some (.paths ts _ ps) =>
    let e := valuation (i.args.map IntPaths.encode)
    ((chosen ps Core.Int.cursor e (Core.Int.result src i)).bind
      (IntFrames.frame c (offsetAt p cert i.entry) Core.Int.cursor ts.length)).map (·, e)
  | some (.closed _) => (closedPlan src p c cert i.entry).map (·, fun _ => 0)
  | none => none

/-- Sierra function of declaration `j`. -/
def function (p : V1.Sierra) {src : ByteArray} (i : Core.Int.Input src) : SFunc :=
  p.funcs.getD i.entry Derived.missing

/-- Logical bounds of a flat type. -/
def domain : Core.Int.Ty → Cell
  | .int (.i w) => .signed w.bits
  | _ => .field

/-- Results of a declaration: exact bounds of a flat result, else the cell counts. -/
def Returns (p : V1.Sierra) (f : SFunc) (t : Core.Int.Ty) : Prop :=
  match t with
  | .felt | .int (.i _) => Automatic.outputDomains p f = some [scalar .rc, scalar (domain t)]
  | _ => (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1, width t]

instance (p : V1.Sierra) (f : SFunc) (t : Core.Int.Ty) : Decidable (Returns p f t) := by
  unfold Returns
  split <;> infer_instance

/-- Verifier-owned ABI of one declaration under its law. -/
def NominalAt (p : V1.Sierra) (f : SFunc) : Option Law → Prop
  | some (.paths ts ret _) =>
    Automatic.inputDomains p f = some (scalar .rc :: ts.map fun t => scalar (domain t)) ∧ Returns p f ret
  | some (.closed n) => Automatic.inputDomains p f = some [scalar .rc] ∧
      (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1, n]
  | none => False

instance (p : V1.Sierra) (f : SFunc) (l : Option Law) : Decidable (NominalAt p f l) := by
  unfold NominalAt
  split <;> infer_instance

/-- Every entry has the ABI of its law. -/
def Nominal (src : ByteArray) (p : V1.Sierra) : Prop :=
  ∀ i : Core.Int.Input src, NominalAt p (function p i) (lawAt src i.entry)

/-- The policy is computed from the source, program, code and certificate only. -/
def policy (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) :
    Policy (Core.Int.Input src) Unit where
  source := Core.Int.model src
  args := Core.Int.args src
  result := Core.Int.result src
  exactResult _ _ := Iff.rfl
  image code i := match planOf src p code cert i with
    | some (q, e) => (q.image code).render e
    | none => #[]
  steps i := ((planOf src p c cert i).map (·.1.steps)).getD 0
  offset i := offsetAt p cert i.entry
  function _ i := function p i
  nominal _ := Nominal src p

/-- Range sites at covered operations, in statement order: a statement of
declaration `j` whose libfunc is in the table of `j`'s law. -/
def required (src : ByteArray) (p : V1.Sierra) : ScopeUses :=
  match Core.Int.read src with
  | .error _ => []
  | .ok ds =>
    let tables := ds.map fun d => (classify d.2).map Law.table
    (List.range p.stmts.size).filterMap fun i => do
    let j ← Derived.owner p i
    let names ← (tables[j]?).join
    let .invoke lf _ _ ← p.stmts[i]? | none
    let decl ← p.libfuncs.lookup lf
    if names.contains decl.generic then some (i, .range_check) else none

/-- Membership in `required`, relative to `Law.table`: a site is listed exactly
when its statement belongs to a covered declaration and its libfunc is named in
that declaration's table. This does not connect a name to range evidence. The
evidence is separate: `SymbolicTrace.replay` checks every active range cell of
every proved run, and the sites reported by the backend must equal this list. -/
theorem justified_exact {src : ByteArray} {p : V1.Sierra} {i : Nat} {s : ProofScope} :
    (i, s) ∈ required src p ↔
    s = .range_check ∧ i < p.stmts.size ∧ ∃ ds j d law lf args bs decl, Core.Int.read src = .ok ds ∧
      Derived.owner p i = some j ∧ ds[j]? = some d ∧ classify d.2 = some law ∧
      p.stmts[i]? = some (.invoke lf args bs) ∧ p.libfuncs.lookup lf = some decl ∧
      decl.generic ∈ law.table := by
  constructor
  · intro h
    unfold required at h
    split at h
    · simp at h
    · next ds hr =>
      simp only [List.mem_filterMap, List.mem_range] at h
      obtain ⟨i', bound, e⟩ := h
      simp only [Option.bind_eq_bind, List.getElem?_map] at e
      cases ho : Derived.owner p i' <;> simp only [ho, Option.bind_none, Option.bind_some,
        reduceCtorEq] at e
      next j =>
      cases hd : ds[j]? <;> simp only [hd, Option.map_none, Option.map_some, Option.join_none, Option.join_some,
        Option.bind_none, reduceCtorEq] at e
      next d =>
      cases hl : classify d.2 <;> simp only [hl, Option.map_none, Option.map_some, Option.bind_none,
        Option.bind_some, reduceCtorEq] at e
      next law =>
      cases hs : p.stmts[i']? <;> simp only [hs, Option.bind_none, Option.bind_some,
        reduceCtorEq] at e
      next st =>
      cases st with
      | ret _ => cases e
      | invoke lf args bs =>
        simp only at e
        cases hk : p.libfuncs.lookup lf <;> simp only [hk, Option.bind_none, Option.bind_some,
          reduceCtorEq] at e
        next decl =>
        split at e
        · next mem =>
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨rfl, bound, ds, j, d, law, lf, args, bs, decl, hr, ho, hd, hl, hs, hk,
            by simpa using mem⟩
        · cases e
  · rintro ⟨rfl, bound, ds, j, d, law, lf, args, bs, decl, hr, ho, hd, hl, hs, hk, mem⟩
    unfold required
    rw [hr]
    simp only [List.mem_filterMap, List.mem_range]
    exact ⟨i, bound, by simp [ho, hd, hl, hs, hk, mem]⟩

/-- Exact evidence for one artifact. -/
structure Bound (version : Upstream) (src : ByteArray) (p : V1.Sierra) (c : V1.Casm)
    (cert : Cert) (md : Meta) where
  /-- The certificate and independent release evidence agree. -/
  profile : cert.upstream = version ∧ Release version p c
  /-- Report of the complete backend check. -/
  r : Report
  /-- The backend accepted this exact artifact. -/
  accepted : Automatic.check p c cert md = .ok r
  /-- All declarations of the unit. -/
  decls : Core.Int.Program
  /-- The reader produced them from these bytes. -/
  parsed : Core.Int.read src = .ok decls
  /-- The unit is admitted. -/
  admitted : Core.Int.Admitted src
  /-- One Sierra function per declaration. -/
  count : p.funcs.length = decls.length
  /-- Distinct functions have distinct entry statements. -/
  entries : (p.funcs.map SFunc.entry).Nodup
  /-- Every declaration has the ABI of its law. -/
  nominal : Nominal src p
  /-- Every input runs through RET on the policy image with the source result. -/
  execution : ∀ i, (policy src p c cert).Ran p c cert md r () i

variable {version : Upstream} {src raw : ByteArray} {p : V1.Sierra} {c : V1.Casm}
  {cert : Cert} {md : Meta}

/-- Obligations shared with every metered source policy. -/
theorem Bound.evidence (b : Bound version src p c cert md) (legal : raw = src) :
    Evidence (policy src p c cert) raw p c cert md b.r () :=
  ⟨by rw [legal]; exact Core.Int.defined b.admitted, b.nominal, b.execution⟩

private theorem word_bounds (w : Core.Int.Word) : -(2^127 : Int) ≤ w.lo ∧ w.hi ≤ 2^128 := by
  cases w <;> rename_i w <;> cases w <;> decide

private theorem ofInt_inj {w : Core.Int.Word} {a b : Int} (ha : w.lo ≤ a ∧ a < w.hi)
    (hb : w.lo ≤ b ∧ b < w.hi) (e : Felt.ofInt a = Felt.ofInt b) : a = b := by
  have bounds := word_bounds w
  have v (n : Int) (lo : -(2^127) ≤ n) (hi : n < 2^128) :
      ((Felt.ofInt n).val : Int) = if 0 ≤ n then n else n + PRIME := by
    have big : (2^130 : Int) < PRIME := by decide
    split
    · rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; omega
    · rw [Felt.val_ofInt_of_neg (by omega) (by omega)]; omega
  have x := v a (by omega) (by omega)
  have y := v b (by omega) (by omega)
  rw [e, y] at x
  have big : (2^130 : Int) < PRIME := by decide
  split at x <;> split at x <;> omega

private def enc : Core.Int.Val → Felt
  | .felt x => x
  | .int _ n => Felt.ofInt n
  | _ => 0

private theorem single {v : Core.Int.Val} {t : Core.Int.Ty} (h : Core.Int.HasTy v t) :
    v.cells = [enc v] := by
  cases v <;> cases t <;> simp_all [Core.Int.HasTy, Core.Int.Val.cells, enc]

private theorem enc_inj {v v' : Core.Int.Val} {t : Core.Int.Ty} (h : Core.Int.HasTy v t)
    (h' : Core.Int.HasTy v' t) (e : enc v = enc v') : v = v' := by
  cases v <;> cases v' <;> cases t <;> simp only [Core.Int.HasTy] at h h' <;> try contradiction
  · simp only [enc] at e; rw [e]
  · obtain ⟨rfl, hn⟩ := h
    obtain ⟨rfl, hm⟩ := h'
    simp only [enc] at e
    rw [ofInt_inj hn hm e]

private theorem cells_inj : ∀ {xs ys : List Core.Int.Val} {ts : List Core.Int.Ty},
    Core.Int.Typed xs ts → Core.Int.Typed ys ts →
    (xs.map Core.Int.Val.cells).flatten = (ys.map Core.Int.Val.cells).flatten → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, [], _, h, _ => h.elim
  | _ :: _, [], [], h, _, _ => h.elim
  | [], _ :: _, _ :: _, h, _, _ => h.elim
  | _ :: _, [], _ :: _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _ => h.elim
  | x :: xs, y :: ys, t :: ts, ⟨hx, tx⟩, ⟨hy, ty⟩, e => by
    simp only [List.map_cons, List.flatten_cons, single hx, single hy, List.singleton_append,
      List.cons.injEq] at e
    rw [enc_inj hx hy e.1, cells_inj tx ty e.2]

/-- Both inputs of an equal entry and equal argument cells are the same input. -/
theorem Bound.distinct (b : Bound version src p c cert md) (x y : Core.Int.Input src)
    (entry : (function p x).entry = (function p y).entry)
    (eq : (Core.Int.args src x).flatten = (Core.Int.args src y).flatten) : x = y := by
  obtain ⟨dx, hx, tx⟩ := Core.Int.Input.lookup b.parsed x
  obtain ⟨dy, hy, ty⟩ := Core.Int.Input.lookup b.parsed y
  have range (j : Nat) (d : String × I) (h : b.decls[j]? = some d) : j < p.funcs.length := by
    rw [b.count]; exact (List.getElem?_eq_some_iff.mp h).1
  have lx := range _ _ hx
  have ly := range _ _ hy
  simp only [function, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lx,
    List.getElem?_eq_getElem ly, Option.getD_some] at entry
  have same : x.entry = y.entry :=
    b.entries.eq_of_getElem_eq (by simpa using lx) (by simpa using ly) (by simpa using entry)
  obtain ⟨ex, ax, vx⟩ := x
  obtain ⟨ey, ay, vy⟩ := y
  simp only at same hx hy tx ty eq
  subst same
  rw [hx] at hy
  cases hy
  simp only [Core.Int.args, List.flatten_append] at eq
  have := cells_inj tx ty (List.append_cancel_left eq)
  subst this
  rfl

private theorem getD_of {j : Nat} {f : SFunc} (h : p.funcs[j]? = some f) :
    p.funcs.getD j Derived.missing = f := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem pointer_ranged {src : ByteArray} {ds : Core.Int.Program} (h : Core.Int.read src = .ok ds)
    {j : Nat} {d : String × I} (hd : ds[j]? = some d) (r : d.2.ranged = true) (k : Nat) :
    Core.Int.pointer src j k = [[Felt.ofNat' (Core.Int.cursor + k)]] := by
  simp [Core.Int.pointer, Core.Int.ranged_decl h hd, r]

private theorem law_of {src : ByteArray} {ds : Core.Int.Program} (h : Core.Int.read src = .ok ds)
    {j : Nat} {d : String × I} (hd : ds[j]? = some d) : lawAt src j = classify d.2 := by
  simp [lawAt, h, hd]

private theorem params_signed : ∀ {ts : List Core.Int.Ty} {i : Nat} {vs : List IntPaths.SVal},
    IntPaths.params i ts = some vs → ∀ t ∈ ts, t = .felt ∨ ∃ w, t = .int (.i w)
  | [], _, _, _, _, h => by simp at h
  | .felt :: ts, i, _, h, t, mem => by
    simp only [IntPaths.params, Option.map_eq_some_iff] at h
    obtain ⟨_, h, _⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl rfl
    · exact params_signed h t mem
  | .int (.i w) :: ts, i, _, h, t, mem => by
    simp only [IntPaths.params, Option.map_eq_some_iff] at h
    obtain ⟨_, h, _⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr ⟨w, rfl⟩
    · exact params_signed h t mem
  | .int (.u _) :: _, _, _, h, _, _ => by simp [IntPaths.params] at h
  | .bool :: _, _, _, h, _, _ => by simp [IntPaths.params] at h
  | .tuple _ :: _, _, _, h, _, _ => by simp [IntPaths.params] at h
  | .option _ :: _, _, _, h, _, _ => by simp [IntPaths.params] at h

private theorem typed_domains : ∀ {ts : List Core.Int.Ty} {xs : List Core.Int.Val},
    (∀ t ∈ ts, t = .felt ∨ ∃ w, t = .int (.i w)) → Core.Int.Typed xs ts →
    TypedFlow.Typed (ts.map fun t => scalar (domain t)) (xs.map Core.Int.Val.cells)
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | t :: ts, x :: xs, signed, ⟨hx, hs⟩ => by
    refine .cons ?_ (typed_domains (fun t m => signed t (List.mem_cons_of_mem _ m)) hs)
    rcases signed t (by simp) with rfl | ⟨w, rfl⟩
    · cases x <;> simp only [Core.Int.HasTy] at hx
      simp only [Core.Int.Val.cells]
      exact .cons trivial .nil
    · cases x <;> simp only [Core.Int.HasTy] at hx
      obtain ⟨rfl, r⟩ := hx
      simp only [Core.Int.Val.cells]
      have width : w.bits ≤ 128 := by cases w <;> decide
      exact .cons ((TypedFlow.signed_iff width _).mpr ⟨_, r.1, r.2, rfl⟩) .nil

private theorem typed_length : ∀ {xs : List Core.Int.Val} {ts : List Core.Int.Ty},
    Core.Int.Typed xs ts → xs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => congrArg (· + 1) (typed_length h.2)

private theorem flat_cells : ∀ {ts : List Core.Int.Ty} {xs : List Core.Int.Val}, Core.Int.Typed xs ts →
    xs.map Core.Int.Val.cells = xs.map fun x => [IntPaths.encode x]
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | t :: _, x :: _, ⟨hx, hs⟩ => by
    rw [List.map_cons, List.map_cons, flat_cells hs]
    congr 1
    cases x <;> cases t <;> simp_all [Core.Int.HasTy, Core.Int.Val.cells, IntPaths.encode]

private theorem operands (xs : List Core.Int.Val) :
    ((List.range xs.length).map fun i => [(IntPaths.operand i).eval (valuation (xs.map IntPaths.encode))]) =
      xs.map fun x => [IntPaths.encode x] := by
  apply List.ext_getElem (by simp)
  intro n h _
  simp only [List.length_map, List.length_range] at h
  simp [IntPaths.valuation_operand, List.getD_eq_getElem?_getD, h]

/-- Prove one declaration for every input. -/
def prove (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) {r : Report}
    (accepted : Automatic.check p c cert md = .ok r) {ds : Core.Int.Program}
    (parsed : Core.Int.read src = .ok ds) (j : Nat) :
    Except String (PLift ((∀ i : Core.Int.Input src, i.entry = j →
      (policy src p c cert).Ran p c cert md r () i) ∧
      ∀ i : Core.Int.Input src, i.entry = j → NominalAt p (function p i) (lawAt src i.entry))) := do
  match hd : ds[j]? with
  | none => throw s!"declaration {j}"
  | some d =>
  match hf : p.funcs[j]? with
  | none => throw s!"declaration {j} has no Sierra function"
  | some f =>
  have g := getD_of hf
  have hl := law_of parsed hd
  match hc : classify d.2 with
  | none => throw s!"declaration {j} ({d.1}) is outside every generic law"
  | some (.paths ts ret ps) =>
    have shape := classify_paths hc
    let ⟨nominal⟩ ← verify (NominalAt p f (some (.paths ts ret ps))) s!"declaration {j}: signature"
    let ⟨all⟩ ← ProgramProof.each
      (fun q => IntFrames.Covered Core.Int.cursor ts.length (offsetAt p cert j) q p c cert md r f)
      (fun q => IntFrames.verify Core.Int.cursor ts.length (offsetAt p cert j) q f accepted) ps
    return ⟨⟨by
      intro i hi
      subst hi
      obtain ⟨d', hd', typed⟩ := Core.Int.Input.lookup parsed i
      rw [hd] at hd'
      cases hd'
      rw [shape.2.1] at typed
      obtain ⟨fs, hrun⟩ := Core.Int.run_decl parsed hd
      obtain ⟨v, q, mem, ev, valid, cells⟩ := IntPaths.paths_sound shape.2.2.2 fs (shape.2.1 ▸ typed)
      have claims : IntFrames.claim Core.Int.cursor q (valuation (i.args.map IntPaths.encode)) =
          Core.Int.result src i := by
        simp only [Core.Int.result, hrun, ev, pointer_ranged parsed hd shape.1, IntFrames.claim, cells,
          List.singleton_append]
      obtain ⟨q', hq, mem', valid', claims'⟩ := chosen_some mem valid claims
      obtain ⟨plan, hplan, good, checked⟩ := all q' mem'
      have hargs : values (valuation (i.args.map IntPaths.encode)) plan.args = Core.Int.args src i := by
        rw [good.args, ← typed_length typed, operands]
        simp only [Core.Int.args, pointer_ranged parsed hd shape.1, flat_cells typed, Nat.add_zero,
          List.singleton_append]
      have adm : Automatic.Admissible p f (values (valuation (i.args.map IntPaths.encode)) plan.args) := by
        have signed : ∀ t ∈ ts, t = .felt ∨ ∃ w, t = .int (.i w) := by
          have h := shape.2.2.2
          simp only [IntPaths.paths, shape.2.1, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨env, h, _⟩ := h
          exact params_signed h
        rw [hargs]
        simp only [Core.Int.args, pointer_ranged parsed hd shape.1, List.singleton_append]
        exact ⟨_, nominal.1, .cons (.cons trivial .nil) (typed_domains signed typed)⟩
      obtain ⟨t, run⟩ := checked.run _ (good.facts _ valid') adm
      rw [hargs, good.result, claims', good.offset] at run
      have found : planOf src p c cert i = some (plan, valuation (i.args.map IntPaths.encode)) := by
        simp only [planOf, hl, hc, hq, Option.bind_some, hplan, Option.map_some]
      refine ⟨t, ?_⟩
      simp only [policy, function, g, found, Option.map_some, Option.getD_some]
      exact run, by
      intro i hi
      subst hi
      simp only [function, g, hl, hc]
      exact nominal⟩⟩
  | some (.closed n) =>
    have shape := classify_closed hc
    let ⟨nominal⟩ ← verify (NominalAt p f (some (.closed n))) s!"declaration {j}: closed signature"
    match hm : closedPlan src p c cert j with
    | none => throw s!"declaration {j}: caller composition"
    | some q =>
      let ⟨mc⟩ ← SymbolicTrace.verify q f accepted
      have hx : ∀ vx, Core.Int.InputValid src j [] := fun _ => by
        simp only [Core.Int.InputValid, parsed, Core.Int.Valid, hd, shape.2.1]; trivial
      let ⟨same⟩ ← verify (q.facts = [] ∧
          values (fun _ => 0) q.args = Core.Int.args src ⟨j, [], hx ()⟩ ∧
          values (fun _ => 0) q.result = Core.Int.result src ⟨j, [], hx ()⟩ ∧
          q.offset = offsetAt p cert j)
        s!"declaration {j}: caller result differs from the source evaluation"
      return ⟨⟨by
        intro i hi
        subst hi
        obtain ⟨d', hd', typed⟩ := Core.Int.Input.lookup parsed i
        rw [hd] at hd'
        cases hd'
        obtain ⟨ex, ax, vx⟩ := i
        simp only at typed hd ⊢
        rw [shape.2.1] at typed
        match ax, typed with
        | [], _ =>
          have valid : Valid q.facts (fun _ => 0) := by rw [same.1]; simp [Valid]
          have adm : Automatic.Admissible p f (values (fun _ => 0) q.args) := by
            rw [same.2.1]
            simp only [Core.Int.args, pointer_ranged parsed hd shape.1, List.map_nil,
              List.append_nil, Nat.add_zero]
            exact ⟨[scalar .rc], nominal.1, .cons (.cons trivial .nil) .nil⟩
          obtain ⟨t, run⟩ := mc.run (fun _ => 0) valid adm
          rw [same.2.1, same.2.2.1, same.2.2.2] at run
          refine ⟨t, ?_⟩
          have found : planOf src p c cert ⟨ex, [], vx⟩ = some (q, fun _ => 0) := by
            simp only [planOf, hl, hc, hm, Option.map_some]
          simp only [policy, function, g, found, Option.map_some, Option.getD_some]
          exact run, by
        intro i hi
        subst hi
        simp only [function, g, hl, hc]
        exact nominal⟩⟩

/-- Check the release, the backend, the reader and every declaration. -/
def validate (version : Upstream) (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (md : Meta) (release : Release version p c) : Except String (Bound version src p c cert md) := do
  if pin : cert.upstream = version then
    let ⟨ds, parsed⟩ ← Automatic.attach (Core.Int.read src)
    let ⟨count⟩ ← verify (p.funcs.length = ds.length) "one Sierra function per declaration"
    let ⟨entries⟩ ← verify (p.funcs.map SFunc.entry).Nodup "distinct function entries"
    -- Refuse an uncovered declaration before any replay. `prove` decides again.
    if let some d := ds.find? fun d => (classify d.2).isNone then
      throw s!"declaration {d.1} is outside every generic law"
    let ⟨r, accepted⟩ ← Automatic.attach (Automatic.check p c cert md)
    let ⟨each⟩ ← ProgramProof.each (fun j => (∀ i : Core.Int.Input src, i.entry = j →
        (policy src p c cert).Ran p c cert md r () i) ∧
        ∀ i : Core.Int.Input src, i.entry = j → NominalAt p (function p i) (lawAt src i.entry))
      (prove src p c cert md accepted parsed) (List.range ds.length)
    have range (i : Core.Int.Input src) : i.entry < ds.length := by
      obtain ⟨_, h, _⟩ := Core.Int.Input.lookup parsed i
      exact (List.getElem?_eq_some_iff.mp h).1
    return ⟨⟨pin, release⟩, r, accepted, ds, parsed, ⟨ds, parsed⟩, count, entries,
      fun i => (each i.entry (List.mem_range.mpr (range i))).2 i rfl,
      fun i => (each i.entry (List.mem_range.mpr (range i))).1 i rfl⟩
  else throw "artifact profile"

/-- A reference translation must present the target release. -/
def bind (v : Upstream) (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) :
    Except String (Bound v src p c t md) :=
  if label : c.upstream = some v then validate v src p c t md (.pinned label)
  else .error "artifact profile"

/-- A native translation needs metered LIR replay for this exact Sierra image. -/
def bindNative (v : Upstream) (src : ByteArray) (c : V1.Casm) (t : Cert) (md : Meta)
    {l s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (checked : LirSierra.check l s w lh sh = .ok tr) :
    Except String (Bound v src tr.target c t md) :=
  if pin : tr.source.upstream = v ∧ tr.source.metered = true ∧ c.upstream = none then
    validate v src tr.target c t md (.placed checked rfl pin.1 pin.2.1 pin.2.2)
  else .error "artifact profile"

/-- Untrusted call plan: the statement index, caller input, child input and
range shift of every call of every closed declaration, in program order. -/
def sites (b : Bound version src p c cert md) :
    List (Nat × Core.Int.Input src × Core.Int.Input src × Nat) :=
  let offsets := (List.range b.decls.length).map fun j => (j, offsetAt p cert j)
  (List.range b.decls.length).flatMap fun j =>
    match composed src p c cert j with
    | none => []
    | some (_, calls) =>
      let own := (List.range p.stmts.size).filter fun i =>
        (directCallAt p md i).isSome && Derived.owner p i == some j
      (own.zip calls).filterMap fun (i, o, xs) => do
        let rc ← xs.head?
        let (k, _) ← offsets.find? (·.2 == o)
        let .paths ts _ _ ← lawAt src k | none
        let args ← decode ts xs.tail
        if h : Core.Int.InputValid src k args then
          if g : Core.Int.InputValid src j [] then
            return (i, ⟨j, [], g⟩, ⟨k, args, h⟩, rc.val - Core.Int.cursor)
          else none
        else none

/-- One input per declaration, exercising every function. -/
def samples (b : Bound version src p c cert md) : List (Core.Int.Input src) :=
  (List.range b.decls.length).filterMap fun j => do
    let d ← b.decls[j]?
    if h : Core.Int.InputValid src j d.2.zeros then some ⟨j, d.2.zeros, h⟩ else none

end HairyCairoChecker.Source.IntDerived
