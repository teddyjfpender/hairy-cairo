import HairyCairoChecker.Source.SignedSums
import HairyCairoChecker.Source.Composite
import HairyCairoChecker.Source.Derived
import HairyCairoSpec.Source.Core.IntLaws
import HairyCairoSpec.Source.Core.IntProgram

/-! # Generic metered proofs for integer-core programs (`derived-int/v1`)

Any unit the integer reader accepts is a candidate. Declaration `j` is the
`j`-th Sierra function. Each declaration must be covered by one generic law,
selected from its resolved shape alone (`classify`):

* `pair w`: the comparison and checked-arithmetic shape at width `w`, proved
  for every ordered pair of `w` words by `SignedPair` (any width);
* `conv k`: the full-width conversion from felt252 with literal fallback `k`,
  proved for every field element by `SignedConv`;
* `sums cs`: a sum of conversions from felt252, one for each width and literal
  fallback of the list `cs`, proved for every field element by `SignedSums`;
* `closed n`: a declaration without parameters. Its frame is proposed by
  `Composite.compose` from the laws of the other declarations and replayed in
  full; its result must equal the integer-core evaluation of the source.

The source meaning of `pair`, `conv` and `sums` is connected to the laws by
`Law.pair_eval`, `Law.conv_eval` and `Law.sums_eval`, which are width-generic. No source text,
statement index or range count is fixed per program: the permitted range
sites (`required`) are computed from the Sierra statements of covered
declarations whose libfunc the covering law justifies.
-/

namespace HairyCairoChecker.Source.IntDerived

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic HairyCairoSpec.Source
open HairyCairoSpec.Source.SignedOps HairyCairoSpec.Math.Signed
open HairyCairoChecker.V1 ProgramProof SymbolicTrace
open HairyCairoSpec.Refine.TypedFlow (scalar)

/-- The integer core. -/
abbrev I := Core.Int.Function

/-- The generic law covering one declaration. -/
inductive Law where
  /-- Comparison and checked arithmetic at a width. -/
  | pair (w : Width)
  /-- Full-width conversion from felt252 with a literal fallback. -/
  | conv (k : Int)
  /-- Sum of conversions from felt252, each with its width and literal fallback. -/
  | sums (cs : List (Width × Int))
  /-- No parameters; `n` result cells after the range pointer. -/
  | closed (n : Nat)
  deriving DecidableEq

/-- Source spelling of a width, as in Sierra libfunc names. -/
def _root_.HairyCairoSpec.Source.SignedOps.Width.name : Width → String
  | .i8 => "i8"
  | .i16 => "i16"
  | .i32 => "i32"
  | .i64 => "i64"
  | .i128 => "i128"

/-- Libfuncs whose range use a law justifies. Every other statement of a
covered declaration must have no range obligation. -/
def Law.table : Law → List String
  | .pair w => [w.name ++ "_diff", w.name ++ "_overflowing_add_impl",
      w.name ++ "_overflowing_sub_impl"]
  | .conv _ => ["i128_try_from_felt252"]
  | .sums cs => cs.map (·.1.name ++ "_try_from_felt252")
  | .closed _ => []

/-- Number of flat cells of a return type. -/
def width : Core.Int.Ty → Nat
  | .felt | .int _ => 1
  | .tuple ts => ts.toList.length
  | _ => 0

/-- Widths of the leading conversions of a body, as a proposal for `sums`. -/
def widths : Core.Int.Expr → List Width
  | .bind 0 (.tryInto (.i w) _) body => w :: widths body
  | _ => []

/-- Fallback literals of the accumulation of a body, as a proposal for `sums`. -/
def fallbacks : Core.Int.Expr → List Int
  | .bind 0 (.opt _ _ (.add _ (.lit .felt k))) body => k :: fallbacks body
  | .bind 0 _ body => fallbacks body
  | _ => []

/-- Longest list of conversions accepted. The proof checks `2 ^ n` shapes. -/
def sumLimit : Nat := 6

/-- Select the law from the resolved declaration only. -/
def classify (d : I) : Option Law :=
  if !d.ranged then none else
  match d.params, d.ret with
  | [.int (.i w), .int (.i w')], .felt => if w = w' ∧ d.body = Core.Int.Law.pair w then some (.pair w) else none
  | [.felt], .felt =>
    match d.body with
    | .bind 0 _ (.opt _ _ (.lit .felt k)) =>
      if d.body = Core.Int.Law.conv .i128 k then some (.conv k) else none
    | body =>
      let cs := (widths body).zip (fallbacks body)
      if cs.length ≤ sumLimit ∧ d.body = Core.Int.Law.sums cs then some (.sums cs) else none
  | [], t => some (.closed (width t))
  | _, _ => none

theorem classify_pair {d : I} {w : Width} (h : classify d = some (.pair w)) :
    d.ranged = true ∧ d.params = [.int (.i w), .int (.i w)] ∧ d.ret = .felt ∧ d.body = Core.Int.Law.pair w := by
  unfold classify at h
  by_cases r : d.ranged = true
  · simp only [r, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · next w₁ w₂ hp hr =>
      split at h
      · next c =>
        cases h
        obtain ⟨e, b⟩ := c
        subst e
        exact ⟨r, hp, hr, b⟩
      · cases h
    · split at h <;> split at h <;> cases h
    · cases h
    · cases h
  · simp [r] at h

theorem classify_conv {d : I} {k : Int} (h : classify d = some (.conv k)) :
    d.ranged = true ∧ d.params = [.felt] ∧ d.ret = .felt ∧ d.body = Core.Int.Law.conv .i128 k := by
  unfold classify at h
  by_cases r : d.ranged = true
  · simp only [r, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · split at h <;> cases h
    · next hp hr =>
      split at h
      · split at h
        · next c => cases h; exact ⟨r, hp, hr, c⟩
        · cases h
      · split at h <;> cases h
    · cases h
    · cases h
  · simp [r] at h

theorem classify_sums {d : I} {cs : List (Width × Int)} (h : classify d = some (.sums cs)) :
    d.ranged = true ∧ d.params = [.felt] ∧ d.ret = .felt ∧ d.body = Core.Int.Law.sums cs := by
  unfold classify at h
  by_cases r : d.ranged = true
  · simp only [r, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · split at h <;> cases h
    · next hp hr =>
      split at h
      · split at h <;> cases h
      · split at h
        · next c => cases h; exact ⟨r, hp, hr, c.2⟩
        · cases h
    · cases h
    · cases h
  · simp [r] at h

theorem classify_closed {d : I} {n : Nat} (h : classify d = some (.closed n)) :
    d.ranged = true ∧ d.params = [] ∧ n = width d.ret := by
  unfold classify at h
  by_cases r : d.ranged = true
  · simp only [r, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · split at h <;> cases h
    · split at h <;> split at h <;> cases h
    · next hp => cases h; exact ⟨r, hp, rfl⟩
    · cases h
  · simp [r] at h

/-- Law of declaration `j` of a unit. -/
def lawAt (src : ByteArray) (j : Nat) : Option Law :=
  match Core.Int.read src with
  | .ok ds => (ds[j]?).bind fun d => classify d.2
  | .error _ => none

/-- Certified offset of declaration `j`. -/
def offsetAt (p : V1.Sierra) (cert : Cert) (j : Nat) : Nat :=
  Derived.offset p cert (p.funcs.getD j Derived.missing)

/-- Decode two field cells as an ordered pair of `w` words, if in range. -/
def decode (w : Width) (a b : Felt) : Option (Pair w) :=
  let x := centered a
  let y := centered b
  if h : (-(w.half : Int) ≤ x ∧ x < w.half) ∧ (-(w.half : Int) ≤ y ∧ y < w.half) then
    some ⟨x, y, h.1, h.2⟩
  else none

/-- The pair law as a callee of the composer. -/
def pairCallee (w : Width) (o : Nat) : Composite.Callee := ⟨o, 3, fun xs => do
  let [rc, a, b] := xs | none
  let u ← decode w a b
  let s := SignedPair.select u
  let e := SignedPair.valuation u
  let cols := (SignedPair.columns w s).map (Term.eval e)
  return ((SignedPair.frame w s rc.val).map (Term.eval e), cols, cols.length, SignedPair.steps w s)⟩

/-- The conversion law as a callee of the composer. -/
def convCallee (k : Felt) (o : Nat) : Composite.Callee := ⟨o, 2, fun xs => do
  let [rc, x] := xs | none
  let ok := SignedConv.accepts x
  let e := SignedConv.valuation x
  return ((SignedConv.frame ok rc.val k).map (Term.eval e),
    (SignedConv.columns ok).map (Term.eval e), SignedConv.used ok, SignedConv.steps ok)⟩

/-- The conversion sum law as a callee of the composer. -/
def sumsCallee (cs : List (Width × Int)) (o : Nat) : Composite.Callee := ⟨o, 2, fun xs => do
  let [rc, x] := xs | none
  let bs := SignedSums.blocks x cs
  let e := SignedSums.valuation x
  return ((SignedSums.frame rc.val bs).map (Term.eval e),
    (SignedSums.columns bs).map (Term.eval e), SignedSums.used bs, SignedSums.steps bs)⟩

/-- Callee laws of every covered open declaration. -/
def callees (ds : Core.Int.Program) (p : V1.Sierra) (cert : Cert) : List Composite.Callee :=
  (List.range ds.length).filterMap fun j => match (ds[j]?).bind (classify ·.2) with
    | some (.pair w) => some (pairCallee w (offsetAt p cert j))
    | some (.conv k) => some (convCallee (Felt.ofInt k) (offsetAt p cert j))
    | some (.sums cs) => some (sumsCallee cs (offsetAt p cert j))
    | _ => none

/-- Untrusted proposal of a closed declaration's plan and its calls. -/
def composed (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (j : Nat) :
    Option (Plan × List (Nat × List Felt)) :=
  match Core.Int.read src, lawAt src j with
  | .ok ds, some (.closed n) =>
    Composite.compose c (offsetAt p cert j) SignedPair.cursor [Felt.ofNat' SignedPair.cursor] [1, n]
      (callees ds p cert)
  | _, _ => none

/-- The plan of a closed declaration. -/
def closedPlan (src : ByteArray) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (j : Nat) : Option Plan :=
  (composed src p c cert j).map Prod.fst

/-- The two words of a pair input. -/
def pairOf (w : Width) : List Core.Int.Val → Option (Pair w)
  | [.int _ a, .int _ b] =>
    if h : (-(w.half : Int) ≤ a ∧ a < w.half) ∧ (-(w.half : Int) ≤ b ∧ b < w.half) then
      some ⟨a, b, h.1, h.2⟩
    else none
  | _ => none

/-- The field operand of a conversion input. -/
def feltOf : List Core.Int.Val → Felt
  | [.felt x] => x
  | _ => 0

/-- Sierra function of declaration `j`. -/
def function (p : V1.Sierra) {src : ByteArray} (i : Core.Int.Input src) : SFunc :=
  p.funcs.getD i.entry Derived.missing

/-- Verifier-owned ABI of one declaration under its law. -/
def NominalAt (p : V1.Sierra) (f : SFunc) : Option Law → Prop
  | some (.pair w) => Automatic.inputDomains p f = some (SignedPair.domains w) ∧
      Automatic.outputDomains p f = some [scalar .rc, scalar .field]
  | some (.conv _) | some (.sums _) => Automatic.inputDomains p f = some SignedConv.domains ∧
      Automatic.outputDomains p f = some [scalar .rc, scalar .field]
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
  image code i := match lawAt src i.entry with
    | some (.pair w) => match pairOf w i.args with
      | some u => SignedPair.image code (offsetAt p cert i.entry) u
      | none => #[]
    | some (.conv k) => SignedConv.image code (offsetAt p cert i.entry) (feltOf i.args) (Felt.ofInt k)
    | some (.sums cs) => SignedSums.image code (offsetAt p cert i.entry) (feltOf i.args) cs
    | some (.closed _) => match closedPlan src p code cert i.entry with
      | some q => (q.image code).render (fun _ => 0)
      | none => #[]
    | none => #[]
  steps i := match lawAt src i.entry with
    | some (.pair w) => match pairOf w i.args with
      | some u => SignedPair.steps w (SignedPair.select u)
      | none => 0
    | some (.conv _) => SignedConv.steps (SignedConv.accepts (feltOf i.args))
    | some (.sums cs) => SignedSums.steps (SignedSums.blocks (feltOf i.args) cs)
    | some (.closed _) => ((closedPlan src p c cert i.entry).map (·.steps)).getD 0
    | none => 0
  offset i := offsetAt p cert i.entry
  function _ i := function p i
  nominal _ := Nominal src p

/-- Range sites justified by the covering laws, in statement order: a
statement of declaration `j` whose libfunc is in the table of `j`'s law. -/
def required (src : ByteArray) (p : V1.Sierra) : ScopeUses :=
  match Core.Int.read src with
  | .error _ => []
  | .ok ds => (List.range p.stmts.size).filterMap fun i => do
    let j ← Derived.owner p i
    let d ← ds[j]?
    let law ← classify d.2
    let .invoke lf _ _ ← p.stmts[i]? | none
    let decl ← p.libfuncs.lookup lf
    if (law.table).contains decl.generic then some (i, .range_check) else none

/-- The permitted sites are exactly the range sites at statements of covered
declarations whose libfunc the covering law justifies: none is missing and
none is added. -/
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
      simp only [Option.bind_eq_bind] at e
      cases ho : Derived.owner p i' <;> simp only [ho, Option.bind_none, Option.bind_some,
        reduceCtorEq] at e
      next j =>
      cases hd : ds[j]? <;> simp only [hd, Option.bind_none, Option.bind_some, reduceCtorEq] at e
      next d =>
      cases hl : classify d.2 <;> simp only [hl, Option.bind_none, Option.bind_some,
        reduceCtorEq] at e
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
    Core.Int.pointer src j k = [[Felt.ofNat' (SignedPair.cursor + k)]] := by
  simp [Core.Int.pointer, Core.Int.ranged_decl h hd, r, Core.Int.cursor, SignedPair.cursor]

private theorem law_of {src : ByteArray} {ds : Core.Int.Program} (h : Core.Int.read src = .ok ds)
    {j : Nat} {d : String × I} (hd : ds[j]? = some d) : lawAt src j = classify d.2 := by
  simp [lawAt, h, hd]

/-- Prove one declaration covered by an open law, for every input. -/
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
  | some (.pair w) =>
    have shape := classify_pair hc
    let ⟨o, b⟩ ← SignedPair.verify w f accepted
    let ⟨e⟩ ← verify (o = offsetAt p cert j) s!"declaration {j}: entry offset"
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
      | [.int _ a, .int _ b'], ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩, _⟩ =>
        let u : Pair w := ⟨a, b', ha, hb⟩
        obtain ⟨t, run⟩ := b.run u
        refine ⟨t, ?_⟩
        obtain ⟨fs, hrun⟩ := Core.Int.run_decl parsed hd
        have hp : pairOf w [.int (.i w) a, .int (.i w) b'] = some u := by
          simp only [pairOf]
          exact dite_eq_left (show (_ ∧ _) ∧ (_ ∧ _) from ⟨ha, hb⟩)
        have ev : Core.Int.eval fs [.int (.i w) b', .int (.i w) a] (Core.Int.Law.pair w) =
            some (.felt u.score, u.used) := Core.Int.Law.pair_eval fs w u
        have hargs : Core.Int.args src ⟨ex, [.int (.i w) a, .int (.i w) b'], vx⟩ = SignedPair.args u := by
          simp only [Core.Int.args, pointer_ranged parsed hd shape.1]
          simp [SignedPair.args, Core.Int.Val.cells, u]
        have hres : Core.Int.result src ⟨ex, [.int (.i w) a, .int (.i w) b'], vx⟩ = SignedPair.result u := by
          simp only [Core.Int.result, hrun, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, shape.2.2.2, ev,
            pointer_ranged parsed hd shape.1]
          simp [SignedPair.result, Core.Int.Val.cells]
        simp only [policy, function, g, hl, hc, hp, hargs, hres, ← e]
        exact run, by
      intro i hi
      subst hi
      simp only [function, g, hl, hc, NominalAt]
      exact ⟨b.inputs, b.outputs⟩⟩⟩
  | some (.conv k) =>
    have shape := classify_conv hc
    let ⟨o, b⟩ ← SignedConv.verify f (Felt.ofInt k) accepted
    let ⟨e⟩ ← verify (o = offsetAt p cert j) s!"declaration {j}: entry offset"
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
      | [.felt x], ⟨_, _⟩ =>
        obtain ⟨t, run⟩ := b.run x
        refine ⟨t, ?_⟩
        obtain ⟨fs, hrun⟩ := Core.Int.run_decl parsed hd
        have hargs : Core.Int.args src ⟨ex, [.felt x], vx⟩ = SignedConv.args x := by
          simp only [Core.Int.args, pointer_ranged parsed hd shape.1]
          simp [SignedConv.args, Core.Int.Val.cells]
        have hres : Core.Int.result src ⟨ex, [.felt x], vx⟩ = SignedConv.result x (Felt.ofInt k) := by
          simp only [Core.Int.result, hrun, List.reverse_cons, List.reverse_nil, List.nil_append,
            shape.2.2.2, Core.Int.Law.conv_eval fs .i128 k x, pointer_ranged parsed hd shape.1]
          simp [SignedConv.result, Core.Int.Val.cells]
        simp only [policy, function, g, hl, hc, feltOf, hargs, hres, ← e]
        exact run, by
      intro i hi
      subst hi
      simp only [function, g, hl, hc, NominalAt]
      exact ⟨b.inputs, b.outputs⟩⟩⟩
  | some (.sums cs) =>
    have shape := classify_sums hc
    let ⟨o, b⟩ ← SignedSums.verify f cs accepted
    let ⟨e⟩ ← verify (o = offsetAt p cert j) s!"declaration {j}: entry offset"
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
      | [.felt x], ⟨_, _⟩ =>
        obtain ⟨t, run⟩ := b.run x
        refine ⟨t, ?_⟩
        obtain ⟨fs, hrun⟩ := Core.Int.run_decl parsed hd
        have hargs : Core.Int.args src ⟨ex, [.felt x], vx⟩ = SignedConv.args x := by
          simp only [Core.Int.args, pointer_ranged parsed hd shape.1]
          simp [SignedConv.args, Core.Int.Val.cells]
        have hres : Core.Int.result src ⟨ex, [.felt x], vx⟩ = SignedSums.result x cs := by
          simp only [Core.Int.result, hrun, List.reverse_cons, List.reverse_nil, List.nil_append,
            shape.2.2.2, Core.Int.Law.sums_eval fs cs x, pointer_ranged parsed hd shape.1]
          simp [SignedSums.result, Core.Int.Val.cells]
        simp only [policy, function, g, hl, hc, feltOf, hargs, hres, ← e]
        exact run, by
      intro i hi
      subst hi
      simp only [function, g, hl, hc, NominalAt]
      exact ⟨b.inputs, b.outputs⟩⟩⟩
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
          simp only [policy, function, g, hl, hc, hm, Option.map_some,
            Option.getD_some]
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
        let args ← match ← lawAt src k, xs with
          | .pair w, [_, a, b'] => do
            let u ← decode w a b'
            pure [Core.Int.Val.int (.i w) u.a, .int (.i w) u.b]
          | .conv _, [_, x] | .sums _, [_, x] => pure [Core.Int.Val.felt x]
          | _, _ => none
        if h : Core.Int.InputValid src k args then
          if g : Core.Int.InputValid src j [] then
            return (i, ⟨j, [], g⟩, ⟨k, args, h⟩, rc.val - SignedPair.cursor)
          else none
        else none

/-- One input per declaration, exercising every function. -/
def samples (b : Bound version src p c cert md) : List (Core.Int.Input src) :=
  (List.range b.decls.length).filterMap fun j => do
    let d ← b.decls[j]?
    if h : Core.Int.InputValid src j d.2.zeros then some ⟨j, d.2.zeros, h⟩ else none

end HairyCairoChecker.Source.IntDerived
