import HairyCairoChecker.SierraCasm.AutomaticOutcome
import HairyCairoChecker.SierraCasm.Dictionaries
import HairyCairoChecker.SierraCasm.Recorded
import HairyCairoSpec.Refine.ArrayFlow

/-! # Array contents of a certified program

`verify` runs the check of `HairyCairoSpec.Refine.ArrayFlow` on a certified
artifact, from every declared function. `run_sound` is what it gives. Take any
halting machine run of a declared function from the backend theorem. It has an
execution of the recorded meaning, and along that execution each array
operation does to the lists what its name says, and the returned arrays hold
lists the run built.

The premises beyond the backend theorem are about the run, not about an honest
prover: memory is indexed by field elements, the caller's arguments hold what
`parameters` claims of them, and the run puts fewer than `2 ^ 128` cells into
arrays. Neither memory contract is used. The other outcome is an ill-typed
execution, as in `V1.check_sound`.

`sites` lists the array statements and says at which of them the analysis knows
the list its input holds. At the others an effect is still proved, but only for a list that
someone else supplies: the array came from a libfunc the analysis does not
follow, such as a system call.

No receipt and no gate line depends on this file.
-/

namespace HairyCairoChecker.V1.ArrayContents

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.ArrayFlow
open HairyCairoSpec.Refine.DictFlow (Call)

/-! ## The operation of a statement -/

/-- What the declarations say that the implementation does not. None of it is trusted. -/
structure Hint where
  /-- The statement is an `array_append` whose store is recorded. -/
  append : Bool := false
  /-- The enum an `enum_init` builds. -/
  shape : Content := .plain
  /-- The width of the elements of a new array or of a span. -/
  width : Nat := 0
  /-- The content of the elements of a new array. -/
  inner : Content := .plain

/-- Widths for which offsets of 32-bit indices stay below `2 ^ 128`. -/
private def sized (n : Nat) (op : Op) : Op := if 0 < n ∧ n < 2 ^ 64 then op else .other

/-- The operation of a registry implementation. -/
def opOf (hint : Hint) : Impl → Op
  | .storeTemp | .rename | .passthrough | .revokeAp => .keep
  | .dup => .dup
  | .storeLocal => .store
  | .structConstruct => .join
  | .structDeconstruct sizes => .cut sizes
  | .enumInit sel pad => .inject (Felt.ofInt sel) pad hint.shape
  | .enumMatchOne _ => .select [(0, 0)]
  | .enumMatch n a b => .select [(0, n - a), (1, n - b)]
  | .enumMatchN n sizes _ => .select ((List.range sizes.length).map fun k =>
      (Felt.ofInt (Sierra.longSelector sizes.length k), n - sizes.getD k 0))
  | .enumV2 false sizes _ => .select (Dictionaries.variants sizes)
  | .arrayNew => .new hint.width hint.inner
  | .arrayAppend => if hint.append then .append else .other
  | .arrayPopFront n _ => sized n (.popFront n)
  | .arrayPopBack n => sized n (.popBack n)
  | .arrayGet n => sized n (.get n)
  | .arrayLen n => sized n (.len n)
  | .arraySlice n => sized n (.slice n)
  | .spanFromTuple n => if n / hint.width * hint.width = n then .span (n / hint.width) hint.width else .other
  | .intoBox n | .localBox _ n => .intoBox n
  | .unbox n => .unbox n
  | _ => .other

private theorem sized_meaning {n : Nat} {op : Op} {H : Sierra.Heap} {b : Nat} {ins outs : List Refine.Value}
    (h : 0 < n ∧ n < 2 ^ 64 → op.Meaning H b ins outs) : (sized n op).Meaning H b ins outs := by
  unfold sized
  split
  · next small => exact h small
  · trivial

private theorem read_total {H : Sierra.Heap} (total : ∀ a, (H a).isSome) (p : Felt) (n : Nat) :
    ∃ x, H.read p n = some x := by
  unfold Sierra.Heap.read
  generalize List.range n = is
  induction is with
  | nil => exact ⟨[], rfl⟩
  | cons i is ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (total (p.val + i))
    exact ⟨y :: x, by simp [hx, hy]⟩

/-- The relation of every implementation means what its operation says, on typed inputs. -/
theorem opOf_sound {hint : Hint} {impl : Impl} {ctx : Sierra.RunContext} {b : Nat} {ins outs : List Refine.Value}
    (total : ∀ a, (ctx.heap a).isSome) (pre : (impl.sem ctx).pre ins) (h : (impl.sem ctx).rel b ins outs)
    (stored : hint.append = true → AppendStored ctx.heap ins) : (opOf hint impl).Meaning ctx.heap b ins outs := by
  unfold opOf
  split
  · obtain ⟨-, v, rfl, rfl⟩ := h; rfl
  · obtain ⟨-, v, rfl, rfl⟩ := h; rfl
  · exact h.2
  · exact h.2
  · obtain ⟨-, v, rfl, rfl⟩ := h; rfl
  · obtain ⟨-, u, v, rfl, rfl⟩ := h; rfl
  · exact h.2
  · exact h.2
  · exact h.2
  · exact Dictionaries.opOf_sound (shape := .plain) (impl := .enumMatchOne _) h
  · exact Dictionaries.opOf_sound (shape := .plain) (impl := .enumMatch _ _ _) h
  · exact Dictionaries.opOf_sound (shape := .plain) (impl := .enumMatchN _ _ _) h
  · exact Dictionaries.opOf_sound (shape := .plain) (impl := .enumV2 false _ _) h
  · exact h
  · split
    · next on => exact ⟨h, stored on⟩
    · trivial
  · exact sized_meaning fun small => ⟨small.1, _, h⟩
  · exact sized_meaning fun small => ⟨small.1, h⟩
  · exact sized_meaning fun small => ⟨small, pre, h⟩
  · exact sized_meaning fun small => ⟨small, h⟩
  · exact sized_meaning fun small => ⟨small, pre, h⟩
  · split
    · next n e =>
      obtain ⟨p, hp⟩ := pre
      obtain ⟨x, hx⟩ := read_total total p n
      exact ⟨by rw [e]; exact h, p, x, hp, by rw [e]; exact hx⟩
    · trivial
  · exact h
  · exact h
  · exact h
  · trivial

/-! ## A proposed analysis -/

/-- Contents larger than this are not followed. -/
private def limit : Nat := 256

private def size : Content → Nat
  | .plain => 1
  | .array _ a | .box _ a => size a + 1
  | .pair _ a b | .variant _ _ a b => size a + size b + 1

/-- One pass over the type declarations. -/
private def typePass (p : Sierra) (known : List (Nat × Content)) : List (Nat × Content) :=
  p.types.foldl (init := known) fun known (id, d) =>
    let of := fun ty => (known.lookup ty).getD .plain
    let width := fun ty => (p.typeSize ty).getD 0
    let fields := (d.args.drop 1).filterMap typeArg
    let content : Content := match d.generic, d.args.head? >>= typeArg with
      | "Array", some ty => .array (width ty) (of ty)
      | "Box", some ty => .box (width ty) (of ty)
      | "Snapshot", some ty => of ty
      | "Struct", _ => joinContent (fields.map fun ty => (width ty, of ty))
      | "Enum", _ =>
        if fields.all fun ty => of ty == .plain then .plain else
          (fields.zip (Dictionaries.variants (fields.map width))).foldr
            (fun (ty, sel, pad) rest => .variant sel pad (of ty) rest) .plain
      | _, _ => .plain
    if content == of id || limit < size content then known else (id, content) :: known

/-- The contents of the types that have arrays or boxes, from the declarations.
A box may be declared before what it points to, so this takes a few passes. A
recursive type is followed that far. -/
def contentTable (p : Sierra) : List (Nat × Content) := typePass p (typePass p (typePass p (typePass p [])))

/-- The slots of a list of types. -/
def slotsOf (p : Sierra) (known : List (Nat × Content)) (tys : List Nat) : List Slot :=
  tys.map fun ty => ((p.typeSize ty).getD 0, (known.lookup ty).getD .plain)

/-- What the declaration of statement `i` says of its operation. -/
def hintAt (p : Sierra) (known : List (Nat × Content)) (i : Nat) : Hint :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) =>
    match p.libfuncs.lookup lf with
    | some d => match d.args.head? >>= typeArg with
      | some ty =>
        let member := ((p.types.lookup ty).bind fun t => (t.args.drop 1).head? >>= typeArg).getD ty
        let elem := if d.generic == "span_from_tuple" then member else ty
        { append := appendsAt p i, shape := (known.lookup ty).getD .plain
          width := (p.typeSize elem).getD 0, inner := (known.lookup elem).getD .plain }
      | none => { append := appendsAt p i }
    | none => {}
  | _ => {}

/-- The operation of statement `i`. -/
def opAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (known : List (Nat × Content)) (i : Nat) : Option Op :=
  (instAt p c cert md i).map fun (impl, _, _) => opOf (hintAt p known i) impl

/-- The recorded program, with the widths its code gives the outputs. -/
def program (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Nat → Option PStmt :=
  sizedProgram (recordedMeaning p md) (compAt p c cert md envs)

/-- Live slots per statement, and the function it belongs to. -/
abbrev Claims := Array (Option (Refine.Env Slot × Nat))

/-- What each function returns, by its entry statement. -/
abbrev Returned := List (Nat × List Slot)

/-- The analysis that a table of claims stands for. -/
def flowOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (known : List (Nat × Content)) (claims : Claims) (returned : Returned) : Plan where
  op := opAt p c cert md known
  widths := fun i => widthsOf (compAt p c cert md envs i)
  ctx := fun i => (claims[i]?.bind id).map (·.1)
  ret := fun i => ((claims[i]?.bind id).bind fun x => returned.lookup x.2).getD []

private def meetSlots (xs ys : List Slot) : List Slot := (xs.zip ys).map fun (a, b) => (a.1, a.2.meet b.2)

/-- What both contexts claim. -/
private def meetEnv (c d : Refine.Env Slot) : Refine.Env Slot := c.filterMap fun (x, s) =>
  (Refine.Env.find? d x).map fun t => (x, s.1, s.2.meet t.2)

private abbrev Item := Nat × Refine.Env Slot × Nat

/-- The claims that statement `i` makes about others, and about what its function returns. -/
private def successors (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (known : List (Nat × Content)) (returned : Returned) (i : Nat) (live : Refine.Env Slot) (fn : Nat) :
    List Item × Option (List Slot) :=
  match program p c cert md envs i with
  | some (.ret args) => ([], Refine.Env.get live args)
  | some (.invoke _ args brs) => (Option.getD (do
      let ins ← Refine.Env.get live args
      let op ← opAt p c cert md known i
      let widths := widthsOf (compAt p c cert md envs i)
      return brs.mapIdx fun b (t, xs) =>
        (t, Refine.Env.setAll (Refine.Env.drop live args) xs (op.outs ins widths b), fn)) [], none)
  | some (.call entry ps args xs) => (Option.getD (do
      let ins ← Refine.Env.get live args
      let rets ← returned.lookup entry
      return [(entry, Refine.Env.ofList ps ins, entry),
        (i + 1, Refine.Env.setAll (Refine.Env.drop live args) xs rets, fn)]) [], none)
  | none => ([], none)

/-- Follow the program from the pending claims. Claims that meet keep what both say. -/
private def follow (next : Nat → Refine.Env Slot → Nat → List Item × Option (List Slot)) :
    Nat → List Item → Claims → Returned → Claims × Returned
  | 0, _, claims, returned => (claims, returned)
  | _, [], claims, returned => (claims, returned)
  | fuel + 1, (i, live, fn) :: rest, claims, returned =>
    let old := claims[i]?.bind id
    let new := match old with
      | some (c, _) => meetEnv c live
      | none => live
    if claims.size ≤ i || old.any (·.1 == new) then follow next fuel rest claims returned else
      let (more, rets) := next i new fn
      let returned := match rets with
        | some ss => returned.map fun (f, r) => (f, if f == fn then meetSlots r ss else r)
        | none => returned
      follow next fuel (more ++ rest) (claims.setIfInBounds i (some (new, fn))) returned

/-- Repeat until no function returns less than was assumed of it. -/
private def settle (pass : Returned → Claims × Returned) : Nat → Returned → Claims × Returned
  | 0, returned => ((pass returned).1, returned)
  | fuel + 1, returned =>
    let (claims, found) := pass returned
    if found == returned then (claims, returned) else settle pass fuel found

/-- The analysis of an artifact, from all its functions. -/
def propose (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Plan :=
  let known := contentTable p
  let start := p.funcs.map fun f =>
    (f.entry, Refine.Env.ofList (f.params.map (·.1)) (slotsOf p known (f.params.map (·.2))), f.entry)
  let pass := fun returned => follow (successors p c cert md envs known returned) (32 * p.stmts.size + p.funcs.length + 1)
    start (Array.replicate p.stmts.size none) returned
  let (claims, returned) := settle pass 16 (p.funcs.map fun f => (f.entry, slotsOf p known f.rets))
  flowOf p c cert md envs known claims returned

/-- What the analysis asks of the arguments of `f`. -/
def parameters (p : Sierra) (F : Plan) (f : SFunc) : List Slot :=
  f.params.map fun (x, ty) => ((F.ctx f.entry).bind fun c => Refine.Env.find? c x).getD ((p.typeSize ty).getD 0, .plain)

/-- The checks on a proposed analysis. -/
def verifyFlow (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) (F : Plan) : Bool :=
  ((List.range p.stmts.size).all fun i =>
    match F.ctx i, program p c cert md envs i with
    | some live, some st => F.stmtOk i live st
    | _, _ => true) &&
  p.funcs.all fun f => F.lands (Refine.Env.ofList (f.params.map (·.1)) (parameters p F f)) f.entry (F.ret f.entry)

/-- **The check.** The analysis holds at every statement it reaches from the declared functions. -/
def verify (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  cert.complete && verifyFlow p c cert md envs (propose p c cert md envs)

/-- An operation on an array. -/
def isArray : Op → Bool
  | .new .. | .append | .popFront _ | .popBack _ | .get _ | .len _ | .slice _ | .span .. => true
  | _ => false

/-- The analysis knows a list that the input array holds. -/
def knows : Op → List Slot → Bool
  | .new .., _ | .span .., _ => true
  | .append, [(_, .array n _), (m, _)] => m == n
  | .popFront n, [(_, .array m _)] | .popBack n, [(_, .array m _)] | .len n, [(_, .array m _)] => m == n
  | .get n, [_, (_, .array m _), _] | .slice n, [_, (_, .array m _), _, _] => m == n
  | _, _ => false

/-- The array statements that `propose` reaches, and whether it knows their input. -/
def sites (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : List (Nat × Bool) :=
  let F := propose p c cert md envs
  (List.range p.stmts.size).filterMap fun i => do
    let op ← F.op i
    let _ ← F.ctx i
    guard (isArray op)
    return (i, (F.inputs (program p c cert md envs) i).any (knows op))

/-! ## Soundness -/

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}

private theorem program_invoke {i : Nat} {sem : Sierra.ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (h : program p c cert md envs i = some (.invoke sem args brs)) :
    ∃ sem', meaning p md i = some (.invoke sem' args brs) ∧
      sem = sizedSem (widthsOf (compAt p c cert md envs i)) (if appendsAt p i then recordSem sem' else sem') := by
  obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨st', hs', eq'⟩ := Option.map_eq_some_iff.mp hs
  cases st' <;> cases eq' <;> cases eq
  exact ⟨_, hs', rfl⟩

private theorem hint_append {known : List (Nat × Content)} {i : Nat} (h : (hintAt p known i).append = true) :
    appendsAt p i = true := by
  unfold hintAt at h
  split at h
  · split at h
    · split at h <;> exact h
    · cases h
  · cases h

private theorem flow_sound (known : List (Nat × Content)) (claims : Claims) (returned : Returned)
    (H : Sierra.RunContext) (total : ∀ a, (H.heap a).isSome) :
    (flowOf p c cert md envs known claims returned).Sound (program p c cert md envs) H := by
  intro i sem args brs op hp hop b vals outs pre rel
  obtain ⟨sem', hm, rfl⟩ := program_invoke hp
  obtain ⟨⟨impl, as, bs⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hop
  cases hm.symm.trans (meaning_of_instAt hi)
  refine ⟨opOf_sound total (recorded_pre ▸ pre) (recorded_rel rel.1) fun on => ?_, rel.2⟩
  have rel := rel.1
  rw [hint_append on] at rel
  exact rel.2

private theorem program_bound {i : Nat} {st : PStmt} (h : program p c cert md envs i = some st) :
    i < p.stmts.size := by
  obtain ⟨st, hs, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨st, hs, -⟩ := Option.map_eq_some_iff.mp hs
  refine Nat.lt_of_not_le fun out => ?_
  simp [meaning, Array.getElem?_eq_none out] at hs

/-- The execution before a run: what the caller passed in, and no invocation. -/
def before (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (mem : Memory)
    (passed : Nat → Refine.Value → List Refine.Value → Prop) (cells : Nat) : World :=
  ⟨mem, opAt p c cert md (contentTable p), passed, cells, []⟩

/-- **What the arrays of an accepted run hold.** For a returning run of any
declared function there is an execution of the recorded meaning with the
invocations `es`. Whatever arrays the caller says it passed in (`passed`, of at
most `cells` cells each), if the arguments hold them, then every invocation has
its effect on the lists, and the returned values hold what the analysis claims,
as lists that `es` built. The same values are a result of `strictMeaning`, the
meaning of the other theorems and of the receipts. -/
theorem run_sound {r : Report} {f : SFunc} {args : List Refine.Value} {mem : Memory} {base : Nat} {s₀ t : Registers}
    (accepted : V1.check p c cert md = .ok r) (ok : verify p c cert md r.envs = true) (member : f ∈ p.funcs)
    (sizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length)) (field : FieldMemory mem)
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    (∃ vs es, Traced (program p c cert md r.envs) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map (·.1)) args) vs es ∧
      Returns (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧
      ∀ passed cells, let W := before p c cert md mem passed cells
        let F := propose p c cert md r.envs
        Slots W (parameters p F f) args → (W.after es).bound < 2 ^ 128 →
          AllTold F (program p c cert md r.envs) W es ∧ Slots (W.after es) (F.ret f.entry) vs) ∨
    IllTyped (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
      (Refine.Env.ofList (f.params.map (·.1)) args) := by
  simp only [verify, Bool.and_eq_true] at ok
  obtain ⟨complete, ok⟩ := ok
  obtain ⟨e, hfe, hpc⟩ := run.entry
  obtain ⟨enabled, N, hrun, hap, hrc⟩ := run.trace
  obtain ⟨hk, hent⟩ := check_kernelC accepted complete
  have strong := kernelC_strengthens hk
  rw [entry_pc hent hfe] at hpc
  have hv := kernelC_valid hk
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨⟨⟨-, -⟩, hlen⟩, hentries⟩ := hk
  obtain ⟨hentry, E, hE, hag⟩ := entry_agree_of (md := md) (c := c) (envs := r.envs) hlen
    (fun x hx => by
      have := hentries x hx
      simp only [entryOkCB, Bool.and_eq_true] at this
      exact this.1) member sizes run.params
  obtain ⟨fe, hfe', hoff⟩ := entry_frame hlen hentries member
  let A := ((annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p)).sized
  have live : A.Live = (annotOf p c cert md r.envs).Live :=
    (Annot.sized_live _).trans (Annot.recorded_live _)
  have retPc : A.RetPc = (annotOf p c cert md r.envs).RetPc :=
    (Annot.sized_retPc _).trans (Annot.recorded_retPc _)
  have base' := Annot.soundC (A := A) (hv.recorded annot_appends).sized
    run.loaded (by simpa [A, Annot.sized, Annot.recorded, annotOfF, annotOf] using run.bound) run.total hentry hpc
    run.frame ⟨E, hE, hag⟩ hfe' hoff (by rw [live]; exact hrun) (by rw [retPc]; exact run.ret) run.fp
    (by rw [live]; exact hap) (by rw [live]; exact hrc)
  rcases base' with ⟨vs, ret, stack, -⟩ | bad
  · obtain ⟨es, traced⟩ := ArrayFlow.traced ret
    refine .inl ⟨vs, es, traced, strong.returns ret.unsized.unrecorded, stack, ?_⟩
    intro passed cells W F args small
    simp only [verifyFlow, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
    obtain ⟨rows, starts⟩ := ok
    have good : F.Ok (program p c cert md r.envs) := fun i live st hc hs => by
      have := rows i (program_bound hs)
      rw [hc, hs] at this
      exact this
    have lands := starts f member
    unfold Plan.lands at lands
    split at lands
    · next c' hc =>
      simp only [Bool.and_eq_true] at lands
      have none : Live W ([] : Refine.Env Slot) ([] : Refine.Env Refine.Value) := fun _ _ h => by cases h
      exact F.contents good (flow_sound _ _ _ _ run.total) field traced c' W rfl rfl hc
        ((none.setAll args).covers lands.1) small
    · cases lands
  · exact .inr (strong.illTyped bad.unsized.unrecorded)

/-- **Results and panic data together.** On an artifact that the outcome check
accepts too, the ill-typed alternative is gone, and the values with these lists
are the ones the outcome evaluator renders. Its pointer `ptr` to the panic data
was unconstrained. Here the panic array holds a list, if the analysis claims
one in `ret`. -/
theorem outcome_sound {r : Report} {f : SFunc} {args : List Refine.Value} {mem : Memory} {base : Nat}
    {s₀ t : Registers} (accepted : AutomaticOutcome.check p c cert md = .ok r) (ok : verify p c cert md r.envs = true)
    (member : f ∈ p.funcs) (admissible : Automatic.Admissible p f args) (field : FieldMemory mem)
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ∃ o ptr es, AutomaticOutcome.evaluate p md f args = .ok o ∧
      Traced (program p c cert md r.envs) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map (·.1)) args) (o.render ptr) es ∧
      (stackRef (o.render ptr).flatten.length).eval mem t = some (o.render ptr).flatten ∧
      ∀ passed cells, let W := before p c cert md mem passed cells
        let F := propose p c cert md r.envs
        Slots W (parameters p F f) args → (W.after es).bound < 2 ^ 128 →
          AllTold F (program p c cert md r.envs) W es ∧ Slots (W.after es) (F.ret f.entry) (o.render ptr) := by
  obtain ⟨sizes, safe, o, eval, -, -, covers⟩ := AutomaticOutcome.progress accepted member admissible
    ⟨mem, base + c.bytecode.toList.length⟩
  rcases run_sound (checkComplete_ok (AutomaticOutcome.complete accepted)).1 ok member sizes field run with
    ⟨vs, es, traced, ret, stack, contents⟩ | bad
  · obtain ⟨ptr, rfl⟩ := covers vs ret
    exact ⟨o, ptr, es, eval, traced, stack, contents⟩
  · exact absurd bad safe

/-- A function whose parameters hold no array and no box asks nothing of its caller. -/
theorem slots_plain {W : World} {ss : List Slot} {vs : List Refine.Value}
    (plain : ss = plains (vs.map List.length)) : Slots W ss vs := plain ▸ slots_plains vs

end HairyCairoChecker.V1.ArrayContents
