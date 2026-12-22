import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.SierraCasm.Semantic
import HairyCairoSpec.Refine.CallSite

/-! # Direct calls of an accepted artifact

`check_sound` relates whole runs from a function's entry. Here the same acceptance gives a fact for
each `function_call` statement of the program: any execution of that `call` whose callee returns
gives the caller results of the callee's own Sierra body (`Evidence.returned`).

The evidence is a claim about returned calls only. It proves neither that a call returns nor that
one exists, and it does not relate the call to the Cairo source. Without the typing policies the
callee may instead have an ill-typed Sierra execution. `Evidence.typed` removes that alternative.
-/

namespace HairyCairoChecker.V1.CallSites

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- Version of the claim, separate from every rule for a local operation. -/
def version : String := "hc-call/returned/v1"

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report} {i : Nat} {f : SFunc}
  {args xs : List Nat} {vals : List Sierra.Value} {mode : Semantic.Mode}
  {mem : Memory} {enabled : Bool} {base N : Nat} {u a w v : Registers}

/-- The annotation that the kernel accepted, with its frame facts. -/
abbrev annot (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) : Annot :=
  annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)

/-- Statement `i` of an accepted artifact calls exactly `f`. -/
structure Evidence (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) (i : Nat)
    (f : SFunc) (args xs : List Nat) : Prop where
  /-- The whole artifact passed the backend checker. -/
  accepted : check p c cert md = .ok r ∧ cert.complete = true
  /-- The declaration of this statement names `f`, and no local rule gives it another meaning. -/
  target : directCallAt p md i = some (f, args, xs)
  /-- `f` is declared in the same program. -/
  member : f ∈ p.funcs
  /-- One argument per parameter and one binding per result. -/
  arity : args.length = f.params.length ∧ xs.length = f.rets.length
  /-- The kernel's cell counts for the results are those of the declared types. -/
  widths : ∃ fe, frmAt (frmsOf p c cert md r.envs) f.entry = some fe ∧ p.sizesOf f.rets = .ok fe.ret

private theorem callee_mem (h : directCallAt p md i = some (f, args, xs)) : f ∈ p.funcs := by
  unfold directCallAt at h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  rename_i d _ _
  cases callee : calleeOf p d with
  | none => rw [callee] at h; cases h
  | some g =>
    rw [callee] at h
    cases h
    unfold calleeOf calleeFrom at callee
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at callee
    obtain ⟨-, -, callee⟩ := callee
    split at callee
    case h_2 => cases callee
    simp only [Option.bind_eq_some_iff] at callee
    obtain ⟨fid, -, g, found, callee⟩ := callee
    have same : g = f := by
      revert callee
      split
      · intro callee; cases callee; rfl
      · intro callee
        obtain ⟨-, -, callee⟩ := Option.bind_eq_some_iff.mp callee
        cases callee; rfl
      · intro callee
        obtain ⟨_, -, callee⟩ := Option.bind_eq_some_iff.mp callee
        obtain ⟨_, -, callee⟩ := Option.bind_eq_some_iff.mp callee
        obtain ⟨rest, -, callee⟩ := Option.bind_eq_some_iff.mp callee
        cases rest <;> cases callee
        rfl
      · intro callee; cases callee
    exact same ▸ List.mem_of_find?_eq_some found

private theorem inside (h : directCallAt p md i = some (f, args, xs)) : i < p.stmts.size := by
  by_cases small : i < p.stmts.size
  · exact small
  · simp [directCallAt, Array.getElem?_eq_none (Nat.le_of_not_lt small)] at h

/-- Decide the evidence at one statement. Everything but the two shape checks follows from
acceptance. -/
def resolve (ok : check p c cert md = .ok r ∧ cert.complete = true) (i : Nat) :
    Option {t : SFunc × List Nat × List Nat // Evidence p c cert md r i t.1 t.2.1 t.2.2} :=
  match target : directCallAt p md i with
  | none => none
  | some (f, args, xs) =>
    match frame : frmAt (frmsOf p c cert md r.envs) f.entry with
    | none => none
    | some fe =>
      match sizes : p.sizesOf f.rets with
      | .error _ => none
      | .ok ns =>
        if h : (args.length = f.params.length ∧ xs.length = f.rets.length) ∧ ns = fe.ret then
          some ⟨(f, args, xs), ok, target, callee_mem target, h.1, fe, frame, by rw [sizes, h.2]⟩
        else none

namespace Evidence

/-- The kernel's annotation at an accepted artifact. -/
theorem valid (h : Evidence p c cert md r i f args xs) : (annot p c cert md r).ValidC :=
  kernelC_valid (check_kernelC h.accepted.1 h.accepted.2).1

private theorem stmt (h : Evidence p c cert md r i f args xs) :
    (annot p c cert md r).stmt i = some (.call f.entry (f.params.map (·.1)) args xs) :=
  meaning_of_directCallAt h.target

/-- The two words of the statement are a relative `call` of the entry of `f`. -/
theorem code (h : Evidence p c cert md r i f args xs) :
    ∃ k, Slice c.bytecode.toList (pcOfCert cert i) (callInstr k).words ∧
      (pcOfCert cert i : Int) + k = pcOfCert cert f.entry ∧
      pcOfCert cert (i + 1) = pcOfCert cert i + 2 := by
  obtain ⟨k, -, slice, jump, -, next⟩ := h.valid.callCode h.stmt (inside h.target)
  exact ⟨k, slice, jump, next⟩

private theorem strict (h : Evidence p c cert md r i f args xs)
    (ans : (annot p c cert md r).Answers (meaning p md) mem base i f.entry (f.params.map (·.1))
      args xs u a w v vals) :
    (annot p c cert md r).Answers (strictMeaning p md) mem base i f.entry (f.params.map (·.1))
      args xs u a w v vals :=
  have up := kernelC_strengthens (check_kernelC h.accepted.1 h.accepted.2).1
  ans.mono up.returns up.illTyped

/-- **A returned call.** Take any memory that holds the code and any state at this `call`, reached or
not, whose stack top holds cells of the declared parameter sizes. If the callee returns in its own
frame, under `Annot.Bounds`, the caller resumes with results of `f`'s Sierra body on those cells. -/
theorem returned (h : Evidence p c cert md r i f args xs)
    (load : Loaded mem base c.bytecode.toList) (bound : base + c.bytecode.size < 2 ^ 64)
    (total : ∀ x, (mem x).isSome)
    (W : (annot p c cert md r).Window mem enabled base i N u a w v)
    (B : (annot p c cert md r).Bounds mem enabled base a)
    (sizes : p.sizesOf (f.params.map (·.2)) = .ok (vals.map List.length))
    (stack : (stackRef vals.flatten.length).eval mem u = some vals.flatten) :
    (annot p c cert md r).Answers (strictMeaning p md) mem base i f.entry (f.params.map (·.1))
      args xs u a w v vals := by
  have hi := inside h.target
  obtain ⟨k, valid, slice, -⟩ := h.valid.callCode h.stmt hi
  have hl : Loaded mem u.pc (callInstr k).words := by rw [W.site]; exact Loaded.slice load slice
  obtain ⟨-, -, -, -, hafp⟩ := call_step valid hl W.enter
  have hk := (check_kernelC h.accepted.1 h.accepted.2).1
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨-, E, hE, agree⟩ := entry_agree_of (md := md) (c := c) (envs := r.envs) hk.1.2
    (fun x hx => by
      have := hk.2 x hx
      simp only [entryOkCB, Bool.and_eq_true] at this
      exact this.1) h.member sizes (by rw [paramCells_eval hafp]; exact stack)
  exact h.strict (h.valid.callSite load (by simpa [annotOfF, annotOf] using bound) total h.stmt hi W B
    ⟨E, hE, agree⟩)

/-- The same from the caller's side. A caller environment that is right at the call supplies the
arguments, whatever run led to it. -/
theorem received {V : Refine.Env Refine.Value} (h : Evidence p c cert md r i f args xs)
    (load : Loaded mem base c.bytecode.toList) (bound : base + c.bytecode.size < 2 ^ 64)
    (total : ∀ x, (mem x).isSome)
    (W : (annot p c cert md r).Window mem enabled base i N u a w v)
    (B : (annot p c cert md r).Bounds mem enabled base a)
    (right : ∃ E, envAt r.envs i = some E ∧ Agree mem u E V) :
    ∃ vals, V.get args = some vals ∧
      (annot p c cert md r).Answers (strictMeaning p md) mem base i f.entry (f.params.map (·.1))
        args xs u a w v vals := by
  obtain ⟨vals, get, ans⟩ := h.valid.callFrom load (by simpa [annotOfF, annotOf] using bound) total
    h.stmt (inside h.target) W B right
  exact ⟨vals, get, h.strict ans⟩

/-- Under either typing policy and with arguments of the declared types, no ill-typed alternative
remains, and the results are the callee's one typed outcome. A panic is such an outcome: the call
returns it to the caller as an ordinary value. -/
theorem typed (h : Evidence p c cert md r i f args xs) (policy : Semantic.Accepted p c cert md r mode)
    (load : Loaded mem base c.bytecode.toList) (bound : base + c.bytecode.size < 2 ^ 64)
    (total : ∀ x, (mem x).isSome)
    (W : (annot p c cert md r).Window mem enabled base i N u a w v)
    (B : (annot p c cert md r).Bounds mem enabled base a)
    (good : Automatic.Admissible p f vals)
    (stack : (stackRef vals.flatten.length).eval mem u = some vals.flatten) :
    ∃ fe o ptr, frmAt (frmsOf p c cert md r.envs) f.entry = some fe ∧
      Semantic.Allowed p f o mode ∧ Semantic.Exact p md f vals o ∧
      (annot p c cert md r).Linked mem base i f.entry u a w v ∧
      (annot p c cert md r).Delivered mem i u v fe args xs (o.render ptr) := by
  obtain ⟨sizes, o, allowed, exactness, -⟩ := policy.sound h.member good
  obtain ⟨fe, frame, linked, ⟨rets, run, held⟩ | bad⟩ := h.returned load bound total W B sizes stack
  · obtain ⟨ptr, rfl⟩ := ((exactness _).2 rets).mp run
    exact ⟨fe, o, ptr, frame, allowed, exactness, linked, held⟩
  · exact absurd bad (exactness _).1

/-- The results have the declared types' cell counts. -/
theorem resultSizes {fe : Frm} {rets : List Sierra.Value} (h : Evidence p c cert md r i f args xs)
    (frame : frmAt (frmsOf p c cert md r.envs) f.entry = some fe)
    (held : (annot p c cert md r).Delivered mem i u v fe args xs rets) :
    p.sizesOf f.rets = .ok (rets.map List.length) := by
  obtain ⟨fe', frame', sizes⟩ := h.widths
  cases Option.some.inj (frame.symm.trans frame')
  rw [sizes, held.shape.1]

end Evidence

/-! ## Observed calls

The theorems above assume a window. For one finite memory image the checker can find it, with proofs
of every premise, so an observed call has no assumption left about the machine. -/

/-- A returned call in the memory `image`, with the code at address 1. -/
structure Seen (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) (i : Nat) (f : SFunc)
    (image : Array Felt) (u a w v : Registers) (N : Nat) (vals : List Sierra.Value) : Prop where
  /-- The code is in memory. -/
  loaded : Loaded (Automatic.memoryAt image) 1 c.bytecode.toList
  /-- It lies below the address bound. -/
  bound : 1 + c.bytecode.size < 2 ^ 64
  /-- The call returned. -/
  window : (annot p c cert md r).Window (Automatic.memoryAt image) false 1 i N u a w v
  /-- `ap` and the range-check cells are in order on the way. -/
  bounds : (annot p c cert md r).Bounds (Automatic.memoryAt image) false 1 a
  /-- The arguments have the declared shape. -/
  sizes : p.sizesOf (f.params.map (·.2)) = .ok (vals.map List.length)
  /-- They were on the stack. -/
  stack : (stackRef vals.flatten.length).eval (Automatic.memoryAt image) u = some vals.flatten

/-- No premise about the machine remains. -/
theorem Evidence.seen {image : Array Felt} (h : Evidence p c cert md r i f args xs)
    (s : Seen p c cert md r i f image u a w v N vals) :
    (annot p c cert md r).Answers (strictMeaning p md) (Automatic.memoryAt image) 1 i f.entry
      (f.params.map (·.1)) args xs u a w v vals :=
  h.returned s.loaded s.bound (fun _ => rfl) s.window s.bounds s.sizes s.stack

/-- Split cells by a list of sizes. -/
def groups (cells : List Felt) : List Nat → List Sierra.Value
  | [] => []
  | n :: ns => cells.take n :: groups (cells.drop n) ns

/-- Replay the call that starts at `u`, for `N` steps of the callee. Range checks start at `rcStart`. -/
def observe (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) (i : Nat) (f : SFunc)
    (image : Array Felt) (rcStart N : Nat) (u : Registers) :
    Option {x : Registers × Registers × Registers × List Sierra.Value //
      Seen p c cert md r i f image u x.1 x.2.1 x.2.2.1 N x.2.2.2} := do
  let mem := Automatic.memoryAt image
  let ⟨a, enter⟩ ← Automatic.hop mem u
  let ⟨w, path⟩ ← Automatic.replay (annot p c cert md r) image a.fp rcStart N a
  let ⟨v, leave⟩ ← Automatic.hop mem w
  match sizes : p.sizesOf (f.params.map (·.2)) with
  | .error _ => none
  | .ok ns =>
    let cells ← (stackRef ns.sum).eval mem u
    let vals := groups cells ns
    if h : (Automatic.loadTest mem 1 c.bytecode.toList = true ∧ 1 + c.bytecode.size < 2 ^ 64) ∧
        (u.pc = 1 + pcOfCert cert i ∧ u.fp < 2 ^ 64) ∧
        ns = vals.map List.length ∧ (stackRef vals.flatten.length).eval mem u = some vals.flatten then
      return ⟨(a, w, v, vals), Automatic.loaded h.1.1, h.1.2,
        ⟨h.2.1.1, h.2.1.2, enter, path.steps, path.ret, path.frame, leave⟩,
        ⟨fun m x run => (path.safe m x run).1, fun m x j co run pc lt hc => (path.safe m x run).2 j co pc lt hc⟩,
        by rw [sizes, h.2.2.1], h.2.2.2⟩
    else none

end HairyCairoChecker.V1.CallSites
