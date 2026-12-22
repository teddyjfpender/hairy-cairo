import HairyCairoChecker.SierraCasm.CallSites

/-! # The receipt field for direct calls

The operation report leaves a `function_call` without a local rule uncovered. This module builds a
separate field with the weaker claim of `CallSites.Evidence.returned` for these statements. Every
listed statement carries its evidence, and every direct call is either listed or named as unresolved.

The field says what holds IF a call returns. It is not a rule for an operation, and it never changes
a row of the operation report.
-/

namespace HairyCairoChecker.V1.CallReceipt

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open Lean (Json)

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}

/-- Statement `i` invokes a declaration of `function_call`. -/
def direct (p : Sierra) (i : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => (p.libfuncs.lookup lf).any (·.generic == "function_call")
  | _ => false

/-- One statement with the evidence for its call. -/
structure Site (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) where
  /-- The statement. -/
  index : Nat
  /-- Its callee. -/
  callee : SFunc
  /-- The caller's argument variables. -/
  args : List Nat
  /-- The caller's result variables. -/
  results : List Nat
  /-- The proof for exactly this statement and callee. -/
  evidence : CallSites.Evidence p c cert md r index callee args results

/-- The evidence of one accepted artifact. -/
structure Receipt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) where
  /-- The calls with evidence, in program order. -/
  sites : List (Site p c cert md r)
  /-- The direct calls without evidence. -/
  unresolved : List Nat
  /-- No direct call is silently dropped. -/
  complete : ∀ i, direct p i = true → i ∈ sites.map (·.index) ∨ i ∈ unresolved
  /-- The typing policy that accepts this artifact, if any. -/
  typing : Option {mode : Semantic.Mode // Semantic.Accepted p c cert md r mode}

private def site? (ok : check p c cert md = .ok r ∧ cert.complete = true) (i : Nat) :
    Option {s : Site p c cert md r // s.index = i} :=
  (CallSites.resolve ok i).map fun ⟨(f, args, xs), h⟩ => ⟨⟨i, f, args, xs, h⟩, rfl⟩

/-- Look for a typing policy. A policy whose report differs from the checked one is not used. -/
private def policy (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (ok : check p c cert md = .ok r) :
    Option {mode : Semantic.Mode // Semantic.Accepted p c cert md r mode} :=
  match Semantic.check p c cert md with
  | .error _ => none
  | .ok ⟨(mode, r'), h⟩ =>
    some ⟨mode, by
      have same : checkComplete p c cert md = .ok r' := h.complete.1
      have : r' = r := Except.ok.inj ((checkComplete_ok same).1.symm.trans ok)
      exact this ▸ h⟩

/-- Collect the field for an accepted artifact with a complete certificate. -/
def collect (ok : check p c cert md = .ok r ∧ cert.complete = true) : Receipt p c cert md r where
  sites := ((List.range p.stmts.size).filter (direct p)).filterMap fun i => (site? ok i).map (·.val)
  unresolved := ((List.range p.stmts.size).filter (direct p)).filter fun i => (site? ok i).isNone
  complete := by
    intro i hi
    have inside : i < p.stmts.size := by
      by_cases small : i < p.stmts.size
      · exact small
      · simp [direct, Array.getElem?_eq_none (Nat.le_of_not_lt small)] at hi
    cases h : site? ok i with
    | none => exact .inr (by simp [inside, hi, h])
    | some s =>
      refine .inl (List.mem_map.mpr ⟨s.val, List.mem_filterMap.mpr ⟨i, by simp [inside, hi], ?_⟩, s.property⟩)
      simp [h]
  typing := policy p c cert md r ok.1

/-- **What a listed call means.** Any returned call at this statement gives the caller results of the
callee's own Sierra body, or the callee has an ill-typed execution on these arguments. -/
theorem Receipt.returned {R : Receipt p c cert md r} {s : Site p c cert md r} {mem : Memory}
    {enabled : Bool} {base N : Nat} {u a w v : Registers} {vals : List Sierra.Value} (_ : s ∈ R.sites)
    (load : Loaded mem base c.bytecode.toList) (bound : base + c.bytecode.size < 2 ^ 64)
    (total : ∀ x, (mem x).isSome)
    (W : (CallSites.annot p c cert md r).Window mem enabled base s.index N u a w v)
    (B : (CallSites.annot p c cert md r).Bounds mem enabled base a)
    (sizes : p.sizesOf (s.callee.params.map (·.2)) = .ok (vals.map List.length))
    (stack : (stackRef vals.flatten.length).eval mem u = some vals.flatten) :
    (CallSites.annot p c cert md r).Answers (strictMeaning p md) mem base s.index s.callee.entry
      (s.callee.params.map (·.1)) s.args s.results u a w v vals :=
  s.evidence.returned load bound total W B sizes stack

/-- **Without the ill-typed alternative.** This holds only when the field names a typing policy, and
only for arguments of the declared types. -/
theorem Receipt.typed {R : Receipt p c cert md r} {s : Site p c cert md r} {mem : Memory}
    {enabled : Bool} {base N : Nat} {u a w v : Registers} {vals : List Sierra.Value}
    {T : {mode : Semantic.Mode // Semantic.Accepted p c cert md r mode}} (_ : s ∈ R.sites)
    (_ : R.typing = some T)
    (load : Loaded mem base c.bytecode.toList) (bound : base + c.bytecode.size < 2 ^ 64)
    (total : ∀ x, (mem x).isSome)
    (W : (CallSites.annot p c cert md r).Window mem enabled base s.index N u a w v)
    (B : (CallSites.annot p c cert md r).Bounds mem enabled base a)
    (good : Automatic.Admissible p s.callee vals)
    (stack : (stackRef vals.flatten.length).eval mem u = some vals.flatten) :
    ∃ fe o ptr, frmAt (frmsOf p c cert md r.envs) s.callee.entry = some fe ∧
      Semantic.Allowed p s.callee o T.val ∧ Semantic.Exact p md s.callee vals o ∧
      (CallSites.annot p c cert md r).Linked mem base s.index s.callee.entry u a w v ∧
      (CallSites.annot p c cert md r).Delivered mem s.index u v fe s.args s.results (o.render ptr) :=
  s.evidence.typed T.property load bound total W B good stack

/-- What a reader must establish before using a listed call. The last one is `Annot.Window.frame`: the
saved frame pointer is a field element, and only an address comes back from it unchanged. -/
def premises : List String :=
  ["callee-returns-within-code", "code-loaded-below-2^64", "memory-total", "argument-cells-on-stack",
   "ap-below-2^64-during-callee", "range-check-cells-valid-during-callee",
   "caller-frame-below-2^64"]

/-- The published field. The three false flags repeat what the claim leaves out. -/
def Receipt.json (R : Receipt p c cert md r) : Json :=
  let mode := R.typing.map fun T => match T.val with
    | .deterministic => "unique-raw"
    | .family => "exact-family"
  Json.mkObj [
    ("claim", .str CallSites.version),
    ("theorem", .str "HairyCairoChecker.V1.CallReceipt.Receipt.returned"),
    ("sites", .arr (R.sites.map fun s => Json.arr #[.num s.index, .num s.callee.entry]).toArray),
    ("unresolved", .arr (R.unresolved.map fun (i : Nat) => Json.num i).toArray),
    ("premises", .arr (premises.map Json.str).toArray),
    ("ill_typed", .str (if mode.isSome then "excluded-for-admissible-arguments" else "possible")),
    ("typing", mode.elim .null .str),
    ("typed_theorem", if mode.isSome then
      .str "HairyCairoChecker.V1.CallReceipt.Receipt.typed" else .null),
    ("termination", .bool false), ("machine_existence", .bool false),
    ("source_preservation", .bool false)]

end HairyCairoChecker.V1.CallReceipt
