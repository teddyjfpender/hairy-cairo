import HairyCairoChecker.Math.Site
import HairyCairoChecker.SierraCasm.Executable
import HairyCairoSpec.Refine.MathTracking

/-! # Local AP tracking control at an exact certificate position

The AP change exposed in this statement's certificate is checked here.
Reference liveness and propagation to a successor remain obligations of
the program checker.
-/

namespace HairyCairoChecker.Math.Tracking

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.Tracking MathTracking MathUnsigned V1

/-- Identify the operation by its full generic name. -/
def ofName (name : String) : Option Op :=
  if name = Op.enable.name then some .enable else
  if name = Op.disable.name then some .disable else
  if name = Op.revoke.name then some .revoke else none

/-- The explicit revocation path removes AP-based references in the glue. -/
def impl : Op → Impl
  | .enable | .disable => .passthrough
  | .revoke => .revokeAp

variable {d : V1.Decl} {ctx : ImplCtx} {op : Op} {site : Site} {p : V1.Sierra}

theorem identify (name : String) (op : Op) : ofName name = some op ↔ name = op.name := by
  unfold ofName
  repeat' split
  all_goals cases op <;> simp_all [Op.name]

/-- Exact signature of the sole empty tuple. -/
def Admitted (d : V1.Decl) (ctx : ImplCtx) (op : Op) : Prop :=
  d.generic = op.name ∧ d.args = [] ∧ ctx.outs = [[]] ∧ ctx.align = 0

instance (d : V1.Decl) (ctx : ImplCtx) (op : Op) : Decidable (Admitted d ctx op) := by
  unfold Admitted
  infer_instance

/-- The exact zero-width fallthrough, including the certificate AP marker. -/
abbrev Located (p : V1.Sierra) (site : Site) (op : Op) : Prop :=
  site.Fallthrough p (impl op) 0 0 op.change []

/-- A replay claim checks both the physical registers and the compiler's AP marker. -/
def check (rules : String) (d : V1.Decl) (ctx : ImplCtx) (op : Op) (xs : List Sierra.Value)
    (a : Answer) (s t : Registers) (n : Nat) (ap : Option Nat) : Bool :=
  decide (rules = version ∧ Admitted d ctx op ∧ xs = [] ∧ a = answer ∧
    (t.pc, t.ap, t.fp, n) = transfer s.pc s.ap s.fp ∧ ap = op.change)

theorem check_iff {rules : String} {xs : List Sierra.Value} {a : Answer}
    {s t : Registers} {n : Nat} {ap : Option Nat} :
    check rules d ctx op xs a s t n ap ↔ rules = version ∧ Admitted d ctx op ∧ xs = [] ∧
      a = ⟨0, []⟩ ∧ t = s ∧ n = 0 ∧ ap = op.change := by
  cases s
  cases t
  simp [check, transfer, answer, and_assoc]

/-- The registry, evaluator and VM must agree on the empty input. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (op : Op) : Prop :=
  Admitted d ctx op ∧ p.implFor d ctx = some (impl op) ∧
    (∀ R fresh, Exact ((impl op).sem R) [] answer ∧
      Executable.run R fresh (impl op) [] = some (0, [])) ∧
    (∀ offset, (impl op).build offset [] = some fragment) ∧
    (∀ s, check version d ctx op [] answer s s 0 op.change) ∧
    (∀ mem s t n, RunIn mem (InRange s.pc fragment.size) n s t →
      fragment.Outcome Sierra.passthrough mem s t n [] 0 [] ∧
        (t.pc, t.ap, t.fp, n) = transfer s.pc s.ap s.fp) ∧
    ∃ mem s, Execution mem s

theorem complete (p : V1.Sierra) (h : Admitted d ctx op) : Evidence p d ctx op := by
  refine ⟨h, ?_, fun _ _ => ?_, fun _ => ?_, fun _ =>
    check_iff.mpr ⟨rfl, h, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => exited, realized⟩
  · obtain ⟨name, args, _⟩ := h
    cases d
    simp only at name args
    subst_vars
    cases op <;> rfl
  · cases op <;> exact ⟨exact_result, rfl⟩
  · cases op <;> rfl

/-- A covered occurrence has no data or explicit target, and its next
statement starts at exactly the same word. -/
theorem required (h : Located p site op) :
    site.args = [] ∧ site.branches = [⟨none, []⟩] ∧
    pcOfCert site.cert (site.index+1) = site.pc ∧
    ∃ st, site.cert.stmts[site.index]? = some st ∧ st.pc = site.pc ∧
      st.impl = (if op = .revoke then "revoke_ap_tracking" else "passthrough") ∧
      st.hints = [] ∧ st.branches.map (fun b => (b.apChange, b.refsOut)) =
        [(if op = .revoke then none else some 0, [])] := by
  obtain ⟨args, branches⟩ := Site.empty h
  obtain ⟨st, atIndex, pc, name, _, hints, marker⟩ := Site.statement h
  obtain ⟨_, _, _, _, _, addr, _⟩ := h
  refine ⟨args, branches, addr, st, atIndex, pc, ?_, hints, ?_⟩
  · cases op <;> exact name
  · cases op <;> exact marker

end HairyCairoChecker.Math.Tracking
