import HairyCairoSpec.Refine.MathAlign
import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoChecker.SierraCasm.Executable

/-! # Branch alignment at the certificate's exact padding distance

The backend separately checks instruction boundaries and the AP changes
of the joining edges. This local rule checks the register effect given
that distance and, for a positive advance, both concrete code words.
-/

namespace HairyCairoChecker.Math.Align

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- Local rule for the empty Sierra tuple. -/
abbrev version := HairyCairoSpec.Math.Align.version

/-- The exact instruction prefix of a nonempty alignment. -/
def encoding (k : Nat) : List Int := wordsOf [⟨.addAp (.imm k), false⟩]

/-- A single empty output tuple and no generic parameters. -/
def Admitted (d : V1.Decl) (ctx : V1.ImplCtx) : Prop :=
  d.generic = "branch_align" ∧ d.args = [] ∧ ctx.outs = [[]] ∧
    ctx.align < 2^32 ∧ (ctx.align = 0 ∨ (ctx.code ()).take 2 = encoding ctx.align)

instance (d : V1.Decl) (ctx : V1.ImplCtx) : Decidable (Admitted d ctx) := by
  unfold Admitted
  infer_instance

/-- Evaluator, registry, compiled image and all exiting witnesses agree. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Prop :=
  Admitted d ctx ∧ p.implFor d ctx = some (.branchAlign ctx.align) ∧
    (∀ R fresh, Executable.run R fresh (.branchAlign ctx.align) [] = some (0, [])) ∧
    (∀ target, (Impl.branchAlign ctx.align).build target [] = branchAlignImpl ctx.align []) ∧
    MathAlign.Realized ctx.align

theorem complete (p : V1.Sierra) {d : V1.Decl} {ctx : V1.ImplCtx}
    (h : Admitted d ctx) : Evidence p d ctx := by
  refine ⟨h, ?_, fun _ _ => rfl, fun _ => rfl, MathAlign.realized _ h.2.2.2.1⟩
  obtain ⟨name, args, _⟩ := h
  cases d
  simp only at name args
  subst_vars
  rfl

end HairyCairoChecker.Math.Align
