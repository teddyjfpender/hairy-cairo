import HairyCairoChecker.Starknet.ReplyWitness
import HairyCairoChecker.Starknet.SpanTyping

/-!
# A replay session from a checked span table

Gas headroom is checked for each frame where the table is used. All
instructions, transfer rules and static pointer plans are checked once.
-/

namespace HairyCairoChecker.V1.Starknet.Span

open HairyCairoSpec

/-- A check at a fixed ceiling suffices at every smaller entry counter. -/
def Decreasing {p : Sierra} {md : Meta} (ctx : ReplyChain.Session p md) : Prop :=
  ∀ {f : SFunc} {n : Nat} {u v : Felt}, u.val ≤ v.val → ctx.opens f n v = true → ctx.opens f n u = true

/-- Prepare a replay session with a proposed annotation for growing arrays.
The plan and the type proposal are untrusted. Replaying a frame also checks
its actual post-entry gas, selected declaration and argument placement. -/
def prepareBounded (p : Sierra) (md : Meta) (plan : Plan) (funs : List SFunc) :
    Except String {ctx : ReplyChain.Session p md // Decreasing ctx} := do
  let kinds := used p md
  let ⟨table, ok⟩ ← typeWithSpan p md plan funs
  let links ← pointerChecks p md kinds funs
  return ⟨{
    kinds := kinds
    links := links
    opens := fundedDoor table plan
    typed := by
      intro f n x gas door point place m system total field chain
      exact typedAt ok door links.thread point place total field chain },
    fun le h => fundedDoor_lower le h⟩

/-- A replay session for checking individual frames. -/
def prepare (p : Sierra) (md : Meta) (plan : Plan) (funs : List SFunc) :
    Except String (ReplyChain.Session p md) := (prepareBounded p md plan funs).map Subtype.val

end HairyCairoChecker.V1.Starknet.Span
