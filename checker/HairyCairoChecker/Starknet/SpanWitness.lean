import HairyCairoChecker.Starknet.ReplyWitness
import HairyCairoChecker.Starknet.SpanTyping

/-!
# A replay session from a checked span table

Gas headroom is checked for each frame where the table is used. All
instructions, transfer rules and static pointer plans are checked once.
-/

namespace HairyCairoChecker.V1.Starknet.Span

/-- Prepare a replay session with a proposed annotation for growing arrays.
The plan and the type proposal are untrusted. Replaying a frame also checks
its actual post-entry gas, selected declaration and argument placement. -/
def prepare (p : Sierra) (md : Meta) (plan : Plan) (funs : List SFunc) :
    Except String (ReplyChain.Session p md) := do
  let kinds := used p md
  let ⟨table, ok⟩ ← typeWithSpan p md plan funs
  let links ← pointerChecks p md kinds funs
  return {
    kinds := kinds
    links := links
    opens := fundedDoor table plan
    typed := by
      intro f n x gas door point place m system total field chain
      exact typedAt ok door links.thread point place total field chain }

end HairyCairoChecker.V1.Starknet.Span
