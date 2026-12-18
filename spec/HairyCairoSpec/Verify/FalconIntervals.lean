import HairyCairoSpec.Verify.FalconGraph

/-! # Kernel evaluation of the fixed 512 output intervals

Keep the finite calculation separate from the general interval proof.
The test visits one node per distinct position of the public transform.
-/

namespace HairyCairoSpec.Verify.Falcon.LinearGraph

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The release shift fits both endpoints of every output interval. -/
theorem intervals : checkIntervals = true := by decide +kernel

/-- The same bounds hold on the expanded linear graph. -/
theorem checked_graph : Packing.checkGraph graph = true := checked intervals

end HairyCairoSpec.Verify.Falcon.LinearGraph
