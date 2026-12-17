import HairyCairoSpec.Sierra.Libfunc

/-! # Array libfuncs

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/array.rs`. An `Array<T>` value is two
cells, the start and the end pointer of its segment. `array_new` returns an empty array: start and
end are the same pointer, a fresh segment the runner allocates (`AllocSegment`). Which address
the segment gets is the runner's choice, so the relation allows any pointer: the semantics is
nondeterministic in the address only, like `alloc_local`.
-/

namespace HairyCairoSpec.Sierra

/-- `array_new<T>`: `() -> (Array<T>)`, an empty array `[p, p]` at some pointer `p`. -/
def arrayNew : LibfuncSem where
  branches := 1
  pre ins := ins = []
  rel b ins outs := b = 0 ∧ ins = [] ∧ ∃ p, outs = [[p, p]]

end HairyCairoSpec.Sierra
