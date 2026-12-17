import HairyCairoSpec.Sierra.Libfunc

/-! # Value-moving libfuncs

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/{mem.rs, drop.rs, duplicate.rs}`.
These do not change values, only where (and how many times) they are held.

* `store_temp<T>`, `rename<T>`: `(a) -> (a)`.
* `dup<T>`: `(a) -> (a, a)`.
* `drop<T>`: `(a) -> ()`.
* `jump`, `branch_align`: `() -> ()` (control flow and `ap` alignment only).
-/

namespace HairyCairoSpec.Sierra

/-- `(a) -> (a)`: `store_temp`, `rename`. -/
def identity : LibfuncSem where
  branches := 1
  pre ins := ∃ v, ins = [v]
  rel b ins outs := b = 0 ∧ ∃ v, ins = [v] ∧ outs = [v]

/-- `dup<T>`. -/
def duplicate : LibfuncSem where
  branches := 1
  pre ins := ∃ v, ins = [v]
  rel b ins outs := b = 0 ∧ ∃ v, ins = [v] ∧ outs = [v, v]

/-- `drop<T>`. -/
def dropValue : LibfuncSem where
  branches := 1
  pre ins := ∃ v, ins = [v]
  rel b ins outs := b = 0 ∧ (∃ v, ins = [v]) ∧ outs = []

/-- `jump`, `branch_align`: no values. -/
def nothing : LibfuncSem where
  branches := 1
  pre ins := ins = []
  rel b ins outs := b = 0 ∧ ins = [] ∧ outs = []

theorem identity_det : identity.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, v, rfl, rfl⟩ ⟨rfl, v', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h; subst h; exact ⟨rfl, rfl⟩

theorem duplicate_det : duplicate.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, v, rfl, rfl⟩ ⟨rfl, v', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h; subst h; exact ⟨rfl, rfl⟩

theorem dropValue_det : dropValue.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩; exact ⟨rfl, rfl⟩

theorem nothing_det : nothing.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩; exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
