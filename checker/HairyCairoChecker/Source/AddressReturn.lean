import HairyCairoChecker.Source.Addresses

/-!
# Consequences of a receipt for `sn_addresses`

The inputs of each entry are exactly those of the source, and every returning run has the source result and the
range-check cells of its conversions. The closed caller has five separate groups of three cells. No theorem fixes a
split where more than one satisfies the constraints.
-/

namespace HairyCairoChecker.Source.Addresses

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Source V1 ProgramProof
open HairyCairoSpec.Source.Addresses HairyCairoSpec.Math.Address
open AddressFrames (field atCursor cursor offset)

variable {v : Upstream} {raw : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

/-- The kernel can have no additional external obligation in this profile. -/
theorem Bound.obligations (b : Bound v raw p c t md) :
    obligationsFor p c t md b.report.envs = required ∧
    b.report.scopes = [("range_check",2)] := by
  obtain ⟨ok,full⟩ := checkComplete_ok (Automatic.complete b.accepted)
  refine ⟨(check_obligations ok full).symm.trans b.complete.2.2.2,?_⟩
  rw [Report.scopes,b.complete.2.2.2]
  rfl

/-- Both named entry points have the entire field as their input domain.
An equal raw argument need not name the same source entry. -/
theorem Bound.all_inputs (b : Bound v raw p c t md) (f : SFunc) (xs : List Sierra.Value) :
    (f ∈ p.funcs ∧ Automatic.Admissible p f xs) ↔
      ∃ i rc, f = b.layout.function i ∧ xs = atCursor rc i := by
  obtain ⟨a,h,d,m⟩ := b.domains
  constructor
  · rintro ⟨hf,ts,domain,typed⟩
    rw [b.layout.funcs] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rw [a.1,Option.some.injEq] at domain
      subst ts
      obtain ⟨rc,_,rfl,_,rest⟩ := TypedFlow.takeCell typed
      obtain ⟨x,_,rfl,_,more⟩ := TypedFlow.takeCell rest
      cases more
      exact ⟨.cast .address ⟨x.val,x.isLt⟩,rc,rfl,rfl⟩
    · rw [h.1,Option.some.injEq] at domain
      subst ts
      obtain ⟨rc,_,rfl,_,rest⟩ := TypedFlow.takeCell typed
      obtain ⟨x,_,rfl,_,more⟩ := TypedFlow.takeCell rest
      cases more
      exact ⟨.cast .hash ⟨x.val,x.isLt⟩,rc,rfl,rfl⟩
    · rw [d,Option.some.injEq] at domain
      subst ts
      cases typed
      exact ⟨.consts,0,rfl,rfl⟩
    · rw [m,Option.some.injEq] at domain
      subst ts
      obtain ⟨rc,_,rfl,_,rest⟩ := TypedFlow.takeCell typed
      cases rest
      exact ⟨.caller,rc,rfl,rfl⟩
  · rintro ⟨i,rc,rfl,rfl⟩
    constructor
    · rw [b.layout.funcs]
      cases i with
      | cast k _ => cases k <;> simp [Layout.function]
      | consts | caller => simp [Layout.function]
    · cases i with
      | caller => exact ⟨_,m,.cons (.cons trivial .nil) .nil⟩
      | consts => exact ⟨_,d,.nil⟩
      | cast k x =>
        cases k
        · exact ⟨_,a.1,.cons (.cons trivial .nil) (.cons (.cons trivial .nil) .nil)⟩
        · exact ⟨_,h.1,.cons (.cons trivial .nil) (.cons (.cons trivial .nil) .nil)⟩

/-- Physical effect at the real entry AP and actual field cursor. The
constant helper issues no cast. A direct cast fixes the selector, exit,
final stack and pointer. The caller fixes five nested frames. -/
def Observed (mem : HairyCairoSpec.Casm.Memory) (base : Nat)
    (s u : HairyCairoSpec.Casm.Registers) (rc : Felt) : Input → Prop
  | .cast k x =>
    AddressLaw.Observed mem s.ap rc x ∧
    u.pc = base + AddressFrames.entry k + AddressLaw.finish (decide (x.val < limit)) ∧
    u.ap = s.ap+8 ∧ (stackRef 2).eval mem u = some [rc+3,Felt.ofNat' (convert k x)]
  | .caller => AddressCaller.Calls mem s.ap rc samples
  | .consts => True

/-- Every compatible returning memory, including arbitrary initial cursors
and all permitted split witnesses, satisfies the conversion equations. -/
theorem Bound.witnesses (b : Bound v raw p c t md) (i : Input) (rc : Felt)
    {mem : HairyCairoSpec.Casm.Memory} {base : Nat} {s u : HairyCairoSpec.Casm.Registers}
    (run : Automatic.Run p c t md b.report (b.layout.function i) (atCursor rc i) mem base s u) :
    Observed mem base s u rc i := by
  obtain ⟨e,entry,here⟩ := run.entry
  rw [b.layout.entry i entry] at here
  cases i with
  | cast k x => exact AddressLaw.openEntry k x b.layout.code.1 b.ready run here
  | caller => exact AddressCaller.caller b.layout.code.1 b.ready run here
  | consts => trivial

/-- A single returning execution supplies both the stack answer and all
of the range evidence required by this source invocation. -/
theorem Bound.returning (b : Bound v raw p c t md) (i : Input)
    {mem : HairyCairoSpec.Casm.Memory} {base : Nat} {s u : HairyCairoSpec.Casm.Registers}
    (run : Automatic.Run p c t md b.report (b.layout.function i) (args i) mem base s u) :
    (stackRef (result i).flatten.length).eval mem u = some (result i).flatten ∧
    Observed mem base s u (Felt.ofNat' (cursor i)) i := by
  obtain ⟨_,exec⟩ := b.evidence.execution i
  exact ⟨(Automatic.check_evaluated_sound b.accepted exec.evaluated run).1,
    b.witnesses i _ run⟩

/-- The same claims hold constructively through the last RET on the
source proof's canonical images, for all source arguments. -/
theorem Bound.composed (b : Bound v raw p c t md) (i : Input) :
    let mem := Automatic.memoryAt (image c i)
    let start := Automatic.start c (offset i) (args i)
    ∃ u, Automatic.Execution p c t md (b.layout.function i) (args i) (image c i)
        (steps i) (result i) b.report (offset i) u ∧
      HairyCairoSpec.Casm.Run mem (steps i + 1) start (Automatic.exit u) ∧
      (stackRef (result i).flatten.length).eval mem u = some (result i).flatten ∧
      Observed mem 1 start u (Felt.ofNat' (cursor i)) i := by
  obtain ⟨u,exec⟩ := b.evidence.execution i
  exact ⟨u,exec,Automatic.finish exec.stepsToReturn exec.last,b.returning i exec.machine⟩

end HairyCairoChecker.Source.Addresses
