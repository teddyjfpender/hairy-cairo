import HairyCairoChecker.SierraCasm.MeteredGetterReturn
import HairyCairoChecker.SierraCasm.MeteredSpan

/-! # Typed, placed getter result for a checked compiler artifact

Only the funded empty-calldata getter, with a successful read of a u128
from the given state. The ordinary compiler and class gates are unchanged. -/

namespace HairyCairoChecker.V1.MeteredRead

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

/-- The exact stock getter signature and entry. -/
def entry : SFunc := ⟨0,0,[(0,0),(1,45),(2,42),(3,36)],[0,45,42,43]⟩

/-- Successful check of the required facts on the same compiler inputs. -/
structure Verified (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) : Prop where
  /-- Complete lowering certificate, including the rest of the class. -/
  lowering : checkComplete p c cert md = .ok r
  /-- Original nominal declarations on the chosen path. -/
  declarations : MeteredLayout.getter p key = true
  /-- The checked statements through the final return. -/
  matched : Success (strictMeaning p md)
  /-- Actual input widths. -/
  sizes : p.sizesOf [0,45,42,36] = .ok [1,1,1,2]
  /-- Every append retains exact end-pointer placement. -/
  fixed : fixedAppends p r.envs = true
  /-- The returned word is supplied by statement 36. -/
  on : appendsAt p 36 = true

/-- Recover all the static premises from the original compiler artifacts. -/
def verify (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) :
    Except String {r // Verified p c cert md r} := do
  if layout : MeteredLayout.getter p key = true then
    let ⟨m⟩ ← inspectSuccess p md
    match backend : checkComplete p c cert md, sz : p.sizesOf [0,45,42,36] with
    | .error e, _ => throw e
    | .ok r, .ok [1,1,1,2] =>
      if app : fixedAppends p r.envs = true ∧ appendsAt p 36 = true then
        return ⟨r,backend,layout,m,sz,app.1,app.2⟩
      else throw "getter append not placed"
    | _, _ => throw "getter input widths"
  else throw "getter declaration or signature"

variable {p : Sierra} {md : Meta} {c : Casm} {cert : Cert} {r : Report}
  {sys owner : Felt} {b : Nat} {s : Storage} {H : RunContext}
  {mem : Memory} {base : Nat} {start stop : Registers}

/-- Gas is a u64. The argument is nominally a span of the stock type 36. -/
def inputs : List Ty :=
  [scalar .rc,scalar .gas,scalar (.handle .system),.mk (some 36) [.field,.field]]

/-- The successful arm of the wrapper's nominal type 43, including the
zero selector and both pointer cells. Their contents are proved separately. -/
def outputs : List Ty :=
  [scalar .rc,scalar .gas,scalar (.handle .system),successTy 43 (.mk (some 37) [.field,.field])]

/-- Original typed inputs, progress on every permitted path, realizability
of every raw output and absence of any other raw or ill-typed return. -/
theorem Verified.sierra (h : Verified p c cert md r) (paid : Paid H.heap sys b s owner) (rc a : Felt) :
    Typed inputs [[rc],[initial b],[sys],[a,a]] ∧
    AllPaths (strictMeaning p md) H 0 (args rc (initial b) sys a) ∧
    ∀ vs, Returns (strictMeaning p md) H 0 (args rc (initial b) sys a) vs ↔
      Typed outputs vs ∧ ∃ ptr, vs = span (rc+2) (left b) (sys+7) ptr := by
  obtain ⟨paths,exact⟩ := getter h.matched paid rc a
  obtain ⟨gas,_,_,rest,_⟩ := paid.balance
  have bound := paid.limit
  have ok : (initial b).val < 2^64 := by omega
  have out : (left b).val < 2^64 := by omega
  refine ⟨.cons (.cons trivial .nil) (.cons (.cons ok .nil)
    (.cons (.cons trivial .nil) (.cons (.cons trivial (.cons trivial .nil)) .nil))),paths,?_⟩
  intro vs
  rw [exact]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  obtain ⟨ptr,rfl⟩ := h
  exact .cons (.cons trivial .nil) (.cons (.cons out .nil)
    (.cons (.cons trivial .nil) (.cons (.cons rfl (.cons trivial (.cons trivial .nil))) .nil)))

/-- For every admissible stored word and budget there is a single context
with two distinct typed raw results. This rules out a vacuous System premise
and explains why this cannot discharge raw deterministic execution. -/
theorem Verified.realizable (h : Verified p c cert md r) (lo : 19480 ≤ b) (hi : b < 2^64)
    (fits : (s owner slot).val < 2^128) (rc a : Felt) :
    ∃ H : RunContext, Paid H.heap 1 b s owner ∧
      ∃ vs ws, Returns (strictMeaning p md) H 0 (args rc (initial b) 1 a) vs ∧
        Returns (strictMeaning p md) H 0 (args rc (initial b) 1 a) ws ∧
        Typed outputs vs ∧ Typed outputs ws ∧ vs ≠ ws := by
  let ctx : RunContext := ⟨sample b (s owner slot),0⟩
  have pay : Paid ctx.heap 1 b s owner := sample_paid lo hi fits
  have raw := (getter (H := ctx) h.matched pay rc a).2
  have typed := (h.sierra (H := ctx) pay rc a).2.2
  have first := (raw _).mpr ⟨(8 : Felt),rfl⟩
  have second := (raw _).mpr ⟨(9 : Felt),rfl⟩
  exact ⟨ctx,pay,_,_,first,second,((typed _).mp first).1,((typed _).mp second).1,
    by simp [span,show (8 : Felt) ≠ 9 by decide]⟩

/-- Recover both the complete raw stack and its actual pointed-to value.
The full run and storage contract must use the same immutable memory. -/
theorem Verified.placed (h : Verified p c cert md r) (paid : Paid mem sys b s owner)
    (rc a : Felt)
    (run : Automatic.Run p c cert md r entry [[rc],[initial b],[sys],[a,a]] mem base start stop) :
    ∃ ptr : Felt, (stackRef 6).eval mem stop = some [rc+2,left b,sys+7,0,ptr,ptr+1] ∧
      mem ptr.val = some (s owner slot) ∧ stop.fp = start.fp := by
  obtain ⟨ok,whole⟩ := checkComplete_ok h.lowering
  obtain ⟨e,he,pc⟩ := run.entry
  obtain ⟨enabled,n,trace,ap,rcBound⟩ := run.trace
  rcases check_sound_placed ok whole h.fixed entry e he [[rc],[initial b],[sys],[a,a]] h.sizes
      mem base start stop n run.loaded run.bound run.total pc run.frame run.params enabled trace
      run.ret run.fp ap rcBound with ⟨vs,ret,stack,fp⟩ | bad
  · obtain ⟨ptr,rfl,word⟩ := stored (H := ⟨mem,base+c.bytecode.toList.length⟩) h.matched paid rc a h.on ret
    exact ⟨ptr,stack,word,fp⟩
  · exact False.elim ((getter (H := ⟨mem,base+c.bytecode.toList.length⟩)
      h.matched paid rc a).1.safe bad.unrecorded)

/-- The specified observation mentions no allocation pointer. -/
def expected (rc sys : Felt) (b : Nat) (s : Storage) (owner : Felt) : MeteredWrapper.Observation :=
  ⟨rc+2,left b,sys+7,false,[s owner slot]⟩

/-- The whole public return is unique, including the word read from the
allocated span. The typed external storage view, budget and caller's choice
of owner are inputs. This is not a proof of the external handler. -/
theorem Verified.public_iff (h : Verified p c cert md r) (paid : Paid mem sys b s owner) (rc a : Felt)
    (run : Automatic.Run p c cert md r entry [[rc],[initial b],[sys],[a,a]] mem base start stop)
    (frame : MeteredWrapper.Frame mem stop) :
    ∀ o, MeteredWrapper.Reads mem stop o ↔ o = expected rc sys b s owner := by
  obtain ⟨ptr,stack,word,_⟩ := h.placed paid rc a run
  obtain ⟨_,_,_,_,_,_,seen,ordered⟩ := frame
  have eq := Option.some.inj (seen.symm.trans stack)
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨_,_,_,_,hp,hq⟩ := eq
  rw [hp,hq] at ordered
  have read : MeteredWrapper.Reads mem stop (expected rc sys b s owner) :=
    ⟨ptr,ptr+1,stack,MeteredWrapper.unwrap ordered,word,trivial⟩
  exact fun _ => ⟨fun other => other.unique read,fun eq => eq.symm ▸ read⟩

end HairyCairoChecker.V1.MeteredRead
