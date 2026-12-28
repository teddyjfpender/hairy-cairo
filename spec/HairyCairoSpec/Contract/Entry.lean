import HairyCairoSpec.Contract.Reader
import HairyCairoSpec.Starknet.Host
import HairyCairoSpec.Trust.Contracts

/-!
# Calls of an entry point

`Runs` is what a call of an entry point may show according to its source. The class theorem has the same frame,
trace and ending, so a claim about the source can be put behind it. The wrapper withdraws an amount of gas that
the source does not name. It is a parameter here, and a checker reads it from the compiled class. See
docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoSpec.Contract

open HairyCairoSpec.EndToEnd (Trace Request Reply Ending)
open HairyCairoSpec.Starknet (Frame entryCost text)

/-- The hash that the Pedersen builtin computes. -/
def pedersen (F : Trust.AirFns) : Hash := fun x y => (F.pedersen [x, y]).headD 0

/-- **What a call of the entry point `a` may show.** With at least `price` gas after the entry charge it asks
the host what the source asks, in the same order and with the same arguments, and it ends with the data of the
source. With less gas it asks nothing and panics with `'Out of gas'`. The gas of requests and the gas that is
left are not part of the claim. `hash` is the hash of storage addresses. -/
def Runs (hash : Hash) (P : Cairo.Program) (a : Act) (price : Nat) {cap : Nat} (i : Frame cap) (t : Trace Request Reply) (e : Ending) :
    Prop :=
  if i.gas.val - entryCost < price then t = [] ∧ e = .panicked [text "Out of gas"]
  else ∃ r, a.Shows hash P [] i.calldata.val t r ∧ e = r.ending

/-- **The source fixes everything but the replies.** Two runs of one call make the same requests until the host
answers differently, and end alike if it never does. -/
theorem Runs.twin {hash : Hash} {P : Cairo.Program} {a : Act} {price cap : Nat} {i : Frame cap} {s t : Trace Request Reply} {e e' : Ending}
    (h : Runs hash P a price i s e) (h' : Runs hash P a price i t e') :
    (s = [] ∧ t = [] ∧ e = e') ∨ ∃ q r, e = q.ending ∧ e' = r.ending ∧ Twin s q t r := by
  unfold Runs at h h'
  split at h
  · next lt => rw [ite_eq_left lt] at h'; exact .inl ⟨h.1, h'.1, h.2.trans h'.2.symm⟩
  · next lt =>
    rw [ite_eq_right lt] at h'
    obtain ⟨q, x, rfl⟩ := h
    obtain ⟨r, y, rfl⟩ := h'
    exact .inr ⟨q, r, rfl, rfl, x.twin y⟩

end HairyCairoSpec.Contract
