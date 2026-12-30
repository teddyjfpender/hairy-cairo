import HairyCairoChecker.Contract.ByteReceipt
import HairyCairoChecker.SierraCasm.Keccak
import HairyCairoChecker.Starknet.Concrete
import HairyCairoChecker.Starknet.ReplyWitness

/-!
# One certified machine execution and its metadata receipt

`verify` starts with one relocated memory and code checked by `certifyCode`. It derives the
requests and result from that memory and uses the very same frame, trace, outcome
and builtin functions in the metadata and host checks. A claimed result or a
caller-supplied list of exchanges cannot stand in for running the checker.
The replay checks each CPU read and public word against the supplied presence
mask. It reads the trace and return data on this sparse image too, and proves
that every extension gives the same answers.
The replay is specific to a frame and a memory. `Verified.sierra` requires
the universal class certificate. `Verified.fromSession` checks the actual
System chain, entry gas, guarded type table and required pointer plans.
`Verified.fromChain` uses the gas-independent table for that check.
-/

namespace HairyCairoChecker.V1.Contract.ByteWitness

open HairyCairoSpec
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Starknet (Frame World Net starknet)
open HairyCairoChecker.V1.Starknet (Class Seat Certified Accepted platform solid Whole home signed)
open HairyCairoChecker.V1.Target (Artifact widths)

variable {cap : Nat} {p : V1.Sierra} {a : Class Gas.Costs} {b : Class Artifact}

private def named (s : String) : Felt := Felt.ofNat' (Keccak.starknet s)

/-- Field, event and external selector names of ERC20Upgradeable 4.0.1. Its map
and byte-array pointers use the permutation functions of the verified run. -/
def profile (F : Trust.AirFns) : ByteReceipt.Profile :=
  ⟨⟨HairyCairoSpec.Contract.Bytes.lane F, Improve.hashes F,
    named "ERC20_name", named "ERC20_symbol", named "Ownable_pending_owner",
    named "Ownable_owner", named "ERC20_total_supply", named "OwnershipTransferred"⟩,
    named "name", named "symbol"⟩

/-- The output is derived from the memory. -/
structure Record where
  /-- Complete system-call trace with both gas counters. -/
  trace : Trace Request EndToEnd.Reply
  /-- The ending and remaining gas. -/
  outcome : Outcome
  /-- Machine steps. -/
  steps : Nat
  /-- Storage and notices after this frame commits or rolls back. -/
  post : World

/-- One selector picks the same, correctly shaped function by index and by offset. -/
def Selected (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact) (i : Frame cap) : Prop :=
  V1.Starknet.ReplyChain.Matched p a b i

private def select (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact) (i : Frame cap) :
    Except String (PLift (Selected p a b i)) :=
  match source : a.find i, target : b.find i with
  | some k, some e =>
    match index : p.funcs[k]? with
    | none => .error "OBL-BYTE-ENTRY: missing function"
    | some f =>
      let n := f.params.length - 3
      match sizes : p.sizesOf (f.params.map Prod.snd) with
      | .error _ => .error "OBL-BYTE-ENTRY: unknown argument width"
      | .ok input =>
        if ok : signed p f = true ∧ home p b.code e = some f ∧
            input = List.replicate n 1 ++ [1, 1, 2] ∧ widths p f = List.replicate n 1 ++ [1, 1, 3] then
          .ok ⟨k, e, f, n, source, target, index, ok.1, ok.2.1, by rw [sizes, ok.2.2.1], ok.2.2.2⟩
        else .error "OBL-BYTE-ENTRY: signature or code offset differs"
  | _, _ => .error "OBL-BYTE-ENTRY: selector missing"

/-- Evidence retained for one execution at one placement, from the same cells. -/
structure Verified (F : Trust.AirFns) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (n : Net) (i : Frame cap) (s : Seat) (cells : Array Felt) (w : World) (r : Record) : Prop where
  /-- The class code, gas table and registry met the code check. -/
  code : Whole p a.code b.code
  /-- The selector picks the same function and widths on both sides. -/
  selected : Selected p a b i
  /-- The given seat fits the frame. -/
  fits : (platform F p cap).fits b i s
  /-- This very memory produces the returned trace, ending, gas and step count. -/
  machine : EndToEnd.Shows (platform F p cap) b i s (solid cells) r.trace r.outcome r.steps
  /-- Replies respect the host contract used by the class theorem. -/
  conforms : (starknet cap).Conforms i [] r.trace
  /-- The executable verdict used by the constructor, getter and rollback theorems. -/
  decision : ByteReceipt.check (profile F) n i w r.trace r.outcome = some r.post
  /-- The same trace runs the model and is a genuine play of the testing host. -/
  receipt : ByteReceipt.Verified (profile F) n i w r.trace r.outcome r.post

/-- The ordinary class theorem gives a Sierra execution **if** the entry is universally
typed. The concrete checker below makes no such assumption or claim. -/
theorem Verified.sierra {F : Trust.AirFns} {n : Net} {i : Frame cap} {s : Seat} {cells : Array Felt}
    {w : World} {r : Record} (v : Verified F p a b n i s cells w r) (h : Certified p a b) :
    Accepted F p a i r.trace r.outcome :=
  (h.sound v.conforms v.fits v.machine).2.1

/-- Derive the Sierra execution, settlement and step bound from evidence
checked for this image and the actual System pointer in the same memory. -/
def Verified.fromSession {F : Trust.AirFns} {n : Net} {i : Frame cap} {s : Seat} {cells : Array Felt}
    {w : World} {r : Record} (v : Verified F p a b n i s cells w r) (ctx : V1.Starknet.ReplyChain.Session p b.code.md) :
    Except String (PLift (V1.Starknet.ReplyChain.Conclusion F p a i r.trace r.outcome r.steps)) :=
  V1.Starknet.ReplyChain.recoverWith (F := F) (a := a) (b := b) ctx v.code i s cells r.trace r.outcome
    r.steps v.selected v.conforms v.fits v.machine

/-- The standard table can check every initial gas value in the entry convention. -/
def Verified.fromChain {F : Trust.AirFns} {n : Net} {i : Frame cap} {s : Seat} {cells : Array Felt}
    {w : World} {r : Record} (v : Verified F p a b n i s cells w r) (ctx : V1.Starknet.ReplyChain.Context p b.code.md) :
    Except String (PLift (V1.Starknet.ReplyChain.Conclusion F p a i r.trace r.outcome r.steps)) :=
  v.fromSession ctx.session

/-- Check a metadata receipt and its sparse CPU execution as one witness.
Both proofs refer to the same trace, outcome and exact step count. A missing
word cannot serve as zero for an instruction, operand, public cell, host
record or returned value. -/
def verify (F : Trust.AirFns) (a : Class Gas.Costs) (b : Class Artifact)
    (h : Whole p a.code b.code) (n : Net) (i : Frame cap) (s : Seat)
    (cells : Array Felt) (fuel : Nat) (w : World) (written : Nat → Bool) :
    Except String {r : Record // Verified F p a b n i s cells w r ∧
      V1.Starknet.Concrete.Checked F p a b i s cells written (r.trace, r.outcome, r.steps) ∧
      V1.Starknet.Concrete.Determined F p b i s cells written (r.trace, r.outcome, r.steps)} := do
  let ⟨selected⟩ ← select p a b i
  let ⟨x, run, stable⟩ ← V1.Starknet.Concrete.observe F p a b ⟨h.enclosed.checked, h.enclosed.complete⟩
    h.priced i s cells written fuel
  match verdict : ByteReceipt.check (profile F) n i w x.1 x.2.1 with
  | none => throw "OBL-BYTE-RECEIPT: exchange, ending or host state differs"
  | some post =>
    return ⟨⟨x.1, x.2.1, x.2.2, post⟩,
      ⟨h, selected, run.fits, run.shown, run.conforms, verdict, ByteReceipt.check_sound verdict⟩, run, stable⟩

end HairyCairoChecker.V1.Contract.ByteWitness
