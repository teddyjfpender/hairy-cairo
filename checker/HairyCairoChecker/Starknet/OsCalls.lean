import HairyCairoChecker.Starknet.Sound
import HairyCairoSpec.Trust.OsChain

/-! # The calls of a Starknet block meet the builtin rules of the platform

`Certified.sound` takes as premises that the range-check segment and the other builtin segments of **one**
call are good (`RcAir` and `BuiltinAir` in the rules of `platform`). `Trust.OsChain` and
`Trust.OsSegmentChain` state what the Starknet operating system (OS) does with the pointers of **all** calls.
This file proves the first from the second.

* `rcAir_of_chain`: `RcAir` for every call.
* `builtinAir_of_chain`: `BuiltinAir` for every call.
* `rules_of_chain`: the rules of `platform`, from the chains and the three rules that are not about builtins:
  field addresses, the bound on the trace and the table of prices.
* `Certified.sound_in_chain`: the class theorem for a call of the chain.

The conditions O1 to O6 stay hypotheses. **They are not proved for the deployed OS**, and no independent
expert has reviewed them (`docs/spec/02-trust-base.md`).

## AddMod and MulMod

The OS checks their pointers in the same way, with instances of 7 cells, so the theorems hold for them too.
But their premise `OsSegmentChain.whole` says more than for a hash. One batch covers as many instances as its
header says, and its instances may lie behind the pointer that the call returned. So the fact about the
instances of one call does not give `BatchContract`, and only the fact about the whole segment can. The tests
of this repository reach too few such instances to support it. No class needs it: `segmentAt_circuit` proves
that `segmentAt` names no use of these segments, and `definite` refuses a class with a use that has no name. The chains
are asked only for the builtins in the signature of the called function, so a call without a circuit builtin
says nothing about them. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet HairyCairoSpec.Trust
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Casm (Memory Registers CellRef)
open HairyCairoSpec.Target (Layout maxGrowth)
open HairyCairoChecker.V1.Target (Artifact widths)

variable {F : AirFns} {p : Sierra} {f : SFunc} {cap : Nat}

/-! ## The entry convention -/

/-- The cells of the range-check pointer. -/
def rangePorts (p : Sierra) (f : SFunc) : Option Ports :=
  (rcAbi p f).map fun x => ⟨x.1, ⟨.ap, -(x.2 : Int)⟩⟩

/-- The cells of another builtin pointer: the argument and the result of its type. Every builtin comes before
the values that take more than one cell. -/
def kindPorts (p : Sierra) (f : SFunc) (K : Trust.Kind) : Option Ports :=
  match slot p K (f.params.map Prod.snd), slot p K f.rets, p.sizesOf (f.params.map Prod.snd) with
  | some k, some r, .ok ws => some ⟨⟨.fp, (k : Int) - (ws.sum : Int) - 2⟩, ⟨.ap, (r : Int) - ((widths p f).sum : Int)⟩⟩
  | _, _, _ => none

/-- A run of a compiled function, as a call of the OS. -/
def callOf (p : Sierra) (f : SFunc) (s z : Registers) : OsCall := ⟨s, z, rangePorts p f, kindPorts p f⟩

/-- One cell of the values on the stack. -/
theorem stackRef_cell {m : Memory} {z : Registers} {w q : Nat} {cells : List Felt} {Q : Felt}
    (all : (stackRef w).eval m z = some cells) (at_ : cells[q]? = some Q) :
    CellRef.read m z ⟨.ap, (q : Int) - (w : Int)⟩ = some Q := by
  have each : ∀ (g : Nat → Option Felt) (l : List Nat) (cells : List Felt) (q : Nat), l.mapM g = some cells →
      cells[q]? = some Q → ∃ i, l[q]? = some i ∧ g i = some Q := by
    intro g l
    induction l with
    | nil => intro cells q h at_; cases h; cases at_
    | cons i l ih =>
      intro cells q h at_
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, hx, xs, hxs, rfl⟩ := h
      cases q with
      | zero => exact ⟨i, rfl, by rw [hx]; exact at_⟩
      | succ q => exact ih xs q hxs at_
  unfold stackRef RefExpr.eval at all
  rw [List.mapM_map] at all
  obtain ⟨i, hi, read⟩ := each _ _ cells q all at_
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.getElem_range] at read
  exact read

/-! ## One call of the chain -/

variable {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange} {seg : Trust.Kind → OsSegment} {j : Nat} {s z : Registers}

/-- **`RcAir` for every call of a chain.** -/
theorem rcAir_of_chain (range : OsChain m n call r) (lt : j < n) (here : call j = callOf p f s z) :
    RcAir p f m s z := by
  intro cell q abi
  have := range.call_cells lt (c := ⟨cell, ⟨.ap, -(q : Int)⟩⟩) (by simp [here, callOf, rangePorts, abi])
  simpa only [here, callOf] using this

/-- The function takes and returns this builtin. -/
def Takes (p : Sierra) (f : SFunc) (K : Trust.Kind) : Prop :=
  (slot p K (f.params.map Prod.snd)).isSome ∧ (slot p K f.rets).isSome

/-- **`BuiltinAir` for every call of a chain.** The arguments are in the frame, as the public cells say. The
chains are needed only for the builtins that the function takes. -/
theorem builtinAir_of_chain (range : OsChain m n call r) (chains : ∀ K, Takes p f K → OsSegmentChain F K m n call r (seg K))
    (lt : j < n) (here : call j = callOf p f s z) {builtins : List Felt} {rest : List Felt} {ws : List Nat}
    (sizes : p.sizesOf (f.params.map Prod.snd) = .ok ws) (count : ws.sum = (builtins ++ rest).length)
    (room : (builtins ++ rest).length + 2 ≤ s.fp)
    (args : ∀ c ∈ block (s.fp - 2 - (builtins ++ rest).length) (builtins ++ rest), m c.1 = some c.2) :
    BuiltinAir F p f m builtins (((stackRef (widths p f).sum).eval m z).getD []) := by
  intro K k q P Q hk hq hP hQ
  have port : (call j).segment K =
      some ⟨⟨.fp, (k : Int) - (ws.sum : Int) - 2⟩, ⟨.ap, (q : Int) - ((widths p f).sum : Int)⟩⟩ := by
    simp [here, callOf, kindPorts, hk, hq, sizes]
  have short : k < builtins.length := (List.getElem?_eq_some_iff.mp hP).1
  have long : k < (builtins ++ rest).length := by simp; omega
  have given : CellRef.read m (call j).start ⟨.fp, (k : Int) - (ws.sum : Int) - 2⟩ = some P := by
    have at_ := args _ (block_cell long)
    have : (builtins ++ rest)[k] = P := by
      rw [List.getElem_append_left short]
      exact (List.getElem?_eq_some_iff.mp hP).2
    rw [this] at at_
    have a : ((s.fp : Int) + ((k : Int) - (ws.sum : Int) - 2)) = ((s.fp - 2 - (builtins ++ rest).length + k : Nat) : Int) := by
      omega
    simp only [here, callOf, CellRef.read, CellRef.addr, Casm.Registers.base]
    rw [Casm.addr_eq (by omega), a, Int.toNat_natCast]
    exact at_
  have back : CellRef.read m (call j).stop ⟨.ap, (q : Int) - ((widths p f).sum : Int)⟩ = some Q := by
    simp only [here, callOf]
    generalize (widths p f).sum = w at hQ
    cases e : (stackRef w).eval m z with
    | none => simp [e] at hQ
    | some cells => exact stackRef_cell e (by simpa [e] using hQ)
  exact (chains K ⟨by simp [hk], by simp [hq]⟩).call_cells range lt port given back

/-! ## The rules of the platform -/

variable {a : Class Gas.Costs} {b : Class Artifact} {i : Frame cap} {l : Seat}

/-- **A call of a certified class in a chain.** Call `j` of the OS is this run of the entry point of the
frame, from the entry registers of its placement to `z`. -/
def Is (p : Sierra) (b : Class Artifact) (i : Frame cap) (l : Seat) (call : Nat → OsCall) (j : Nat) (z : Registers) :
    Prop :=
  ∀ e f, b.find i = some e → home p b.code e = some f → call j = callOf p f (l.layout.start e) z

/-- **The builtin premises of `Certified.sound` follow for every call of a chain.** What is left of the rules
of the platform is not about builtins: field addresses, the length of the trace and the table of prices.
`cells` are the public cells of the platform, which `Accepts.loaded` has already. -/
theorem rules_of_chain (range : OsChain m n call r)
    (chains : ∀ e f, b.find i = some e → home p b.code e = some f → ∀ K, Takes p f K →
      OsSegmentChain F K m n call r (seg K))
    (lt : j < n) (here : Is p b i l call j z) (enters : turned (b.find i) i = none)
    (fits : (platform F p cap).fits b i l) (cells : ∀ c ∈ (platform F p cap).cells b i l, m c.1 = some c.2) {steps : Nat}
    (field : FieldMemory m) (short : l.layout.fp + steps * maxGrowth < 2 ^ 64)
    (prices : Tabled p b.code.md ⟨m, l.layout.base + b.code.casm.bytecode.toList.length⟩) :
    (platform F p cap).rules b i l m steps z := by
  refine ⟨field, short, fun e f he hf => ⟨rcAir_of_chain range lt (here e f he hf), ?_, prices⟩⟩
  obtain ⟨e', f', he', hf', fit⟩ := fits enters
  cases he.symm.trans he'
  cases hf.symm.trans hf'
  have flat : (callArgs l.pointers i).flatten = l.pointers.builtins ++ [Felt.ofNat' (i.gas.val - entryCost), l.pointers.system,
      Felt.ofNat' l.pointers.data, Felt.ofNat' (l.pointers.data + i.calldata.val.length)] := by
    have one : ∀ xs : List Felt, (xs.map ([·])).flatten = xs := by
      intro xs; induction xs <;> simp_all
    simp [callArgs, one]
  have room := fit.room
  rw [flat] at room
  refine builtinAir_of_chain range (chains e f he hf) lt (here e f he hf) fit.sizes ?_ room ?_
  · rw [← List.length_flatten, flat]
  · intro c hc
    refine cells c ?_
    simp only [platform, Target.Abi.cells, callAbi, List.mem_append]
    exact .inl (.inl (.inl (.inr (by rw [flat]; exact hc))))

/-- **A finished call in a chain is an execution of its Sierra program.** This is `Certified.sound` with the
builtin premises replaced by the conditions on the OS. The run is given by its public cells, its steps and its
halt, and `conforms` is the host contract. -/
theorem Certified.sound_in_chain (h : Certified p a b) (range : OsChain m n call r)
    (chains : ∀ e f, b.find i = some e → home p b.code e = some f → ∀ K, Takes p f K →
      OsSegmentChain F K m n call r (seg K))
    (lt : j < n) (here : Is p b i l call j z) (enters : Starknet.turned (b.find i) i = none)
    (fits : (platform F p cap).fits b i l) (all : ∀ x, (m x).isSome)
    (cells : ∀ c ∈ (platform F p cap).cells b i l, m c.1 = some c.2) {steps : Nat}
    (run : Casm.RunS m (fun x => x.pc ≠ (platform F p cap).halt l) steps ((platform F p cap).start b i l) z)
    (halted : z.pc = (platform F p cap).halt l)
    (field : FieldMemory m) (short : l.layout.fp + steps * maxGrowth < 2 ^ 64)
    (prices : Tabled p b.code.md ⟨m, l.layout.base + b.code.casm.bytecode.toList.length⟩)
    {t : Trace Request Reply} {o : Outcome} {k : Nat} (shows : (platform F p cap).read b i l m steps z = (t, o, k))
    (conforms : (starknet cap).Conforms i [] t) : o.Settled ∧ Accepted F p a i t o :=
  have shown : EndToEnd.Shows (platform F p cap) b i l m t o k :=
    .ran (by simp [platform, enters])
      ⟨all, cells, run, halted, rules_of_chain range chains lt here enters fits cells field short prices⟩ shows
  have sound := h.sound conforms fits shown
  ⟨sound.1, sound.2.1⟩

/-! ## Circuits -/

/-- The class theorem follows no use of the segments of circuits. A class that has one is refused, because it is
not `definite`. -/
theorem segmentAt_circuit (md : Meta) (i : Nat) : segmentAt p md i ≠ some .addMod ∧ segmentAt p md i ≠ some .mulMod := by
  have none : ∀ op : Impl, consumer op ≠ some .addMod ∧ consumer op ≠ some .mulMod := by
    intro op
    unfold consumer
    split
    · rename_i op; cases op <;> exact ⟨by decide, by decide⟩
    all_goals exact ⟨by decide, by decide⟩
  unfold segmentAt
  split
  · split
    · exact none _
    · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

end HairyCairoChecker.V1.Starknet
