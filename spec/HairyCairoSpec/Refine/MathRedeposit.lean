import HairyCairoSpec.Math.Redeposit
import HairyCairoSpec.Refine.Libfuncs.Locals
import HairyCairoSpec.Refine.AutomaticRules

/-! # Constant refunds on an exact gas cell

The local arithmetic theorem carries headroom. The unconditional typing
rule preserves the entire gas domain and therefore admits only zero.
The same input reference is used for construction and all possible exits.
-/

namespace HairyCairoSpec.Refine.MathRedeposit

open HairyCairoSpec.Math.Redeposit Casm Sierra MathUnsigned TypedFlow

/-- Every run of code that only names its outputs stays where it is and gives the answer. -/
theorem _root_.HairyCairoSpec.Refine.MathUnsigned.Exact.named {sem : LibfuncSem} {xs ys : List Value}
    {outs ins : List RefExpr} {mem : Memory} {s t : Registers} {n : Nat} (proof : Exact sem xs ⟨0, ys⟩)
    (sound : (Compiled.names outs).Implements sem ins)
    (setup : (Compiled.names outs).Setting sem ins mem s xs)
    (run : RunIn mem (InRange s.pc (Compiled.names outs).size) n s t) :
    t = s ∧
      n = 0 ∧ evalRefs mem t outs = some ys ∧ (Compiled.names outs).Outcome sem mem s t n xs 0 ys := by
  obtain ⟨rfl, rfl⟩ := run.stop (Compiled.names_outside _ _ _)
  obtain ⟨b, ys, br, hb, pc, ap, fp, ticks, result, rel⟩ :=
    sound mem _ _ 0 xs setup (.done _) (Compiled.names_outside _ _ _)
  obtain ⟨rfl, rfl⟩ := (proof.iff b ys).mp rel
  cases hb
  exact ⟨rfl, rfl, result, _, rfl, pc, ap, fp, ticks, result, rel⟩

/-- One output counter, with its amount computed in the naturals first. -/
def answer (k : Nat) (g : Felt) : Answer :=
  ⟨0, [[Felt.ofNat' (credit k g.val)]]⟩

variable {k : Nat} {g : Felt} {cell : CellRef}

theorem no_wrap (h : Admits k g.val) :
    (g + Felt.ofNat' k).val = credit k g.val ∧
    g + Felt.ofNat' k = Felt.ofNat' (credit k g.val) := by
  have hk : k < 2^64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  have small := read_nat hk (by decide)
  have room : g.val + (Felt.ofNat' k).val < PRIME := by
    rw [small]
    exact Nat.lt_trans h (by decide)
  have eq : (g + Felt.ofNat' k).val = credit k g.val := by
    rw [Felt.val_add_of_lt room, small]
    rfl
  exact ⟨eq,Fin.ext (eq.trans (read_nat h (by decide)).symm)⟩

theorem exact_result (h : Admits k g.val) :
    Exact (redepositGas k) [[g]] (answer k g) := by
  refine ⟨⟨[g],rfl⟩, by change 0 < 1; decide, ⟨rfl,g,rfl,?_⟩, redepositGas_det k⟩
  simp [answer,(no_wrap h).2]

/-- An admissible input and a guarded credit preserve the linear gas token. -/
theorem typed (h : Admits k g.val) :
    Typed [scalar .gas] [[g]] ∧ Typed [scalar .gas] (answer k g).outputs ∧
    Balance k g.val (g + Felt.ofNat' k).val := by
  have bb : Balance k g.val (credit k g.val) := exact_credit.mpr ⟨h,rfl⟩
  have out : (Felt.ofNat' (credit k g.val)).val < 2^64 := by
    rw [read_nat bb.2.1 (by decide)]
    exact bb.2.1
  rw [(no_wrap h).1]
  exact ⟨.cons (.cons bb.1 .nil) .nil,.cons (.cons out .nil) .nil,bb⟩

/-- A positive credit requires a stronger precondition than a gas token. -/
theorem all_inputs (k : Nat) : (∀ x : Felt, Cell.gas.ok x →
    ∃ z, Balance k x.val z) ↔ k = 0 := by
  rw [← uniform k]
  constructor
  · intro all n hn
    let x := Felt.ofNat' n
    have hx : x.val = n := read_nat hn (by decide)
    have h := all x (show x.val < 2^64 by omega)
    rw [hx] at h
    exact (headroom ..).mp h
  · intro all x hx
    exact (headroom ..).mpr (all _ hx)

/-- The zero-credit specialization can be applied to an arbitrary input gas token. -/
def unchanged : Rule (fun _ => redepositGas 0) :=
  single _ [scalar .gas] [scalar .gas] id (redepositGas_det 0) fun _ hv => by
    obtain ⟨x, rfl, _⟩ := oneCell hv
    have zero : x + Felt.ofNat' 0 = x := by
      apply Fin.ext
      rw [Felt.val_add, Felt.val_ofNat']
      simp [Nat.mod_eq_of_lt x.isLt]
    exact ⟨hv,⟨[x],rfl⟩,rfl,x,rfl,by rw [zero]; rfl⟩

/-- A direct AP or FP dereference within the signed offset range. -/
abbrev Fits (c : CellRef) := -(2^15) ≤ c.offset ∧ c.offset < 0

/-- Exact input of the zero-instruction builder. -/
def refs (c : CellRef) : List RefExpr := [[.deref c]]

/-- Zero adds no operation to the reference. A positive credit is an immediate. -/
def output (c : CellRef) (k : Nat) : List RefExpr :=
  [[if k = 0 then .deref c else .binOp .add c (.imm k)]]

/-- Every invocation falls through with no AP advance. -/
def fragment (c : CellRef) (k : Nat) : Compiled :=
  ⟨[],[⟨.fallthrough,0,0,output c k⟩],0,none⟩

theorem built (c : CellRef) (k : Nat) :
    redepositGasImpl k (refs c) = some (fragment c k) := rfl

/-- Every actual run keeps its registers and evaluates the full result. -/
theorem exited {mem : Memory} {s t : Registers} {n : Nat} (h : Admits k g.val)
    (setup : (fragment cell k).Setting (redepositGas k) (refs cell) mem s [[g]])
    (run : RunIn mem (InRange s.pc (fragment cell k).size) n s t) :
    t = s ∧ n = 0 ∧ evalRefs mem t (output cell k) = some (answer k g).outputs ∧
      (fragment cell k).Outcome (redepositGas k) mem s t n [[g]] 0 (answer k g).outputs := by
  exact (exact_result h).named (redepositGasImpl_sound (built cell k)) setup run

/-- The source address and register bounds required by the machine model. -/
abbrev Placed (c : CellRef) (s : Registers) :=
  s.pc < 2^64 ∧ s.ap < 2^64 ∧ c.addr s ≠ none

/-- An input that evaluates has an address. -/
theorem placed_of_input {mem : Memory} {s : Registers} (pc : s.pc < 2^64) (ap : s.ap < 2^64)
    (inputs : evalRefs mem s (refs cell) = some [[g]]) : Placed cell s := by
  refine ⟨pc,ap,fun missing => ?_⟩
  simp [refs,evalRefs,RefExpr.eval,CellExpr.eval,CellRef.read,missing] at inputs

/-- A witness at the actual program counter, for either register kind. -/
def start (pc : Nat) : Registers := ⟨pc,2^15,2^15⟩

theorem start_placed {pc : Nat} (hpc : pc < 2^64) (fit : Fits cell) :
    Placed cell (start pc) := by
  have eq : (start pc).base cell.register = 2^15 := by cases cell.register <;> rfl
  refine ⟨hpc,show 2^15 < 2^64 by decide,?_⟩
  rw [CellRef.addr, eq, addr_eq (by omega)]
  exact Option.some_ne_none _

theorem setting_placed {mem : Memory} {s : Registers}
    (setup : (fragment cell k).Setting (redepositGas k) (refs cell) mem s [[g]]) :
    Placed cell s := by
  exact placed_of_input setup.pcBound setup.apBound setup.inputs

/-- A complete standalone execution of the selected concrete reference. -/
def Realized (c : CellRef) (k : Nat) (g : Felt) (s : Registers) : Prop :=
  ∃ mem, (fragment c k).Setting (redepositGas k) (refs c) mem s [[g]] ∧
    RunIn mem (InRange s.pc (fragment c k).size) 0 s s ∧
    ¬ InRange s.pc (fragment c k).size s.pc ∧
    (fragment c k).Outcome (redepositGas k) mem s s 0 [[g]] 0 (answer k g).outputs

theorem realized {s : Registers} (place : Placed cell s) (h : Admits k g.val) :
    Realized cell k g s := by
  let mem : Memory := fun _ => some g
  have read : cell.read mem s = some g := by
    obtain ⟨_, ok⟩ := Option.ne_none_iff_exists'.mp place.2.2
    rw [CellRef.read,ok]
    rfl
  have setup : (fragment cell k).Setting (redepositGas k) (refs cell) mem s [[g]] :=
    .names place.1 place.2.1 (evalRefs_single_deref.mpr ⟨g,read,rfl⟩) ⟨[g],rfl⟩ fun _ => rfl
  exact ⟨mem,setup,.done _,Compiled.names_outside _ _ _,(exited h setup (.done _)).2.2.2⟩

end HairyCairoSpec.Refine.MathRedeposit
