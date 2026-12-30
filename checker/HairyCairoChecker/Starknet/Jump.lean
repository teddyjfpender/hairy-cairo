import HairyCairoChecker.Target.Contain

/-! # Relative jumps through stored enum selectors

Some enum matches first store the tag and payload in a sequence of `ap++` instructions.
A postulated tag would be insufficient for containment, which is proved before a Sierra
execution has been reconstructed. Here an instruction itself must establish the tag.
The check covers all branches, call targets, return sites and function entries. -/

namespace HairyCairoChecker.V1.Starknet.Tag

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoChecker.V1.Flow

/-- At a word offset, an optional pair of AP-relative address and stored literal. -/
structure Plan where
  /-- Store the checked facts by PC so each edge needs one lookup. -/
  slots : Array (Option (Int × Int))

instance : CoeFun Plan (fun _ => Nat → Option (Int × Int)) :=
  ⟨fun p i => (p.slots[i]?).join⟩

private def scan (t : Table) (v : Int) : Nat → Nat → Int → List (Nat × Int × Int)
  | 0, _, _ => []
  | fuel + 1, o, d =>
    match t.at o with
    | some (⟨.jump (.deref ⟨.ap, k⟩) true, _⟩, _) => if k == d then [(o, d, v)] else []
    | some (ins@⟨.assertEq .., true⟩, _) =>
      match scan t v fuel (o + ins.size) (d - 1) with
      | [] => []
      | rest => (o, d, v) :: rest
    | _ => []

/-- Find a short series of stores ending at a jump. The limit only affects search.
The proofs use the checked plan and do not depend on this algorithm. -/
def propose (t : Table) : Plan :=
  let tags := (List.range t.size).flatMap fun o =>
    match t.at o with
    | some (ins@⟨.assertEq ⟨.ap, 0⟩ (.imm v), true⟩, _) => scan t v 16 (o + ins.size) (-1)
    | _ => []
  ⟨tags.foldl (init := Array.replicate t.size none) fun marks (o, tag) => marks.setIfInBounds o (some tag)⟩

/-- Any edge that can arrive without establishing a tag must land at an unmarked instruction. -/
def free (t : Table) (π : Plan) (o : Nat) : Bool := t.start o && (π o).isNone

/-- A mark in the next state either follows an immediate store or remains at
the same absolute address after the allocation pointer moves. -/
def store (before after : Option (Int × Int)) (dst : CellRef) (r : ResOperand) (inc : Bool) : Bool :=
  match after with
  | none => true
  | some (d, v) =>
    let k := d + (incApBy inc : Int)
    (dst == ⟨.ap, k⟩ && r == .imm v) || before == some (k, v)

/-- The next instruction starts at an allowed location. Only a tracked AP-relative
operand is allowed to act as a computed displacement. Calls may also use the runner's RET. -/
def succ (ws : List Int) (t : Table) (π : Plan) (rets : Nat → Bool) (o : Nat) (ins : Instr) : Bool :=
  match ins.body with
  | .assertEq dst r => t.start (o + ins.size) && store (π o) (π (o + ins.size)) dst r ins.incAp
  | .qm31 .. | .blake .. | .addAp _ => free t π (o + ins.size)
  | .jump (.imm v) true => (target o v).any (free t π)
  | .jump (.deref ⟨.ap, k⟩) true =>
    (π o).any fun (d, v) => k == d && (target o v).any (free t π)
  | .jnz (.imm v) _ => free t π (o + ins.size) && (target o v).any (free t π)
  | .call (.imm v) true =>
    free t π (o + ins.size) && (target o v).any fun a => free t π a || a == ws.length
  | .ret => rets o
  | _ => false

/-- Check the words, instruction validity, successors and initial states, including
every destination of an edge entering the middle of a run of stores. -/
def checked (ws : List Int) (t : Table) (π : Plan) (rets : Nat → Bool) (entries : List Nat) : Bool :=
  (List.range t.size).all (fun o => (t.at o).all fun (ins, _) =>
    slice ws o ins.words && ins.valid && succ ws t π rets o ins) && entries.all (free t π)

variable {m : Memory} {base : Nat} {ws : List Int} {t : Table} {π : Plan} {rets : Nat → Bool}
    {entries : List Nat} {x y : Registers} {o : Nat} {ins : Instr} {f : Option Own.Footprint}

/-- A valid row gives all three local facts, independently of how the plan was produced. -/
theorem entry (ok : checked ws t π rets entries) (e : t.at o = some (ins, f)) :
    slice ws o ins.words ∧ ins.valid ∧ succ ws t π rets o ins := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 o (List.mem_range.mpr (Table.at_lt e))
  simp only [e, Option.all_some, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Every instruction lies in the loaded image. -/
theorem lt (ok : checked ws t π rets entries) (st : t.start o) : o < ws.length := by
  obtain ⟨⟨i, f⟩, e⟩ := Table.start_iff.mp st
  exact slice_lt (entry ok e).1 (by simp [Instr.words])

/-- An instruction at a return site can be entered without relying on an incoming tag. -/
theorem returned (ok : checked ws t π rets entries) (site : t.retSite o) : free t π o := by
  obtain ⟨i, ⟨body, inc⟩, f, e, call, rfl⟩ := Table.retSite_call site
  have h := (entry ok e).2.2
  cases body <;> simp [isCall] at call
  rename_i tg rel
  cases tg <;> cases rel <;> simp [succ] at h
  exact h.1

/-- Meaning of a mark in an actual machine state. -/
def Holds (tag : Option (Int × Int)) (m : Memory) (x : Registers) : Prop :=
  ∀ d v, tag = some (d, v) → CellRef.read m x ⟨.ap, d⟩ = some (Felt.ofInt v)

/-- An unmarked instruction needs no premise on the tag cell. -/
theorem unmarked (h : free t π o) : t.start o ∧ Holds (π o) m x := by
  simp only [free, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1, fun d v e => by cases h.2.symm.trans e⟩

private theorem shift {d : Int} {n : Nat} (ap : y.ap = x.ap + n) :
    CellRef.read m y ⟨.ap, d⟩ = CellRef.read m x ⟨.ap, d + (n : Int)⟩ := by
  simp [CellRef.read, CellRef.addr, Registers.base, Casm.addr, ap, Int.add_assoc, Int.add_comm]

/-- A checked store establishes its successor's assertion by its machine semantics. -/
theorem stored {before after : Option (Int × Int)} {dst : CellRef} {r : ResOperand} {inc : Bool}
    (here : Holds before m x) (valid : store before after dst r inc)
    (sem : Instr.Sem ⟨.assertEq dst r, inc⟩ m x y) : Holds after m y := by
  obtain ⟨⟨z, read, eq⟩, _, ap, _⟩ := sem
  intro d v h
  rw [shift ap]
  simp only [store, h, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at valid
  rcases valid with ⟨rfl, rfl⟩ | held
  · cases Option.some.inj eq
    exact read
  · exact here _ _ held

/-- A checked relative displacement selects an unmarked instruction in the image. -/
theorem destination {v : Int} (ok : checked ws t π rets entries)
    (hb : base + ws.length < 2 ^ 64) (pc : x.pc = base + o)
    (h : (target o v).any (free t π))
    (to : y.pc = (x.pc + (Felt.ofInt v).val) % PRIME) :
    ∃ a, y.pc = base + a ∧ free t π a := by
  obtain ⟨a, ha, st⟩ := (Option.any_eq_true ..).mp h
  have near := lt ok (Bool.and_eq_true_iff.mp st).1
  unfold target at ha
  split at ha
  · cases ha
    exact ⟨_, by rw [to, rel_target (by omega) (by omega)]; omega, st⟩
  · cases ha

end HairyCairoChecker.V1.Starknet.Tag
