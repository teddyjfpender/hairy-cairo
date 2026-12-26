import MeteredCounterIO

/-! Compose the constructive CPU trace at syscall boundaries. Shared
prefixes are verified once with an arbitrary tail in each private array.
In each use the whole immutable memory is the same from entry to return. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Route
set_option maxRecDepth 8192

/-- A plan fragment supplies the next group of stack cells, range checks
and system words. Event payloads are owned by the final fragment. -/
structure Piece where
  stack : List Value
  checks : List Nat
  sys : List Value
  path : List Registers

def Piece.before (h : Piece) (t : Route) : Route :=
  {t with stack := (h.stack ++ t.stack.toList).toArray
          checks := (h.checks ++ t.checks.toList).toArray
          sys := (h.sys ++ t.sys.toList).toArray
          path := h.path ++ t.path}

/-- An extensional readback on the three arrays extended by a fragment.
List access only needs the prefix through the last consumed element. -/
def Piece.view (h : Piece) (t : Route) (q : Request) (r : Receipt) : MemoryView := fun a =>
  if a.segment = 1 then (h.stack ++ t.stack.toList)[a.offset]?
  else if a.segment = 2 then (h.checks ++ t.checks.toList)[a.offset]?.map word
  else if a.segment = 3 then (h.sys ++ t.sys.toList)[a.offset]?
  else t.fast q r a

theorem Piece.view_eq (h : Piece) (t : Route) (q : Request) (r : Receipt) :
    (h.before t).view q r = h.view t q r := by
  rw [fast_eq]
  funext a
  rcases a with ⟨s,i⟩
  by_cases hs : s = 1
  · subst s; simp [Piece.view,before,fast,Route.view,Segments.view,memory]
  by_cases hr : s = 2
  · subst s; simp [Piece.view,before,fast,Route.view,Segments.view,memory]
    rw [← List.map_append,List.getElem?_map]
  by_cases hu : s = 3
  · subst s; simp [Piece.view,before,fast,Route.view,Segments.view,memory]
  simp [Piece.view,before,fast,Route.view,Segments.view,memory,hs,hr,hu]

def Slice (t : Route) (q : Request) (r : Receipt) (a : Registers) (xs : List Registers)
    (b : Registers) : Prop :=
  ∀ (m : Store) (c : Statement), c.programBase = ⟨0,0⟩ → c.program = image contract →
    m.read = t.view q r → ∀ ys, checkSteps c m b ys → checkSteps c m a (xs ++ ys)

variable {t : Route} {q : Request} {r : Receipt} {a b d : Registers} {xs ys : List Registers}

theorem Slice.trans (h : t.Slice q r a xs b) (k : t.Slice q r b ys d) :
    t.Slice q r a (xs ++ ys) d := by
  intro m c base prog read zs rest
  rw [List.append_assoc]
  exact h m c base prog read _ (k m c base prog read zs rest)

theorem Slice.close {e : Entry} (h : t.Slice q r (initial e) t.path (exitReg t.stack.size)) :
    t.Walked q e r := by
  intro m c base prog last read
  simpa only [List.append_nil] using h m c base prog read [] (by
    simp [checkSteps,last])

/-- Split the CPU edge before reducing symbolic arithmetic. This lets the
kernel check large immediates without expanding Nat.add recursively. -/
theorem step {m : Store} {c : Statement} {cur nxt : Registers}
    (i : DecodedInstruction) (o : Operands) (regs : RegistersValid cur)
    (load : fetch m cur = .ok i) (bound : c.Covers cur i)
    (ext : i.opcodeExtension = .stone) (ops : readOperands m cur i = .ok o)
    (ok : (finish cur i o).toOption == some nxt) : edge c m cur nxt := by
  simp [edge,regs,load,bound,ext,ops]
  exact beq_iff_eq.mp ok

/-- Put a large literal on the left of addition for efficient reduction. -/
theorem addLeft (r : Registers) (i : DecodedInstruction) (a b : Nat)
    (next : Registers) (small : a+b < feltModulus)
    (how : i.res = .add) (op : i.opcode = .assertEq)
    (exec : updateRegisters r i ⟨word (b+a),word a,word b⟩ (some (word (b+a))) = .ok next) :
    (finish r i ⟨word (b+a),word a,word b⟩).toOption == some next := by
  rw [Nat.add_comm b a] at exec ⊢
  exact added r i a b next small how op exec

/-- A constrained multiplication followed by an ordinary assertion. -/
theorem multiplied (r : Registers) (i : DecodedInstruction) (a b z : Nat)
    (next : Registers) (sm : a < feltModulus) (sb : b < feltModulus)
    (same : a*b = z) (how : i.res = .mul) (op : i.opcode = .assertEq)
    (exec : updateRegisters r i ⟨word z,word a,word b⟩ (some (word z)) = .ok next) :
    (finish r i ⟨word z,word a,word b⟩).toOption == some next := by
  refine asserted _ _ _ _ ?_ op exec
  have mul : Felt.mul (Felt.ofNat a) (Felt.ofNat b) = Felt.ofNat z := by
    apply Fin.ext
    change (a % feltModulus * (b % feltModulus)) % feltModulus = z % feltModulus
    rw [Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt sb,same]
  simp only [result,how]
  change (Except.ok (some (Value.felt (Felt.mul (Felt.ofNat a) (Felt.ofNat b)))) :
    Execution.Base.Outcome (Option Value)) = .ok (some (word z))
  rw [mul]
  rfl

theorem total (r : Registers) (i : DecodedInstruction) (a b z : Nat)
    (next : Registers) (small : z < feltModulus) (same : a+b = z)
    (how : i.res = .add) (op : i.opcode = .assertEq)
    (exec : updateRegisters r i ⟨word z,word a,word b⟩ (some (word z)) = .ok next) :
    (finish r i ⟨word z,word a,word b⟩).toOption == some next := by
  subst z
  exact added r i a b next small how op exec

private def cell (f : MemoryView) (a : Address) : Execution.Base.Outcome Value :=
  match f a with
  | some v => .ok v
  | none => .error (.missingCell a)

private def readsAt (f : MemoryView) (r : Registers) (i : DecodedInstruction) :
    Execution.Base.Outcome Operands := do
  let ad ← dstAddress r i
  let a0 ← op0Address r i
  let dst ← cell f ad
  let op0 ← cell f a0
  let a1 ← op1Address r i a0 (some op0)
  let op1 ← cell f a1
  return ⟨dst, op0, op1⟩

/-- The exact operands are evaluated over a transparent memory view.
The proof below connects this view to the actual VM's readOperands. -/
theorem run {m : Store} {c : Statement} {cur nxt : Registers} {f : MemoryView}
    (base : c.programBase = ⟨0,0⟩) (prog : c.program = image contract)
    (read : m.read = f) (i : DecodedInstruction) (o : Operands)
    (valid : decide (RegistersValid cur ∧ cur.pc.segment = 0 ∧
      cur.pc.offset + i.size ≤ (image contract).size ∧ i.opcodeExtension = .stone))
    (load : (do
      let v ← cell f cur.pc
      match v with
      | .relocatable _ => throw .invalidOperand
      | .felt w => (decodeInstruction w.val).mapError (fun _ => .invalidInstruction w.val))
        = Except.ok i)
    (ops : readsAt f cur i = .ok o)
    (ok : (finish cur i o).toOption == some nxt) : edge c m cur nxt := by
  obtain ⟨regs,seg,len,ext⟩ := of_decide_eq_true valid
  refine step i o regs ?_ ?_ ext ?_ ok
  · rw [← read] at load
    exact load
  · simp only [Statement.Covers,base,prog,Nat.zero_add]
    exact ⟨seg,Nat.zero_le _,len⟩
  · rw [← read] at ops
    exact ops

#print axioms run
#print axioms Piece.view_eq
#print axioms Slice.trans
#print axioms Slice.close
#print axioms step
#print axioms addLeft
#print axioms multiplied
#print axioms total
end MeteredCounter.Route
