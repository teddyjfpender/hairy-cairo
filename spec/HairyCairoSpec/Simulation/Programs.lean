import HairyCairoSpec.Simulation.Controls

/-! # Two small languages for the controls

Programs are data. The source has mutable variables, an explicit call stack and a metering
instruction. The target has registers and no stack: it asserts that a cell of the prover's memory
holds the caller's registers and return address, and reads them back on return. Its decrement
takes the result from the same memory and checks it. One cell belongs to each time step, so an
address is never used twice, as with Cairo's `ap`.

These languages serve only the controls of this library. They are not models of Lowered or CASM.
-/

namespace HairyCairoSpec.Simulation.Programs

open Controls (Outcome)

/-- Values by number. Missing ones are 0. -/
abbrev Vars := List Nat

/-- Read. -/
def Vars.get (v : Vars) (i : Nat) : Nat := v.getD i 0

/-- Write. -/
def Vars.set : Vars → Nat → Nat → Vars
  | [], 0, x => [x]
  | [], d + 1, x => 0 :: Vars.set [] d x
  | _ :: vs, 0, x => x :: vs
  | v :: vs, d + 1, x => v :: Vars.set vs d x

theorem Vars.get_set (v : Vars) (d x i : Nat) :
    (v.set d x).get i = if i = d then x else v.get i := by
  induction d generalizing v i with
  | zero => cases v <;> cases i <;> simp [set, get]
  | succ d ih =>
    cases v <;> cases i <;> simp only [set]
    · simp [get]
    · rename_i i; have := ih [] i; simpa [get] using this
    · simp [get]
    · rename_i vs i; have := ih vs i; simpa [get] using this

/-! ## Source -/

/-- Source instructions. `next` and the like are positions in the program. -/
inductive Src where
  /-- `d := a + b`. -/
  | add (d a b next : Nat)
  /-- `d := a - 1`, or go to `ifZero`. -/
  | dec (d a ifZero next : Nat)
  /-- Emit an event. -/
  | emit (a next : Nat)
  /-- Pay one unit of gas or stop. -/
  | tick (next : Nat)
  /-- `d := f(a)`. The argument becomes variable 0 of the callee. -/
  | call (f a d next : Nat)
  /-- Return to the caller. -/
  | ret (a : Nat)
  /-- Abort the whole program with data, at any depth. -/
  | panic (a : Nat)
  /-- Nothing. -/
  | nop (next : Nat)
deriving DecidableEq, Repr

/-- A suspended source activation. -/
structure Saved where
  /-- Where to continue. -/
  pc : Nat
  /-- The variables. -/
  env : Vars
  /-- The variable that receives the result. -/
  dst : Nat
deriving DecidableEq

/-- A source configuration. -/
structure SrcState where
  /-- Position. -/
  pc : Nat
  /-- Variables. -/
  env : Vars
  /-- Budget left. -/
  gas : Nat
  /-- Suspended activations. -/
  stack : List Saved
deriving DecidableEq

/-- The source interpreter. -/
def srcNext (p : Array Src) (s : SrcState) : Next SrcState Nat Outcome :=
  match p[s.pc]? with
  | some (.add d a b n) => .go [] ⟨n, s.env.set d (s.env.get a + s.env.get b), s.gas, s.stack⟩
  | some (.dec d a z n) =>
    if s.env.get a = 0 then .go [] ⟨z, s.env, s.gas, s.stack⟩
    else .go [] ⟨n, s.env.set d (s.env.get a - 1), s.gas, s.stack⟩
  | some (.emit a n) => .go [s.env.get a] ⟨n, s.env, s.gas, s.stack⟩
  | some (.tick n) => if s.gas = 0 then .done .outOfGas else .go [] ⟨n, s.env, s.gas - 1, s.stack⟩
  | some (.call f a d n) => .go [] ⟨f, [s.env.get a], s.gas, ⟨n, s.env, d⟩ :: s.stack⟩
  | some (.ret a) =>
    match s.stack with
    | [] => .done (.ret (s.env.get a))
    | f :: fs => .go [] ⟨f.pc, f.env.set f.dst (s.env.get a), s.gas, fs⟩
  | some (.panic a) => .done (.panic [s.env.get a])
  | some (.nop n) => .go [] ⟨n, s.env, s.gas, s.stack⟩
  | none => .stuck

/-- The rank of a position. -/
def rankOf (rank : Array Nat) (k : Nat) : Nat := rank[k]?.getD 0

/-- Every instruction but `tick` leads to a smaller rank. A call accounts for the callee and for
what remains afterwards. -/
def Src.Metered (size : Nat) (rank : Nat → Nat) (k : Nat) : Src → Prop
  | .add _ _ _ n | .emit _ n | .nop n => n < size ∧ rank n < rank k
  | .dec _ _ z n => (z < size ∧ rank z < rank k) ∧ n < size ∧ rank n < rank k
  | .tick n => n < size
  | .call f _ _ n => f < size ∧ n < size ∧ rank f + rank n < rank k
  | .ret _ => 0 < rank k
  | .panic _ => True

instance (size rank k) (i : Src) : Decidable (i.Metered size rank k) := by
  cases i <;> unfold Src.Metered <;> infer_instance

/-- Source legality: every cycle, including one through calls, pays for gas. -/
def Metered (p : Array Src) (rank : Array Nat) : Prop :=
  0 < p.size ∧ ∀ k : Fin p.size, p[k].Metered p.size (rankOf rank) k

instance (p rank) : Decidable (Metered p rank) := by unfold Metered; infer_instance

/-- The source level. It has no adversary. An input is an argument and a budget. -/
def S : Machine (Array Src) (Nat × Nat) Nat Outcome where
  State := SrcState
  Choice := Unit
  admissible p := ∃ rank, Metered p rank
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start _ i _ s := s = ⟨0, [i.1], i.2, []⟩
  sys p _ _ := .ofNext (srcNext p)

/-- Positions stay in the program. -/
def InProgram (p : Array Src) (s : SrcState) : Prop :=
  s.pc < p.size ∧ ∀ f ∈ s.stack, f.pc < p.size

/-- Work left before the next payment. -/
def work (rank : Nat → Nat) (s : SrcState) : Nat := rank s.pc + (s.stack.map (rank ·.pc)).sum

theorem metered_step {p : Array Src} {rank : Array Nat} (h : Metered p rank) {s : SrcState}
    (inv : InProgram p s) : srcNext p s ≠ .stuck ∧ ∀ e t, srcNext p s = .go e t →
      InProgram p t ∧ (t.gas < s.gas ∨ t.gas = s.gas ∧
        work (rankOf rank) t < work (rankOf rank) s) := by
  obtain ⟨pc, env, gas, stack⟩ := s
  obtain ⟨hpc, hs⟩ := inv
  have m := h.2 ⟨pc, hpc⟩
  have hp : p[pc]? = some p[pc] := Array.getElem?_eq_getElem hpc
  simp only at hpc hs
  simp only [Fin.getElem_fin] at m
  generalize p[pc] = i at m hp
  simp only [srcNext, hp]
  cases i <;> simp only [Src.Metered] at m <;> dsimp only
  case ret a =>
    cases stack with
    | nil => simp
    | cons f fs =>
      refine ⟨by simp, ?_⟩
      rintro e t h
      cases h
      refine ⟨⟨hs f (List.mem_cons_self ..), fun g hg => hs g (List.mem_cons_of_mem _ hg)⟩,
        .inr ⟨rfl, ?_⟩⟩
      simp only [work, List.map_cons, List.sum_cons]; omega
  case dec d a z n =>
    split
    · refine ⟨by simp, ?_⟩; rintro e t h; cases h
      exact ⟨⟨m.1.1, hs⟩, .inr ⟨rfl, by simp only [work]; omega⟩⟩
    · refine ⟨by simp, ?_⟩; rintro e t h; cases h
      exact ⟨⟨m.2.1, hs⟩, .inr ⟨rfl, by simp only [work]; omega⟩⟩
  case tick n =>
    split
    · simp
    · refine ⟨by simp, ?_⟩; rintro e t h; cases h
      exact ⟨⟨m, hs⟩, .inl (by simp only; omega)⟩
  case call f a d n =>
    refine ⟨by simp, ?_⟩; rintro e t h; cases h
    refine ⟨⟨m.1, ?_⟩, .inr ⟨rfl, ?_⟩⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact m.2.1
      · exact hs g hg
    · simp only [work, List.map_cons, List.sum_cons]; omega
  case panic a => simp
  all_goals
    refine ⟨by simp, ?_⟩; rintro e t h; cases h
    exact ⟨⟨m.1, hs⟩, .inr ⟨rfl, by simp only [work]; omega⟩⟩

/-- Metered programs are defined at every argument and budget, including recursive ones. -/
theorem defined {p : Array Src} {rank : Array Nat} (h : Metered p rank) :
    Source.Defined S.semantics p := by
  have good : ∀ g n s, s.gas = g → work (rankOf rank) s = n → InProgram p s →
      (Lts.ofNext (srcNext p)).Safe s ∧ (Lts.ofNext (srcNext p)).Terminates s := by
    intro g
    induction g using Nat.strongRecOn with
    | ind g outer =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n inner =>
    rintro s rfl rfl inv
    obtain ⟨live, next⟩ := metered_step h inv
    refine Lts.settle_of_next (fun st => live (Lts.ofNext_stuck.mp st)) fun e t a => ?_
    obtain ⟨inv', less | ⟨same, less⟩⟩ := next e t a
    · exact outer _ less _ t rfl rfl inv'
    · exact inner _ less t same rfl inv'
  refine Machine.defined_of_ok ⟨(0, 0)⟩ ⟨rank, h⟩ (fun _ => ⟨(), trivial⟩)
    (fun _ _ _ => ⟨_, rfl⟩) ?_
  rintro i _ s _ rfl
  exact good _ _ _ rfl rfl ⟨h.1, by simp⟩

/-! ## Target -/

/-- Target instructions. -/
inductive Tgt where
  /-- `d := a + b`. -/
  | add (d a b next : Nat)
  /-- Branch on zero. -/
  | jz (a ifZero next : Nat)
  /-- Take `d` from memory and assert `d + 1 = a`. -/
  | dec (d a next : Nat)
  /-- Emit an event. -/
  | emit (a next : Nat)
  /-- Pay one unit of gas or stop. -/
  | tick (next : Nat)
  /-- Assert that memory holds the frame, then enter `f`. -/
  | call (f a d next : Nat)
  /-- Read the frame and continue in the caller. -/
  | ret (a : Nat)
  /-- Abort with data. -/
  | panic (a : Nat)
  /-- `d := a`. -/
  | mov (d a next : Nat)
deriving DecidableEq, Repr

/-- One cell of the prover's memory. -/
structure Cell where
  /-- A hinted value. -/
  value : Nat := 0
  /-- Saved return address. -/
  pc : Nat := 0
  /-- Saved frame pointer. -/
  fp : Nat := 0
  /-- Register for the result. -/
  dst : Nat := 0
  /-- Saved registers. -/
  regs : Vars := []

/-- A target configuration. There is no stack. -/
structure TgtState where
  /-- Position. -/
  pc : Nat
  /-- Registers. -/
  regs : Vars
  /-- Budget left. -/
  gas : Nat
  /-- The cell with the current frame, or 0 in the outermost activation. -/
  fp : Nat
  /-- The next free cell. -/
  clock : Nat

/-- The target machine for one fixed memory. -/
def tgtNext (q : Array Tgt) (mem : Nat → Cell) (s : TgtState) : Next TgtState Nat Outcome :=
  match q[s.pc]? with
  | some (.add d a b n) =>
    .go [] ⟨n, s.regs.set d (s.regs.get a + s.regs.get b), s.gas, s.fp, s.clock + 1⟩
  | some (.jz a z n) =>
    if s.regs.get a = 0 then .go [] ⟨z, s.regs, s.gas, s.fp, s.clock + 1⟩
    else .go [] ⟨n, s.regs, s.gas, s.fp, s.clock + 1⟩
  | some (.dec d a n) =>
    if (mem s.clock).value + 1 = s.regs.get a then
      .go [] ⟨n, s.regs.set d (mem s.clock).value, s.gas, s.fp, s.clock + 1⟩
    else .stuck
  | some (.emit a n) => .go [s.regs.get a] ⟨n, s.regs, s.gas, s.fp, s.clock + 1⟩
  | some (.tick n) =>
    if s.gas = 0 then .done .outOfGas else .go [] ⟨n, s.regs, s.gas - 1, s.fp, s.clock + 1⟩
  | some (.call f a d n) =>
    if (mem s.clock).pc = n ∧ (mem s.clock).fp = s.fp ∧ (mem s.clock).dst = d ∧
        (mem s.clock).regs = s.regs then
      .go [] ⟨f, [s.regs.get a], s.gas, s.clock, s.clock + 1⟩
    else .stuck
  | some (.ret a) =>
    if s.fp = 0 then .done (.ret (s.regs.get a))
    else .go [] ⟨(mem s.fp).pc, (mem s.fp).regs.set (mem s.fp).dst (s.regs.get a), s.gas,
      (mem s.fp).fp, s.clock + 1⟩
  | some (.panic a) => .done (.panic [s.regs.get a])
  | some (.mov d a n) => .go [] ⟨n, s.regs.set d (s.regs.get a), s.gas, s.fp, s.clock + 1⟩
  | none => .stuck

/-- What the reference prover writes at a state. -/
def write (q : Array Tgt) (s : TgtState) : Cell :=
  match q[s.pc]? with
  | some (.dec _ a _) => { value := s.regs.get a - 1 }
  | some (.call _ _ d n) => { pc := n, fp := s.fp, dst := d, regs := s.regs }
  | _ => {}

/-- The initial configuration. -/
def begin (i : Nat × Nat) : TgtState := ⟨0, [i.1], i.2, 0, 1⟩

/-- The reference prover: state and memory after `n` steps. -/
def exec (q : Array Tgt) (i : Nat × Nat) : Nat → TgtState × (Nat → Cell)
  | 0 => (begin i, fun _ => {})
  | n + 1 =>
    let s := (exec q i n).1
    let mem := fun a => if a = s.clock then write q s else (exec q i n).2 a
    (match tgtNext q mem s with | .go _ t => t | _ => { s with clock := s.clock + 1 }, mem)

/-- The memory left by the reference prover. -/
def honest (q : Array Tgt) (i : Nat × Nat) (a : Nat) : Cell := (exec q i a).2 a

theorem next_clock {q mem s e t} (h : tgtNext q mem s = .go e t) : t.clock = s.clock + 1 := by
  unfold tgtNext at h
  repeat' split at h
  all_goals cases h <;> rfl

theorem exec_clock (q i n) : (exec q i n).1.clock = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exec]
    split
    · rename_i h; rw [next_clock h, ih]
    · simp [ih]

theorem next_fp {q mem s e t bound} (h : tgtNext q mem s = .go e t) (hs : s.fp ≤ bound)
    (hm : ∀ a, (mem a).fp ≤ bound) (hc : s.clock ≤ bound) : t.fp ≤ bound := by
  unfold tgtNext at h
  repeat' split at h
  all_goals cases h <;> first | exact hs | exact hc | exact hm _

theorem write_fp (q s) : (write q s).fp ≤ s.fp := by
  unfold write; split <;> simp

theorem exec_fp (q i n) : (exec q i n).1.fp ≤ n ∧ ∀ a, ((exec q i n).2 a).fp ≤ n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | succ n ih =>
    have mem : ∀ a, ((exec q i (n + 1)).2 a).fp ≤ n + 1 := by
      intro a
      simp only [exec]
      split
      · have := write_fp q (exec q i n).1; omega
      · have := ih.2 a; omega
    refine ⟨?_, mem⟩
    have clock := exec_clock q i n
    simp only [exec] at mem ⊢
    split
    · rename_i h; exact next_fp h (by omega) mem (by omega)
    · simp only; omega

theorem exec_memory (q i) {a n} (h : a ≤ n) : (exec q i n).2 a = honest q i a := by
  induction h with
  | refl => rfl
  | @step n h ih =>
    rw [← ih]
    have := exec_clock q i n
    simp only [exec]
    rw [ite_eq_right (by simp only [Nat.le_eq] at h; omega)]

/-- The reference memory holds what was written at each state. -/
theorem honest_write (q i n) :
    honest q i (exec q i n).1.clock = write q (exec q i n).1 := by
  rw [exec_clock]
  have := exec_clock q i n
  simp [honest, exec, this]

theorem next_congr {q mem mem' s} (h : mem s.clock = mem' s.clock) (h' : mem s.fp = mem' s.fp) :
    tgtNext q mem s = tgtNext q mem' s := by unfold tgtNext; rw [h, h']

/-- The reference memory drives the machine through the states of the reference prover. -/
theorem honest_next {q i n e t} (h : tgtNext q (honest q i) (exec q i n).1 = .go e t) :
    t = (exec q i (n + 1)).1 := by
  have clock := exec_clock q i n
  have fp := (exec_fp q i n).1
  have same : tgtNext q (exec q i (n + 1)).2 (exec q i n).1 = .go e t := by
    rw [← h]
    exact next_congr (exec_memory q i (by omega)) (exec_memory q i (by omega))
  simp only [exec] at same ⊢
  rw [same]

/-- Positions named by an instruction exist. -/
def Tgt.InRange (size : Nat) : Tgt → Prop
  | .add _ _ _ n | .dec _ _ n | .emit _ n | .tick n | .mov _ _ n => n < size
  | .jz _ z n => z < size ∧ n < size
  | .call f _ _ n => f < size ∧ n < size
  | .ret _ | .panic _ => True

instance (size) (i : Tgt) : Decidable (i.InRange size) := by
  cases i <;> unfold Tgt.InRange <;> infer_instance

/-- The target level. Every memory is accepted. -/
def T : Machine (Array Tgt) (Nat × Nat) Nat Outcome where
  State := TgtState
  Choice := Nat → Cell
  admissible q := ∀ k : Fin q.size, q[k].InRange q.size
  accepts _ _ _ := True
  honest q i mem := mem = Programs.honest q i
  honest_accepts _ := trivial
  start _ i _ s := s = begin i
  sys q _ mem := .ofNext (tgtNext q mem)

end HairyCairoSpec.Simulation.Programs
