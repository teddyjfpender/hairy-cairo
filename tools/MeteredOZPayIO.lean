import MeteredOZPayReceipt

/-! Public inputs and outputs of the checked call, including the program
footer, segmented stack, exact low-limb calldata and return span. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered CairoVM.Trace
open MeteredPayment.Progress MeteredOZ.Spend

namespace MeteredOZ.Pay.Plan
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def fixedCells (t : Tape) (bs : Array Binding) :=
  bs.all fun b => decide (t b.address = some (.fixed b.value))

def initialCells (p : Plan) :=
  block 1 0 #[ptr 8 0,ptr 2 0,word 990000,ptr 3 0,ptr 4 0,
    ptr 4 (if p.b.route.direct then 3 else 4),ptr 1 0,ptr 5 0]

def finalCells (p : Plan) :=
  block 1 (p.top-5-2) #[.relocatable p.hashPort.stop,.relocatable p.rcPort.stop] ++
  block 1 (p.top-5) #[word p.b.remaining,ptr 3 p.stop,word p.answer.panic.toNat,
    ptr p.resultSeg 0,ptr p.resultSeg 1] ++
  block p.resultSeg 0 #[word p.b.route.answer]

def io (p : Plan) (cls : Class) :=
  fixedCells (p.tape cls) p.initialCells && fixedCells (p.tape cls) p.finalCells &&
    decide (p.tape cls ⟨p.resultSeg,0⟩ = some (k p.b.route.answer))

variable {p : Plan} {x : Data} {cls : Class} {m : Store} {s : World} {limit : Nat}
local notation "q" => p.request cls s x limit
local notation "r" => p.receipt s x
local notation "w" => p.witness cls s x limit

private theorem fixed_ok {bs : Array Binding} {t : Tape} (ok : fixedCells t bs)
    (view : m.read = MeteredPayment.Progress.read t x) : publicMatches m bs := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro b hb
  simp only [beq_iff_eq]
  exact atCell view (of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp ok b hb))

theorem program (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) (c : Statement)
    (origin : c.programBase = ⟨0,0⟩) (prog : c.program = image cls) :
    c.codeMatches m := by
  have all : ∀ i : Fin c.program.size, m.read (c.programAddress i) = some (.felt c.program[i]) := by
    rw [prog]
    rintro ⟨i,hi⟩
    simp [Statement.programAddress,origin,view,MeteredPayment.Progress.read,tape,segment,base,
      Array.getElem?_push,Nat.ne_of_lt hi,hi,Cell.eval]
  simpa [Statement.codeMatches,Nat.all_eq_finRange_all,List.all_eq_true,List.finRange,
    List.mem_ofFn] using all

theorem input (ok : p.io cls) (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    publicMatches m (inputs q p.b.route.entry) := by
  have first := fixed_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 view
  have foot : m.read ⟨0,cls.code.size+1⟩ = some (ptr 6 0) := by
    have footSize : (image cls).size = cls.code.size + 1 := by simp [image]
    simp only [view,MeteredPayment.Progress.read,tape,base,segment,↓reduceIte,
      show (0 : Int) ≠ 32 from by decide,Nat.zero_le,Nat.sub_zero,Array.getElem?_push,
      Array.size_map,footSize]
    rfl
  have count : (q).args.size = if p.b.route.direct then 3 else 4 := by
    change (p.args x).size = _
    unfold args; split <;> rfl
  have gas : (q).gas = 990000 := by change 1000000-10000 = 990000; decide
  unfold publicMatches inputs
  rw [order,count,gas]
  simp only [Array.all_append,Bool.and_eq_true]
  refine ⟨⟨⟨⟨first,?_⟩,rfl⟩,?_⟩,?_⟩
  · change publicMatches m (block 4 0 ((p.args x).map Value.felt))
    have eq : (p.segment cls 4).map (Cell.eval x) = (p.args x).map Value.felt := by
      unfold segment args
      cases p.b.route.direct <;> rfl
    rw [← eq]
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro b hb
    simp only [block,Array.mem_mapIdx,Array.size_map,Array.getElem_map] at hb
    obtain ⟨i,hi,rfl⟩ := hb
    simp [view,MeteredPayment.Progress.read,tape,base,hi]
  · change publicMatches m #[⟨⟨0,cls.code.size+1⟩,ptr 6 0⟩]
    unfold publicMatches
    rw [Array.all_eq_true_iff_forall_mem]
    intro b hb
    simp only [Array.mem_singleton] at hb
    subst b
    exact beq_iff_eq.mpr foot
  · rw [view]; rfl

theorem output (ok : p.io cls) (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    publicMatches m (outputs p.b.route.entry r w) := by
  have last := fixed_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 view
  unfold outputs
  simp only [height,bindings,order,stop_eq]
  exact last

theorem returned (ok : p.io cls) (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    words m p.resultSeg 0 1 = some [p.b.route.answer] := by
  have cell := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have small : p.b.route.answer < feltModulus := by
    unfold Route.answer; split_ifs <;> decide
  have found : scalar m ⟨p.resultSeg,0⟩ = some p.b.route.answer :=
    numeric (atCell view cell) small
  simp [words,found]

theorem ports (fit : Fits p.b x) (rc : p.rangeCheck cls) (ped : p.hashesCheck cls)
    (view : m.read = MeteredPayment.Progress.read (p.tape cls) x) :
    let c := statement q p.b.route.entry r w
    Builtin.validateAll (c.builtins.map Prod.snd) m := by
  simp only [statement,height,bindings,order]
  rw [Builtin.validateAll_iff]
  change ([8,2] : List Nat).Nodup ∧ ∀ z ∈ [p.hashPort,p.rcPort], z.Valid m.read
  refine ⟨by decide,?_⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact hashes_ok ped view
  exact range_ok fit rc view

#print axioms program
#print axioms input
#print axioms output
#print axioms returned
#print axioms ports
end MeteredOZ.Pay.Plan
