import HairyCairoSpec.Trust.Qualify
import HairyCairoSpec.Trust.OsChain
import HairyCairoSpec.Refine.Recorded
import HairyCairoSpec.Sierra.Libfuncs.Failure

/-! # Checking AddMod and MulMod in the memory of a shared segment

`batch_of_valid` uses a bounded heap. A nonempty field-addressed heap is
never bounded in that sense, since every cell repeats after PRIME. Here the
checker works on a sparse observation below 2^64. The resulting contract
holds in **every** field-addressed memory agreeing with the observations.
This includes the memory of the OS, if that agreement is established.

Check the entire segment once, including the offsets and values in other
segments. Only then restrict the statement to an interval of headers. A
batch started by a call can require equations beyond the returned pointer.

No translation of an AIR or proof of circuit execution is assumed here.
The header and gate checks reuse the executable rules of `Trust.Model`.
-/

namespace HairyCairoSpec.Trust.OsBatch

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit
open HairyCairoSpec.Refine (FieldMemory)

/-- Only the two operations with the seven-cell modular layout. -/
inductive Family where
  /-- Addition modulo the modulus in the header. -/
  | add
  /-- Multiplication modulo the modulus in the header. -/
  | mul

/-- Arithmetic on four little-endian limbs, before taking residues. -/
def Family.op : Family → Nat → Nat → Nat
  | .add => (· + ·)
  | .mul => (· * ·)

/-- Corresponding OS segment. -/
def Family.kind : Family → Kind
  | .add => .addMod
  | .mul => .mulMod

/-- Retain only cells at ordinary relocated addresses. Missing cells stay absent. -/
def observed (image : Heap) : Heap := fun a => if a < 2^64 then image a else none

/-- An admissible completion preserves every observed word and respects field addresses.
There is no requirement to fill a missing cell with a particular value. -/
structure Completion (image H : Heap) : Prop where
  /-- Aliases modulo PRIME denote one cell. -/
  field : FieldMemory H
  /-- All recorded cells agree. -/
  agrees : ∀ a x, observed image a = some x → H a = some x

/-- Full segment check. Each row checks a seven-word header, three offsets and
three four-limb operands. The final pass checks the countdown and continuation.
The extent is given by actual endpoints, so a partial header is refused. -/
def check (k : Family) (image : Heap) (base stop : Nat) : Bool :=
  let n := (stop - base) / 7
  let H := observed image
  decide (base + n * 7 = stop ∧ stop < 2^64) &&
    (List.range n).all (fun i => modCheck k.op H (base + i * 7)) &&
    finalCheck H base n

variable {k : Family} {image H : Heap} {base stop i : Nat}

private theorem bounded (image : Heap) : Bounded (observed image) := by
  intro a h
  simp [observed, Nat.not_lt.mpr h]

/-- Successful checks recover the exact segment extent and the existing model's validity. -/
theorem valid (ok : check k image base stop) :
    base + ((stop-base)/7)*7 = stop ∧ stop < 2^64 ∧
      SegmentValid (modRule k.op) (observed image) base ((stop-base)/7) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, modCheck_iff, finalCheck_iff] at ok
  obtain ⟨⟨⟨last,small⟩,rows⟩,fin⟩ := ok
  exact ⟨last,small,rows,fin⟩

private theorem preserved (c : Completion image H) {a : Nat} {v : Value}
    (cells : (observed image).Cells a v) : H.Cells a v := by
  induction v generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨c.agrees _ _ cells.1,ih cells.2⟩

private theorem relocated (field : FieldMemory H) {a b : Nat} {v : Value}
    (eq : a % PRIME = b % PRIME) (cells : H.Cells a v) : H.Cells b v := by
  induction v generalizing a b with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih ?_ cells.2⟩
    · rw [field b,← eq,← field a]
      exact cells.1
    · rw [Nat.add_mod a, Nat.add_mod b, eq]

private theorem header (c : Completion image H) {p : Felt} {xs : Value}
    (r : Region H p xs) : H.Cells p.val xs := by
  obtain ⟨a,j,_,rfl,cells⟩ := r
  apply relocated c.field _ cells
  rw [Felt.ofInt_natCast,Felt.val_add,Felt.val_ofNat',Nat.mod_mod,Nat.add_mod_mod]

private theorem operand (c : Completion image H) {v o a : Felt} {j : Nat} {x : Value}
    (arg : ModArg (observed image) v o j x) (off : H (o.val + j) = some a) :
    LimbValue H v a x ∧ word x < (2^96)^4 := by
  obtain ⟨a',offset,_,len,cells,small⟩ := arg
  have same := Option.some.inj ((c.agrees _ _ offset).symm.trans off)
  subst a'
  have alignment : (v+a).val = v.val+a.val := by
    match x, len, cells with
    | _ :: _, _, h => exact (bounded image).add_val h.1
  have bound := word_bound small
  rw [len] at bound
  exact ⟨⟨len,alignment.symm ▸ preserved c cells,small⟩,bound⟩


/-- Every addressed gate has three four-limb values from the same completed heap.
The output as well as the inputs is bounded. No canonical residue is assumed. -/
theorem gate (ok : check k image base stop) (c : Completion image H)
    (hi : i < (stop-base)/7) {m : Value} {v start n : Felt}
    (first : ModHeader (observed image) (base+i*7) m v start n)
    {j : Nat} (lt : j < n.val) {r : Row}
    (left : H (start.val+3*j) = some r.left)
    (right : H (start.val+3*j+1) = some r.right)
    (out : H (start.val+3*j+2) = some r.out) :
    i+j < (stop-base)/7 ∧
    ∃ x y z, LimbValue H v r.left x ∧ LimbValue H v r.right y ∧ LimbValue H v r.out z ∧
      word x < (2^96)^4 ∧ word y < (2^96)^4 ∧ word z < (2^96)^4 ∧
      k.op (word x) (word y) % word m = word z % word m := by
  have seg := (valid ok).2.2
  obtain ⟨hj,o,nn,hrow,ho,_⟩ := batch_rows seg hi first rfl j lt
  obtain ⟨p,v',o',n',x,y,z,h,ax,ay,az,eq⟩ :
      ModValid k.op (observed image) (base+(i+j)*7) := seg.1 _ hj
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h.unique hrow
  rw [← ho] at left right out
  obtain ⟨lx,bx⟩ := operand c ax left
  obtain ⟨ly,by'⟩ := operand c ay right
  obtain ⟨lz,bz⟩ := operand c az out
  exact ⟨hj,x,y,z,lx,ly,lz,bx,by',bz,eq⟩

/-- The model's batch implication in a possibly total, field-addressed OS memory.
In particular the caller cannot choose a different modulus, number of rows or
offsets table by pointing to an alias of a checked header. -/
theorem batch (ok : check k image base stop) (c : Completion image H)
    (hi : i < (stop-base)/7) :
    BatchContract k.op H (Chain 7 (Felt.ofNat' base) i) := by
  intro v start m rows lm _ _ lr region cells r mem
  obtain ⟨last,small,seg⟩ := valid ok
  have h := header c region
  rw [row_val (n := (stop-base)/7) (by omega) hi] at h
  obtain ⟨cm,rest⟩ := Heap.cells_append.mp h
  simp only [lm,Heap.Cells] at rest
  obtain ⟨hv,hs,hN,_⟩ := rest
  obtain ⟨p,v',o,n,hh,_⟩ := seg.2 i hi
  have hp : p = m := (preserved c hh.2.1).unique cm (by rw [hh.1,lm])
  have hv' : v' = v := Option.some.inj ((c.agrees _ _ hh.2.2.2.1).symm.trans hv)
  have ho : o = start := Option.some.inj ((c.agrees _ _ hh.2.2.2.2.1).symm.trans hs)
  have hn : n = Felt.ofNat' rows.length :=
    Option.some.inj ((c.agrees _ _ hh.2.2.2.2.2.1).symm.trans hN)
  subst p v' o n
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  have lt : j < (Felt.ofNat' rows.length).val := by
    have := two_pow_251_lt_PRIME
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hj
  obtain ⟨left,right,out⟩ := rows_at cells hj
  obtain ⟨_,x,y,z,lx,ly,lz,_,_,_,eq⟩ :=
    gate (r := rows[j]) ok c hi hh lt left right out
  exact ⟨x,y,z,lx,ly,⟨lz.1,lz.2.1⟩,eq⟩

/-- The `whole` premise for any interval of integral rows of a validated segment.
The checks use the full segment, not just the subinterval. -/
theorem slice (ok : check k image base stop) (c : Completion image H) (F : AirFns)
    {lo hi : Felt} {j : Nat} (start : lo.val = base+j*7) (end_ : hi.val ≤ stop)
    (n : Nat) (fits : lo.val + n * k.kind.width ≤ hi.val) :
    AirContract F k.kind H lo n := by
  have w : k.kind.width = 7 := by cases k <;> rfl
  rw [w] at fits
  obtain ⟨last,small,_⟩ := valid ok
  intro r hr
  have atRow := batch (i := j+r) ok c (by omega)
  have eq : Chain k.kind.width lo r = Chain 7 (Felt.ofNat' base) (j+r) := by
    apply Fin.ext
    rw [w,chain_val (by have := two_pow_64_lt_PRIME; omega)]
    simp only [Chain, Felt.val_add, Felt.val_ofNat']
    have := two_pow_64_lt_PRIME
    rw [Nat.mod_eq_of_lt (a := r*7) (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [eq]
  cases k <;> exact atRow

/-- The exact `whole` premise needed by the OS segment constructor for both families. -/
theorem whole {lo hi : Felt} (ok : check k image lo.val hi.val)
    (c : Completion image H) (F : AirFns) :
    ∀ n, lo.val + n * k.kind.width ≤ hi.val → AirContract F k.kind H lo n :=
  slice (j := 0) (lo := lo) (hi := hi) ok c F rfl (Nat.le_refl _)


/-- A concrete total field heap, parameterized by a fill value for absent addresses. -/
def fill (image : Heap) (missing : Nat → Felt) : Heap :=
  fun a => some ((observed image (a % PRIME)).getD (missing (a % PRIME)))

/-- The completion premise is inhabited, for any choice of missing words. Linking
a particular execution still requires checking that its observations agree. -/
theorem completion (image : Heap) (missing : Nat → Felt) :
    Completion image (fill image missing) := by
  constructor
  · intro a
    simp only [fill,Nat.mod_mod]
  · intro a x assigned
    have lt := Nat.lt_trans ((bounded image).lt assigned) two_pow_64_lt_PRIME
    simp [fill,Nat.mod_eq_of_lt lt,assigned]



/-- Check a full segment and identify a designated header within it. This is
stronger than checking only the seven words at the circuit pointer. -/
def checkAt (k : Family) (image : Heap) (base stop : Nat) (ptr : Felt) : Bool :=
  let j := (ptr.val-base)/7
  decide (base+j*7 = ptr.val ∧ j < (stop-base)/7) && check k image base stop

/-- Recover a batch directly at a Sierra query pointer. -/
theorem at_pointer {ptr : Felt} (ok : checkAt k image base stop ptr)
    (c : Completion image H) : BatchContract k.op H ptr := by
  simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨at_,lt⟩,rows⟩ := ok
  have h := batch rows c lt
  have ptrEq : Chain 7 (Felt.ofNat' base) ((ptr.val-base)/7) = ptr := by
    apply Fin.ext
    rw [chain_val (at_.symm ▸ ptr.isLt)]
    exact at_
  rw [ptrEq] at h
  exact h

/-- The descriptor fixes the tables. A family needs a checked pointer
only when there is a gate of that family. Empty tables produce no row claims. -/
theorem evaluated {l : Layout} {q : Query} {ws : List Value} {a b d e : Nat}
    (c : Completion image H)
    (desc : (descriptor l H).rel 0 [] [q.header])
    (address : q.adds.val + l.words.length < PRIME) (length : l.words.length < 2^96)
    (run : (evaluate l H).rel 0 q.args ws) (small : Small q.m) (modulus : 1 < word q.m)
    (add : 0 < l.adds.length → checkAt .add image a b q.add)
    (mul : 0 < l.muls.length → checkAt .mul image d e q.mul) :
    ws = q.outputs l ∧ H.Cells (q.base l).val [1,0,0,0] ∧
    (∀ t ∈ l.adds, Equation (· + ·) H (q.base l) q.m t.row) ∧
    (∀ t ∈ l.muls, Equation (· * ·) H (q.base l) q.m t.row) := by
  obtain ⟨q',eq,width,⟨_,recs,result⟩ | ⟨bad,_⟩⟩ := run
  case inr => cases bad
  cases Query.args_inj eq
  obtain ⟨one,writes,product⟩ := recs
  obtain ⟨_,_,p,hp,data⟩ := desc
  simp only [Query.header,Layout.header,List.cons.injEq,and_true] at hp
  obtain ⟨rfl,aCount,mPtr,mCount⟩ := hp
  have cap := l.wordCount
  have mulAddr : q.muls.val = q.adds.val + 3*l.adds.length := by
    rw [mPtr,Felt.val_add,Felt.val_ofNat',Nat.mod_eq_of_lt (show 3*l.adds.length < PRIME by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [Layout.words,List.flatMap_append,List.map_append,← rows_words] at data
  obtain ⟨as,ms⟩ := split_cells data
  rw [rows_size,← mulAddr] at ms
  refine ⟨result,one,?_,?_⟩
  · intro t ht
    have pos := List.length_pos_of_mem ht
    have w := writes pos
    rw [aCount] at w
    exact at_pointer (add pos) c _ q.adds _ (l.adds.map Triple.row) width small modulus
      (by rw [List.length_map]; omega) (by rw [List.length_map]; exact w) as _ (List.mem_map_of_mem ht)
  · intro t ht
    rw [mCount] at product
    exact at_pointer (mul (List.length_pos_of_mem ht)) c _ q.muls _ (l.muls.map Triple.row)
      width small modulus (by rw [List.length_map]; omega) (by rw [List.length_map]; exact product)
      ms _ (List.mem_map_of_mem ht)

/-- The failure relation uses a separate MulMod header after the completed
gates. Its address must itself be in the checked segment. Other range and
Sierra premises remain explicit. -/
theorem failed {l : Layout} {q : Query} {actual r rc : Felt} {token : Value}
    (c : Completion image H)
    (desc : (descriptor l H).rel 0 [] [q.header])
    (address : q.adds.val + l.words.length < PRIME) (length : l.words.length < 2^96)
    (run : (evaluate l H).rel 1 q.args (q.failure l actual))
    (verified : (failure H).rel 0 (q.asFailure l actual rc).args
      ((q.asFailure l actual rc).outputs token))
    (lo : Contract96 H (rc + Felt.ofInt 4)) (hi : Contract96 H (rc + Felt.ofInt 5))
    (strict : Strict H r 4 token) (range : Contract96 H r)
    (small : Small q.m) (modulus : 1 < word q.m)
    (mul : checkAt .mul image base stop (q.mul + actual * Felt.ofInt 7)) :
    ∃ (lt : actual.val < l.muls.length) (ys : Value),
      l.muls[actual.val].row.out = 0 ∧ LimbValue H (q.base l) l.muls[actual.val].row.right ys ∧
      ¬∃ z, (word ys * z) % word q.m = 1 :=
  failed_gate desc address length run verified lo hi strict range small modulus (at_pointer mul c)

end HairyCairoSpec.Trust.OsBatch
