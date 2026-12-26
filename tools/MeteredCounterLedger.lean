import MeteredCounterFailure

/-! The counter methods read an append-only transcript over a single
system memory. A private trace cannot supply a syscall response without
a corresponding journal row, or hide a suffix after the actual stop. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter

/-- The public operation prefix already forced by an arbitrary CPU walk. -/
structure Journal (m : Store) (ctx : Context) (r : Receipt)
    (atOffset : Nat) (prior : List Op) : Prop where
  rest : ∃ sites ops, r.ops = prior ++ ops ∧ Transcript m ctx r.stop atOffset sites ops
  bound : ∀ i v, m.read ⟨3,i⟩ = some v → i < r.stop

namespace Journal

variable {m : Store} {q : Request} {e : Entry} {r : Receipt} {w : Witness}
variable {ctx : Context} {i : Nat} {prior : List Op}

/-- The public checker establishes this fact for the exact witness store. -/
theorem start (ok : frame q e r w) (cert : Certified q e r w m) :
    Journal m q.ctx r 0 [] := by
  refine ⟨⟨_,_,rfl,cert.journal⟩,?_⟩
  intro i v cell
  obtain ⟨mem,cpu,extra⟩ := checkWith_sound (Bool.and_eq_true_iff.mp ok).2
  have found : mem.read ⟨3,i⟩ = some v :=
    (cpu.witness _ _).mpr ((cert.execution.witness _ _).mp cell)
  simp only [boundary,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at extra
  have active := extra.1.1.2 _ (Store.mem_bindings_iff.mpr found)
  simpa using active.2

/-- Consuming a syscall constrains its checked response at the exact
cursor. The aligned pointer and visits were checked by the VM as well. -/
theorem next (h : Journal m ctx r i prior) {v : Value} (cell : m.read ⟨3,i⟩ = some v) :
    ∃ op, record m ctx i = some op ∧ Journal m ctx r (i+op.size) (prior ++ [op]) := by
  obtain ⟨sites,ops,eq,trace⟩ := h.rest
  have inside := h.bound _ _ cell
  cases trace with
  | nil => exact False.elim (by omega)
  | @cons j _ _ sites op rest _ _ _ rec tail =>
    exact ⟨op,rec,⟨sites,rest,by simpa using eq,tail⟩,h.bound⟩

/-- Only the empty unconsumed suffix fits a stop equal to the cursor. -/
theorem doneAt (h : Journal m ctx r i prior) (stop : r.stop = i) : r.ops = prior := by
  obtain ⟨sites,ops,eq,trace⟩ := h.rest
  have sum {k sites ops} (t : Transcript m ctx r.stop k sites ops) :
      k + (ops.map Op.size).sum = r.stop := by
    induction t with
    | nil => simp
    | cons _ _ _ _ ih => simpa [Nat.add_assoc] using ih
  have size := sum trace
  cases ops with
  | nil => simpa using eq
  | cons a xs =>
    have pos : 0 < a.size := by cases a <;> simp [Op.size]; split <;> decide
    simp only [List.map_cons,List.sum_cons] at size
    omega

/-- The attempted operations really are a prefix. This is enough to
recover a successful read from the caller's world. -/
theorem acceptedPrefix (h : Journal m ctx r i prior) : ∃ rest, r.ops = prior ++ rest := by
  obtain ⟨_,rest,eq,_⟩ := h.rest
  exact ⟨rest,eq⟩

/-- An initial storage read must agree with the prestate, including on
a panic trace which later discards writes. -/
theorem readValue {g k v : Nat} (h : Journal m q.ctx r i [.read g k v])
    (cert : Certified q e r w m) : q.before.get k = v := by
  obtain ⟨_,ops⟩ := h.acceptedPrefix
  have closeOk := cert.applied
  by_contra ne
  simp [ops,close,replay,ne] at closeOk

#print axioms start
#print axioms next
#print axioms doneAt
#print axioms acceptedPrefix
#print axioms readValue
end Journal

/-- A bounded one-segment span in this memory. Both indices may alias
other checked cells. The content and length must agree regardless. -/
structure Buffer (m : Store) (a b : Address) (vs : List Nat) : Prop where
  same : a.segment = b.segment
  size : a.offset + vs.length = b.offset
  contents : words m a.segment a.offset vs.length = some vs

namespace Buffer
variable {m : Store} {lo hi : Address} {vs : List Nat} {segment : Int} {i : Nat}

theorem readPointer {u a} (h : pointer m u = some a) : m.read u = some (.relocatable a) := by
  cases eq : m.read u with
  | none => simp [pointer,eq] at h
  | some x => cases x <;> simp [pointer,eq] at h; rw [h]

theorem of_span (ok : span m segment i = some vs) :
    ∃ a b, m.read ⟨segment,i⟩ = some (.relocatable a) ∧
      m.read ⟨segment,i+1⟩ = some (.relocatable b) ∧ Buffer m a b vs := by
  obtain ⟨a,hlo,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,hhi,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,valid,values⟩ := Option.bind_eq_some_iff.mp rest
  simp at valid
  have count := (words_iff.mp values).1
  refine ⟨a,b,readPointer hlo,readPointer hhi,valid.1.1,?_,?_⟩
  · rw [count,Nat.add_sub_of_le valid.1.2]
  · rw [count]; exact values

theorem via {x y : Address} (left : m.read ⟨segment,i⟩ = some (.relocatable x))
    (right : m.read ⟨segment,i+1⟩ = some (.relocatable y)) (data : Buffer m x y vs)
    (bound : vs.length ≤ 4096) : span m segment i = some vs := by
  have same := data.same
  have le : x.offset ≤ y.offset := data.size ▸ Nat.le_add_right ..
  have count : y.offset-x.offset = vs.length := by rw [← data.size]; omega
  have cap : y.offset ≤ 4096 + x.offset := by omega
  simp [span,pointer,left,right,← same,le,count,cap,data.contents]

theorem empty (m : Store) (x : Address) : Buffer m x x [] := ⟨rfl,rfl,rfl⟩

theorem singleton {v : Nat} (cell : m.read lo = some (word v)) (bound : v < feltModulus) :
    Buffer m lo ⟨lo.segment,lo.offset+1⟩ [v] := by
  refine ⟨rfl,rfl,?_⟩
  simp [words,scalarWord cell bound]

theorem payload {q : Request} {e : Entry} {r : Receipt} {w : Witness}
    (cert : Certified q e r w m) (data : Buffer m w.lo w.hi vs) :
    r.outcome.words = vs := by
  have count : r.outcome.words.length = vs.length :=
    Nat.add_left_cancel (cert.span.2.trans data.size.symm)
  have observed : words m w.lo.segment w.lo.offset r.outcome.words.length =
      some r.outcome.words := words_iff.mpr ⟨rfl,cert.payload⟩
  rw [count,data.contents] at observed
  exact (Option.some.inj observed).symm

#print axioms readPointer
#print axioms of_span
#print axioms via
#print axioms empty
#print axioms singleton
#print axioms payload
end Buffer
end MeteredCounter
