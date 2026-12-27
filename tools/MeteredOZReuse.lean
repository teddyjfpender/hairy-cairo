import MeteredOZSpendHistory

/-! Move a checked token execution to another sparse world. The private
execution stays fixed. Recompute the full poststate instead of replacing
any read or supplying an expected business outcome. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredOZ.Reuse

abbrev Table := MeteredHistory.Table

/-- Read requests before the first write to their key depend on the
incoming state. A failed storage request consumes no incoming value. -/
def reads : List Op → List Nat
  | [] => []
  | .read _ k _ :: tail => k :: reads tail
  | .write _ k _ :: tail => (reads tail).filter (· != k)
  | _ :: tail => reads tail

def Same (s t : World) (ks : List Nat) := ∀ k ∈ ks, s.get k = t.get k

def Valid (t : World) := t.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)

variable {k : Nat} {s t u : World} {ks : List Nat} {ops : List Op} {q : Request} {r : Receipt}
  {table : Table} {w : Witness} {e : Entry}

theorem same_cons : Same s t (k :: ks) ↔ s.get k = t.get k ∧ Same s t ks := by
  simp [Same]

theorem same_write (v : Nat) :
    Same {s with cells := (k,v)::s.cells} {t with cells := (k,v)::t.cells} ks ↔
    Same s t (ks.filter (· != k)) := by
  constructor
  · intro ok j mem
    obtain ⟨inKs,ne⟩ := List.mem_filter.mp mem
    have h : (j == k) = false := by simpa using ne
    simpa [World.get,List.lookup,h] using ok j inKs
  · intro ok j mem
    by_cases eq : j = k
    · simp [eq,World.get]
    have h : (j == k) = false := by simpa using eq
    simpa [World.get,List.lookup,h] using ok j (List.mem_filter.mpr ⟨mem,by simpa using eq⟩)

/-- Necessary as well as sufficient. Later overwrites cannot hide
staleness of earlier reads. Events never constrain the input log. -/
theorem replay_iff (h : replay s ops = some u) :
    (∃ v, replay t ops = some v) ↔ Same s t (reads ops) := by
  induction ops generalizing s t with
  | nil => simp [Same,reads,replay]
  | cons op tail ih =>
    cases op with
    | read g k x =>
      rw [replay] at h ⊢
      split at h
      · rename_i live
        rw [reads,same_cons,live]
        split
        · rename_i changed
          rw [changed,eq_self,true_and]
          exact ih h
        · rename_i changed
          simp [Ne.symm changed]
      · contradiction
    | write g k x =>
      rw [replay] at h ⊢
      rw [reads,← same_write x]
      exact ih h
    | emit g keys data =>
      rw [replay] at h ⊢
      exact ih (s := {s with events := s.events ++ [(keys,data)]})
        (t := {t with events := t.events ++ [(keys,data)]}) h
    | info | invoke | libraryMiss | contractMiss | storageFailure | eventFailure =>
      exact ih h

theorem typed (original : MeteredABI.accepts table q e r w) : Valid q.before := by
  obtain ⟨_,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp original).2
  exact (Bool.and_eq_true_iff.mp cert.valid).2

/-- For a replacement world with valid cells, the sole remaining check
is on the attempted operations and the committed state. -/
theorem same_execution (original : MeteredABI.accepts table q e r w) (valid : Valid t) :
    MeteredABI.accepts table {q with before := t} e {r with after := u} w ↔
    close t r.ops r.outcome = some u := by
  simp only [MeteredABI.accepts,frame,Bool.and_eq_true,decide_eq_true_eq] at original ⊢
  obtain ⟨tableOk,⟨⟨admitted,shapeOk⟩,_⟩,verified⟩ := original
  obtain ⟨rows,ready,charge,gas⟩ := admission.mp admitted
  simp only [Request.valid,Bool.and_eq_true] at ready
  exact ⟨fun accepted => accepted.2.1.2,fun current => ⟨tableOk,⟨⟨admission.mpr
    ⟨rows,Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.and_eq_true] using ready.1,valid⟩,
      charge,gas⟩,shapeOk⟩,current⟩,verified⟩⟩

/-- A valid changed state can use this very trace, calldata, context,
gas, result status and journal exactly when every initial read still agrees. -/
theorem frame_iff (original : MeteredABI.accepts table q e r w) (valid : Valid t) :
    (∃ u, MeteredABI.accepts table {q with before := t} e {r with after := u} w) ↔
    Same q.before t (reads r.ops) := by
  obtain ⟨_,cert⟩ := frame_sound (Bool.and_eq_true_iff.mp original).2
  obtain ⟨u,replayed,_⟩ := Option.map_eq_some_iff.mp cert.applied
  rw [← replay_iff replayed]
  constructor
  · rintro ⟨after,ok⟩
    obtain ⟨_,now,_⟩ := Option.map_eq_some_iff.mp ((same_execution original valid).mp ok)
    exact ⟨_,now⟩
  · rintro ⟨_,done⟩
    exact ⟨_,(same_execution original valid).mpr (by rw [close,done]; rfl)⟩

#print axioms replay_iff
#print axioms same_execution
#print axioms frame_iff
end MeteredOZ.Reuse
