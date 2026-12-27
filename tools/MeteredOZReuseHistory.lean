import MeteredOZReusePayment

/-! Reissue a history without changing its execution witnesses. A panic
contributes attempted reads to the required state but never removes an
incoming dependency of a later call. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredHistory

namespace MeteredOZ.Reuse

def changed (a : Action) (u : World) : Action :=
  {a with result := {a.result with after := u}}

def issue (s : World) : List Action → Option (List Action × World)
  | [] => some ([],s)
  | a :: rest => do
    let u ← close s a.result.ops a.result.outcome
    let (tail,last) ← issue u rest
    return (changed a u :: tail,last)

def writes (a : Action) := ((committed a).filterMap write).reverse

def removeWrites : List (Nat × Nat) → List Nat → List Nat
  | [], ks => ks
  | (k,_) :: tail, ks => removeWrites tail (ks.filter (· != k))

def needed : List Action → List Nat
  | [] => []
  | a :: tail => reads a.result.ops ++ removeWrites (writes a) (needed tail)

variable {cls : Class} {table : Table} {owner : Nat} {s t u v : World} {a : Action}
  {as : List Action} {ks : List Nat} {ws : List (Nat × Nat)}

theorem same_append {xs ys : List Nat} : Same s t (xs ++ ys) ↔ Same s t xs ∧ Same s t ys := by
  simp [Same,List.mem_append,or_imp,forall_and]

theorem overlay (left : u.cells = ws ++ s.cells) (right : v.cells = ws ++ t.cells) :
    Same u v ks ↔ Same s t (removeWrites ws ks) := by
  have eq : Same u v ks ↔ Same {s with cells := ws ++ s.cells}
      {t with cells := ws ++ t.cells} ks := by simp [Same,World.get,left,right]
  rw [eq]
  clear eq left right
  induction ws generalizing ks with
  | nil => simp [removeWrites]
  | cons x rest ih =>
    obtain ⟨k,value⟩ := x
    exact (same_write (k := k) (s := {s with cells := rest ++ s.cells})
      (t := {t with cells := rest ++ t.cells}) value).trans ih

theorem committed_cells (ok : one cls table owner s a) :
    a.result.after.cells = writes a ++ s.cells := by
  have tested : run cls table owner s [a] = some a.result.after := by simp [run,ok]
  simpa [writes] using (settlement tested).1

theorem remains_valid (valid : Valid t) (admitted : Valid u)
    (left : u.cells = ws ++ s.cells) (right : v.cells = ws ++ t.cells) : Valid v := by
  simp only [Valid,left,right,List.all_append,Bool.and_eq_true] at admitted ⊢
  exact ⟨admitted.1,valid⟩

theorem typed_start (accepted : run cls table owner s as = some u) (ne : as ≠ []) : Valid s := by
  cases as with
  | nil => contradiction
  | cons a tail =>
    rw [run] at accepted
    split at accepted
    · rename_i checked
      exact typed (Bool.and_eq_true_iff.mp checked).2
    · contradiction

theorem one_iff (original : one cls table owner s a) (valid : Valid t) :
    one cls table owner t (changed a v) ↔ close t a.result.ops a.result.outcome = some v := by
  obtain ⟨noEdges,orig⟩ := Bool.and_eq_true_iff.mp original
  rw [one,Bool.and_eq_true]
  exact and_iff_right noEdges |>.trans (same_execution orig valid)

theorem one_possible (original : one cls table owner s a) (valid : Valid t) :
    (∃ v, close t a.result.ops a.result.outcome = some v) ↔ Same s t (reads a.result.ops) := by
  have h := frame_iff (Bool.and_eq_true_iff.mp original).2 valid
  simp only [same_execution (Bool.and_eq_true_iff.mp original).2 valid] at h
  exact h

/-- Exact compatibility of the original trace list with a new world.
Both directions include the metered history checker, not just journal replay. -/
theorem history_iff (original : run cls table owner s as = some u) (valid : as ≠ [] → Valid t) :
    (∃ bs v, issue t as = some (bs,v) ∧ run cls table owner t bs = some v) ↔
    Same s t (needed as) := by
  induction as generalizing s t with
  | nil => simp [Same,needed,issue,run]
  | cons a tail ih =>
    have typedNew := valid (by simp)
    rw [run] at original
    split at original
    · rename_i previous
      have headCells := committed_cells previous
      have tailOK (v : World) (res : close t a.result.ops a.result.outcome = some v) :
          (∃ bs last, issue v tail = some (bs,last) ∧ run cls table owner v bs = some last) ↔
          Same s t (removeWrites (writes a) (needed tail)) := by
        have replayed := (one_iff previous typedNew).mpr res
        have newCells : v.cells = writes a ++ t.cells := committed_cells replayed
        rw [← overlay headCells newCells]
        exact ih original (fun ne => remains_valid typedNew (typed_start original ne) headCells newCells)
      rw [needed,same_append,← one_possible previous typedNew]
      constructor
      · rintro ⟨bs,last,q,verified⟩
        obtain ⟨v,first,left⟩ := Option.bind_eq_some_iff.mp q
        obtain ⟨⟨ys,next⟩,rest,res⟩ := Option.bind_eq_some_iff.mp left
        change some (changed a v :: ys,next) = some (bs,last) at res
        cases res
        have checked := (one_iff previous typedNew).mpr first
        rw [run,if_pos checked] at verified
        exact ⟨⟨v,first⟩,(tailOK v first).mp ⟨ys,_,rest,verified⟩⟩
      · rintro ⟨⟨v,first⟩,eq⟩
        obtain ⟨bs,last,rest,verified⟩ := (tailOK v first).mpr eq
        have checked := (one_iff previous typedNew).mpr first
        exact ⟨changed a v :: bs,last,by simp [issue,first,rest],by rwa [run,if_pos checked]⟩
    · contradiction

#print axioms overlay
#print axioms committed_cells
#print axioms one_iff
#print axioms history_iff
end MeteredOZ.Reuse
