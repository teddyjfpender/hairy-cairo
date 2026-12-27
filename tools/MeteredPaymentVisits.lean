import MeteredPaymentRecords

/-! Joins the exact hint-site projection to the proved replies, including
discarded operations. A missing, duplicated or relocated site fails this
check even if the arithmetic code is unchanged. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


abbrev Places := List (Option (Address × Nat))

def Path.places (p : Path) : Places :=
  if p = .init then [some (⟨1,2⟩,0),some (⟨1,2⟩,7),some (⟨1,2⟩,14)]
  else if p = .balances then [some (⟨1,12⟩,0),some (⟨1,12⟩,7),some (⟨1,12⟩,14)]
  else
    ([0,5,12,19,26,33,40,47,55].take p.count).map fun i => some (⟨1,17⟩,i)

def sightings (cls : Class) (p : Path) : Places :=
  ((initial p.entry :: p.rows).dropLast.flatMap fun r =>
    ((cls.sites.filter fun s => r.pc.segment == 0 && s.pc == r.pc.offset).map (Site.atStep r)))

variable {p : Path} {cls : Class} {m : Store} {x : Data}

theorem seen (s : World) (limit : Nat) (found : sightings cls p = p.places) :
    visits cls.sites (witness p cls s x limit).fixture = p.places := by
  change (initial p.entry :: p.rows.toArray.toList).dropLast.flatMap _ = _
  rw [List.toList_toArray]
  exact found

private theorem deploy {ctx : Context} (ok : Ready .init x)
    (view : m.read = read (tape .init cls) x) :
    Metered.issued m ctx 21 0 Path.init.places (Path.init.ops x) := by
  have pointerAt : pointer m ⟨1,2⟩ = some ⟨3,0⟩ := by unfold pointer; rw [view]; rfl
  obtain ⟨a,b,c⟩ := creates (ctx := ctx) ok view
  simp [Path.places,Path.ops,Metered.issued,pointerAt,Op.size,a,b,c]

private theorem getter {ctx : Context} (ok : Ready .balances x)
    (view : m.read = read (tape .balances cls) x) :
    Metered.issued m ctx 21 0 Path.balances.places (Path.balances.ops x) := by
  have pointerAt : pointer m ⟨1,12⟩ = some ⟨3,0⟩ := by unfold pointer; rw [view]; rfl
  obtain ⟨a,b,c⟩ := readings (ctx := ctx) ok view
  simp [Path.places,Path.ops,Metered.issued,pointerAt,Op.size,a,b,c]

private theorem send (entered : p ≠ .init) (sent : p ≠ .balances) (ok : Ready p x)
    (view : m.read = read (tape p cls) x) :
    Metered.issued m (p.ctx x) p.stop 0 p.places (p.ops x) := by
  have pointerAt : pointer m ⟨1,17⟩ = some ⟨3,0⟩ := by
    unfold pointer
    rw [view]
    cases p <;> first | contradiction | rfl
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := replies ok entered sent view
  cases p <;> first | contradiction | skip
  all_goals simp only [Path.count] at c d e f g h i
  all_goals simp [Path.places,Path.ops,Path.count,Path.stop,Metered.issued,pointerAt,Op.size,
    a,b,c,d,e,f,g,h,i]

theorem visits_ok (ok : Ready p x) (view : m.read = read (tape p cls) x) :
    Metered.issued m (p.ctx x) p.stop 0 p.places (p.ops x) := by
  by_cases h : p = .init
  · subst p
    exact deploy ok view
  · by_cases b : p = .balances
    · subst p
      exact getter ok view
    · exact send h b ok view

#print axioms seen
#print axioms visits_ok
end MeteredPayment.Progress
