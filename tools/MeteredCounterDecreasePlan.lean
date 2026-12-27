import MeteredCounterDecrease
import MeteredCounterDecreaseWalk
import MeteredCounterUpdateLow

/-! Check the gas-dependent missing-call plans with the same store as
the CPU path. The system arguments span is empty and the reply carries
one or two felts according to the explicit empty-registry gas rule. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Decrease
set_option maxRecDepth 8192

def plan (s : World) (amount g : Nat) :=
  route amount (s.get ownerKey) g (g-5000) (missingLeft (g-5000)) (missingWords (g-5000)).length

variable {caller owner amount budget g : Nat} {s : World}
local notation "query" => invoke caller owner s amount budget
local notation "pathway" => plan s amount g
local notation "out" => missed s g
local notation "payload" => missingWords (g-5000)

private theorem sites :
    visits contract.sites ((pathway).fixture query external228 out).fixture =
      [some (⟨1,17⟩,0),some (⟨1,17⟩,7)] := by rfl

private theorem dataSpan {m : Store} {t : Route} {q : Request} {r : Receipt}
    (read : m.read = t.view q r)
    (lo : m.read ⟨3,15⟩ = some (ptr 32 0))
    (hi : m.read ⟨3,16⟩ = some (ptr 32 r.outcome.words.length))
    (cap : r.outcome.words.length ≤ 4096)
    (valid : ∀ x ∈ r.outcome.words, x < feltModulus) :
    span m 3 15 = some r.outcome.words := by
  apply Buffer.via lo hi _ cap
  refine ⟨rfl,Nat.zero_add _,words_iff.mpr ⟨rfl,?_⟩⟩
  intro j
  apply scalarWord _ (valid _ (List.getElem_mem j.isLt))
  change m.read ⟨32,0+j.val⟩ = _
  simp [read,Route.view,Segments.view,Route.memory,j.isLt]

private theorem payloadSmall : ∀ x ∈ (out).outcome.words, x < feltModulus := by
  simp only [missed,missingWords]
  split <;> simp <;> decide

private theorem transcript (valid : s.get ownerKey < 2^251) (paid : 5000 ≤ g)
    (bound : g < 2^64) : (pathway).Issued query external228 out := by
  intro m read
  unfold plan route at read
  obtain ⟨seen,base⟩ := Update.paidRead read bound paid (valid.trans (by decide))
  have request : CallAt m (g-5000) (s.get ownerKey) := by
    refine ⟨?_,?_,?_,?_,?_,(Nat.sub_le ..).trans_lt bound,valid⟩
    all_goals rw [read]; rfl
  have call : record m (query).ctx 7 =
      some (.contractMiss (g-5000) (s.get ownerKey) delegatedSelector []) := by
    apply request.issue rfl
    · unfold span pointer words; rw [read]; rfl
    · rw [read]; rfl
    · rw [read]; rfl
    · have span := dataSpan read (by rw [read]; rfl)
        (by rw [read]; simp only [missed]; rfl)
        (by simp only [missed,missingWords]; split <;> decide)
        payloadSmall
      simpa only [missed] using span
  rw [sites]
  change Metered.issued m (query).ctx 17 0 _
    [.read g ownerKey (s.get ownerKey),.contractMiss (g-5000) (s.get ownerKey) delegatedSelector []]
  change record m (query).ctx 0 = some (.read g ownerKey (s.get ownerKey)) at seen
  simp [Metered.issued,base,seen,call,Op.size]

private theorem size (x : Nat) : (missingWords (x-5000)).length < 2^64 := by
  unfold missingWords
  split <;> decide

private theorem finite : (pathway).Finite query out := by
  refine ⟨show 86 < 2^64 by decide,show 5 < 2^64 by decide,show 17 < 2^64 by decide,
    show 1 < 2^64 by decide,by simpa only [missed] using size g,show 0 < 2^64 by decide,show 0 < 2^64 by decide,?_,?_⟩
  all_goals
    have cap : (payload).length < 18446744073709551616 := size g
    simp [plan,route,Route.Piece.before,Update.start,Update.paid,continuation,Update.returns,
      Update.resume,Update.pc,Update.meth,Method.row,external228,ptr,word,Value.Valid64,Address.Valid64,cap]

private theorem checks (fits : amount < 2^128) (valid : s.get ownerKey < 2^251)
    (bound : g < 2^64) : ∀ x ∈ (pathway).checks, x < 2^128 := by
  let a := s.get ownerKey
  obtain ⟨hi,_,lo,shift,_⟩ := AddressTest.limbs valid
  intro x hx
  replace hx := Array.mem_toList_iff.mpr hx
  change x ∈ [g,amount,a/AddressTest.unit,a%AddressTest.unit,
    (2^128-AddressTest.unit)+(a%AddressTest.unit)] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact bound.trans (by decide)
  · exact fits
  · exact hi
  · exact lo
  · exact shift

theorem gate (auth : (query).valid external228) (paid : 10000 ≤ budget) :
    admitCall query = .enter external228 (query).gas :=
  admission.mpr ⟨rfl,auth,paid,rfl⟩

private theorem shapeOk (cost : g ≤ budget) :
    shape query external228 out ((pathway).fixture query external228 out) := by
  have eq : shape query external228 out ((pathway).fixture query external228 out) =
      (true && decide ((out).remaining ≤ budget) && true && true && true && true) := by
    unfold plan missed missingWords
    split <;> rfl
  have left : (out).remaining ≤ budget := by
    simp only [missed]
    exact (CallAt.remaining (g-5000)).trans ((Nat.sub_le ..).trans cost)
  rw [eq]
  simp [left]

-- The symbolic 86-cell stack is twice as large as the constructor's
-- largest deployment path. The CPU and journal are checked separately.
set_option maxHeartbeats 800000 in
theorem complete (auth : (query).valid external228)
    (fits : amount < 2^128) (valid : s.get ownerKey < 2^251)
    (paid : 68400 ≤ budget) (gas : g = budget-63400) :
    Metered.check query external228 out ((pathway).fixture query external228 out) := by
  have high : budget < 2^64 := (valid_iff.mp auth).2.2.1
  have bound : g < 2^64 := by omega
  have port : external228.ports = [.rc] := rfl
  have used : (out).used = [5] := rfl
  have last : ((pathway).fixture query external228 out).fixture.final = exitReg (pathway).stack.size := rfl
  have stop : (pathway).stack[(pathway).stack.size-5-1]? = some (ptr 2 5) := rfl
  refine Route.complete ⟨rfl,gate auth (by omega),by decide,port,rfl,rfl,finite,checks fits valid bound,
    stop,?_,last,shapeOk (by omega),Route.input rfl port ?_,Route.output port used last stop ?_,
    ?_,rfl,walked rfl valid bound,transcript valid (by omega) bound⟩
  · exact payloadSmall
  · rw [show (query).gas = 53400+g by change budget-10000 = _; omega]
    rfl
  · simp only [plan,missed]
    rfl
  · simp [invoke,request,missed,close,replay,settle]

#print axioms gate
#print axioms complete
end MeteredCounter.Decrease
