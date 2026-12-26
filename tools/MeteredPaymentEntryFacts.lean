import MeteredPaymentRoutes

/-! Any successful execution of either remaining Payment entry must expose
these operand bindings. As with transfer_from, hint values and the complete
private memory are arbitrary. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredTrace MeteredPrice HairyCairoSpec.Host.Payment
open MeteredPayment.Progress

namespace MeteredPayment.Entries
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def getter : Entry :=
  ⟨.external,1065622543624526936256554561967983185612257046533136611876836524258158810564,
   116,[.rc]⟩

def createArgs : List Fact :=
  [.load 10 3 0,.plus 16 3 1,.load 19 16 0,.plus 21 16 1,.load 24 21 0,
   .plus 47 2 21,.copy 49 44,.copy 50 44]

def createTypes : List Fact :=
  [.scale 13 11 limb,.sum 10 13 12,.load 11 0 1,.load 12 0 2,.plus 14 12 bias,
   .load 14 0 3,.load 19 0 4,.load 24 0 5]

def createGoal : Flow.Goal :=
  ⟨51, createArgs ++ (createTypes ++
    (storageAt 2 true 0 31 30 32 10 layout.spender ++
    (storageAt 2 true 7 36 35 37 19 layout.payer ++
     storageAt 2 true 14 41 40 42 24 layout.grant))),[],[]⟩

def readSlots : List Fact :=
  [.plus 10 0 1,.copy 12 2,.load 19 10 0,.load 26 10 1,.load 33 10 2,
   .plus 50 12 21,.copy 58 50]

def output : List Fact :=
  [.copy 52 19,.copy 53 26,.copy 54 33,.load 52 55 0,.load 53 55 1,.load 54 55 2,
   .copy 60 55,.plus 61 55 3]

def getGoal : Flow.Goal :=
  ⟨62, readSlots ++ (output ++
    (storageAt 12 false 0 17 16 18 19 layout.payer ++
    (storageAt 12 false 7 24 23 25 26 layout.recipient ++
     storageAt 12 false 14 31 30 32 33 layout.grant))),[],[]⟩

def checked (cls : Class) (e : Entry) (g : Flow.Goal) :=
  (Flow.prove cls g 256 e.offset 7 7 [] []).isSome

def covered (cls : Class) :=
  decide (getter ∈ cls.entries ∧ constructorEntry ∈ cls.entries) &&
    checked cls constructorEntry createGoal && checked cls getter getGoal

variable {q : Request} {e : Entry} {r : Receipt} {w : Witness} {m : Store}

theorem path {g : Flow.Goal} (c : Certified q e r w m) (ports : e.ports = [.rc])
    (ok : checked q.cls e g) (success : r.outcome.panic = false) :
    g.Valid m w.fixture.final.ap := by
  have tag := c.tag
  rw [success] at tag
  have walk : MeteredExit.At m w.fixture.final.ap e.offset 7 7 := by
    have start : initial e = reg e.offset 7 7 := by simp [initial,reg,ports]
    unfold MeteredExit.At
    rw [← start]
    exact ⟨_,_,_,rfl,rfl,c.execution.steps,rfl⟩
  have proof : Flow.Bound q.cls g e.offset 7 7 [] [] := ((Flow.prove q.cls g 256 e.offset 7 7 [] []).get ok).down
  exact proof (program ⟨q,rfl,c⟩) (slot_eq tag)
    ⟨inputFor c ports 5 _ rfl,inputFor c ports 6 _ rfl⟩ (by simp [All]) walk

theorem stop21 (sys : Execution.Base.ValueSum (ptr 3 0) (word 21) (ptr 3 r.stop)) :
    r.stop = 21 := by
  obtain ⟨a,off,equal⟩ := sys
  have same := congrArg Address.offset (Value.relocatable.inj equal)
  rw [← off.2.2] at same
  exact same

theorem small (a : Small) : a.val < feltModulus := a.isLt.trans (by decide)

#print axioms path
#print axioms stop21
#print axioms small
end MeteredPayment.Entries
