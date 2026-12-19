import HairyCairoSpec.Refine.ChargedNetworkSteps

/-! # Strict allocation, initialization and disposal

All controls are part of the same flow proof as ordinary instructions.
In particular the proof does not assign any meaning to the initial slot
contents, even when an uninitialized local survives a recursive call.
-/

namespace HairyCairoSpec.Refine.Charged.Network

open Sierra TypedFlow OutcomeSteps

variable {P : Nat → Option PStmt} {s : Signature} {book : List Signature}
  {i g x y z id : Nat} {d : Int} {T : Env Ty}

/-- The evaluator chooses zero. Its result is proved unchanged when
Sierra chooses any other element of the field. -/
def Flow.alloc (hp : Next P i (allocLocal 1) [] [x]) (free : g ∉ [x])
    (tail : Flow P book s (i+1) ((T.drop []).set x (slot id)) g d) :
    Flow P book s i T g d where
  run call V := tail.run call ((V.drop []).set x [0])
  blind := fun call _ _ same => tail.blind call (Agree.alloc (same.drop []))
  valid := by
    intro n call prev start V state cap
    have step (a : Felt) := tail.valid prev
      ((state.drop (args := []) (by simp)).ordinary free
        (show Typed [slot id] [[a]] from .cons (slot_any a) .nil)) cap
    refine ⟨(step 0).1,allocation hp ?_⟩
    intro a
    rw [tail.blind call (Agree.alloc (id := id) (x := x) (w := [a])
      (Agree.refl (T := T.drop []) (V := V.drop [])))]
    exact (step a).2

/-- A slot may be discarded on any path that no longer needs it. -/
def Flow.discard (hp : Next P i dropValue [x] []) (localTy : T.find? x = some (slot id))
    (free : g ∉ [x]) (tail : Flow P book s (i+1) (T.drop [x]) g d) :
    Flow P book s i T g d where
  run call V := tail.run call (V.drop [x])
  blind := fun call _ _ same => tail.blind call (same.drop [x])
  valid := by
    intro n call prev start V state cap
    obtain ⟨v,hv,_⟩ := state.fit x _ localTy
    have next := tail.valid prev (state.drop free) cap
    exact next.before fun _ after => .invoke (b := 0) (vals := [v]) (ys := []) hp
      (by simp [Env.get,hv]) (fun _ => ⟨⟨v,rfl⟩,dropValue_det,rfl,⟨v,rfl⟩,rfl⟩) rfl rfl after

/-- A store consumes the exact one-cell slot and a fresh initialized
value. Only that value is retained. -/
def Flow.initialize {t : Ty} (hp : Next P i storeLocal [x,y] [z])
    (localTy : T.find? x = some (slot id)) (valueTy : T.find? y = some t)
    (width : t.cells.length = 1) (read : readable t)
    (free : g ∉ [x,y]) (fresh : g ∉ [z])
    (tail : Flow P book s (i+1) ((T.drop [x,y]).set z t) g d) :
    Flow P book s i T g d where
  run call V := tail.run call ((V.drop [x,y]).set z ((V.find? y).getD []))
  blind := by
    intro call V W same
    rw [same valueTy read]
    exact tail.blind call (Agree.set (same.drop [x,y]) _ _ _)
  valid := by
    intro n call prev start V state cap
    obtain ⟨u,hu,ok⟩ := state.fit x _ localTy
    obtain ⟨v,hv,shape⟩ := state.fit y _ valueTy
    have size : u.length = v.length := ok.length.trans (width.symm.trans shape.good.length.symm)
    rw [hv]
    have next := tail.valid prev ((state.drop free).ordinary fresh
      (show Typed [t] [v] from .cons shape .nil)) cap
    exact next.before fun _ after => .invoke (b := 0) (vals := [u,v]) (ys := [v]) hp
      (by simp [Env.get,hu,hv]) (fun _ =>
        ⟨⟨u,v,rfl,size⟩,storeLocal_det,rfl,u,v,rfl,rfl⟩) rfl rfl after

end HairyCairoSpec.Refine.Charged.Network
