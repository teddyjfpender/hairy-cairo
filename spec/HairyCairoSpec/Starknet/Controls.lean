import HairyCairoSpec.Sierra.Libfuncs.System
import HairyCairoSpec.Starknet.Run

/-!
# What the Starknet host does and does not accept

Small contracts behind the host with a limit of eight words. Each `Stop` is reached, a caught
failure and a caught panic go on, and no contract catches a stop. The expected values were worked
out by hand from the runner's source. The comparison with the runner itself is
`tools/check_starknet_host.py`.
-/

namespace HairyCairoSpec.Starknet.Controls

open HairyCairoSpec.EndToEnd

/-! ## Data -/

/-- No words. -/
def none' : Span 8 := ⟨[], by decide⟩

/-- Some transaction. -/
def tx : Tx 8 :=
  ⟨1, 2, 3, 1, 4, 0, none', 9, 9, 0, ⟨[], by decide⟩, 0, none', 0, 0, none', none'⟩

/-- Class 1 has entry point 5, class 2 has entry point 6, and class 3 only has a constructor. -/
def net : Net := ⟨[(1, [5], false), (2, [6], false), (3, [], true)], [(7, 70)], fun _ _ _ _ => 99⟩

/-- Contract 7 has class 1, and contract 8 has class 2. Contract 6 has a class that nobody declared. -/
def world : World := { cells := [((7, 1), 5)], classes := [(7, 1), (8, 2), (6, 4)] }

/-- A frame of class 1 at address 7. -/
def frame (gas : Fin (2 ^ 64)) : Frame 8 := ⟨tx, .external, 1, 11, 7, 5, none', gas⟩

/-- A frame of class 2 at address 8. -/
def outer (gas : Fin (2 ^ 64)) : Frame 8 := ⟨tx, .external, 2, 11, 8, 6, none', gas⟩

/-- The host's own reply and the next world. -/
def served (op : Op) (g : Nat) : Reply × World :=
  (host 8 net).serve (frame 100000) world (op.request g)

section
unseal text constructorSelector

/-! ## Single requests -/

/-- Exactly the price is enough, and all of it is spent. -/
theorem write_paid :
    served (.write 0 1 9) 5000 = (⟨0, .done []⟩, world.write 7 1 9) := by decide +kernel

/-- One unit less is an ordinary failure: nothing is spent and nothing changes. -/
theorem write_unpaid : served (.write 0 1 9) 4999 =
    (⟨4999, .failed [text "Syscall out of gas"]⟩, world) := by decide +kernel

/-- The price is taken before the domain is looked at. -/
theorem wrong_domain : served (.write 1 1 9) 5000 =
    (⟨0, .failed [text "Unsupported address domain"]⟩, world) := by decide +kernel

/-- A read sees the storage of its own contract. -/
theorem reads : (served (.read 0 1) 6000).1 = ⟨1000, .done [[5]]⟩ ∧
    (served (.read 0 2) 6000).1 = ⟨1000, .done [[0]]⟩ := by decide +kernel

/-- The class table: a known contract, an unknown one, and a word that is no address. -/
theorem classes : (served (.classAt 7) 5000).1.answer = .done [[1]] ∧
    (served (.classAt 77) 5000).1.answer = .done [[0]] ∧
    (served (.classAt (Felt.ofNat' (2 ^ 251))) 5000).1.answer = .done [[0]] := by decide +kernel

/-- A failed second deployment changes nothing. The 2.22.0 runner replaces the class of the
existing contract in this case, although it reports the failure. This is a deliberate difference,
and the differential test expects it. -/
theorem redeploy : (host 8 net).serve (frame 100000) { world with classes := [(99, 1)] }
      ((Op.deploy 2 0 [] true).request 80000) =
    (⟨0, .failed [text "CONTRACT_ALREADY_DEPLOYED"]⟩, { world with classes := [(99, 1)] }) := by
  decide +kernel

/-! ## Every stop is reached -/

/-- A system call that the runner has and the model does not. -/
theorem stop_unsupported : ((host 8 net).serve (frame 100000) world
    ⟨text "Keccak", 5000, [[1]]⟩).2.stop = some (.unsupported (text "Keccak")) ∧
    ((host 8 net).serve (frame 100000) world
    ⟨text "MetaTxV0", 5000, [[7], [5], [], []]⟩).2.stop = some (.unsupported (text "MetaTxV0")) := by
  decide +kernel

/-- A known system call with another shape of arguments, and a block number that is no `u64`. -/
theorem stop_shape : ((host 8 net).serve (frame 100000) world
      ⟨text "StorageRead", 5000, [[0, 1]]⟩).2.stop = some (.unsupported (text "StorageRead")) ∧
    ((host 8 net).serve (frame 100000) world
      ⟨text "GetBlockHash", 5000, [[Felt.ofNat' (2 ^ 64)]]⟩).2.stop =
        some (.unsupported (text "GetBlockHash")) := by decide +kernel

/-- A contract without a declared class. -/
theorem stop_undeclared : (served (.call 6 5 []) 61000).2.stop = some (.undeclared 4) := by
  decide +kernel

/-- A request with more gas than the frame got. -/
theorem stop_inflated : (served (.read 0 1) 100001).2.stop = some .inflated := by decide +kernel

/-- Eight words of calldata start a frame, and nine do not. -/
theorem stop_oversized : (served (.call 7 5 (List.replicate 9 0)) 61000).2.stop = some .oversized ∧
    ((host 8 net).child (frame 100000) world
      ((Op.call 7 5 (List.replicate 8 0)).request 61000)).isSome := by decide +kernel

/-- Results: too much gas, too much data, and an ending without a reply. Seven words are fine. -/
theorem stop_results :
    let ends (o : Outcome) := ((host 8 net).commit (frame 100000) world world o).stop
    ends ⟨.returned [], 100001⟩ = some .inflated ∧
    ends ⟨.panicked (List.replicate 8 0), 5⟩ = some .oversized ∧
    ends ⟨.exhausted, 5⟩ = some .unanswerable ∧
    ends ⟨.panicked (List.replicate 7 0), 5⟩ = none := by decide +kernel

/-! ## Whole frames -/

/-- Class 1 writes 9 and then ends as asked. Class 2 writes 3, calls contract 7, catches a failure
and returns its data after a 0. Every other class panics. -/
def code (after : Outcome) : Code 8 := fun i =>
  if i.cls = 1 then .ask ((Op.write 0 1 9).request (i.gas.val - entryCost)) fun r =>
    .done ⟨after.ending, min r.gas after.gas⟩
  else if i.cls = 2 then .ask ((Op.write 0 2 3).request (i.gas.val - entryCost)) fun r =>
    .ask ((Op.call 7 5 []).request r.gas) fun r => match r.answer with
      | .done d => .done ⟨.returned d.flatten, r.gas⟩
      | .failed e => .done ⟨.returned (0 :: e), r.gas⟩
      | .garbled => .stuck
  else .done ⟨.panicked [4], i.gas.val - entryCost⟩

/-- What a reader is told about a frame of class 2, if class 1 ends in this way. -/
def told (after : Outcome) : Option Report :=
  (exec net (code after) 3 (outer 100000) world).map fun x => report x.1 x.2

/-- The callee returns: its write and the write of the caller stay. The callee got 34000 and spent
the entry charge and one write. -/
theorem returns : told ⟨.returned [6], 100000⟩ = some (.ended ⟨.returned [6], 19000⟩
    ((world.write 8 2 3).write 7 1 9)) := by decide +kernel

/-- The callee panics: its write is gone, the write of the caller stays, the spent gas stays spent,
and the host appended one word. -/
theorem catches : told ⟨.panicked [42], 100000⟩ = some (.ended
    ⟨.returned [0, 42, text "ENTRYPOINT_FAILED"], 19000⟩ (world.write 8 2 3)) := by decide +kernel

/-- A callee that the host turns away is reported in the same way. -/
theorem refused : told ⟨.refused [text "Out of gas"], 100000⟩ = some (.ended
    ⟨.returned [0, text "Out of gas", text "ENTRYPOINT_FAILED"], 19000⟩ (world.write 8 2 3)) := by
  decide +kernel

/-- **The same caller cannot catch a stop.** It goes on and returns, and the reader is told that the
transaction was given up. -/
theorem cannot_catch : told ⟨.diverged, 100000⟩ = some (.stopped .unanswerable) ∧
    told ⟨.panicked (List.replicate 8 0), 100000⟩ = some (.stopped .oversized) := by decide +kernel

/-- Too little gas for the call is caught as well. -/
theorem poor_call : (exec net (code ⟨.returned [], 0⟩) 3 (outer 70999) world).map
      (fun x => report x.1 x.2) = some (.ended
    ⟨.returned [0, text "Syscall out of gas"], 55999⟩ (world.write 8 2 3)) := by decide +kernel

/-- A failed constructor: the address is free again, so nothing remains of the deployment. -/
theorem failed_constructor :
    let q := (Op.deploy 3 0 [] true).request 80000
    ((host 8 net).child (frame 100000) world q).map (fun x => (x.1.address, x.1.caller, x.2.classes)) =
      some (99, 7, (99, 3) :: world.classes) ∧
    ((host 8 net).child (frame 100000) world q).map (fun x =>
      (host 8 net).commit x.1 x.2 (x.2.write 99 1 1) ⟨.panicked [4], 0⟩) = some world ∧
    (host 8 net).reply (frame 100000) q ⟨.panicked [4], 0⟩ =
      ⟨0, .failed [4, text "CONSTRUCTOR_FAILED"]⟩ := by decide +kernel

end

/-! ## The limit -/

/-- Code that tries one call to a contract that does not exist. -/
def lonely (q : Request) : Code 1 := fun _ => .ask q fun r => .done ⟨.returned [], r.gas⟩

section
unseal text

/-- **A limit of one word is too small** for `closed`: the runner's own failure texts have two. -/
theorem needs_two : ¬ Closed (starknet 1) (host 1 net) .unit
    (frames (lonely ((Op.call 12 5 []).request 61000))) := by
  intro closed
  let i : Frame 1 := ⟨⟨1, 2, 3, 1, 4, 0, ⟨[], by decide⟩, 9, 9, 0, ⟨[], by decide⟩, 0,
    ⟨[], by decide⟩, 0, 0, ⟨[], by decide⟩, ⟨[], by decide⟩⟩, .external, 1, 11, 7, 5,
    ⟨[], by decide⟩, 100000⟩
  let q := (Op.call 12 5 []).request 61000
  have free : (host 1 net).child i world q = none :=
    Option.isNone_iff_eq_none.mp (by decide +kernel)
  have ok := (closed i world _ _ () (.serve free .nil)).1
  have two : ((host 1 net).serve i world q).1 =
      ⟨0, .failed [text "CONTRACT_NOT_DEPLOYED", text "ENTRYPOINT_FAILED"]⟩ := by decide +kernel
  have long := ok.2
  rw [two] at long
  exact absurd long (by decide)

/-- The names are read as the Sierra rules read them, so a request read from memory is the one the
compiled call wrote. -/
theorem same_selector (op : Sierra.SystemCall) : text op.name = Felt.ofInt op.selector := by
  rw [Felt.ofInt_natCast]
  rfl

end

end HairyCairoSpec.Starknet.Controls
