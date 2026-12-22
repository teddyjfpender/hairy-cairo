import HairyCairoSpec.Simulation.ProgramCheck

/-! # Accepted programs, forged witnesses and wrong programs

A loop, two calls of one function, and a recursion with a panic inside a callee are validated by
evaluating the checker. Each single change of a witness is refused at the place of the change.
Wrong target programs are refused with every witness. The last section shows which checks and
premises of the general theorem cannot be dropped.
-/

namespace HairyCairoSpec.Simulation.Programs

open Controls (Outcome)
open HairyCairoSpec.Source

/-- An edge on which both sides move. -/
def both (c : Control) : Edge := ⟨c, true, true⟩

/-- A node that needs no rank. -/
def at_ (src tgt : Nat) (places : Places) (edges : List Edge) : Node Point :=
  ⟨0, 0, edges, ⟨src, tgt, places⟩⟩

/-! ## A loop in which each side stands still once -/

/-- Sum of the numbers up to the argument. -/
def loopSrc : Array Src := #[.tick 1, .dec 1 0 6 2, .emit 0 3, .add 2 2 0 4, .add 0 1 3 5, .nop 0,
  .ret 2]

/-- Other registers, one additional copy, and no counterpart of `nop`. -/
def loopTgt : Array Tgt := #[.tick 1, .jz 0 7 2, .dec 2 0 3, .emit 0 4, .add 1 1 0 5, .mov 4 2 6,
  .add 0 4 5 0, .ret 1]

/-- The witness. Node 4 is the copy and node 6 the `nop`. -/
def loopWitness : Witness Point where
  format := "hc-cert/controls/v1"
  entries := [0]
  nodes := #[
    at_ 0 0 [(0, 0), (2, 1), (3, 5)] [both (.jump 1)],
    at_ 1 1 [(0, 0), (2, 1), (3, 5)] [both (.jump 7), both (.jump 2)],
    at_ 2 3 [(0, 0), (1, 2), (2, 1), (3, 5)] [both (.jump 3)],
    at_ 3 4 [(0, 0), (1, 2), (2, 1), (3, 5)] [both (.jump 4)],
    ⟨1, 0, [⟨.jump 5, false, true⟩], ⟨4, 5, [(1, 2), (2, 1), (3, 5)]⟩⟩,
    at_ 4 6 [(1, 4), (2, 1), (3, 5)] [both (.jump 6)],
    ⟨0, 1, [⟨.jump 0, true, false⟩], ⟨5, 0, [(0, 0), (2, 1), (3, 5)]⟩⟩,
    at_ 6 7 [(2, 1)] [both .ret]]

theorem loop_accepted : checker.refusals loopSrc loopTgt loopWitness = [] := by decide

theorem loop_legal : Metered loopSrc #[0, 5, 4, 3, 2, 1, 1] := by decide

theorem loop_preserved : Preserves S.semantics T.semantics loopSrc loopTgt :=
  validated loop_legal loop_accepted

/-! ## One function called from two places -/

/-- Four times the argument. -/
def callSrc : Array Src := #[.call 4 0 1 1, .call 4 1 2 2, .emit 2 3, .ret 2, .add 1 0 0 5, .ret 1]

/-- Other registers in both functions. -/
def callTgt : Array Tgt := #[.call 4 0 3 1, .call 4 3 0 2, .emit 0 3, .ret 0, .add 2 0 0 5, .ret 2]

/-- The return edge of node 5 leads to node 1 or node 2, depending on the caller. -/
def callWitness : Witness Point where
  format := "hc-cert/controls/v1"
  entries := [0]
  nodes := #[
    at_ 0 0 [(0, 0)] [both (.call 4 1)],
    at_ 1 1 [(1, 3)] [both (.call 4 2)],
    at_ 2 2 [(2, 0)] [both (.jump 3)],
    at_ 3 3 [(2, 0)] [both .ret],
    at_ 4 4 [(0, 0)] [both (.jump 5)],
    at_ 5 5 [(1, 2)] [both .ret]]

theorem call_accepted : checker.refusals callSrc callTgt callWitness = [] := by decide

theorem call_legal : Metered callSrc #[8, 5, 2, 1, 2, 1] := by decide

theorem call_preserved : Preserves S.semantics T.semantics callSrc callTgt :=
  validated call_legal call_accepted

/-- Encoding of the payload of these controls. -/
def Point.render (x : Point) : String :=
  "{\"places\":" ++ Witness.jsonArray (x.places.map fun e =>
    Witness.jsonArray [toString e.1, toString e.2]) ++
  ",\"src\":" ++ toString x.src ++ ",\"tgt\":" ++ toString x.tgt ++ "}"

-- The example in docs/spec/22-simulation.md section 22.7.
#guard callWitness.render Point.render ==
  "{\"entries\":[0],\"format\":\"hc-cert/controls/v1\",\"nodes\":[" ++
  "{\"data\":{\"places\":[[0,0]],\"src\":0,\"tgt\":0},\"edges\":[{\"control\":{\"call\":{\"resume\":1,\"to\":4}}," ++
  "\"source_moves\":true,\"target_moves\":true}],\"source_rank\":0,\"target_rank\":0}," ++
  "{\"data\":{\"places\":[[1,3]],\"src\":1,\"tgt\":1},\"edges\":[{\"control\":{\"call\":{\"resume\":2,\"to\":4}}," ++
  "\"source_moves\":true,\"target_moves\":true}],\"source_rank\":0,\"target_rank\":0}," ++
  "{\"data\":{\"places\":[[2,0]],\"src\":2,\"tgt\":2},\"edges\":[{\"control\":{\"jump\":3}," ++
  "\"source_moves\":true,\"target_moves\":true}],\"source_rank\":0,\"target_rank\":0}," ++
  "{\"data\":{\"places\":[[2,0]],\"src\":3,\"tgt\":3},\"edges\":[{\"control\":\"return\"," ++
  "\"source_moves\":true,\"target_moves\":true}],\"source_rank\":0,\"target_rank\":0}," ++
  "{\"data\":{\"places\":[[0,0]],\"src\":4,\"tgt\":4},\"edges\":[{\"control\":{\"jump\":5}," ++
  "\"source_moves\":true,\"target_moves\":true}],\"source_rank\":0,\"target_rank\":0}," ++
  "{\"data\":{\"places\":[[1,2]],\"src\":5,\"tgt\":5},\"edges\":[{\"control\":\"return\"," ++
  "\"source_moves\":true,\"target_moves\":true}],\"source_rank\":0,\"target_rank\":0}]}"

/-! ## Recursion -/

/-- `f 0 = 0`, `f 1` panics, `f n = n + f (n - 2)`. The variable `n` is live across the call. -/
def recSrc : Array Src := #[.tick 1, .dec 1 0 7 2, .dec 2 1 8 3, .emit 0 4, .call 0 2 3 5,
  .add 4 0 3 6, .ret 4, .ret 0, .panic 0]

/-- The same with a hinted decrement and frames in memory. -/
def recTgt : Array Tgt := #[.tick 1, .jz 0 9 2, .dec 1 0 3, .jz 1 10 4, .dec 2 1 5, .emit 0 6,
  .call 0 2 3 7, .add 1 0 3 8, .ret 1, .ret 0, .panic 0]

/-- The cycle goes through the call edge of node 4. -/
def recWitness : Witness Point where
  format := "hc-cert/controls/v1"
  entries := [0]
  nodes := #[
    at_ 0 0 [(0, 0)] [both (.jump 1)],
    at_ 1 1 [(0, 0)] [both (.jump 7), both (.jump 2)],
    at_ 2 3 [(0, 0), (1, 1)] [both (.jump 8), both (.jump 3)],
    at_ 3 5 [(0, 0), (2, 2)] [both (.jump 4)],
    at_ 4 6 [(0, 0), (2, 2)] [both (.call 0 5)],
    at_ 5 7 [(0, 0), (3, 3)] [both (.jump 6)],
    at_ 6 8 [(4, 1)] [both .ret],
    at_ 7 9 [(0, 0)] [both .ret],
    at_ 8 10 [(0, 0)] []]

theorem rec_accepted : checker.refusals recSrc recTgt recWitness = [] := by decide

theorem rec_legal : Metered recSrc #[0, 6, 5, 4, 3, 2, 1, 1, 0] := by decide

theorem rec_preserved : Preserves S.semantics T.semantics recSrc recTgt :=
  validated rec_legal rec_accepted

/-! ## What the validated programs do -/

/-- A source run found by evaluation. -/
theorem src_run {p : Array Src} {i : Nat × Nat} {b : Behaviour Nat Outcome} (fuel : Nat)
    (h : runNext (srcNext p) fuel ⟨0, [i.1], i.2, []⟩ = some b) : S.semantics.possible p i b :=
  have ⟨n, run⟩ := runNext_sound h
  ⟨(), _, n, trivial, rfl, run⟩

/-- A target run with a memory of our choice, found by evaluation. -/
theorem tgt_run {q : Array Tgt} {i : Nat × Nat} {b : Behaviour Nat Outcome}
    (mem : Nat → Cell) (fuel : Nat) (h : runNext (tgtNext q mem) fuel (begin i) = some b) :
    T.semantics.possible q i b :=
  have ⟨n, run⟩ := runNext_sound h
  ⟨mem, _, n, trivial, rfl, run⟩

/-- The source has one behaviour at each input. -/
theorem src_unique {p : Array Src} {i : Nat × Nat} {b b' : Behaviour Nat Outcome}
    (h : S.semantics.possible p i b) (h' : S.semantics.possible p i b') : b = b' := by
  obtain ⟨_, _, _, _, rfl, run⟩ := h
  obtain ⟨_, _, _, _, rfl, run'⟩ := h'
  exact (Lts.ofNext_determinate _).unique run run'

/-- The honest target returns through two suspended activations, panics below one, and runs out
of gas below one. -/
theorem rec_outcomes :
    T.semantics.honest recTgt (4, 9) (some ⟨[4, 2], .ret 6⟩) ∧
    T.semantics.honest recTgt (3, 9) (some ⟨[3], .panic [1]⟩) ∧
    T.semantics.honest recTgt (4, 1) (some ⟨[4], .outOfGas⟩) :=
  ⟨rec_preserved.realize _ _ (src_run 40 (by decide)),
    rec_preserved.realize _ _ (src_run 40 (by decide)),
    rec_preserved.realize _ _ (src_run 40 (by decide))⟩

theorem loop_outcome : T.semantics.honest loopTgt (3, 4) (some ⟨[3, 2, 1], .ret 6⟩) :=
  loop_preserved.realize _ _ (src_run 40 (by decide))

theorem call_outcome : T.semantics.honest callTgt (5, 0) (some ⟨[20], .ret 20⟩) :=
  call_preserved.realize _ _ (src_run 40 (by decide))

/-! ## Forged witnesses -/

/-- Replace one node. -/
def edit (w : Witness Point) (k : Nat) (f : Node Point → Node Point) : Witness Point :=
  { w with nodes := w.nodes.modify k f }

/-- A refusal at an edge. -/
def atEdge (k j : Nat) (o : Obligation) : Refusal := ⟨some k, some j, o⟩

/-- Ranks that do not fall. -/
theorem flat_rank :
    checker.refusals loopSrc loopTgt (edit loopWitness 4 ({ · with sourceRank := 0 })) =
      [atEdge 4 0 (.rank .source)] ∧
    checker.refusals loopSrc loopTgt (edit loopWitness 6 ({ · with targetRank := 0 })) =
      [atEdge 6 0 (.rank .target)] := by decide

/-- A false claim that a side moves is refused by the pass, a withdrawn true claim by the rank. -/
theorem flipped_moves :
    checker.refusals loopSrc loopTgt
        (edit loopWitness 4 ({ · with edges := [⟨.jump 5, true, true⟩] })) =
      [⟨some 4, none, .pass shape⟩] ∧
    checker.refusals loopSrc loopTgt
        (edit loopWitness 3 ({ · with edges := [⟨.jump 4, true, false⟩] })) =
      [atEdge 3 0 (.rank .target)] ∧
    checker.refusals recSrc recTgt
        (edit recWitness 6 ({ · with edges := [⟨.ret, false, true⟩] })) =
      [atEdge 6 0 (.rank .source)] := by decide

/-- Nodes that do not exist. The pass cannot find them either. -/
theorem dangling :
    checker.refusals recSrc recTgt
        (edit recWitness 0 ({ · with edges := [both (.jump 9)] })) =
      [atEdge 0 0 .target, atEdge 0 0 (.pass position)] ∧
    checker.refusals recSrc recTgt
        (edit recWitness 4 ({ · with edges := [both (.call 0 9)] })) =
      [atEdge 4 0 .resume, atEdge 4 0 (.pass position)] ∧
    checker.refusals recSrc recTgt { recWitness with entries := [9] } =
      [⟨some 9, none, .entry⟩, ⟨none, none, .pass position⟩] := by decide

/-- An existing node that is the wrong one: the other caller, a later point of the caller, and the
wrong entry. -/
theorem misdirected :
    checker.refusals callSrc callTgt
        (edit callWitness 0 ({ · with edges := [both (.call 4 2)] })) =
      [atEdge 0 0 (.pass position), atEdge 0 0 (.pass location)] ∧
    checker.refusals recSrc recTgt
        (edit recWitness 4 ({ · with edges := [both (.call 0 6)] })) =
      [atEdge 4 0 (.pass position), atEdge 4 0 (.pass location)] ∧
    checker.refusals recSrc recTgt { recWitness with entries := [7] } =
      [⟨none, none, .pass position⟩] := by decide

/-- A branch without its second edge, a jump in place of a call, and no entry. -/
theorem incomplete :
    checker.refusals recSrc recTgt
        (edit recWitness 1 ({ · with edges := [both (.jump 7)] })) =
      [⟨some 1, none, .pass shape⟩] ∧
    checker.refusals recSrc recTgt
        (edit recWitness 4 ({ · with edges := [both (.jump 0)] })) =
      [⟨some 4, none, .pass shape⟩] ∧
    checker.refusals recSrc recTgt { recWitness with entries := [] } =
      [⟨none, none, .pass position⟩] := by decide

/-- A variable in the wrong register, and a register claimed to survive a call that overwrites
it. -/
theorem misplaced :
    checker.refusals recSrc recTgt
        (edit recWitness 6 ({ · with data := ⟨6, 8, [(4, 2)]⟩ })) =
      [atEdge 5 0 (.pass location), ⟨some 6, none, .pass location⟩] ∧
    checker.refusals recSrc recTgt
        (edit recWitness 5 ({ · with data := ⟨5, 7, [(0, 0), (3, 3), (1, 3)]⟩ })) =
      [atEdge 4 0 (.pass location)] := by decide

/-- Another version, a witness of another program, and an empty one. -/
theorem stale :
    checker.refusals recSrc recTgt { recWitness with format := "hc-cert/controls/v2" } =
      [⟨none, none, .format⟩] ∧
    checker.refusals recSrc recTgt loopWitness ≠ [] ∧
    checker.refusals recSrc recTgt ⟨"hc-cert/controls/v1", [], #[]⟩ ≠ [] := by decide

/-! ## Wrong programs -/

/-- The event is missing. -/
def dropped : Array Tgt := recTgt.set! 4 (.dec 2 1 6)

/-- The callee returns behind the addition. -/
def skipping : Array Tgt := recTgt.set! 6 (.call 0 2 3 8)

/-- The payment is missing in the recursion. -/
def free : Array Tgt := recTgt.set! 6 (.call 1 2 3 7)

/-- A different behaviour, with any memory, excludes every witness. -/
theorem no_witness {p : Array Src} {rank : Array Nat} {q : Array Tgt} {i : Nat × Nat}
    {b b' : Behaviour Nat Outcome} (legal : Metered p rank) (hb : S.semantics.possible p i b)
    (hb' : T.semantics.possible q i b') (ne : b' ≠ b) (w : Witness Point) :
    checker.refusals p q w ≠ [] :=
  fun ok => ne (src_unique ((validated legal ok).reflect _ _ hb') hb)

/-- Memory for one recursion from 2 to 0. -/
def script (pc : Nat) : Nat → Cell
  | 3 => { value := 1 }
  | 5 => { value := 0 }
  | 6 => { pc, dst := 3, regs := [2, 1, 0] }
  | 7 => { pc, dst := 3, regs := [2, 1, 0] }
  | _ => {}

theorem dropped_refused (w : Witness Point) : checker.refusals recSrc dropped w ≠ [] :=
  no_witness (i := (2, 9)) (b := ⟨[2], .ret 2⟩) (b' := ⟨[], .ret 2⟩) rec_legal
    (src_run 40 (by decide)) (tgt_run (script 7) 40 (by decide)) (by decide) w

theorem skipping_refused (w : Witness Point) : checker.refusals recSrc skipping w ≠ [] :=
  no_witness (i := (2, 9)) (b := ⟨[2], .ret 2⟩) (b' := ⟨[2], .ret 1⟩) rec_legal
    (src_run 40 (by decide)) (tgt_run (script 8) 40 (by decide)) (by decide) w

theorem free_refused (w : Witness Point) : checker.refusals recSrc free w ≠ [] :=
  no_witness (i := (2, 1)) (b := ⟨[2], .outOfGas⟩) (b' := ⟨[2], .ret 2⟩) rec_legal
    (src_run 40 (by decide)) (tgt_run (script 7) 40 (by decide)) (by decide) w

/-! ## What cannot be dropped -/

/-- A target that copies a register for ever, for a source that returns. -/
def spinning : Array Tgt := #[.mov 1 0 0]

/-- Every local check passes. -/
def spinWitness : Witness Point :=
  ⟨"hc-cert/controls/v1", [0], #[at_ 0 0 [(0, 0)] [⟨.jump 0, false, true⟩]]⟩

theorem spinning_diverges (mem : Nat → Cell) (s : TgtState) (h : s.pc = 0) :
    ¬ (Lts.ofNext (tgtNext spinning mem)).Terminates s := by
  intro fin
  induction fin with
  | intro s _ ih => exact ih _ ⟨[], by simp [Lts.ofNext, tgtNext, h, spinning]; rfl⟩ rfl

/-- **The rank check is needed.** It is the only one that refuses this witness, and the target
does not preserve the source. The run stays related for ever, so `reflect` alone says nothing. -/
theorem rank_needed : checker.refusals #[.ret 0] spinning spinWitness =
      [atEdge 0 0 (.rank .source)] ∧
    ¬ Preserves S.semantics T.semantics #[.ret 0] spinning :=
  ⟨by decide, fun h => h.safe (0, 0)
    ⟨_, rfl, .inr ⟨_, rfl, fun ok => spinning_diverges _ _ rfl ok.2⟩⟩⟩

/-- A graph in which nothing ever happens. -/
def idle : Witness Unit := ⟨"", [0], #[⟨0, 0, [⟨.jump 0, false, false⟩], ()⟩]⟩

/-- The local obligations of the idle graph hold between any two systems. The two rank checks are
all that refuses it. -/
theorem idle_local {X Y E R : Type} (driver : Lts X E R) (follower : Lts Y E R) (d : Side) :
    (⟨Unit, fun _ => True, fun _ _ => True, fun _ _ _ _ _ => True⟩ : Meaning X Y).AllLocal driver
      follower d True idle (fun _ => True) ∧
    idle.faults = [atEdge 0 0 (.rank .source), atEdge 0 0 (.rank .target)] := by
  refine ⟨?_, by decide⟩
  intro k n c fs x y hn _ _ _
  obtain rfl : n = ⟨0, 0, [⟨.jump 0, false, false⟩], ()⟩ := by
    cases k with
    | zero => exact (Option.some.inj hn).symm
    | succ k => simp [idle] at hn
  exact .stutter ⟨_, List.mem_singleton.mpr rfl, .inr (by cases d <;> rfl), 0, y, 0, c, fs,
    .refl y, by cases d <;> exact nofun, .jump (fun _ h => h) id, trivial⟩

/-! ## A source with several answers -/

/-- Pick an allowed number and return it. There is one program. -/
def pick (allowed : Nat → Prop) : Machine Unit Unit Nat Nat where
  State := Option Nat
  Choice := Unit
  admissible _ := True
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start _ _ _ s := s = none
  sys _ _ _ :=
    { step := fun s e t => s = none ∧ e = [] ∧ ∃ n, allowed n ∧ t = some n
      final := fun s r => s = some r
      halted := by rintro s r e t rfl ⟨h, _⟩; cases h }

/-- The source: zero or one. -/
def coin : Nat → Prop := (· < 2)

theorem pick_live {allowed : Nat → Prop} (h : allowed 0) (s : Option Nat) :
    ¬ ((pick allowed).sys () () ()).Stuck s := by
  intro st
  cases s with
  | none => exact st.2 _ _ ⟨rfl, rfl, 0, h, rfl⟩
  | some n => exact st.1 n rfl

theorem coin_defined : Defined (pick coin).semantics () := by
  refine Machine.defined_of_ok ⟨()⟩ trivial (fun _ => ⟨(), trivial⟩) (fun _ _ _ => ⟨_, rfl⟩) ?_
  rintro _ _ s _ rfl
  refine Lts.settle_of_next (pick_live (Nat.zero_lt_two) _) ?_
  rintro e t ⟨_, _, n, _, rfl⟩
  exact Lts.settle_of_next (pick_live (Nat.zero_lt_two) _) fun e t h => nomatch h.1

/-- The start and the answer. -/
def pickWitness : Witness Unit :=
  ⟨"hc-cert/pick/v1", [0], #[⟨0, 0, [both (.jump 1)], ()⟩, ⟨0, 0, [], ()⟩]⟩

/-- Only the shape of the graph is left to check. -/
def pickChecker : Checker Unit Unit Unit where
  format := "hc-cert/pick/v1"
  whole _ _ w := require (w.entries = [0]) shape
  node _ _ _ k n := require (n.edges = if k = 0 then [both (.jump 1)] else []) (none, shape)

/-- Equal states, at the node for the state. -/
def pickMeaning : Meaning (Option Nat) (Option Nat) :=
  ⟨Unit, fun _ => True, fun _ _ => True, fun k _ _ x y => x = y ∧ (k = 0 ↔ x = none)⟩

/-- One lock-step proof, for either side driving. -/
theorem pick_local {f g : Nat → Prop} (sub : ∀ n, f n → g n) (zero : f 0) {H d k c fs x y}
    {n : Node Unit} (ok : n.edges = if k = 0 then [both (.jump 1)] else [])
    (r : pickMeaning.rel k c fs x y) :
    pickMeaning.Local ((pick f).sys () () ()) ((pick g).sys () () ()) d H n c fs x y := by
  obtain ⟨rfl, hk⟩ := r
  refine .single (fun r h => ⟨0, x, .refl _, h⟩) ?_ fun _ => pick_live zero x
  rintro e t ⟨rfl, rfl, m, hm, rfl⟩
  rw [ite_eq_left (hk.mpr rfl)] at ok
  exact ⟨both (.jump 1), by simp [ok], .inl rfl, 1, some m, 1, c, fs,
    .one ⟨rfl, rfl, m, sub m hm, rfl⟩, fun _ => Nat.one_pos, .jump (fun _ h => h) id, rfl, by simp⟩

theorem pick_starts {w : Witness Unit} (ok : pickChecker.refusals () () w = []) :
    pickMeaning.Starts w none none := by
  have h : w.entries = [0] := require_nil.mp (Checker.whole_ok ok)
  exact ⟨0, by simp [h], (), trivial, rfl, by simp⟩

/-- Everything that `Justification` asks for holds if the target answers 0 or 1 and may answer
0. -/
def pickJustification {f : Nat → Prop} (zero : f 0) (sub : ∀ n, f n → coin n) :
    Justification pickChecker (pick coin) (pick f) where
  meaning _ _ _ _ _ _ := pickMeaning
  legal _ := trivial
  init := by
    rintro _ _ w ok _ _ _ _ rfl
    exact ⟨(), _, trivial, rfl, fun _ => trivial, pick_starts ok⟩
  starts _ _ _ _ _ := ⟨_, rfl⟩
  prepare := by rintro _ _ w ok _ _ _ _ rfl; exact ⟨(), _, trivial, rfl, pick_starts ok⟩
  step ok _ _ _ _ _ _ _ _ _ hn _ r _ :=
    pick_local sub zero (require_nil.mp (Checker.node_ok ok hn)) r

/-- **The determinacy premise of `Justification.sound` is needed.** The target always answers 0.
All other premises hold and every accepted run is a source run, but the answer 1 is lost. -/
theorem determinacy_needed :
    Nonempty (Justification pickChecker (pick coin) (pick (· = 0))) ∧
    pickChecker.refusals () () pickWitness = [] ∧
    Defined (pick coin).semantics () ∧ (pick coin).Settled () ∧
    ¬ Preserves (pick coin).semantics (pick (· = 0)).semantics () () := by
  refine ⟨⟨pickJustification rfl (by rintro n rfl; exact Nat.zero_lt_two)⟩, by decide, coin_defined,
    (pick coin).settled_of_closed _ fun _ _ => id, fun h => ?_⟩
  have one : (pick coin).semantics.possible () () ⟨[], 1⟩ :=
    ⟨(), none, 1, trivial, rfl, some 1, .one ⟨rfl, rfl, 1, Nat.one_lt_two, rfl⟩, rfl⟩
  obtain ⟨_, _, _, _, rfl, t, run, f⟩ := h.realize _ _ one
  generalize (([], 1) : Behaviour Nat Nat).1 = es at run
  cases run with
  | refl => cases f
  | cons a run =>
    obtain ⟨_, _, n, rfl, rfl⟩ := a
    cases run with
    | refl => cases f
    | cons a _ => cases a.1

/-- With the source driving as well, a source with several answers is covered. -/
theorem forward_preserved : Preserves (pick coin).semantics (pick coin).semantics () () :=
  let r := pickJustification (f := coin) Nat.zero_lt_two fun _ => id
  let forward : r.Forward :=
    { meaning := fun _ _ _ _ _ _ => pickMeaning
      prepare := by rintro _ _ w ok _ _ _ _ rfl; exact ⟨(), _, trivial, rfl, pick_starts ok⟩
      step := fun ok _ _ _ _ _ _ _ _ _ hn _ r _ =>
        pick_local (fun _ => id) Nat.zero_lt_two (require_nil.mp (Checker.node_ok ok hn)) r }
  forward.sound (w := pickWitness) (by decide) coin_defined
    ((pick coin).settled_of_closed _ fun _ _ => id)

end HairyCairoSpec.Simulation.Programs
