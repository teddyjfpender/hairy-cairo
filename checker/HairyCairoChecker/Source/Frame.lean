import HairyCairoChecker.Source.Prefix

/-! # From a symbolic run to a complete execution

A validator derives the machine steps of one function on a finite image. Here
that run becomes the evidence that the backend theorem asks for: the path up
to the return of the frame, the premises of `Automatic.Run`, and the
`Automatic.Execution` through the last RET.
-/

namespace HairyCairoChecker.Source

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine V1

/-! ## Images -/

theorem memoryAt_ofFn (n : Nat) (g : Nat → Felt) :
    Automatic.memoryAt (Array.ofFn fun i : Fin n => g i.val) =
      fun a => some (if a < n then g a else 0) := by
  funext a
  simp only [Automatic.memoryAt, Array.getElem?_ofFn]
  split <;> rfl

/-- An image that starts with zero and the program words has the code at one. -/
theorem loaded_code {m : Memory} {ws : List Int}
    (h : ∀ i ≤ ws.length, m i = some (Felt.ofInt ((0 :: ws)[i]?.getD 0))) : Loaded m 1 ws := by
  intro i hi
  rw [h _ (by omega), Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_eq_getElem hi]
  rfl

theorem loaded_image (ws : List Int) (stack : List Felt) :
    Loaded (Automatic.memoryAt (0 :: (ws.map Felt.ofInt ++ stack)).toArray) 1 ws := by
  intro i hi
  simp [Automatic.memoryAt, Nat.add_comm 1, List.getElem?_append_left, hi]

/-- The memory of zero, `n` program words and a stack, as a table that reduces at each address. -/
def imageMemory (n : Nat) (ws : List Int) (stack : List Felt) : Memory := fun i =>
  if i ≤ n then some (Felt.ofInt ((0 :: ws)[i]?.getD 0)) else some (stack[i-(n+1)]?.getD 0)

theorem memoryAt_image {n : Nat} {ws : List Int} (len : ws.length = n) (stack : List Felt) :
    Automatic.memoryAt (0 :: (ws.map Felt.ofInt ++ stack)).toArray = imageMemory n ws stack := by
  subst len
  funext i
  simp only [Automatic.memoryAt, List.getElem?_toArray, imageMemory]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.getElem?_cons_succ, Nat.succ_le_iff, Nat.add_sub_add_right]
    split
    · next h =>
      rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map]

/-- RET is one word. -/
theorem loaded_ret {m : Memory} {pc : Nat} (h : m pc = some (Felt.ofInt 2345108766317314046)) :
    Loaded m pc retInstr.words
  | 0, _ => h

/-! ## Annotations -/

theorem retPc_iff {A : Annot} {n : Nat} {last : Nat → Bool}
    (h : ((List.range n).all fun pc => Automatic.atReturn A pc == last pc) = true)
    {pc : Nat} (lt : pc < n) : A.RetPc 1 pc ↔ last pc = true := by
  rw [← Automatic.atReturn_iff, beq_iff_eq.mp (List.all_eq_true.mp h pc (List.mem_range.mpr lt))]

/-- A statement without a range-check pointer has no range-check obligation. -/
theorem unranged {m : Memory} {u : Registers} {c : Compiled} (h : c.rcBase = none) :
    RcHyp m u c := by
  intro _ _ base
  rw [h] at base
  contradiction

theorem all_unranged {A : Annot} (h : ((List.range A.n).all fun i =>
      (A.comp i).all fun c => decide (c.rcBase = none ∧ c.rcUses = 0)) = true)
    {m : Memory} {u : Registers} {i : Nat} {c : Compiled} (hi : i < A.n) (hc : A.comp i = some c) :
    RcHyp m u c := by
  have row := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [hc, Option.all_some, decide_eq_true_eq] at row
  exact unranged row.1

/-! ## Runs -/

/-- A run is a path if its states lie in the code, below the last `ap` and before the return of the
frame, and if the range checks hold in each of its states. -/
theorem path_of {A : Annot} {m : Memory} {P : Registers → Prop} {n : Nat} {s t : Registers}
    (run : RunS m P n s t)
    (inside : ∀ u, P u → 1 ≤ u.pc ∧ u.pc ≤ A.pcOf A.n ∧ u.ap ≤ t.ap ∧
      ¬ (A.RetPc 1 u.pc ∧ u.fp = s.fp))
    (ret : A.RetPc 1 t.pc) (fp : t.fp = s.fp) (small : t.ap < 2^64)
    (ranges : ∀ u, P u ∨ u = t → ∀ i c, u.pc = 1 + A.pcOf i → i < A.n → A.comp i = some c →
      RcHyp m u c) : Automatic.Path A m s.fp n s t := by
  refine ⟨RunS.mono (fun u hu => ?_) run, ret, fp, fun k u other => ?_⟩
  · obtain ⟨lo, hi, _, before⟩ := inside u hu
    exact ⟨.inl ⟨lo, by omega⟩, before⟩
  · have seen := visited run (fun live => live.2 ⟨ret, fp⟩) other
    refine ⟨?_, ranges u seen⟩
    rcases seen with hu | rfl
    · exact Nat.lt_of_le_of_lt (inside u hu).2.2.1 small
    · exact small

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report} {f : SFunc}
  {args vs : List Sierra.Value} {n e : Nat} {t : Registers}

/-- A path from a fresh frame gives all premises of the backend theorem. -/
theorem run_of {m : Memory} {s : Registers}
    (path : Automatic.Path (annotOf p c cert md r.envs) m s.fp n s t)
    (entry : (f, some e) ∈ p.funcs.zip cert.entries) (pc : s.pc = 1 + e) (fresh : s.ap = s.fp)
    (code : Loaded m 1 c.bytecode.toList) (bound : 1 + c.bytecode.size < 2^64)
    (total : ∀ a, (m a).isSome)
    (params : (paramCells args.flatten.length).eval m s = some args.flatten) :
    Automatic.Run p c cert md r f args m 1 s t :=
  ⟨⟨e, entry, pc⟩, code, bound, total, fresh, params, path.ret, path.frame, false, n, path.steps,
    fun k u run => (path.safe k u run).1, fun k u i comp run => (path.safe k u run).2 i comp⟩

/-- The facts about one concrete frame, from its entry through the last RET. -/
structure Frame (A : Annot) (m : Memory) (ws : List Int) (n : Nat) (s t : Registers)
    (args out : List Felt) : Prop where
  /-- The steps before the last RET. -/
  path : Automatic.Path A m s.fp n s t
  /-- The program words at one. -/
  loaded : Loaded m 1 ws
  /-- The argument cells. -/
  params : (paramCells args.length).eval m s = some args
  /-- The result cells at the return. -/
  result : (stackRef out.length).eval m t = some out
  /-- The return instruction. -/
  ret : Loaded m t.pc retInstr.words
  /-- The saved frame pointer. -/
  savedFrame : m (t.fp - 2) = some (Felt.ofNat' t.ap)
  /-- The saved return address. -/
  savedPc : m (t.fp - 1) = some (Felt.ofNat' t.ap)
  /-- The step that restores the caller. -/
  last : Step m t (Automatic.exit t)

namespace Frame

variable {image : Array Felt} {out : List Felt}

theorem run (h : Frame (annotOf p c cert md r.envs) (Automatic.memoryAt image) c.bytecode.toList n
      (Automatic.start c e args) t args.flatten out)
    (entry : (f, some e) ∈ p.funcs.zip cert.entries) (bound : 1 + c.bytecode.size < 2^64) :
    Automatic.Run p c cert md r f args (Automatic.memoryAt image) 1 (Automatic.start c e args) t :=
  run_of h.path entry rfl rfl h.loaded bound (fun _ => rfl) h.params

/-- The evaluator gives the result that the frame leaves on the stack. -/
theorem evaluated (h : Frame (annotOf p c cert md r.envs) (Automatic.memoryAt image)
      c.bytecode.toList n (Automatic.start c e args) t args.flatten vs.flatten)
    (entry : (f, some e) ∈ p.funcs.zip cert.entries) (bound : 1 + c.bytecode.size < 2^64)
    (accepted : Automatic.check p c cert md = .ok r) (input : Automatic.Admissible p f args)
    (output : (Automatic.outputDomains p f).map (·.map (·.cells.length)) =
      some (vs.map List.length)) : Automatic.evaluate p md f args = .ok vs :=
  (Automatic.evaluate_iff_stack accepted input (h.run entry bound) output).mpr h.result

theorem execution (h : Frame (annotOf p c cert md r.envs) (Automatic.memoryAt image)
      c.bytecode.toList n (Automatic.start c e args) t args.flatten out)
    (entry : (f, some e) ∈ p.funcs.zip cert.entries) (bound : 1 + c.bytecode.size < 2^64)
    (accepted : Automatic.check p c cert md = .ok r)
    (evaluated : Automatic.evaluate p md f args = .ok vs) :
    Automatic.Execution p c cert md f args image n vs r e t :=
  have run := h.run entry bound
  ⟨accepted, evaluated, entry, run, h.path.steps,
    (Automatic.check_evaluated_sound accepted evaluated run).1, h.ret, h.savedFrame, h.savedPc, h.last⟩

end Frame

end HairyCairoChecker.Source
