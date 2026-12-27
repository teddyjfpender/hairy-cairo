import HairyCairoChecker.Improve.Calls

/-! # From the list of paths to a program that a person reads

`Paths.explore` gives the paths of an entry point: a long list, because each test doubles it. A `Behaviour` says the same in
a few lines. This file proves that the calls on these paths run a given behaviour, in two steps.

1. An `Outline` is the entry point as a tree of tests and system calls on numbers with names (`Num`), in the order of the
   compiled code. `follows` compares it with each path. The kernel runs this, and `follows_sound` is the theorem about it.
2. `Matches` says that an outline and a behaviour do the same. Here 128-bit halves become whole numbers, and a test that can only
   go one way disappears. A person proves this once for each entry point, from lemmas about the steps.

`Original.of_outline` puts both together. Nobody needs to trust or read an outline: a wrong one is refused by the first step or cannot
be matched in the second one.
-/

namespace HairyCairoChecker.Improve.Paths

open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Trust (AirFns)
open HairyCairoSpec.Calls (Behaviour Runs)

/-! ## Outlines -/

/-- An entry point on numbers with names. -/
inductive Outline where
  /-- A system call with these arguments. After a failure the program panics with its reason. -/
  | ask (op : SystemCall) (args : List (List Num)) (next : Outline)
  /-- A test, and what comes after it if the fact is true and if it is not. -/
  | test (fact : Found) (yes no : Outline)
  /-- A test of the gas. If it fails the program panics with `'Out of gas'`. -/
  | gas (next : Outline)
  /-- It returns these words. -/
  | returns (data : List Num)
  /-- It panics with this word. -/
  | panics (word : Nat)

/-- The results of an entry point that returns these words. -/
def returnedTerm (data : List Num) : Term := .variant 0 (.cons (.cons (.built data) .nil) .nil)

/-- The results of an entry point that panics with these words. -/
def panickedTerm (data : List Num) : Term := .variant 1 (.cons .nil (.cons (.built data) .nil))

/-- The results of an entry point that passes on the reason of answer `k`. -/
def passedTerm (k : Nat) : Term := .variant 1 (.cons .nil (.cons (.failed k) .nil))

/-- The path is one of the outline. `k` system calls came before, `asks` are the next ones, and `facts` are all facts of the
path. A test that the path does not have may go either way. -/
def follows (facts : List Found) (result : Option Term) : Outline → Nat → List Ask → Bool
  | .ask op args next, k, a :: rest => a.op == op && a.args == args.map some &&
    if a.ok then follows facts result next (k + 1) rest else rest.isEmpty && result == some (passedTerm k)
  | .test f yes no, k, asks => (facts.contains f.no || follows facts result yes k asks) &&
    (facts.contains f || follows facts result no k asks)
  | .gas next, k, asks => (asks.isEmpty && result == some (panickedTerm [.lit Calls.outOfGasText])) ||
    follows facts result next k asks
  | .returns data, _, asks => asks.isEmpty && data.length < PRIME && result == some (returnedTerm data)
  | .panics word, _, asks => asks.isEmpty && result == some (panickedTerm [.lit word])
  | .ask .., _, [] => false

/-! ## Outlines and behaviours -/

/-- These words as a person reads them. -/
def Scene.words (C : Scene) (ns : List Num) : List Calls.Word := wordsOf (ns.map fun n => Felt.ofNat' (n.eval C))

/-- **Outline and behaviour do the same from here on**, after `k` system calls. -/
def Matches (C : Scene) : Nat → Outline → Behaviour → Prop
  | k, .ask op args next, b => ∃ goOn, b = .ask (requestOf (Felt.ofInt op.selector)
      (args.map fun ns => ns.map fun n => Felt.ofNat' (n.eval C))) goOn ∧
    ∀ data answer, C.answers[k]? = some (.done data) → answerOf (requestOf (Felt.ofInt op.selector)
      (args.map fun ns => ns.map fun n => Felt.ofNat' (n.eval C))) (.done data) = some (.done answer) →
      Matches C (k + 1) next (goOn answer)
  | k, .test f yes no, b => (f.Holds C → Matches C k yes b) ∧ (¬ f.Holds C → Matches C k no b)
  | k, .gas next, b => ∃ goOn, b = .gas goOn ∧ Matches C k next goOn
  | _, .returns data, b => b = .stop (.returned (C.words data))
  | _, .panics word, b => b = .stop (.panicked [word % PRIME])

/-! ## The comparison is right -/

private theorem array_of_kept {p q : Felt} : arrayOf (Shape.kept [p, q]) = some (p.val, q.val) :=
  ite_eq_left ⟨p.isLt, q.isLt⟩

variable {C : Scene}

/-- The array in the memory has the words that the path knows. -/
private theorem span_built {xs : List Num} (small : xs.length < PRIME) {p : Felt}
    (cells : ∀ j n, xs[j]? = some n → C.heap (p.val + j) = some (Felt.ofNat' (n.eval C))) :
    Shape.span C.heap p.val (p + Felt.ofNat' xs.length).val = xs.map fun n => Felt.ofNat' (n.eval C) :=
  built_span rfl small cells

private theorem ending_returned {vs : List Val} {v : Val} {data : List Num} (small : data.length < PRIME)
    (last : vs.getLast? = some v) (is : (returnedTerm data).Is C v) :
    endedAs (endingIn C.heap vs) = some (.returned (C.words data)) := by
  obtain ⟨_, rfl, _, _, rfl, ⟨_, _, rfl, ⟨p, rfl, cells⟩, nil⟩, nil'⟩ := is
  cases (show _ = Val.nil from nil); cases (show _ = Val.nil from nil')
  simp only [endingIn, last, array_of_kept, span_built small cells, endedAs, Scene.words]

private theorem ending_panicked {vs : List Val} {v : Val} {data : List Num} (small : data.length < PRIME)
    (last : vs.getLast? = some v) (is : (panickedTerm data).Is C v) :
    endedAs (endingIn C.heap vs) = some (.panicked (C.words data)) := by
  obtain ⟨_, rfl, _, _, rfl, -, _, _, rfl, ⟨p, rfl, cells⟩, nil⟩ := is
  cases (show _ = Val.nil from nil)
  simp only [endingIn, last, array_of_kept, span_built small cells, endedAs, Scene.words]

private theorem ending_passed {vs : List Val} {v : Val} {k : Nat} (last : vs.getLast? = some v)
    (is : (passedTerm k).Is C v) {e : Calls.Ending} (ended : endedAs (endingIn C.heap vs) = some e) :
    ∃ reason, C.answers[k]? = some (.failed reason) ∧ e = .panicked (wordsOf reason) := by
  obtain ⟨_, rfl, _, _, rfl, -, _, _, rfl, passed, nil⟩ := is
  cases (show _ = Val.nil from nil)
  rcases passed with rfl | ⟨p, q, rfl, answer⟩
  · simp only [endingIn, last, arrayOf, endedAs] at ended; cases ended
  · simp only [endingIn, last, array_of_kept, endedAs, Option.some.injEq] at ended
    exact ⟨_, answer, ended.symm⟩

private theorem words_one {n : Nat} : C.words [.lit n] = [n % PRIME] := by
  simp only [Scene.words, List.map_cons, List.map_nil, wordsOf, Num.eval, Felt.val_ofNat']

private theorem sent_known : ∀ {args : List (List Num)} {vs : List (List Felt)}, Sent C (args.map some) vs →
    vs = args.map fun ns => ns.map fun n => Felt.ofNat' (n.eval C)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.map_cons, ← sent_known h.2, h.1 _ rfl]

private theorem follows_sound {facts : List Found} (known : ∀ f ∈ facts, f.Holds C) {result : Option Term}
    {vs : List Val} (ends : ∀ t, result = some t → ∃ v, vs.getLast? = some v ∧ t.Is C v) {ending : Calls.Ending}
    (ended : endedAs (endingIn C.heap vs) = some ending) :
    ∀ (outline : Outline) (k : Nat) (asks : List Ask) (es : Trace Request Reply) (b : Behaviour) (xs : List Calls.Exchange),
      follows facts result outline k asks = true → AskIs C asks es →
      C.answers.drop k = es.map (·.response.answer) → exchangesOf es = some xs → Matches C k outline b → Runs b xs ending := by
  have single (n : Nat) : [Num.lit n].length < PRIME := show 1 < PRIME by decide
  have none_ {asks : List Ask} {es : Trace Request Reply} {xs : List Calls.Exchange} (nil : asks.isEmpty = true)
      (is : AskIs C asks es) (eq : exchangesOf es = some xs) : xs = [] := by
    cases asks with
    | cons => cases nil
    | nil =>
      cases es with
      | nil => cases eq; rfl
      | cons => exact is.elim
  intro outline
  induction outline with
  | returns data =>
    intro k asks es b xs run is _ eq same
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at run
    obtain ⟨⟨nil, small⟩, last⟩ := run
    obtain ⟨v, last, fits⟩ := ends _ last
    cases (ending_returned small last fits).symm.trans ended
    cases none_ nil is eq
    cases (show b = _ from same)
    exact .stop
  | panics word =>
    intro k asks es b xs run is _ eq same
    simp only [follows, Bool.and_eq_true, beq_iff_eq] at run
    obtain ⟨v, last, fits⟩ := ends _ run.2
    cases (ending_panicked (single _) last fits).symm.trans ended
    cases none_ run.1 is eq
    cases (show b = _ from same)
    rw [words_one]
    exact .stop
  | gas next ih =>
    intro k asks es b xs run is answers eq same
    obtain ⟨goOn, rfl, same⟩ := same
    simp only [follows, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at run
    rcases run with ⟨nil, last⟩ | run
    · obtain ⟨v, last, fits⟩ := ends _ last
      cases (ending_panicked (single _) last fits).symm.trans ended
      cases none_ nil is eq
      rw [words_one, show Calls.outOfGasText % PRIME = Calls.outOfGasText by decide]
      exact .short
    · exact .enough (ih k asks es goOn xs run is answers eq same)
  | test f yes no left right =>
    intro k asks es b xs run is answers eq same
    simp only [follows, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at run
    by_cases holds : f.Holds C
    · refine left k asks es b xs (run.1.resolve_left fun mem => ?_) is answers eq (same.1 holds)
      exact Found.no_iff.mp (known _ mem) holds
    · exact right k asks es b xs (run.2.resolve_left fun mem => holds (known _ mem)) is answers eq (same.2 holds)
  | ask op args next ih =>
    intro k asks es b xs run is answers eq same
    obtain ⟨goOn, rfl, same⟩ := same
    cases asks with
    | nil => cases run
    | cons a rest =>
      cases es with
      | nil => exact is.elim
      | cons e es =>
        obtain ⟨here, is⟩ := is
        simp only [follows, Bool.and_eq_true, beq_iff_eq] at run
        obtain ⟨⟨rfl, known_⟩, run⟩ := run
        have sent := here.args
        rw [known_] at sent
        have sent := sent_known sent
        have at_ : C.answers[k]? = some e.response.answer := by
          have := congrArg (·[0]?) answers
          simpa using this
        have later : C.answers.drop (k + 1) = es.map (·.response.answer) := by
          have := congrArg List.tail answers
          simpa [List.tail_drop] using this
        simp only [exchangesOf, here.op, sent] at eq
        split at eq
        · rename_i answer more told_ rest_
          cases eq
          split at run
          · rename_i ok
            obtain ⟨data, done⟩ := here.ok ok
            rw [done] at told_ at_
            simp only [answerOf, Option.some.injEq] at told_
            subst told_
            exact .done (ih (k + 1) rest es _ more run is later rest_ (same data _ at_ rfl))
          · simp only [Bool.and_eq_true, beq_iff_eq] at run
            obtain ⟨v, last, fits⟩ := ends _ run.2
            obtain ⟨reason, failed, rfl⟩ := ending_passed last fits ended
            cases none_ run.1 is rest_
            rw [Option.some.inj (at_.symm.trans failed)] at told_
            simp only [answerOf, Option.some.injEq] at told_
            subst told_
            exact .failed
        · cases eq

/-! ## The arguments of an entry point -/

/-- The arguments of an entry point with `n` parameters: cursors and counters, and at the end the calldata. -/
def entryArgs (n : Nat) : List Term := List.replicate (n - 1) .any ++ [.cons (.rest 0) .nil]

/-- **Every path of the entry point is one of the outline.** The kernel runs this on the literal. -/
def Outline.covers (outline : Outline) (P : Excerpt) (fuel : Nat) : Bool :=
  match P.paths fuel (entryArgs P.start.2.length) with
  | some ps => ps.all fun p => follows p.facts p.result.getLast? outline 0 p.asks
  | none => false

/-- The calldata of a call, in the memory of its run. -/
structure Scene.Calldata (C : Scene) (words : List Calls.Word) : Prop where
  /-- It has as many words as there are cells from the first to the last pointer. -/
  size : words.length = (C.last - C.first).val
  /-- These are its words. -/
  word : ∀ k, k < words.length → words[k]? = some (C.word k).val

private theorem last_is : ∀ {ts : List Term} {vs : List Val} {t : Term}, AllIs C ts vs → ts.getLast? = some t →
    ∃ v, vs.getLast? = some v ∧ t.Is C v
  | [], _, _, _, h => by cases h
  | [_], [v], _, all, h => by cases h; exact ⟨v, rfl, all.1⟩
  | a :: b :: ts, v :: w :: vs, t, all, h => by
    simpa [List.getLast?_cons_cons] using last_is all.2 (by simpa [List.getLast?_cons_cons] using h)
  | [_], [], _, all, _ | [_], _ :: _ :: _, _, all, _ | _ :: _ :: _, [], _, all, _ | _ :: _ :: _, [_], _, all, _ => by
    simp [AllIs] at all

private theorem entry_args : ∀ {vs : List Val} {v : Val}, vs.getLast? = some v → (Term.cons (.rest 0) .nil).Is C v →
    AllIs C (entryArgs vs.length) vs
  | [], _, h, _ => by cases h
  | [_], _, h, is => by cases h; exact ⟨is, trivial⟩
  | _ :: w :: vs, _, h, is => ⟨trivial, entry_args (vs := w :: vs) (by simpa [List.getLast?_cons_cons] using h) is⟩

private theorem calldata_words (field : Refine.FieldMemory C.heap) :
    C.Calldata (wordsOf (Shape.span C.heap C.first.val C.last.val)) := by
  have size : (wordsOf (Shape.span C.heap C.first.val C.last.val)).length = (C.last - C.first).val := by
    simp only [wordsOf, Shape.span, List.length_map, List.length_range, Felt.val_sub]
    have := C.first.isLt
    congr 1; omega
  refine ⟨size, fun k lt => ?_⟩
  simp only [wordsOf, Shape.span, List.length_map, List.length_range] at lt
  simp only [wordsOf, Shape.span, List.getElem?_map, List.getElem?_range lt, Option.map_some, Scene.word]
  rw [show (C.first + Felt.ofNat' k).val = (C.first.val + k) % PRIME by rw [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod],
    ← field]

/-- **An outline that covers all paths and matches the program proves the program.** `reads` compares the literal with the
original. In `same` the person who writes the summary has the calldata, and what the tests have shown. -/
theorem _root_.HairyCairoChecker.Improve.Original.of_outline {J : Join} {P : Excerpt} (reads : J.reads P = true)
    {outline : Outline}
    {fuel : Nat} (covers : outline.covers P fuel = true) {program : Calls.Hashes → List Calls.Word → Behaviour}
    (same : ∀ (C : Scene) (words : List Calls.Word), C.Calldata words → Matches C 0 outline (program (hashes C.air) words)) :
    Original J P.entry fun H call => Runs (program H call.calldata) call.exchanges call.ending := by
  intro F R refund i sane here y run call read
  have right := reads_sound reads
  -- As many arguments as parameters.
  have count : i.args.length = P.start.2.length := by
    obtain ⟨_, _, ⟨f, look, len, -⟩, -⟩ := run
    dsimp only at look len
    rw [here, right.start] at look
    cases look
    exact len
  -- The calldata.
  unfold callOf at read
  split at read
  · rename_i calldata exchanges ending at_ all ended
    cases read
    unfold calldataIn at at_
    split at at_
    · rename_i data last
      obtain ⟨⟨a, b⟩, arr, rfl⟩ := Option.map_eq_some_iff.mp at_
      obtain ⟨p, q, rfl, rfl, rfl⟩ : ∃ p q : Felt, data = Shape.kept [p, q] ∧ a = p.val ∧ b = q.val := by
        unfold arrayOf at arr
        split at arr
        · split at arr
          · rename_i small
            cases arr
            exact ⟨⟨_, small.1⟩, ⟨_, small.2⟩, rfl, rfl, rfl⟩
          · cases arr
        · cases arr
      unfold Outline.covers at covers
      split at covers
      · rename_i ps paths
        let C : Scene := ⟨F, R.heap, p, q, (observed y).1.map (·.response.answer)⟩
        have first : p + Felt.ofNat' 0 = p := Fin.ext (by rw [Felt.val_add]; exact Nat.mod_eq_of_lt p.isLt)
        have args : AllIs C (entryArgs P.start.2.length) i.args := count ▸ entry_args last
          ⟨_, _, rfl, show _ = Shape.kept [p + Felt.ofNat' 0, q] by rw [first], rfl⟩
        obtain ⟨path, mem, vs, is, ending'⟩ := explore_sound sane.1.2 right paths here args run
        rw [ending'] at ended
        exact follows_sound is.facts (fun t eq => last_is is.result eq) ended outline 0 path.asks _ _ _
          (List.all_eq_true.mp covers path mem) is.asks rfl all (same C _ (calldata_words sane.1.2))
      · cases covers
    · cases at_
  · cases read

end HairyCairoChecker.Improve.Paths
