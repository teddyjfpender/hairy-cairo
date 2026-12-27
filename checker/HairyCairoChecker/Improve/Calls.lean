import HairyCairoSpec.Calls.Behaviour
import HairyCairoChecker.Improve.PathsSound

/-! # The runs of a compiled class as calls that a person reads

`HairyCairoSpec.Calls.Call` is the format of properties: calldata, requests with answers, ending. This file reads a run
in that format and proves the bridge.

* `callOf` reads the arguments of an entry point and what the run shows. It is the definition to review.
* `Optimized.Serves` says that every accepted run of a CASM from one offset is such a call and has a property.
* `Optimized.Valid.on_calls`: if the property holds on all paths of the **original Sierra** entry point, then it holds for every
  accepted run of the CASM of **each** class that `accept` accepted as its successor, the original itself included.
* `Optimized.Valid.answers` goes from the offset to the selector, with the table of entry points of the class.

**Gas.** The optimized class may finish a call where the original runs out of gas. So it is not enough that a property
holds for the calls that the original finishes with the gas of the call. `Original` asks for it on all paths of the original, whatever
each gas test says and whatever Starknet answers to the same request at another gas level. A property of this format does not
see gas, so nothing else is lost.
-/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.V1 (Sierra Casm Cert)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Trust (AirFns)

/-! ## How a run is read -/

/-- What the hash builtins compute, on numbers. -/
def hashes (F : AirFns) : Calls.Hashes where
  pedersen x y := ((F.pedersen [Felt.ofNat' x, Felt.ofNat' y]).headD 0).val

/-- Words as numbers. -/
def wordsOf (v : List Felt) : List Calls.Word := v.map (·.val)

/-- The selector word of a system call: its name as a short string. -/
def codeOf (name : String) : Felt := Felt.ofInt (SystemCall.selector ⟨name, [], []⟩)

/-- A request as a person reads it. One with other arguments than these is `other`. -/
def requestOf (selector : Felt) (args : List (List Felt)) : Calls.Request :=
  if selector = codeOf "GetExecutionInfo" ∧ args = [] then .info
  else if selector = codeOf "StorageRead" then match args with
    | [[domain], [address]] => if domain = 0 then .read address.val else .other selector.val (args.map wordsOf)
    | _ => .other selector.val (args.map wordsOf)
  else if selector = codeOf "StorageWrite" then match args with
    | [[domain], [address], [value]] =>
      if domain = 0 then .write address.val value.val else .other selector.val (args.map wordsOf)
    | _ => .other selector.val (args.map wordsOf)
  else if selector = codeOf "EmitEvent" then match args with
    | [keys, data] => .emit (wordsOf keys) (wordsOf data)
    | _ => .other selector.val (args.map wordsOf)
  else .other selector.val (args.map wordsOf)

/-- An answer as a person reads it. The first two words of the execution info point to more data in the memory of the
run. They mean nothing outside of it, so they are left out. -/
def answerOf (request : Calls.Request) : Answer → Option Calls.Answer
  | .done data => some (.done (data.map fun v => wordsOf (if request = .info then v.drop 2 else v)))
  | .failed reason => some (.failed (wordsOf reason))
  | .garbled => none

/-- The exchanges, or nothing if one of the replies is no reply. -/
def exchangesOf : Trace Request Reply → Option (List Calls.Exchange)
  | [] => some []
  | e :: rest =>
    let request := requestOf e.request.selector e.request.args
    match answerOf request e.response.answer, exchangesOf rest with
    | some answer, some more => some (⟨request, answer⟩ :: more)
    | _, _ => none

/-- An array as a value: its first cell, and the cell after its last one. Both are field elements. -/
def arrayOf : Val → Option (Nat × Nat)
  | .cons (.word a) (.cons (.word b) .nil) => if a < PRIME ∧ b < PRIME then some (a, b) else none
  | _ => none

/-- **How the results of an entry point are read.** The last one is a `PanicResult<(Span<felt252>,)>`. -/
def endingIn (H : Heap) (results : List Val) : Ending := match results.getLast? with
  | some (.variant 0 (.cons (.cons data .nil) .nil)) => match arrayOf data with
    | some (a, b) => .returned (Shape.span H a b)
    | none => .malformed
  | some (.variant 1 (.cons _ (.cons data .nil))) => match arrayOf data with
    | some (a, b) => .panicked (Shape.span H a b)
    | none => .malformed
  | _ => .malformed

/-- The ending as a person reads it. -/
def endedAs : Ending → Option Calls.Ending
  | .returned data => some (.returned (wordsOf data))
  | .panicked data => some (.panicked (wordsOf data))
  | _ => none

/-- The calldata: the last argument of an entry point is a `Span<felt252>`. -/
def calldataIn (H : Heap) (args : List Val) : Option (List Felt) := match args.getLast? with
  | some (.cons data .nil) => (arrayOf data).map fun (a, b) => Shape.span H a b
  | _ => none

/-- **A finished run as a call.** `H` is the memory of the run, `args` are the arguments of the entry point, and `z` is what
the run shows, with its results read by `endingIn H`. -/
def callOf (H : Heap) (args : List Val) (z : Observation) : Option Calls.Call :=
  match calldataIn H args, exchangesOf z.1, endedAs z.2.ending with
  | some calldata, some exchanges, some ending => some ⟨wordsOf calldata, exchanges, ending⟩
  | _, _, _ => none

/-! ## Gas is not part of a call -/

theorem exchangesOf_blind : ∀ {s t : Trace Request Reply},
    s.map (fun e => (e.request.selector, e.request.args, e.response.answer)) =
      t.map (fun e => (e.request.selector, e.request.args, e.response.answer)) → exchangesOf s = exchangesOf t
  | [], [], _ => rfl
  | e :: s, f :: t, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨a, b, c⟩, more⟩ := h
    simp only [exchangesOf, a, b, c, exchangesOf_blind more]
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem callOf_blind {H : Heap} {args : List Val} {y z : Observation} (h : content y = content z) :
    callOf H args y = callOf H args z := by
  simp only [content, Prod.mk.injEq] at h
  simp only [callOf, exchangesOf_blind h.1, h.2]

/-! ## Every accepted run can be read -/

/-- The function has the form of an entry point of a contract: the last argument is a `Span<felt252>`, and the last result is
a `PanicResult<(Span<felt252>,)>`. -/
def Join.wraps (J : Join) (entry : Nat) : Bool := J.code.funcs.all fun f =>
  J.pair.new.listing.funcs[entry]? != some (f.entry, f.params.map (·.1)) ||
  match (J.shapesOf (f.params.map (·.2))).bind (·.getLast?), (J.shapesOf f.rets).bind (·.getLast?) with
  | some (.struct [.array _]), some (.enum [.struct [.struct [.array _]], .struct [_, .array _]]) => true
  | _, _ => false

private theorem last_read : ∀ {ss : List Shape} {vs : List Value} {s : Shape}, AllFit ss vs → ss.getLast? = some s →
    ∃ v, (readings ss vs).getLast? = some (s.read v) ∧ s.Fits v
  | [], _, _, _, h => by cases h
  | [s'], [v], s, fit, h => by cases h; exact ⟨v, rfl, fit.2 (s', v) (by simp)⟩
  | s' :: s'' :: ss, v :: v' :: vs, s, fit, h => by
    have rest : AllFit (s'' :: ss) (v' :: vs) := ⟨by simpa using fit.1, fun p mem => fit.2 p (by
      simp only [List.zip_cons_cons, List.mem_cons] at mem ⊢; exact .inr mem)⟩
    obtain ⟨w, eq, good⟩ := last_read rest (by simpa [List.getLast?_cons_cons] using h)
    exact ⟨w, by simpa [readings, List.getLast?_cons_cons] using eq, good⟩
  | [_], [], _, fit, _ | [_], _ :: _ :: _, _, fit, _ | _ :: _ :: _, [], _, fit, _ | _ :: _ :: _, [_], _, fit, _ => by
    have := fit.1; simp at this

private theorem array_read {n : Nat} {v : Value} (h : Shape.Fits (.array n) v) :
    ∃ a b, arrayOf (Shape.kept v) = some (a, b) := by
  simp only [Shape.Fits] at h
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = [a, b] := by
    match v, h with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  exact ⟨a.val, b.val, ite_eq_left ⟨a.isLt, b.isLt⟩⟩

private theorem answered_all : ∀ {t : Trace Request Reply}, (∀ e ∈ t, e.response.answer ≠ .garbled) →
    ∃ xs, exchangesOf t = some xs
  | [], _ => ⟨[], rfl⟩
  | e :: t, h => by
    obtain ⟨xs, eq⟩ := answered_all fun e mem => h e (List.mem_cons_of_mem _ mem)
    have here := h e (List.mem_cons_self ..)
    simp only [exchangesOf, eq]
    cases a : e.response.answer with
    | garbled => exact (here a).elim
    | done | failed => exact ⟨_, rfl⟩

/-- Every accepted run of a function with the form of an entry point is a call. -/
theorem Join.Genuine.call {J : Join} {R : RunContext} {i : Input Val} {y : Shown} (h : J.Genuine (endingIn R.heap) i y)
    (wraps : J.wraps i.entry = true) : ∃ call, callOf R.heap i.args (observed y) = some call := by
  obtain ⟨⟨f, mem, named, ss, ts, args, vs, takes, gives, fit, fits, same, ending⟩, answered⟩ := h
  have form := List.all_eq_true.mp wraps f mem
  rw [named, takes, gives] at form
  simp only [bne_self_eq_false, Bool.false_or, Option.bind_some] at form
  split at form
  · rename_i p a q s b last_in last_out
    obtain ⟨xs, exchanges⟩ := answered_all (t := (observed y).1) answered
    obtain ⟨v, eq, good⟩ := last_read fit last_in
    obtain ⟨w, eq', good'⟩ := last_read fits last_out
    have calldata : ∃ d, calldataIn R.heap i.args = some d := by
      rw [same]
      unfold calldataIn
      rw [eq]
      simp only [Shape.Fits, Shape.FitsAll] at good
      obtain ⟨x, z, arr⟩ := array_read (n := a) (by simpa only [Shape.Fits] using good.1)
      simp only [Shape.read, Shape.readAll, Val.list, arr, Option.map_some]
      exact ⟨_, rfl⟩
    have ended : ∃ e, endedAs (observed y).2.ending = some e := by
      show ∃ e, endedAs y.2.ending = some e
      rw [ending]
      unfold endingIn
      rw [eq']
      simp only [Shape.Fits] at good'
      obtain ⟨c, inner, rfl, -, good'⟩ := good'
      simp only [Shape.read]
      generalize Shape.chosen _ c = k at good' ⊢
      rcases k with _ | _ | k
      · simp only [Shape.FitsVariant, Shape.Fits, Shape.FitsAll] at good'
        obtain ⟨x, z, arr⟩ := array_read (n := q) (by simpa only [Shape.Fits] using good'.1.1)
        simp only [Shape.readVariant, Shape.read, Shape.readAll, Val.list, arr]
        exact ⟨_, rfl⟩
      · simp only [Shape.FitsVariant, Shape.Fits, Shape.FitsAll] at good'
        obtain ⟨x, z, arr⟩ := array_read (n := b) (by simpa only [Shape.Fits] using good'.2.1)
        simp only [Shape.readVariant, Shape.read, Shape.readAll, Val.list, arr]
        exact ⟨_, rfl⟩
      · simp [Shape.FitsVariant] at good'
    obtain ⟨d, calldata⟩ := calldata
    obtain ⟨e, ended⟩ := ended
    exact ⟨⟨wordsOf d, xs, e⟩, by simp only [callOf, calldata, exchanges, ended]⟩
  · cases form

/-! ## The bridge -/

variable {x : Optimized} {old new : Sierra} {c : Casm} {cert : Cert}

/-- **The property holds on every path of this entry point of the original Sierra**, whatever each gas test says. `entry` is
its place in the comparison. This is what one proves, once. `Paths.explore_sound` lists the paths. -/
def Original (J : Join) (entry : Nat) (φ : Calls.Property) : Prop :=
  ∀ (F : AirFns) (R : RunContext) (refund : Nat → List Val → Nat) (i : Input Val), Sane F R → i.entry = entry →
  ∀ y : Shown, (J.original F R refund (endingIn R.heap)).free J.pair.old.listing ⟨i, trivial⟩ (y.1, some y.2) →
  ∀ call, callOf R.heap i.args (observed y) = some call → φ (hashes F) call

/-- **Every accepted run of the CASM from this offset is a call, and the property holds for it.** The premises about a run are
those of `Join.EveryRun`. -/
def Optimized.Serves (x : Optimized) (c : Casm) (cert : Cert) (offset : Nat) (φ : Calls.Property) : Prop :=
  ∃ entry,
    -- There is a function at this offset, so the rest is not empty.
    (∃ f, (f, some offset) ∈ x.join.code.funcs.zip cert.entries ∧
      x.join.pair.new.listing.funcs[entry]? = some (f.entry, f.params.map (·.1))) ∧
    -- All runs that start at this offset are runs of this one entry point of the comparison.
    (∀ f j, (f, some offset) ∈ x.join.code.funcs.zip cert.entries →
      x.join.pair.new.listing.funcs[j]? = some (f.entry, f.params.map (·.1)) → j = entry) ∧
    x.join.EveryRun x.types c cert x.report fun F R _ decode i y => i.entry = entry → decode = endingIn R.heap →
      ∃ call, callOf R.heap i.args (observed y) = some call ∧ φ (hashes F) call

/-- **From the original Sierra to the CASM of every accepted class.** -/
theorem Optimized.Valid.on_calls (h : x.Valid old new c cert) {entry : Nat} {φ : Calls.Property}
    (wraps : x.join.wraps entry = true) (proved : Original x.join entry φ) :
    x.join.EveryRun x.types c cert x.report fun F R _ decode i y => i.entry = entry → decode = endingIn R.heap →
      ∃ call, callOf R.heap i.args (observed y) = some call ∧ φ (hashes F) call := by
  refine (joined_run_genuine h.ok h.typable h.checked h.complete).mono
    fun F R refund decode i y ⟨⟨sane, run⟩, genuine⟩ here eq => ?_
  subst eq
  obtain ⟨call, read⟩ := genuine.call (R := R) (by rw [here]; exact wraps)
  refine ⟨call, read, ?_⟩
  exact (h.cheaper (fun _ => false) F R refund (endingIn R.heap)).carry_blind
    (φ := fun z => ∀ call, callOf R.heap i.args z = some call → φ (hashes F) call)
    (fun y z same has call read => has call (by rwa [callOf_blind same]))
    (proved F R refund i sane here) run call read

/-! ## Selectors -/

/-- One row of the table of entry points of a class: the selector, the id of the Sierra function, and its offset in the
CASM. `hc certify` writes the table to `class-entries.json` and checks it against the class file. -/
abbrev Doors := List (Nat × Nat × Nat)

/-- The offset leads to this entry point of the comparison and to no other one. -/
def Optimized.opens (x : Optimized) (cert : Cert) (offset entry : Nat) : Bool :=
  ((x.join.code.funcs.zip cert.entries).any fun (f, at_) => at_ == some offset &&
    x.join.pair.new.listing.funcs[entry]? == some (f.entry, f.params.map (·.1))) &&
  (x.join.code.funcs.zip cert.entries).all fun (f, at_) => at_ != some offset ||
    (List.range x.join.pair.new.listing.funcs.size).all fun j =>
      x.join.pair.new.listing.funcs[j]? != some (f.entry, f.params.map (·.1)) || j == entry

theorem Optimized.opens_sound {offset entry : Nat} (h : x.opens cert offset entry = true) :
    (∃ f, (f, some offset) ∈ x.join.code.funcs.zip cert.entries ∧
      x.join.pair.new.listing.funcs[entry]? = some (f.entry, f.params.map (·.1))) ∧
    ∀ f j, (f, some offset) ∈ x.join.code.funcs.zip cert.entries →
      x.join.pair.new.listing.funcs[j]? = some (f.entry, f.params.map (·.1)) → j = entry := by
  simp only [Optimized.opens, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨f, at_⟩, mem, rfl, is⟩, h⟩ := h
  refine ⟨⟨f, mem, is⟩, fun f j mem named => ?_⟩
  have all := List.all_eq_true.mp h _ mem
  simp only [bne_self_eq_false, Bool.false_or] at all
  have inside := (Array.getElem?_eq_some_iff.mp named).1
  simpa [named] using List.all_eq_true.mp all j (List.mem_range.mpr inside)

/-- **The class answers this selector with the property.** There is a row for the selector, and each accepted run from the
offset of such a row is a call with the property. -/
def Optimized.Answers (x : Optimized) (c : Casm) (cert : Cert) (doors : Doors) (selector : Nat) (φ : Calls.Property) :
    Prop :=
  (∃ row ∈ doors, row.1 = selector) ∧ ∀ row ∈ doors, row.1 = selector → x.Serves c cert row.2.2 φ

/-- The selector leads to this entry point of the comparison, which has the form of one. -/
def Optimized.leads (x : Optimized) (cert : Cert) (doors : Doors) (selector entry : Nat) : Bool :=
  x.join.wraps entry && (doors.any fun row => row.1 == selector) &&
    doors.all fun row => row.1 != selector || x.opens cert row.2.2 entry

/-- **A property of one entry point of the original Sierra holds for the CASM of every accepted class, by selector.** `leads`
compares the table of the class with the pair. It runs outside the kernel. -/
theorem Optimized.Valid.answers (h : x.Valid old new c cert) {doors : Doors} {selector entry : Nat} {φ : Calls.Property}
    (leads : x.leads cert doors selector entry = true) (proved : Original x.join entry φ) :
    x.Answers c cert doors selector φ := by
  simp only [Optimized.leads, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq] at leads
  obtain ⟨⟨wraps, row, mem, is⟩, all⟩ := leads
  refine ⟨⟨row, mem, is⟩, fun row mem is => ?_⟩
  have opens := Optimized.opens_sound (h := show x.opens cert row.2.2 entry = true by simpa [is] using all row mem)
  exact ⟨entry, opens.1, opens.2, h.on_calls wraps proved⟩

/-- A weaker property holds as well. -/
theorem Optimized.Answers.mono {doors : Doors} {selector : Nat} {φ ψ : Calls.Property}
    (h : x.Answers c cert doors selector φ) (sub : ∀ H call, φ H call → ψ H call) : x.Answers c cert doors selector ψ :=
  ⟨h.1, fun row mem is => by
    obtain ⟨entry, here, door, every⟩ := h.2 row mem is
    exact ⟨entry, here, door, every.mono fun F R _ decode i y has here eq => by
      obtain ⟨call, read, holds⟩ := has here eq
      exact ⟨call, read, sub _ _ holds⟩⟩⟩

end HairyCairoChecker.Improve
