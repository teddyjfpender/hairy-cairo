import HairyCairoSpec.Improve.Sure
import HairyCairoChecker.Improve.PathsSound
import HairyCairoChecker.Target.Realize
import HairyCairoChecker.Starknet.Bounded

/-! # From a proof about the CASM of the original

`Improve/Carry` needs a property that was proved about the **Sierra** of the original. Here the property was proved about
all accepted runs of the **CASM** of the original. That says nothing about a Sierra path that no accepted run of this
CASM takes, and the optimized program may take such a path (`Improve/RealizedControls`). So the other direction is
needed: each relevant Sierra path has an accepted run.

* `Join.Realized` is the exact statement for one path: some accepted run of the CASM shows this content however one reads
  the run. Equivalently (`Join.Realized.tells`), what holds for all accepted runs holds for this content.
* `Optimized.Valid.from_casm` turns a property of all accepted runs of the original CASM into one of the optimized
  CASM, if the paths of the original are realized. `Join.Realized.needed` shows that nothing weaker works: a content that
  the optimized CASM must show and that the original does not realize gives a property that does not transfer.
* `Repeats.realized` proves that all paths are realized for a class of programs, with the run of the reference prover
  (`Target.planned_run`). The checks of the class are decidable. It has no gas test, no system call, no dictionary and
  no hash builtin, so **no contract entry point is in it**.
* `Optimized.Valid.from_original` puts both together.
-/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.V1 (Sierra Casm Cert)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Casm (Memory Registers Loaded RunS CellRef)
open HairyCairoSpec.Simulation (Listing Row)
open HairyCairoSpec.Trust (AirFns)
open HairyCairoChecker.V1.Target (Input Artifact Contained Answers abi)
open HairyCairoSpec.Refine (FieldMemory stackRef paramCells RefExpr)

/-! ## The statement -/

/-- What a finished call shows without its gas: the exchanges with Starknet, and how it ends. -/
abbrev Content := List (Felt × List (List Felt) × Answer) × Ending

/-- A property of a call: the position of the entry point, the contents of the arguments, and what the call shows. It
sees neither gas, nor the memory of the run, nor the host. -/
abbrev Told := Nat → List Val → Content → Prop

/-- A run that is read with `dec` has the property. -/
def Tells (dec : List Val → Ending) (ψ : Told) : Join.Showing := fun _ _ _ decode i y =>
  decode = dec → ψ i.entry i.args (content (observed y))

/-- **Some accepted run of the CASM shows this content, however one reads the run.** The definition says that not every
accepted run has a reading that shows something else. -/
def Join.Realized (J : Join) (D : Std.HashMap Nat Ty) (c : Casm) (cert : Cert) (k : V1.Report)
    (dec : List Val → Ending) : Told := fun j args w =>
  ¬ J.EveryRun D c cert k (Tells dec fun j' args' w' => ¬ (j' = j ∧ args' = args ∧ w' = w))

variable {J : Join} {D : Std.HashMap Nat Ty} {c : Casm} {cert : Cert} {k : V1.Report} {dec : List Val → Ending}

/-- **What holds for every accepted run holds for each realized content.** -/
theorem Join.Realized.tells {ψ : Told} {j : Nat} {args : List Val} {w : Content}
    (real : J.Realized D c cert k dec j args w) (all : J.EveryRun D c cert k (Tells dec ψ)) : ψ j args w :=
  Classical.byContradiction fun no => real <| all.mono fun F R refund decode i y h eq same => by
    have := h eq
    rw [same.1, same.2.1, same.2.2] at this
    exact no this

/-- `Realized` is the strongest thing that proofs about all accepted runs can use. -/
theorem Join.realized_iff {j : Nat} {args : List Val} {w : Content} : J.Realized D c cert k dec j args w ↔
    ∀ ψ : Told, J.EveryRun D c cert k (Tells dec ψ) → ψ j args w :=
  ⟨fun real _ all => real.tells all, fun h all => h _ all ⟨rfl, rfl, rfl⟩⟩

/-- **Nothing weaker works.** If each property of all accepted runs of `c` is one of all accepted runs of `c'`, then `c`
realizes all that `c'` realizes. -/
theorem Join.Realized.needed {J' : Join} {D' : Std.HashMap Nat Ty} {c' : Casm} {cert' : Cert} {k' : V1.Report}
    (transfer : ∀ ψ : Told, J.EveryRun D c cert k (Tells dec ψ) → J'.EveryRun D' c' cert' k' (Tells dec ψ))
    {j : Nat} {args : List Val} {w : Content} (real : J'.Realized D' c' cert' k' dec j args w) :
    J.Realized D c cert k dec j args w := fun all => real (transfer _ all)

variable {x : Optimized} {old new : Sierra}

/-- **A property of all accepted runs of the original CASM holds for all accepted runs of the optimized CASM**, if the
original CASM realizes what the paths of the original Sierra show. `J`, `D`, `c`, `cert` and `k` are those of the original,
compiled and checked by itself. The paths are all paths, whatever each gas test says (`Level.free`). -/
theorem Optimized.Valid.from_casm {c' : Casm} {cert' : Cert} (h : x.Valid old new c' cert') {ψ : Told}
    (realized : ∀ F R refund i, Sane F R → ∀ y : Shown,
      (x.join.original F R refund dec).free x.join.pair.old.listing ⟨i, trivial⟩ (y.1, some y.2) →
        J.Realized D c cert k dec i.entry i.args (content (observed y)))
    (told : J.EveryRun D c cert k (Tells dec ψ)) :
    x.join.EveryRun x.types c' cert' x.report (Tells dec ψ) := by
  have covers := h.carry_blind (φ := fun F R decode i z => decode = dec → ψ i.entry i.args (content z))
    (fun F R decode i y z same has eq => same ▸ has eq)
    fun F R refund decode i sane y path eq => (realized F R refund i sane y (eq ▸ path)).tells told
  exact covers

/-! ## The memory of the reference prover, indexed by field elements -/

/-- The memory of the prover with zeros in its unset cells, repeated so that addresses are field elements. -/
def around (m : Memory) : Memory := fun a => some ((m (a % PRIME)).getD 0)

theorem around_total (m : Memory) (a : Nat) : (around m a).isSome := rfl

theorem around_field (m : Memory) : FieldMemory (around m) := fun a => by simp only [around, Nat.mod_mod]

private theorem around_low {m : Memory} {a : Nat} (small : a < PRIME) : around m a = some ((m a).getD 0) := by
  simp only [around, Nat.mod_eq_of_lt small]

private theorem around_le {m : Memory} (high : ∀ a, PRIME ≤ a → m a = none) : m.Le (around m) := fun a v h => by
  have small : a < PRIME := Nat.lt_of_not_le fun no => by rw [high a no] at h; cases h
  rw [around_low small, h, Option.getD_some]

open HairyCairoSpec.Target in
private theorem accepts_around {P I : Type} {abi : HairyCairoSpec.Target.Abi P I} {b : P} {i : I} {l : Layout} {e n : Nat}
    {m : Memory} {z : Registers} (h : Accepts abi b i l e m n z) (tight : Tight m z (abi.base i) (abi.slot i))
    (high : ∀ a, PRIME ≤ a → m a = none) : Accepts abi b i l e (around m) n z where
  ok := h.ok
  loaded k hk := around_le high _ _ (h.loaded k hk)
  params := paramCells_mono (around_le high) h.params
  ret := around_le high _ _ h.ret
  saved := around_le high _ _ h.saved
  run := h.run.extend (around_le high)
  done := h.done
  checked := by
    intro q hq Q read
    obtain ⟨R, own, -⟩ := tight q hq
    obtain ⟨a, address, cell⟩ := Option.bind_eq_some_iff.mp own
    have same : CellRef.read (around m) z ⟨.ap, -(q : Int)⟩ = some R := by
      simp only [CellRef.read, address, Option.bind_some]
      exact around_le high _ _ cell
    cases read.symm.trans same
    have seg := h.checked q hq Q own
    refine ⟨seg.le, seg.bound, fun a lo hi v hv => ?_⟩
    have bound := seg.bound
    rw [around_low (by rw [PRIME_eq]; omega)] at hv
    cases old : m a with
    | none => rw [old] at hv; cases hv; decide
    | some w => rw [old] at hv; cases hv; exact seg.valid a lo hi _ old
  short := h.short

/-! ## The checks -/

/-- The value of this implementation does not depend on what the hash builtins compute. -/
def hashless : Impl → Bool
  | .builtin _ => false
  | _ => true

theorem outcome_hashless {i : Impl} (h : hashless i = true) (F F' : AirFns) (vs : List Val) :
    Join.outcome F i vs = Join.outcome F' i vs := by
  cases i <;> first | rfl | cases h

/-- What two comparisons say together about a declaration. -/
def kindOf (J J' : Join) (lib : Nat) : Option Kind :=
  match J.pair.decl lib, J'.pair.decl lib with
  | some (.known op), some (.known op') => if op = op' then some (.op op) else none
  | some (.function n), some (.function n') => some <| match J.impl lib 0, J'.impl lib 0 with
    | some i, some i' => if n = n' ∧ i = i' ∧ hashless i = true then .sure else .other
    | _, _ => .other
  | some .other, some .other => some .other
  | _, _ => none

/-- The kinds are right in both models, for all memories, hash builtins and refunds. -/
theorem kindOf_fits {J J' : Join} {F F' : AirFns} {R R' : RunContext} {refund refund' : Nat → List Val → Nat} :
    ∀ lib k a a', kindOf J J' lib = some k → model (J.others F R refund) J.pair.decl lib = some a →
      model (J'.others F' R' refund') J'.pair.decl lib = some a' → k.Fits a a' := by
  intro lib k a a' kind left right
  unfold kindOf at kind
  split at kind
  · rename_i op op' d d'
    split at kind <;> cases kind
    rename_i eq; subst eq
    simp only [model, d, d', Option.some.injEq] at left right
    exact ⟨left.symm, right.symm⟩
  · rename_i n n' d d'
    simp only [model, d, d', Option.some.injEq] at left right
    subst left; subst right
    cases kind
    split
    · rename_i i i' im im'
      split
      · rename_i eq
        obtain ⟨rfl, rfl, free⟩ := eq
        refine ⟨_, _, _, _, _, _, rfl, rfl, fun vs b outs b' outs' one two => ?_⟩
        simp only [Others.call, Join.others, Join.apply, im, im', Option.bind_eq_bind, Option.bind_some,
          outcome_hashless free F' F] at one two
        cases one.symm.trans two
        exact ⟨rfl, rfl⟩
      · exact ⟨_, _, _, _, _, _, rfl, rfl⟩
    · exact ⟨_, _, _, _, _, _, rfl, rfl⟩
  · rename_i d d'
    simp only [model, d, d', Option.some.injEq] at left right
    subst left; subst right
    cases kind
    exact ⟨_, _, _, _, _, _, rfl, rfl⟩
  · cases kind

/-- Where the prover puts the range-check segment. -/
def seat : Nat := 5 * 2 ^ 60

open HairyCairoSpec.Refine.TypedFlow in
/-- An argument of this type can be given to the reference prover: a number below a limit, a field element, the
range-check pointer or the gas counter. -/
def seatable : HairyCairoSpec.Refine.TypedFlow.Ty → Shape → Bool
  | .mk _ [.field], .word _ => true
  | .mk _ [.word b], .word (some n) => n ≤ 2 ^ b
  | .mk _ [.rc], .blank n => n == 1
  | .mk _ [.gas], .gas => true
  | _, _ => false

open HairyCairoSpec.Refine.TypedFlow in
/-- The same argument with the range-check pointer of the prover, and no gas. -/
def seated : HairyCairoSpec.Refine.TypedFlow.Ty → Value → Value
  | .mk _ [.rc], _ => [Felt.ofNat' seat]
  | .mk _ [.gas], _ => [0]
  | _, v => v

/-- **The check of the original**, compiled by itself (`J`), for the class of `Repeats`: no system call, no dictionary, no
builtin but range checks, all types known, and simple arguments. -/
def Join.still (J : Join) (D : Std.HashMap Nat Ty) : Bool :=
  ((List.range J.pair.new.listing.rows.size).all fun i => match J.libAt i with
    | some lib => (J.call lib).isNone && J.pair.decl lib != some .squash && J.prepared D lib i &&
        (J.impl lib i).all (fun op => (V1.Provenance.needs op).isEmpty) &&
        (match J.pair.decl lib with | some (.syscall _) => false | _ => true) &&
        ((J.signature[lib]?).map (·.results)).all fun tss => tss.zipIdx.all fun (us, b) =>
          (List.range us.length).all fun k => J.settled D lib i b k
    | none => true) &&
  J.code.funcs.all fun f => V1.Target.entersOk J.code f &&
    match V1.Automatic.inputDomains J.code f, J.shapesOf (f.params.map (·.2)), J.tys D (f.params.map (·.2)) with
    | some ins, some ss, some us => ins.length == ss.length && (ins.zip ss).all (fun x => seatable x.1 x.2) &&
        (us.zip ss).all fun x => simple x.1 x.2
    | _, _, _ => false

/-- **The check that ties the comparison `J` of the optimized program to the original compiled by itself, `J'`**: the same
rows and entry points, with arguments of the same shapes, and a table `T` with which the paths of the original from one entry point end alike. -/
def Join.repeats (J J' : Join) (T : Grips) : Bool :=
  J.pair.old.listing.rows == J'.pair.new.listing.rows && J.pair.old.listing.funcs == J'.pair.new.listing.funcs &&
    (J'.pair.new.listing.funcs.all fun (e, ps) => T.ok (kindOf J J') J'.pair.new.listing e ps) &&
    (List.range J.pair.new.listing.funcs.size).all fun j => J.code.funcs.all fun f =>
      J.pair.new.listing.funcs[j]? != some (f.entry, f.params.map (·.1)) ||
        J'.code.funcs.any fun g => J'.pair.new.listing.funcs[j]? == some (g.entry, g.params.map (·.1)) &&
          match J.shapesOf (f.params.map (·.2)), J'.shapesOf (g.params.map (·.2)) with
          | some ss, some ss' => Shape.beqs ss ss'
          | _, _ => false

/-- `dec` does not look at what a prover may choose in the results of an entry point, such as the address of the array
with the data of a panic. -/
def Reads (J : Join) (T : Grips) (dec : List Val → Ending) : Prop :=
  ∀ (j e : Nat) (ps : List Nat), J.pair.new.listing.funcs[j]? = some (e, ps) → ∀ f G, T.here[e]? = some (some (f, G)) →
    ∀ vs ws, AllRel (T.result f) vs ws → dec vs = dec ws

/-- **The original is in the class.** `x₀` is the original, compared with any predecessor (with itself will do), `c` and `cert`
are its CASM, `x` is the comparison with the optimized program. All fields but `answers` are checks that run on the files.
`answers` follows from the typing gate (`Target.Admitted.answers`): every call returns, and never leaves the
preconditions of its operations. -/
structure Repeats (x x₀ : Optimized) (c : Casm) (cert : Cert) (T : Grips) : Prop where
  /-- The control flow stays in the code. -/
  inside : V1.Target.contained x₀.join.code ⟨c, cert, x₀.join.md, x₀.report⟩ = true
  /-- The reference prover has a plan for every statement. -/
  planned : V1.Target.planned x₀.join.code ⟨c, cert, x₀.join.md, x₀.report⟩ = true
  /-- Every call has an answer. -/
  answers : ∀ i : Input x₀.join.code, ∃ render, Answers x₀.join.code x₀.join.md i render
  /-- No host, no builtin but range checks, simple arguments. -/
  still : x₀.join.still x₀.types = true
  /-- The same original, with paths that end alike. -/
  same : x.join.repeats x₀.join T = true

/-! ## The class -/

/-- The host is never asked. -/
private def silentHost : EndToEnd.Env Request Reply := fun _ _ => ⟨0, .garbled⟩

/-- A choice of the hash builtins that the premise about the curve allows. -/
private def plainFns : AirFns := ⟨fun _ => [], fun _ => [], fun xs => xs.take 2⟩

private theorem plain_curved : Infer.Curved plainFns := fun u v _ _ _ on _ => ⟨u, v, rfl, on⟩

private theorem libAt_row {J : Join} {i lib : Nat} (h : J.libAt i = some lib) : i < J.pair.new.listing.rows.size := by
  simp only [Join.libAt] at h
  split at h
  · rename_i row; exact (Array.getElem?_eq_some_iff.mp row).1
  · cases h

/-- What `Join.still` says about one statement. -/
private theorem still_row (still : J.still D = true) {i lib : Nat} (named : J.libAt i = some lib) :
    J.call lib = none ∧ J.pair.decl lib ≠ some .squash ∧ J.prepared D lib i = true ∧
      (∀ op, J.impl lib i = some op → V1.Provenance.needs op = []) ∧ (∀ ws, J.pair.decl lib ≠ some (.syscall ws)) ∧
      ∀ b us k, J.signature[lib]? >>= (·.results[b]?) = some us → k < us.length → J.settled D lib i b k = true := by
  simp only [Join.still, Bool.and_eq_true] at still
  have here := List.all_eq_true.mp still.1 i (List.mem_range.mpr (libAt_row named))
  simp only [named, Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq] at here
  obtain ⟨⟨⟨⟨⟨call, squash⟩, prep⟩, impl⟩, sys⟩, results⟩ := here
  refine ⟨call, squash, prep, fun op eq => ?_, fun ws eq => ?_, fun b us k branch lt => ?_⟩
  · simpa [eq] using impl
  · simp [eq] at sys
  · obtain ⟨g, sig, branch⟩ := Option.bind_eq_some_iff.mp branch
    simp only [sig, Option.map_some, Option.all_some, List.all_eq_true] at results
    exact results (us, b) (List.mem_zipIdx_iff_getElem?.mpr branch) k (List.mem_range.mpr lt)

/-- For such a program the run has to supply only the table of prices. -/
private theorem still_supplied (still : J.still D = true) {R : RunContext} {arrived performed}
    (costs : HairyCairoSpec.Trust.BuiltinCosts R) : J.Supplied D R plainFns arrived performed where
  results := fun i b ins outs lib us ts k t w _ named branch known at_ _ settled _ => by
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [HairyCairoSpec.Refine.mapM_length known] at lt
    rw [(still_row still named).2.2.2.2.2 b us k branch lt] at settled
    cases settled
  replies := fun i b ins outs lib ss ts _ named call _ _ => by
    rw [(still_row still named).1] at call; cases call
  operands := fun i ins lib sem _ named _ no => by
    rw [(still_row still named).2.2.1] at no; cases no
  builtins := fun i b ins outs lib op _ named impl K a mem => by
    rw [(still_row still named).2.2.2.1 op impl] at mem; cases mem
  curve := plain_curved
  costs := costs

/-- Nothing is asked. -/
private theorem still_asks (still : J.still D = true) (H : Heap) : ∀ L : List Join.Entry, asks (J.marks H L) = []
  | [] => rfl
  | x :: L => by
    have rest := still_asks still H L
    have append : ∀ a b : List Mark, asks (a ++ b) = asks a ++ asks b := by
      intro a b
      induction a with
      | nil => rfl
      | cons m a ih => cases m <;> simp [asks, ih]
    have one : asks (J.shown H x) = [] := by
      obtain ⟨i, b, ins, res⟩ := x
      simp only [Join.shown, Option.bind_eq_bind]
      cases named : J.libAt i with
      | none => rfl
      | some lib =>
        have sys := (still_row still named).2.2.2.2.1
        simp only [Option.bind_some]
        cases d : J.pair.decl lib with
        | none => rfl
        | some d' =>
          cases d' with
          | syscall ws => exact absurd d (sys ws)
          | known op =>
            simp only [Option.bind_some]
            split
            · rename_i eq; cases eq
            · split <;> rfl
            · rfl
          | _ => rfl
    simp only [Join.marks, List.flatMap_cons] at rest ⊢
    rw [append, one, rest]
    rfl

private theorem still_hosted (still : J.still D = true) (R : RunContext) (L : List Join.Entry) :
    J.Hosted R (fun _ _ => 0) silentHost L where
  refunds := fun x _ lib _ _ named squash => absurd squash (still_row still named).2.1
  host := by rw [still_asks still]; trivial

open HairyCairoSpec.Refine.TypedFlow in
private theorem seat_one {ty : HairyCairoSpec.Refine.TypedFlow.Ty} {s : Shape} {v : Value} (ok : seatable ty s = true)
    (here : s.Fits v) : ty.Valid (seated ty v) ∧ s.Fits (seated ty v) ∧ s.read (seated ty v) = s.read v ∧
      (∀ c, s = .gas → seated ty v = [c] → c = 0) := by
  unfold seatable at ok
  split at ok
  · rename_i tag l
    refine ⟨?_, here, rfl, nofun⟩
    have : ∃ a, v = [a] := by
      cases l with
      | none => exact List.length_eq_one_iff.mp here
      | some n => obtain ⟨a, eq, _⟩ := here; exact ⟨a, eq⟩
    obtain ⟨a, rfl⟩ := this
    exact .cons trivial .nil
  · rename_i tag b n
    obtain ⟨a, rfl, lt⟩ := here
    exact ⟨.cons (Nat.lt_of_lt_of_le lt (by simpa using ok)) .nil, ⟨a, rfl, lt⟩, rfl, nofun⟩
  · rename_i tag n
    have : n = 1 := by simpa using ok
    subst this
    exact ⟨.cons trivial .nil, rfl, rfl, nofun⟩
  · exact ⟨.cons (Nat.two_pow_pos 64) .nil, ⟨0, rfl, Nat.two_pow_pos 128⟩, rfl, fun c _ eq => by cases eq; rfl⟩
  · cases ok

open HairyCairoSpec.Refine.TypedFlow in
/-- Simple arguments fit into a call of the reference prover, with the same contents. -/
private theorem seat_args : ∀ {ts : List Nat} {ins : List HairyCairoSpec.Refine.TypedFlow.Ty} {ss : List Shape}
    {args : List Value} {p : Sierra},
    ts.mapM (fun n => V1.Automatic.domain p n <|> (V1.Automatic.orderedRange p n).map (.orderedRange n ·)) = some ins →
    (ts.all fun t => !V1.Target.isRc p t || V1.Automatic.domain p t == some (scalar .rc)) = true →
    ins.length = ss.length → (ins.zip ss).all (fun x => seatable x.1 x.2) = true → AllFit ss args →
    ∃ args', Typed ins args' ∧ AllFit ss args' ∧ readings ss args' = readings ss args ∧ gasIn ss args' < 2 ^ 127 ∧
      ∀ (k t : Nat), ts[k]? = some t → V1.Target.isRc p t = true → args'[k]? = some [Felt.ofNat' seat]
  | [], ins, ss, args, p, dom, _, len, _, fit => by
    cases (show ins = [] by simpa using dom.symm)
    obtain rfl : ss = [] := List.eq_nil_of_length_eq_zero len.symm
    obtain rfl : args = [] := List.eq_nil_of_length_eq_zero fit.1.symm
    exact ⟨[], .nil, fit, rfl, by simp [gasIn], fun k t at_ => by simp at at_⟩
  | t :: ts, ins, ss, args, p, dom, rc, len, ok, fit => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at dom
    obtain ⟨ty, one, tys, more, rfl⟩ := dom
    match ss, args, len, fit with
    | [], _, len, _ => cases len
    | s :: ss, [], _, fit => cases fit.1
    | s :: ss, v :: args, len, fit =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ok rc
      obtain ⟨args', typed, fit', same, gas, seats⟩ := seat_args more rc.2 (by simpa using len) ok.2
        (args := args) ⟨by simpa using fit.1, fun q mem => fit.2 q (by simp [mem])⟩
      have here : s.Fits v := fit.2 (s, v) (by simp)
      have fine := seat_one ok.1 here
      refine ⟨seated ty v :: args', .cons fine.1 typed, ⟨by simp [fit'.1], fun q mem => ?_⟩, ?_, ?_, fun k u at_ is => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact fine.2.1
        · exact fit'.2 q mem
      · simp only [readings, List.zipWith_cons_cons, fine.2.2.1] at same ⊢
        rw [same]
      · simp only [gasIn, List.zip_cons_cons, List.findSome?_cons] at gas ⊢
        split
        · rename_i c eq
          split at eq
          · rename_i a eq'
            cases eq
            simp only [Prod.mk.injEq] at eq'
            rw [fine.2.2.2 a eq'.1 eq'.2]
            decide
          · cases eq
        · exact gas
      · cases k with
        | zero =>
          cases at_
          have dom : V1.Automatic.domain p t = some (scalar .rc) := by simpa [is] using rc.1
          rw [dom] at one
          cases one
          rfl
        | succ k => exact seats k u (by simpa using at_) is

open HairyCairoSpec.Target in
/-- A placement with free cells at the lowest addresses and after the code, where the table of prices is read. -/
private def spot : Layout := ⟨2 ^ 60, 3 * 2 ^ 60 + 2 ^ 59, 0, 0⟩

open HairyCairoSpec.Target in
private theorem spot_honest {code args : Nat} (hc : code < room) (ha : args < room) : spot.Honest code args seat := by
  simp only [room] at hc ha
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [spot, seat, room] <;> omega

/-- The table of prices in the memory of the prover holds zeros. -/
private theorem spot_costs {m : Memory} {code : Nat} (small : code < 2 ^ 60)
    (after : m (2 ^ 60 + code + 1) = none) (low : ∀ a, a < 7 → m a = none) :
    HairyCairoSpec.Trust.BuiltinCosts ⟨around m, 2 ^ 60 + code⟩ := by
  have big := PRIME_eq
  have there : around m (2 ^ 60 + code + 1) = some 0 := by rw [around_low (by omega), after]; rfl
  refine ⟨⟨0, there⟩, fun s mem => ⟨0, ?_, by decide⟩⟩
  have zero : (RunContext.priceTable ⟨around m, 2 ^ 60 + code⟩).val = 0 := by
    simp only [RunContext.priceTable, there]; rfl
  have lt : s < 7 := by
    simp only [Price.slots, List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
  rw [zero, Nat.zero_add]
  show around m s = some 0
  rw [around_low (by omega), low s lt]
  rfl

private theorem flat_eq : ∀ {vs ws : List Value}, vs.map List.length = ws.map List.length → vs.flatten = ws.flatten → vs = ws
  | [], [], _, _ => rfl
  | v :: vs, w :: ws, len, eq => by
    simp only [List.map_cons, List.cons.injEq] at len
    simp only [List.flatten_cons] at eq
    obtain ⟨rfl, rest⟩ := List.append_inj eq len.1
    rw [flat_eq len.2 rest]
  | [], _ :: _, len, _ | _ :: _, [], len, _ => by cases len

private theorem shapes_of_tys : ∀ {ts : List Nat} {us : List Ty}, J.tys D ts = some us → ∃ ss, J.shapesOf ts = some ss
  | [], _, _ => ⟨[], rfl⟩
  | t :: ts, us, h => by
    simp only [Join.tys, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, one, us, more, -⟩ := h
    simp only [Join.ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at one
    obtain ⟨_, _, s, shape, _⟩ := one
    obtain ⟨ss, rest⟩ := shapes_of_tys (us := us) more
    exact ⟨s :: ss, by simp only [Join.shapesOf] at rest ⊢; simp [shape, rest]⟩

/-- **Every relevant Sierra path of the original has an accepted run of its CASM.** For each path of the original from an
entry point, whatever the memory, the hash builtins, the gas and the host of that path, there is an accepted run of the
CASM on arguments with the same contents that shows the same however one reads it. The arguments of the path are the
contents `readings ss args` of values that fit the declared types. The run is that of the reference prover. -/
theorem Repeats.realized {x₀ : Optimized} {T : Grips} {old₀ new₀ : Sierra} (h : Repeats x x₀ c cert T)
    (valid : x₀.Valid old₀ new₀ c cert) (reads : Reads x₀.join T dec)
    {f : V1.SFunc} {j : Nat} {ss : List Shape} {args : List Value} (member : f ∈ x₀.join.code.funcs)
    (named : x₀.join.pair.new.listing.funcs[j]? = some (f.entry, f.params.map (·.1)))
    (takes : x₀.join.shapesOf (f.params.map (·.2)) = some ss) (fit : AllFit ss args)
    {F : AirFns} {R : RunContext} {refund : Nat → List Val → Nat} {i : Improve.Input Val} (entry : i.entry = j)
    (contents : i.args = readings ss args) {y : Shown}
    (path : (x.join.original F R refund dec).free x.join.pair.old.listing ⟨i, trivial⟩ (y.1, some y.2)) :
    x₀.join.Realized x₀.types c cert x₀.report dec i.entry i.args (content (observed y)) := by
  intro told
  let A : Artifact := ⟨c, cert, x₀.join.md, x₀.report⟩
  have contained : Contained x₀.join.code A := ⟨valid.checked, valid.complete, h.inside⟩
  have all := h.still
  simp only [Join.still, Bool.and_eq_true] at all
  have own := List.all_eq_true.mp all.2 f member
  simp only [Bool.and_eq_true] at own
  obtain ⟨enters, own⟩ := own
  split at own
  case h_2 => cases own
  rename_i ins ss' us domains takes' types
  cases takes.symm.trans takes'
  simp only [Bool.and_eq_true, beq_iff_eq] at own
  obtain ⟨⟨len, seats⟩, simples⟩ := own
  -- The call of the reference prover.
  obtain ⟨args', typed, fit', same, gas, placed⟩ := seat_args domains enters len seats fit
  let I : Input x₀.join.code := ⟨f, member, args', ⟨ins, domains, typed⟩, seat, by simp only [seat]; omega, placed⟩
  obtain ⟨render, a⟩ := h.answers I
  obtain ⟨e, entered⟩ := V1.entries_given (V1.check_kernelC contained.checked contained.complete).2 member
  have plan := h.planned
  simp only [V1.Target.planned, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at plan
  have entryOk := plan.2 f member
  have sizes := a.sizes
  simp only [V1.Target.entryOk, Bool.and_eq_true, show x₀.join.code.sizesOf (f.params.map Prod.snd) =
    .ok (args'.map List.length) from sizes, decide_eq_true_eq] at entryOk
  have codeSmall : c.bytecode.toList.length < HairyCairoSpec.Target.room := by simpa using plan.1.1
  have honest : spot.Honest c.bytecode.toList.length I.args.flatten.length I.rc :=
    spot_honest codeSmall (by rw [List.length_flatten]; exact entryOk.2)
  obtain ⟨n, σ, z, plays, acc, tight, shown, still⟩ := V1.Target.planned_run contained h.planned a honest entered
  have argsSmall : I.args.flatten.length < 2 ^ 60 := by rw [List.length_flatten]; exact entryOk.2
  simp only [HairyCairoSpec.Target.room] at codeSmall
  have big := PRIME_eq
  -- Cells that nobody writes.
  have fits := honest.fits
  have unset : ∀ b, b < 2 ^ 60 ∨ b = 2 ^ 60 + c.bytecode.toList.length + 1 ∨ PRIME ≤ b → σ.mem b = none := by
    intro b far
    have stack := honest.codeStack
    simp only [spot, HairyCairoSpec.Target.room] at fits stack
    rw [still b (by simp only [spot, HairyCairoSpec.Target.room]; omega)
      (by simp only [I, seat, HairyCairoSpec.Target.room]; omega)]
    have code : A.casm.bytecode.toList.length = c.bytecode.toList.length := rfl
    have base : spot.base = 2 ^ 60 := rfl
    have fp : spot.fp = 3 * 2 ^ 60 + 2 ^ 59 := rfl
    simp only [HairyCairoSpec.Target.initial]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have acc' := accepts_around acc tight fun b far => unset b (.inr (.inr far))
  obtain ⟨u, run, last⟩ := contained.backend acc' entered (around_total _) a.sizes
  obtain ⟨enabled, N, steps, small, checks⟩ := run.trace
  let R' : RunContext := ⟨around σ.mem, spot.base + c.bytecode.toList.length⟩
  have whole : Infer.Whole R' := ⟨around_total _, around_field _⟩
  have costs : HairyCairoSpec.Trust.BuiltinCosts R' := spot_costs codeSmall (unset _ (.inr (.inl rfl)))
    fun b lt => unset b (.inl (by omega))
  -- Both theorems about accepted runs, for this run.
  have good := goods_of_fit whole (us := us) (ss := ss) (by
    rw [HairyCairoSpec.Refine.mapM_length types, HairyCairoSpec.Refine.mapM_length takes]) simples fit'
  obtain ⟨ts, rets⟩ : ∃ ts, x₀.join.shapesOf f.rets = some ts := by
    have known := valid.typable
    simp only [Join.typable, Bool.and_eq_true, List.all_eq_true] at known
    obtain ⟨tys, known⟩ := Option.isSome_iff_exists.mp (known.1 f member).2
    exact shapes_of_tys known
  have region : spot.base + c.bytecode.size + 2 ^ 32 < 2 ^ 64 := by
    simp only [Array.length_toList] at codeSmall
    simp only [spot]; omega
  have ranged : Ranged x₀.join.code c cert x₀.join.md x₀.report f (around σ.mem) spot.base enabled (spot.start e) u N :=
    .inr checks
  obtain ⟨vs, L, traced, out, -, tells⟩ := told f e j ss ts us args' entered named takes rets types a.sizes
    (around σ.mem) spot.base (spot.start e) u N enabled good gas run.loaded region (around_total _) (around_field _) rfl
    run.frame run.params steps run.ret run.fp small ranged plainFns (still_supplied h.still costs)
  obtain ⟨vs', L', traced', out', -, lifts⟩ := joined_run valid.ok valid.typable valid.checked valid.complete
    f e j ss ts us args' entered named takes rets types a.sizes
    (around σ.mem) spot.base (spot.start e) u N enabled good gas run.loaded region (around_total _) (around_field _) rfl
    run.frame run.params steps run.ret run.fp small ranged plainFns (still_supplied h.still costs)
  -- Both readings return the same cells.
  have shaped : ∀ {vs L}, V1.Host.Traced x₀.join.program Join.all R' f.entry
      (Refine.Env.ofList (f.params.map (·.1)) args') vs L → vs.map List.length = V1.Target.widths x₀.join.code f := by
    intro vs L traced
    obtain ⟨p, rfl⟩ := (a.exact _ _).mp (V1.recorded_strict.1 _ traced.returns)
    exact a.shape p
  have equal : vs' = vs := by
    have eq := (shaped traced').trans (shaped traced).symm
    refine flat_eq eq ?_
    rw [List.length_flatten, eq, ← List.length_flatten, out] at out'
    exact (Option.some.inj out').symm
  subst equal
  refine tells _ silentHost dec (still_hosted h.still _ _) rfl ⟨entry.symm, by rw [contents, ← same]; rfl, ?_⟩
  -- The path and the run are paths of the same rows.
  obtain ⟨-, w, s, n₁, _, st, t, moves, final⟩ := lifts _ silentHost dec (still_hosted h.still _ _)
  obtain ⟨w', s', st', n₂, t', moves', final'⟩ := path
  have link := h.same
  simp only [Join.repeats, Bool.and_eq_true, beq_iff_eq] at link
  obtain ⟨⟨⟨rows, funcs⟩, tables⟩, -⟩ := link
  have listing : x.join.pair.old.listing = x₀.join.pair.new.listing := by
    revert rows funcs
    generalize x.join.pair.old.listing = p
    generalize x₀.join.pair.new.listing = q
    cases p; cases q
    rintro rfl rfl; rfl
  rw [listing] at st' moves' final'
  obtain ⟨g, at_, count, rfl⟩ := st
  obtain ⟨g', at', count', rfl⟩ := st'
  simp only [entry] at at'
  cases at'.symm.trans named
  cases (show _ = some g from at_).symm.trans named
  have table := Array.all_eq_true_iff_forall_mem.mp tables _ (Array.mem_of_getElem? named)
  rw [contents, ← same] at moves' count'
  obtain ⟨m₁, m₂, ending⟩ := Grips.runs_agree table
    (kindOf_fits (F := F) (R := R) (refund := refund) (F' := plainFns) (R' := R') (refund' := fun _ _ => 0))
    (reads j _ _ named) count' moves' (final' _ rfl) moves final
  simp only at m₁
  simp only [content, observed, m₁, still_asks h.still]
  exact congrArg _ ending.symm

/-- **From the CASM of the original to that of the optimized program.** The original is in the class `Repeats`, and `dec` reads
nothing that a prover chooses. Then a property that was proved about all accepted runs of the original CASM holds for all
accepted runs of the optimized CASM. No premise about Sierra paths is left. -/
theorem Optimized.Valid.from_original {c' : Casm} {cert' : Cert} (h : x.Valid old new c' cert') {x₀ : Optimized} {T : Grips}
    {old₀ new₀ : Sierra} (valid : x₀.Valid old₀ new₀ c cert) (own : Repeats x x₀ c cert T) (reads : Reads x₀.join T dec)
    {ψ : Told} (told : x₀.join.EveryRun x₀.types c cert x₀.report (Tells dec ψ)) :
    x.join.EveryRun x.types c' cert' x.report (Tells dec ψ) := by
  intro f entry j ss ts us args a b takes d types g mem base s t N enabled live R V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 F h15
  obtain ⟨vs, L, traced, out, done, all⟩ := h.covers f entry j ss ts us args a b takes d types g mem base s t N enabled
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 F h15
  refine ⟨vs, L, traced, out, done, fun refund env decode hosted eq => ?_⟩
  subst eq
  obtain ⟨-, run⟩ := all refund env decode hosted
  refine (h.cheaper (fun _ => false) F R refund decode).carry_blind (φ := fun z => ψ j (readings ss args) (content z))
    (fun y z same has => by simpa only [same] using has) (fun y path => ?_) run
  -- The same entry point of the original.
  have link := own.same
  simp only [Join.repeats, Bool.and_eq_true] at link
  have lt := (Array.getElem?_eq_some_iff.mp b).1
  have here := List.all_eq_true.mp (List.all_eq_true.mp link.2 j (List.mem_range.mpr lt)) f (List.of_mem_zip a).1
  simp only [b, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at here
  obtain ⟨f₀, member, named, shapes⟩ := here
  rw [takes] at shapes
  split at shapes
  · rename_i ss' left takes₀
    cases left
    cases Paths.shapes_eq shapes
    exact (own.realized valid reads member named takes₀ (goods_fit types takes h1) rfl rfl path).tells told
  · cases shapes

end HairyCairoChecker.Improve
