import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.SierraCasm.RcSound
import HairyCairoChecker.SierraCasm.Semantic
import HairyCairoSpec.Target.Semantics

/-! # A checked program at both levels

`Input` is one top-level call. Sierra gives it a meaning from the program and a cost table, never
from the artifact: `gasOf` solves for the gas amounts. An artifact that carries other amounts is
outside every class (`Priced`). CASM runs it at the entry point the kernel
checked. The range-check base belongs to the input, because it is part of the public memory and
Sierra programs return pointers into the segment.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Target

/-- A compiled program with its evidence. The checker recomputes `report`. -/
structure Artifact where
  /-- Bytecode and hints. -/
  casm : V1.Casm
  /-- The certificate. -/
  cert : Cert
  /-- Gas amounts used by the checker. Untrusted: `Priced` compares them with the solver's. -/
  md : Meta
  /-- What the checker reported. -/
  report : Report

/-- Is this type the range-check builtin? -/
def isRc (p : V1.Sierra) (t : Nat) : Bool := (p.types.lookup t).any (·.generic == "RangeCheck")

/-- One top-level call with raw arguments. Only the range-check pointer is placed, because it is
part of the public memory. What the other cells mean is left to the contract that uses the call. -/
structure Call (p : V1.Sierra) where
  /-- The function. -/
  f : SFunc
  /-- It is an entry of the program. -/
  declared : f ∈ p.funcs
  /-- Grouped arguments. -/
  args : List Sierra.Value
  /-- First cell of the range-check segment. -/
  rc : Nat
  /-- The segment has room below `2 ^ 64`. -/
  bound : rc < 2 ^ 63
  /-- A range-check argument is the segment base. -/
  placed : ∀ (k : Nat) (t : Nat), (f.params.map Prod.snd)[k]? = some t → isRc p t = true →
    args[k]? = some [Felt.ofNat' rc]

/-- One top-level call of a declared function with legal arguments. -/
structure Input (p : V1.Sierra) where
  /-- The function. -/
  f : SFunc
  /-- It is an entry of the program. -/
  declared : f ∈ p.funcs
  /-- Grouped arguments. -/
  args : List Sierra.Value
  /-- They satisfy the declared types. -/
  typed : Automatic.Admissible p f args
  /-- First cell of the range-check segment. Relocated runs have small values. -/
  rc : Nat
  /-- The segment has room below `2 ^ 64`. -/
  bound : rc < 2 ^ 63
  /-- A range-check argument is the segment base. No other pointer can enter. -/
  placed : ∀ (k : Nat) (t : Nat), (f.params.map Prod.snd)[k]? = some t → isRc p t = true →
    args[k]? = some [Felt.ofNat' rc]

/-- Declared sizes of the results. -/
def widths (p : V1.Sierra) (f : SFunc) : List Nat :=
  match p.sizesOf f.rets with
  | .ok ns => ns
  | .error _ => []

/-- How a verifier invokes the artifact. -/
def abi (p : V1.Sierra) : Abi Artifact (Input p) where
  legal A := V1.check p A.casm A.cert A.md = .ok A.report ∧ A.cert.complete = true
  code A := A.casm.bytecode.toList
  entry A i e := (i.f, some e) ∈ p.funcs.zip A.cert.entries
  args i := i.args.flatten
  width i := (widths p i.f).sum
  base i := i.rc
  slot i := (rcAbi p i.f).map Prod.snd

/-- An input is a call whose arguments are admissible. -/
def Input.call {p : V1.Sierra} (i : Input p) : Call p := ⟨i.f, i.declared, i.args, i.rc, i.bound, i.placed⟩

/-- How a verifier invokes the artifact, for any raw arguments. -/
def callAbi (p : V1.Sierra) : Abi Artifact (Call p) where
  legal := (abi p).legal
  code := (abi p).code
  entry A i e := (i.f, some e) ∈ p.funcs.zip A.cert.entries
  args i := i.args.flatten
  width i := (widths p i.f).sum
  base i := i.rc
  slot i := (rcAbi p i.f).map Prod.snd

/-- Both descriptions accept the same runs. -/
theorem Input.accepts {p : V1.Sierra} {A : Artifact} {i : Input p} {l : Layout} {e n : Nat} {m : Memory}
    {z : Registers} : Accepts (callAbi p) A i.call l e m n z ↔ Accepts (abi p) A i l e m n z :=
  ⟨fun h => ⟨h.ok, h.loaded, h.params, h.ret, h.saved, h.run, h.done, h.checked, h.short⟩,
    fun h => ⟨h.ok, h.loaded, h.params, h.ret, h.saved, h.run, h.done, h.checked, h.short⟩⟩

/-- The gas amounts of a program under a cost table, from the checked solver. The table names the
Sierra file it belongs to. Comparing that digest with a file is the caller's duty. -/
def gasOf (p : V1.Sierra) (table : Gas.Costs) : Except String Meta :=
  (Gas.settle p table table.sierraSha256).map fun paid =>
    ⟨paid.rows, table.usages.filter fun row => row.2.any (· != 0)⟩

/-- **The artifact uses the solver's amounts.** Without this an artifact could choose the constants
that its source returns, and a wrong program would satisfy the claim. -/
def Priced (p : V1.Sierra) (table : Gas.Costs) (A : Artifact) : Prop := gasOf p table = .ok A.md

/-- What the Sierra program means. The only parameter is the cost table, which the reader of the
claim supplies. A table that does not fit the program gives no meaning at all. -/
def meaning (p : V1.Sierra) : Meaning Gas.Costs (Input p) where
  legal table := p.funcs ≠ [] ∧ ∃ md, gasOf p table = .ok md
  code table := match gasOf p table with
    | .ok md => strictMeaning p md
    | .error _ => fun _ => none
  entry i := i.f.entry
  env i := Refine.Env.ofList (i.f.params.map Prod.fst) i.args

/-- **The claim for one artifact.** Program and cost table fix the source. The claim names its view,
since a view can hide a difference (`Target.Controls.blind_accepts`), and its prover. -/
def Whole (p : V1.Sierra) (table : Gas.Costs) (A : Artifact) {O : Type} (view : View (Input p) O)
    (π : Prover Artifact) : Prop :=
  Source.Preserves (sierra (meaning p) view) (casm (abi p) view π) table A

theorem Priced.code {p : V1.Sierra} {table : Gas.Costs} {A : Artifact} (h : Priced p table A) :
    (meaning p).code table = strictMeaning p A.md := by
  simp only [meaning, show gasOf p table = .ok A.md from h]

/-- One program and one table allow one choice of amounts. -/
theorem Priced.unique {p : V1.Sierra} {table : Gas.Costs} {A B : Artifact} (h : Priced p table A)
    (g : Priced p table B) : A.md = B.md := Except.ok.inj (Eq.trans (Eq.symm h) g)

/-! ## The range-check rule in the form the kernel uses -/

private theorem mapM_get {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ∀ k : Nat, xs[k]?.bind g = ys[k]?
  | [], _, h, k => by cases h; simp
  | x :: xs, _, h, k => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, rest, rfl⟩ := h
    cases k with
    | zero => simpa using hy
    | succ k => simpa using mapM_get rest k

/-- One argument cell. -/
theorem params_cell {m : Memory} {s : Registers} {vs : List Felt}
    (h : (paramCells vs.length).eval m s = some vs) {k : Nat} (hk : k < vs.length) :
    CellRef.read m s ⟨.fp, (k : Int) - (vs.length : Int) - 2⟩ = vs[k]? := by
  have cell := mapM_get h k
  simpa [paramCells, hk, CellExpr.eval] using cell

private theorem rcIndex_get {p : V1.Sierra} {tys : List Nat} {a : Nat}
    (h : RcPlan.rcIndex p tys = some a) : ∃ t, tys[a]? = some t ∧ isRc p t = true := by
  unfold RcPlan.rcIndex at h
  dsimp only at h
  split at h
  · rename_i t j only
    cases h
    have mem : (t, a) ∈ (tys.zipIdx).filter fun (ty, _) =>
        (p.types.lookup ty).any (·.generic == "RangeCheck") := by
      rw [only]; exact List.mem_singleton_self _
    obtain ⟨mem, rc⟩ := List.mem_filter.mp mem
    exact ⟨t, by simpa using List.mem_zipIdx_iff_getElem?.mp mem, rc⟩
  · cases h

private theorem flatten_cell {xs : List (List Felt)} {a : Nat} {v : Felt} (h : xs[a]? = some [v]) :
    xs.flatten[((xs.map List.length).take a).sum]? = some v := by
  induction xs generalizing a with
  | nil => simp at h
  | cons x xs ih =>
    cases a with
    | zero => simp at h; simp [h]
    | succ a =>
      have := ih (a := a) (by simpa using h)
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatten_cons]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact this

variable {p : V1.Sierra} {A : Artifact} {i : Call p} {l : Layout} {e n : Nat} {m : Memory}
  {z : Registers}

/-- The range-check parameter holds the segment base. -/
theorem rcParam {s : Registers} {cell : CellRef} {q : Nat} (found : rcAbi p i.f = some (cell, q))
    (params : (paramCells i.args.flatten.length).eval m s = some i.args.flatten)
    (sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length)) :
    cell.read m s = some (Felt.ofNat' i.rc) := by
  unfold rcAbi at found
  split at found
  · rename_i a r ps rs summary hp _
    cases sizes.symm.trans hp
    split at found
    · cases found
      obtain ⟨j, first, rest⟩ := Option.bind_eq_some_iff.mp summary
      obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      obtain ⟨t, at_, rc⟩ := rcIndex_get first
      have own := flatten_cell (i.placed _ t at_ rc)
      have total : (i.args.map List.length).sum = i.args.flatten.length := by
        rw [List.length_flatten]
      have bound := (List.getElem?_eq_some_iff.mp own).1
      rw [total]
      exact (params_cell params bound).trans own
    · cases found
  · cases found

/-- **The verifier's rule gives the contract `air.range_check`.** The input fixes the pointer that
enters, so the run cannot name another segment. -/
theorem rcAir (h : Accepts (callAbi p) A i l e m n z)
    (sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length)) :
    RcAir p i.f m (l.start e) z := by
  intro cell q found
  have slot : (callAbi p).slot i = some q := by simp [callAbi, found]
  refine ⟨Felt.ofNat' i.rc, rcParam found h.params sizes, ?_, ?_⟩
  · have := i.bound
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]
    omega
  · have := i.bound
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]
    exact fun Q read => h.checked q slot Q read

/-! ## Every function can be called -/

/-- The declared range-check parameters are decoded as range-check pointers. Checked, because
`Input.placed` reads the declaration and `Admissible` the decoded type. -/
def entersOk (p : V1.Sierra) (f : SFunc) : Bool :=
  (f.params.map Prod.snd).all fun t => !isRc p t || Automatic.domain p t == some (scalar .rc)

/-- Put the segment base into every range-check argument. -/
def place (p : V1.Sierra) (rc : Nat) (tys : List Nat) (vs : List Sierra.Value) :
    List Sierra.Value :=
  tys.zipWith (fun t v => if isRc p t then [Felt.ofNat' rc] else v) vs

/-- **No function is left without an input**, at any segment base. `Defined.inhabited` alone would
hold if only one function could be called. -/
theorem Input.exists {f : SFunc} (hf : f ∈ p.funcs) (ok : entersOk p f = true)
    {vs : List Sierra.Value} (typed : Automatic.Admissible p f vs) {rc : Nat} (bound : rc < 2 ^ 63) :
    ∃ i : Input p, i.f = f ∧ i.rc = rc ∧ i.args = place p rc (f.params.map Prod.snd) vs := by
  obtain ⟨ins, decoded, good⟩ := typed
  have keep : ∀ {tys : List Nat} {ins : List Ty} {vs : List Sierra.Value},
      (tys.all fun t => !isRc p t || Automatic.domain p t == some (scalar .rc)) = true →
      (tys.mapM fun n => Automatic.domain p n <|>
        (Automatic.orderedRange p n).map (.orderedRange n ·)) = some ins →
      Typed ins vs → Typed ins (place p rc tys vs) ∧
        ∀ (k : Nat) (t : Nat), tys[k]? = some t → isRc p t = true →
          (place p rc tys vs)[k]? = some [Felt.ofNat' rc] := by
    intro tys
    induction tys with
    | nil =>
      intro ins vs _ h good
      cases h
      cases good
      exact ⟨.nil, fun k t h => by simp at h⟩
    | cons ty tys ih =>
      intro ins vs all h good
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨t, ht, ts, rest, rfl⟩ := h
      simp only [List.all_cons, Bool.and_eq_true] at all
      cases good with
      | cons one more =>
        obtain ⟨typed, cells⟩ := ih all.2 rest more
        constructor
        · refine .cons ?_ typed
          by_cases rc : isRc p ty = true
          · have dom : Automatic.domain p ty = some (scalar .rc) := by simpa [rc] using all.1
            rw [dom] at ht
            cases ht
            simp only [rc, ite_true]
            exact .cons trivial .nil
          · simpa [rc] using one
        · intro k u at_ rc
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
            subst at_
            simp [place, rc]
          | succ k => exact cells k u (by simpa using at_) rc
  obtain ⟨typed, cells⟩ := keep ok decoded good
  exact ⟨⟨f, hf, _, ⟨ins, decoded, typed⟩, rc, bound, cells⟩, rfl, rfl, rfl⟩

end HairyCairoChecker.V1.Target
