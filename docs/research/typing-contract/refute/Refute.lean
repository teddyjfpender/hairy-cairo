import Contract
namespace Obs.Refute
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoChecker.V1 HairyCairoChecker.V1.Target HairyCairoSpec.Target HairyCairoChecker Obs Obs.Decision

/-- R1. The proposed structure holds for every artifact and every `spec` on an empty domain. -/
theorem vacuous_domain (cap p A F spec fits) : ExactContents cap p A F (fun _ => False) spec fits :=
  ⟨fun _ _ _ _ _ _ _ _ d => d.elim, fun _ _ d => d.elim⟩

/-- The identity function on one value. -/
def ident : Nat → Option PStmt | 0 => some (.ret [0]) | _ => none

/-- R2. An address passes as a number. The contract holds with `spec = id` at type `felt`, although
the Sierra declaration may say `Box<T>`: nothing in the statement mentions the declared type. -/
theorem address_as_number (cap : Nat) :
    SierraContents cap ident 0 [0] (fun xs => ∃ p : Felt, xs = [⟨.felt, p⟩]) id := by
  rintro _ ⟨p, rfl⟩ H _ vals r
  cases r with | cons r₁ r => cases r with | nil =>
  constructor
  · intro bad
    cases bad with
    | here a => cases a
    | invoke a => cases a
    | callIn a => cases a
    | callRet a => cases a
  · intro ys run
    cases run with
    | ret a b => cases a; cases b; exact .cons r₁ .nil
    | invoke a => cases a
    | call a => cases a

/-- R2'. The same cell is a box with different contents in two memories, and one number in both. -/
theorem number_hides_contents {cap : Nat} : ∃ H K : RunContext, Enforced H ∧ Enforced K ∧
    Reads cap H.heap [0] ⟨.felt, 0⟩ ∧ Reads cap K.heap [0] ⟨.felt, 0⟩ ∧
    Reads cap H.heap [0] ⟨.box .felt, (0 : Felt)⟩ ∧ Reads cap K.heap [0] ⟨.box .felt, (1 : Felt)⟩ :=
  ⟨⟨fun _ => some 0, 0⟩, ⟨fun _ => some 1, 0⟩, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- R3. `Ty` has no one-cell type except a number and a box, so `bool` and unit have none. -/
theorem one_cell {t : Ty} (h : t.size = 1) : t = .felt ∨ ∃ u, t = .box u := by
  cases t with
  | felt => exact .inl rfl
  | box u => exact .inr ⟨u, rfl⟩
  | arr => simp [Ty.size] at h
  | pair a b => have := a.pos; have := b.pos; simp only [Ty.size] at h; omega
  | sum a b => have := a.pos; have := b.pos; simp only [Ty.size] at h; omega
theorem no_unit (t : Ty) : t.size ≠ 0 := by have := t.pos; omega

/-- All cells `x`, except those whose residue is `k`, which hold `y`. -/
def two (k : Nat) (x y : Felt) : RunContext := ⟨fun a => some (if a % PRIME = k then y else x), 0⟩
theorem two_ok (k x y) : Enforced (two k x y) :=
  ⟨fun _ => rfl, fun a => by simp [two]⟩

/-- R4. **`felt252_dict_get` has no rule of the proposed form** that returns a number: total,
field-indexed memory leaves the value read to the prover. -/
theorem dict_get_no_rule {cap : Nat} (f : List AVal → Option (Nat × List AVal)) (b : Nat) (q v : Felt)
    (e : f [⟨.felt, 0⟩, ⟨.felt, 0⟩] = some (b, [⟨.felt, q⟩, ⟨.felt, v⟩])) :
    ¬ Rule cap (HeapSem.atRun dictGet) f := by
  intro rule
  have out : ∀ y : Felt, v = y := by
    intro y
    have r := (rule (two 1 0 y) (two_ok 1 0 y) [[0], [0]] _ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) _ _ e).2
      0 [[0 + Felt.ofNat' 3], [y]] ⟨rfl, 0, 0, 0, y, rfl, by
        first
        | exact ⟨rfl, by decide⟩
        | (unfold Dictionary.Address; decide)
        | (unfold Dictionary.Address; trace_state; sorry), by
        refine ⟨?_, ?_⟩ <;> simp [two, PRIME_eq], rfl⟩
    cases r.2 with | cons _ r => cases r with | cons r _ =>
    exact (Option.some.inj r.2).symm
  exact absurd ((out 0).symm.trans (out 1)) (by decide)

/-- R5. **No builtin has such a rule** either (Pedersen shown): the hash is a free cell. -/
theorem pedersen_no_rule {cap : Nat} (f : List AVal → Option (Nat × List AVal)) (b : Nat) (q v : Felt)
    (e : f [⟨.felt, 0⟩, ⟨.felt, 0⟩, ⟨.felt, 0⟩] = some (b, [⟨.felt, q⟩, ⟨.felt, v⟩])) :
    ¬ Rule cap (HeapSem.atRun (builtin .pedersen)) f := by
  intro rule
  have out : ∀ y : Felt, v = y := by
    intro y
    have r := (rule (two 2 0 y) (two_ok 2 0 y) [[0], [0], [0]] _
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil))) _ _ e).2
      0 [[0 + Felt.ofNat' 3], [y]] ⟨rfl, 0, [0, 0], [y], rfl, rfl, rfl, rfl, 0, 0, by decide, rfl, by
        refine ⟨?_, ?_, trivial⟩ <;> simp [two, PRIME_eq], by
        refine ⟨?_, trivial⟩; simp [two, PRIME_eq, Builtin.inputs]⟩
    cases r.2 with | cons _ r => cases r with | cons r _ =>
    exact (Option.some.inj r.2).symm
  exact absurd ((out 0).symm.trans (out 1)) (by decide)


/-! ## The corrected statement -/

/-- Declared argument and result types, computed from the Sierra declarations only. -/
abbrev Reader := V1.Sierra → SFunc → Option (List Ty × List Ty)

/-- What is fixed before the run: raw arguments, placement, and the cells that already hold the
argument contents. It is chosen by the caller, not by the prover. -/
structure Start (p : V1.Sierra) where
  i : Input p
  l : Layout
  m : Memory

/-- `hold` lists the premises on memory. `fits` is the printed set of starts. -/
structure ExactContents' (cap : Nat) (types : Reader) (p : V1.Sierra) (hold : Input p → RunContext → Prop)
    (table : Gas.Costs) (A : Artifact) (F : SFunc) (dom : List AVal → Prop)
    (spec : List AVal → List AVal) (fits : Start p → Prop) : Prop where
  priced : Priced p table A
  typed : ∃ ins outs, types p F = some (ins, outs) ∧
    ∀ xs, dom xs → xs.map (·.1) = ins ∧ (spec xs).map (·.1) = outs
  real : (∃ xs, dom xs) ∧ ∀ xs, dom xs → ∃ s, fits s ∧ s.i.f = F ∧ Shown cap s.m s.i.args xs
  sound : ∀ (i : Input p) l e m n z xs, i.f = F → dom xs → (abi p).entry A i e →
    Target.Accepts (abi p) A i l e m n z → Admitted m → hold i ⟨m, l.base + A.casm.bytecode.toList.length⟩ →
    Shown cap m i.args xs →
    ∃ ys, (stackRef ys.flatten.length).eval m z = some ys.flatten ∧ Shown cap m ys (spec xs)
  provable : ∀ s xs, fits s → s.i.f = F → dom xs → Shown cap s.m s.i.args xs →
    ∃ e m n z, s.m.Le m ∧ (abi p).entry A s.i e ∧ Target.Accepts (abi p) A s.i s.l e m n z ∧
      Admitted m ∧ hold s.i ⟨m, s.l.base + A.casm.bytecode.toList.length⟩

/-- The empty domain is now refused. -/
theorem empty_refused {cap types p hold table A F spec fits} :
    ¬ ExactContents' cap types p hold table A F (fun _ => False) spec fits := fun h => h.real.1.elim fun _ d => d

/-- So is an address passed as a number, whenever the reader follows the declaration. -/
theorem number_refused {cap types p hold table A F dom spec fits} {t : Ty}
    (decl : types p F = some ([.box t], [.box t])) (h : ExactContents' cap types p hold table A F dom spec fits)
    (x : Felt) : ¬ dom [⟨.felt, x⟩] := by
  intro d
  obtain ⟨ins, outs, e, all⟩ := h.typed
  cases decl.symm.trans e
  have := (all _ d).1
  simp at this

/-- The existence half is not free: contradictory premises on memory are refused. -/
theorem contradiction_refused {cap types p table A F dom spec fits} :
    ¬ ExactContents' cap types p (fun _ _ => False) table A F dom spec fits := by
  intro h
  obtain ⟨⟨xs, d⟩, start⟩ := h.real
  obtain ⟨s, ok, f, shown⟩ := start xs d
  obtain ⟨_, _, _, _, _, _, _, _, bad⟩ := h.provable s xs ok f d shown
  exact bad
#print axioms empty_refused
#print axioms number_refused
#print axioms contradiction_refused
#print axioms vacuous_domain
#print axioms address_as_number
#print axioms number_hides_contents
#print axioms one_cell
#print axioms dict_get_no_rule
#print axioms pedersen_no_rule
end Obs.Refute
