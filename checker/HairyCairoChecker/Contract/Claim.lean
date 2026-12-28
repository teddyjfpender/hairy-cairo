import HairyCairoChecker.Contract.WalkSound
import HairyCairoChecker.Starknet.Report
import HairyCairoSpec.Contract.Entry

/-!
# From an entry point in Cairo to its compiled code

`compare_sound` says what an accepted comparison means for the Sierra code of an entry point, and `Covers.source`
puts it behind the class theorem of docs/spec/26-starknet-host.md. Together they speak about finished calls of
the compiled class: every accepted run shows what the source shows. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.Contract

open HairyCairoSpec HairyCairoSpec.SourceSierra HairyCairoSpec.Contract
open HairyCairoSpec.EndToEnd (Trace Request)
open HairyCairoSpec.Starknet (Frame entryCost starknet text)
open HairyCairoChecker.V1.SourceSierra
open HairyCairoChecker.V1.Starknet (Performs Class Covers Enters callArgs platform Seat turned)
open HairyCairoChecker.V1.Target (Artifact gasOf)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

private theorem mapM_length {ε α β : Type} {f : α → Except ε β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → ys.length = xs.length
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      cases hs : xs.mapM f with
      | error => simp only [bind, Except.bind, hs] at h; cases h
      | ok ys =>
        simp only [bind, Except.bind, hs] at h
        cases h
        rw [List.length_cons, List.length_cons, mapM_length hs]

private theorem sizes_length {p : V1.Sierra} {ts ns : List Nat} (h : p.sizesOf ts = .ok ns) : ns.length = ts.length :=
  mapM_length h

/-- **The Sierra code of an entry point shows what its source shows**, in every execution: for every caller, all
calldata, every amount of gas and all replies of the host. -/
theorem compare_sound {p : V1.Sierra} {md : Meta} {P : Cairo.Program} {f : SFunc} {a : Act} {fuel price n : Nat}
    (ok : named p md = true) (e : compare p md P f a fuel = .ok (price, n)) {F : Trust.AirFns} {cap : Nat}
    {i : Frame cap} {t : Trace Request EndToEnd.Reply} {o : EndToEnd.Outcome} (h : Performs F p md f i t o) :
    HairyCairoSpec.Contract.Runs (pedersen F) P a price i t o.ending := by
  obtain ⟨H, q, vs, L, sizes, total, field, tab, data, run, ev, rfl⟩ := h
  unfold compare at e
  dsimp only at e
  cases hw : walk ⟨p, md, P, firstPrice p md 16 f.entry⟩ fuel (start f (f.params.length - 3) a) with
  | error => rw [hw] at e; cases e
  | ok m =>
  rw [hw] at e
  cases e
  have count : f.params.length - 3 = q.builtins.length := by
    have := sizes_length sizes
    simp [callArgs] at this
    omega
  rw [count] at hw
  let all : List Felt := q.builtins ++ [Felt.ofNat' (i.gas.val - entryCost), q.system, Felt.ofNat' q.data,
    Felt.ofNat' (q.data + i.calldata.val.length)]
  let w : World := fun j => ((all.getD j 0).val : Int)
  let l : Lists := fun _ => i.calldata.val
  have low : ∀ j (lt : j < q.builtins.length), Felt.ofInt (w j) = q.builtins[j] := fun j lt => by
    simp only [w, all, List.getD_eq_getElem?_getD, List.getElem?_append_left lt, List.getElem?_eq_getElem lt,
      Option.getD_some, ofInt_val]
  have high : ∀ j, Felt.ofInt (w (q.builtins.length + j)) = [Felt.ofNat' (i.gas.val - entryCost), q.system,
      Felt.ofNat' q.data, Felt.ofNat' (q.data + i.calldata.val.length)].getD j 0 := fun j => by
    simp only [w, all, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ofInt_val]
  have h₀ : Felt.ofInt (w q.builtins.length) = Felt.ofNat' (i.gas.val - entryCost) := by
    have := high 0
    rwa [Nat.add_zero, List.getD_cons_zero] at this
  have h₁ : Felt.ofInt (w (q.builtins.length + 1)) = q.system := by
    have := high 1
    rwa [List.getD_cons_succ, List.getD_cons_zero] at this
  have h₂ : Felt.ofInt (w (q.builtins.length + 2)) = Felt.ofNat' q.data := by
    have := high 2
    rwa [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero] at this
  have h₃ : Felt.ofInt (w (q.builtins.length + 3)) = Felt.ofNat' (q.data + i.calldata.val.length) := by
    have := high 3
    rwa [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero] at this
  have args : (params q.builtins.length).map (cellsDen w) = callArgs q i := by
    simp only [params, callArgs, List.map_append, List.map_map, List.map_cons, List.map_nil, cellsDen, words, Term.eval]
    refine congr (congrArg HAppend.hAppend ?_) ?_
    · refine List.ext_getElem (by simp) fun j lt _ => ?_
      simp only [List.length_map, List.length_range] at lt
      simp only [List.getElem_map, List.getElem_range, Function.comp, words, List.map_cons, List.map_nil, Term.eval,
        low j lt]
    · simp only [h₀, h₁, h₂, h₃]
  clear_value w
  have good := walk_sound (F := F) hw H field total tab w l ⟨⟨noFacts, nofun⟩, ?_, nofun, nofun, nofun⟩ _ ?_ vs L t (traced_recorded ok field run) ev
  · unfold Path.Shows at good
    simp only [start, Term.eval, h₀, Felt.val_ofNat'] at good
    have small : (i.gas.val - entryCost) % PRIME = i.gas.val - entryCost :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans i.gas.isLt (Nat.lt_trans (by decide) two_pow_251_lt_PRIME)))
    rw [small] at good
    unfold HairyCairoSpec.Contract.Runs
    split
    · next lt => rw [ite_eq_left lt] at good; exact good
    · next lt =>
      rw [ite_eq_right lt] at good
      simpa only [Src.Shows, SV.dens, dens, Piece.den, List.drop_zero, List.append_nil, l] using good
  · intro r m
    cases List.mem_singleton.mp m
    simp only [Region.holds, Term.eval, h₂, h₃]
    exact data
  · intro x v h
    simp only [start, Refine.Env.ofList, Refine.Env.map_setAll, args] at h
    exact h

/-- **What an accepted entry point means for the compiled class.** Take any frame that enters there, any placement
and any memory of the platform. If the replies in it keep the contract of the host, then the run shows what the
source shows. A frame that cannot pay the entry charge is turned away. It is not said that a run exists, and nothing
is said about the gas that is left. -/
def Follows (p : V1.Sierra) (b : Class Artifact) (P : Cairo.Program) (a : Act) (price : Nat) (make : Bool) (s : Felt) :
    Prop :=
  ∀ (cap : Nat) (i : Frame cap), Enters make s i → ∀ (F : Trust.AirFns) (seat : Seat) (m : Casm.Memory)
    (t : Trace Request EndToEnd.Reply) (o : EndToEnd.Outcome) (c : Nat), (starknet cap).Conforms i [] t →
    (platform F p cap).fits b i seat → EndToEnd.Shows (platform F p cap) b i seat m t o c →
    if i.gas.val < entryCost then t = [] ∧ o.ending = .refused [text "Out of gas"]
    else HairyCairoSpec.Contract.Runs (pedersen F) P a price i t o.ending

/-- The row of an entry point in the Sierra class. -/
def Row (p : V1.Sierra) (c : Class Gas.Costs) (make : Bool) (s : Felt) (f : SFunc) : Prop :=
  ∃ k, (if make then c.constructor else c.external).lookup s = some k ∧ p.funcs[k]? = some f

/-- **From the source to finished calls of the compiled class.** -/
theorem follows {p : V1.Sierra} {c : Class Gas.Costs} {b : Class Artifact} {make : Bool} {s : Felt} {md : Meta}
    {P : Cairo.Program} {f : SFunc} {a : Act} {fuel price n : Nat} (covers : Covers p c b make s) (row : Row p c make s f)
    (gas : gasOf p c.code = .ok md) (ok : named p md = true) (e : compare p md P f a fuel = .ok (price, n)) :
    Follows p b P a price make s := by
  intro cap i enters F seat m t o steps conforms fits shown
  obtain ⟨_, runs, _⟩ := covers cap i enters F seat m t o steps conforms fits shown
  obtain ⟨k, found, func⟩ := row
  have find : c.find i = some k := by
    rw [← found]
    obtain ⟨rfl, kind⟩ := enters
    unfold Class.find Class.rows
    cases make <;> cases e : i.kind <;> simp_all
  unfold V1.Starknet.Accepted at runs
  split
  · next lt =>
    simp only [turned, find, Option.isNone_some, Bool.false_eq_true, ite_false, lt, ite_true] at runs
    exact ⟨runs.1, by rw [runs.2]⟩
  · next lt =>
    simp only [turned, find, Option.isNone_some, Bool.false_eq_true, ite_false, lt] at runs
    obtain ⟨k', f', md', same, func', gas', performs⟩ := runs
    cases same
    cases func.symm.trans func'
    cases gas.symm.trans gas'
    exact compare_sound ok e performs

end HairyCairoChecker.V1.Contract
