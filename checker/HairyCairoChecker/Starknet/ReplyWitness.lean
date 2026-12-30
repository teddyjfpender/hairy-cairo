import HairyCairoChecker.Starknet.ReplyTyping
import HairyCairoChecker.Starknet.Witness

/-!
# Sierra execution from a concrete System chain

This check reuses the class code proof, pointer plans, price table, builtin
segments and machine replay of the class theorem. Its typing proof is specific
to a memory and its initial System pointer. `recover` yields `Accepted` for
that execution without requiring a universal `Certified` premise.
-/

namespace HairyCairoChecker.V1.Starknet.ReplyChain

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Target (maxGrowth)
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoChecker.V1.Target (Artifact widths)

variable {p : Sierra} {md : Meta} {cap : Nat}
  {a : Class Gas.Costs} {b : Class Artifact} {F : Trust.AirFns}

/-- Evidence shared across a group of executions of the same code. -/
structure Context (p : Sierra) (md : Meta) where
  /-- The builtin segments needed for this class. -/
  kinds : Used p md
  /-- Checked System and builtin pointer plans. -/
  links : PointerChecks p md
  /-- The type table. -/
  table : Table
  /-- The typing rules are checked, including all successors. -/
  consistent : Consistent (program p md) table

/-- Select functions for the untrusted search. Every witness must still match a
checked entry. An omitted entry has no typing claim. -/
def prepare (p : Sierra) (md : Meta) (funs : List SFunc) : Except String (Context p md) := do
  let kinds := used p md
  let ⟨table, ok⟩ ← typeWithChain p md funs
  let links ← pointerChecks p md kinds funs
  return ⟨kinds, links, table, ok⟩

/-- The same frame selects one signed entry by index and by offset. -/
def Matched (p : Sierra) (a : Class Gas.Costs) (b : Class Artifact) (i : Frame cap) : Prop :=
  ∃ k e f n, a.find i = some k ∧ b.find i = some e ∧ p.funcs[k]? = some f ∧ signed p f = true ∧
    home p b.code e = some f ∧ p.sizesOf (f.params.map Prod.snd) = .ok (List.replicate n 1 ++ [1, 1, 2]) ∧
    widths p f = List.replicate n 1 ++ [1, 1, 3]

/-- The usual execution conclusion, including settlement and the step bound. -/
def Conclusion (F : Trust.AirFns) (p : Sierra) (a : Class Gas.Costs) (i : Frame cap)
    (t : Trace Request Reply) (o : Outcome) (c : Nat) : Prop :=
  o.Settled ∧ Accepted F p a i t o ∧ c ≤ 2 ^ 48

/-- A predicate on the actual entry counter together with its typing proof.
A session never supplies the entry selection, System chain, builtin layout
or machine replay. Those are checked independently by `recoverWith`. -/
structure Session (p : Sierra) (md : Meta) where
  /-- All builtin segments in use. -/
  kinds : Used p md
  /-- System and builtin placement. -/
  links : PointerChecks p md
  /-- The entry check at the post-entry gas counter. -/
  opens : SFunc → Nat → Felt → Bool
  /-- For each admitted counter, the real unguarded semantics is safe. -/
  typed : ∀ {f : SFunc} {n x : Nat} {gas : Felt}, opens f n gas = true →
    bound (f.params.map Prod.fst) (n + 1) = some x →
    (links.plan[f.entry]?).join = some ⟨some x, n + 1⟩ →
    ∀ {m : Sierra.Heap} {system : Felt}, (∀ i, (m i).isSome) → FieldMemory m →
      Suffix m system → TypedAtGas p md f n system m gas

/-- The ordinary reply table is independent of the actual initial gas. -/
def Context.session (ctx : Context p md) : Session p md where
  kinds := ctx.kinds
  links := ctx.links
  opens f n _ := fundedDoor ctx.table f n
  typed := by
    intro f n x gas door point place m system total field chain bs a b
    exact typedAt ctx.consistent door ctx.links.thread point place total field chain bs _ a b

/-- The guard covers every possible reply on a finite prefix starting at this
System pointer. Together with the plans and checked table this discharges the
typing obligations of the backend theorem. -/
theorem soundWith (ctx : Session p b.code.md) (whole : Whole p a.code b.code)
    {i : Frame cap} {s : Seat} {cells : Array Felt} {t : Trace Request Reply} {o : Outcome} {c : Nat}
    (matched : Matched p a b i) (conforms : (starknet cap).Conforms i [] t)
    (fits : (platform F p cap).fits b i s)
    (shown : EndToEnd.Shows (platform F p cap) b i s (solid cells) t o c)
    {k x : Nat} {f : SFunc} (src : a.find i = some k) (idx : p.funcs[k]? = some f)
    (point : bound (f.params.map Prod.fst) (s.pointers.builtins.length + 1) = some x)
    (place : (ctx.links.plan[f.entry]?).join = some ⟨some x, s.pointers.builtins.length + 1⟩)
    (door : ctx.opens f s.pointers.builtins.length (Felt.ofNat' (i.gas.val - entryCost)) = true)
    (carried : ∀ K, employs p b.code.md K = true → Carried p (ctx.links.plans K) K f s.pointers.builtins.length)
    (chain : Suffix (solid cells) s.pointers.system) : Conclusion F p a i t o c := by
  obtain ⟨k', e, f', w, src', target, idx', _, there, inputs, outputs⟩ := matched
  cases src.symm.trans src'
  cases idx.symm.trans idx'
  have turn : turned (b.find i) i = Starknet.turned (a.find i) i := by rw [target, src]; rfl
  unfold Conclusion Accepted
  cases shown with
  | refused no =>
    simp only [platform, Option.map_eq_some_iff, Prod.mk.injEq] at no
    obtain ⟨o', no, rfl, rfl⟩ := no
    rw [← turn, no]
    refine ⟨?_, ⟨rfl, rfl⟩, Nat.zero_le _⟩
    unfold Starknet.turned at no
    split at no
    · cases no; trivial
    · split at no
      · cases no; trivial
      · cases no
  | @ran n z _ _ _ yes acc eq =>
    simp only [platform, Option.map_eq_none_iff] at yes
    have places : ∀ f, home p b.code e = some f → s.Fits p b.code f i := by
      intro f hf
      obtain ⟨_, _, found', hf', fit⟩ := fits yes
      cases target.symm.trans found'
      cases hf.symm.trans hf'
      exact fit
    have len : s.pointers.builtins.length = w := by
      have sizes := (places _ there).sizes
      have eq := congrArg List.length (Except.ok.inj (sizes.symm.trans inputs))
      simpa [callArgs] using eq
    rw [← len] at inputs outputs
    have safe := ctx.typed door point place (solid_total cells) (solid_field cells) chain
    obtain ⟨good, rfl, f, index, performs⟩ :=
      runAtGas whole.enclosed whole.small ctx.links.thread ctx.links.segments idx there inputs outputs point place safe
        carried target places acc eq conforms
    have short := acc.rules.2.1
    rw [← turn, yes]
    exact ⟨good, ⟨k, f, _, src, index, whole.priced, performs⟩, by simp only [maxGrowth] at short; omega⟩

/-- Replay under a table admitting all initial gas values below 2^64. -/
theorem sound (ctx : Context p b.code.md) (whole : Whole p a.code b.code)
    {i : Frame cap} {s : Seat} {cells : Array Felt} {t : Trace Request Reply} {o : Outcome} {c : Nat}
    (matched : Matched p a b i) (conforms : (starknet cap).Conforms i [] t)
    (fits : (platform F p cap).fits b i s)
    (shown : EndToEnd.Shows (platform F p cap) b i s (solid cells) t o c)
    {k x : Nat} {f : SFunc} (src : a.find i = some k) (idx : p.funcs[k]? = some f)
    (point : bound (f.params.map Prod.fst) (s.pointers.builtins.length + 1) = some x)
    (place : (ctx.links.plan[f.entry]?).join = some ⟨some x, s.pointers.builtins.length + 1⟩)
    (door : fundedDoor ctx.table f s.pointers.builtins.length = true)
    (carried : ∀ K, employs p b.code.md K = true → Carried p (ctx.links.plans K) K f s.pointers.builtins.length)
    (chain : Suffix (solid cells) s.pointers.system) : Conclusion F p a i t o c := by
  exact soundWith ctx.session whole matched conforms fits shown src idx point place door carried chain

/-- Verify that every employed builtin pointer enters and leaves this entry in its declared slot. -/
def allCarried (p : Sierra) (md : Meta) (kinds : Used p md) (plans : Plans) (f : SFunc) (n : Nat) :
    Except String (PLift (∀ K, employs p md K = true → Carried p (plans K) K f n)) := do
  let ⟨carried⟩ ← everyKind (P := fun K => K ∈ kinds.val → Carried p (plans K) K f n) fun K =>
    if there : K ∈ kinds.val then (carriedAt p (plans K) K f n).map fun ⟨h⟩ => ⟨fun _ => h⟩
    else .ok ⟨fun h => absurd h there⟩
  return ⟨fun K h => carried K (kinds.property K h)⟩

/-- Check the System chain, entry signature, table and builtin placement for
an already replayed witness. The result speaks about the same trace and ending. -/
def recoverWith (ctx : Session p b.code.md) (whole : Whole p a.code b.code)
    (i : Frame cap) (s : Seat) (cells : Array Felt) (t : Trace Request Reply) (o : Outcome) (c : Nat)
    (matched : Matched p a b i) (conforms : (starknet cap).Conforms i [] t)
    (fits : (platform F p cap).fits b i s)
    (shown : EndToEnd.Shows (platform F p cap) b i s (solid cells) t o c) :
    Except String (PLift (Conclusion F p a i t o c)) :=
  match src : a.find i with
  | none => .error "HOST-CHAIN: absent selector"
  | some k =>
    match idx : p.funcs[k]? with
    | none => .error "HOST-CHAIN: absent Sierra function"
    | some f =>
      let n := s.pointers.builtins.length
      match point : bound (f.params.map Prod.fst) (n + 1) with
      | none => .error "HOST-CHAIN: System pointer missing"
      | some x =>
        if place : (ctx.links.plan[f.entry]?).join = some ⟨some x, n + 1⟩ then
          if door : ctx.opens f n (Felt.ofNat' (i.gas.val - entryCost)) = true then
            if chain : check (solid cells) t.length s.pointers.system = true then do
              let ⟨carried⟩ ← allCarried p b.code.md ctx.kinds ctx.links.plans f n
              return ⟨soundWith ctx whole matched conforms fits shown src idx point place door carried ⟨_, chain⟩⟩
            else .error "HOST-CHAIN: unchecked System suffix"
          else .error "HOST-CHAIN: untyped entry"
        else .error "HOST-CHAIN: unplanned System pointer"

/-- Replay using a table that admits every entry gas value below 2^64. -/
def recover (ctx : Context p b.code.md) (whole : Whole p a.code b.code)
    (i : Frame cap) (s : Seat) (cells : Array Felt) (t : Trace Request Reply) (o : Outcome) (c : Nat)
    (matched : Matched p a b i) (conforms : (starknet cap).Conforms i [] t)
    (fits : (platform F p cap).fits b i s)
    (shown : EndToEnd.Shows (platform F p cap) b i s (solid cells) t o c) :
    Except String (PLift (Conclusion F p a i t o c)) :=
  recoverWith (F := F) (a := a) (b := b) ctx.session whole i s cells t o c matched conforms fits shown

end HairyCairoChecker.V1.Starknet.ReplyChain
