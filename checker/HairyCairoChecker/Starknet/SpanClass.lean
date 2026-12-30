import HairyCairoChecker.Starknet.SpanWitness

/-!
# A complete class table under a checked System chain

Every entry of both tables gets a signature, code offset and pointer
proof, and the check validates every entry at the same post-entry gas
ceiling. Unknown selectors agree too. The conclusion uses the actual
System chain in the accepted memory.
-/

namespace HairyCairoChecker.V1.Starknet.Span

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoChecker.V1.Target (Artifact widths)
open ReplyChain (Session Conclusion Suffix allCarried)

variable {ceiling : Felt} {p : Sierra} {cap : Nat} {A : Artifact}
  {a : Class Gas.Costs} {b : Class Artifact} {F : Trust.AirFns}

/-- Both classes have a signed entry here. Its static table covers arbitrary
calldata and every post-entry counter up to the ceiling. -/
def Ready (A : Artifact) (ctx : Session p A.md) (ceiling : Felt) (k e : Nat) : Prop :=
  ∃ f n x, p.funcs[k]? = some f ∧ signed p f = true ∧ home p A e = some f ∧
    p.sizesOf (f.params.map Prod.snd) = .ok (List.replicate n 1 ++ [1, 1, 2]) ∧
    widths p f = List.replicate n 1 ++ [1, 1, 3] ∧
    bound (f.params.map Prod.fst) (n + 1) = some x ∧
    (ctx.links.plan[f.entry]?).join = some ⟨some x, n + 1⟩ ∧
    (∀ gas : Felt, gas.val ≤ ceiling.val → ctx.opens f n gas = true) ∧
    ∀ K, employs p A.md K = true → Carried p (ctx.links.plans K) K f n

/-- The entire dispatch table, including methods not used in a later test. -/
structure Covered (p : Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (ctx : Session p b.code.md) (ceiling : Felt) : Prop where
  /-- Checked code and calculation of gas amounts. -/
  whole : Whole p a.code b.code
  /-- No selector can hide another entry within its group. -/
  uniqueExternal : (a.external.map Prod.fst).Nodup
  /-- Constructor selectors are unambiguous too. -/
  uniqueConstructor : (a.constructor.map Prod.fst).Nodup
  /-- Every external entry point. -/
  external : Rows (Ready b.code ctx ceiling) a.external b.external
  /-- Every constructor. -/
  constructor : Rows (Ready b.code ctx ceiling) a.constructor b.constructor

private theorem lookup {ctx : Session p b.code.md} (coverage : Covered p a b ctx ceiling) (i : Frame cap) :
    (a.find i = none ∧ b.find i = none) ∨
      ∃ k e, a.find i = some k ∧ b.find i = some e ∧ Ready b.code ctx ceiling k e := by
  unfold Class.find Class.rows
  cases i.kind
  · exact coverage.external.lookup _
  · exact coverage.external.lookup _
  · exact coverage.constructor.lookup _

/-- Every selector, including one missing from the class, gets the same
entry decision for Sierra and CASM. -/
theorem Covered.turn {ctx : Session p b.code.md} (coverage : Covered p a b ctx ceiling) (i : Frame cap) :
    turned (b.find i) i = Starknet.turned (a.find i) i := by
  rcases lookup coverage i with ⟨x, y⟩ | ⟨_, _, x, y, _⟩ <;> rw [x, y] <;> rfl

/-- For every entry and every finite memory, a successful chain check
recovers a Sierra execution from a conforming, accepted machine run.
A frame turned away before entry has no chain obligation. -/
theorem Covered.sound {ctx : Session p b.code.md} (coverage : Covered p a b ctx ceiling)
    {i : Frame cap} {s : Seat} {cells : Array Felt}
    {t : Trace Request Reply} {o : Outcome} {c : Nat}
    (conforms : (starknet cap).Conforms i [] t)
    (fits : (platform F p cap).fits b i s)
    (shown : EndToEnd.Shows (platform F p cap) b i s (solid cells) t o c)
    (gas : turned (b.find i) i = none → (Felt.ofNat' (i.gas.val - entryCost)).val ≤ ceiling.val)
    (chain : turned (b.find i) i = none → Suffix (solid cells) s.pointers.system) :
    Conclusion F p a i t o c := by
  cases entry : turned (b.find i) i with
  | some no =>
    cases shown with
    | refused refused =>
      simp only [platform, entry, Option.map_some, Option.some.injEq, Prod.mk.injEq] at refused
      obtain ⟨rfl, rfl, rfl⟩ := refused
      unfold Conclusion Accepted
      rw [← coverage.turn i, entry]
      refine ⟨?_, ⟨rfl, rfl⟩, Nat.zero_le _⟩
      unfold Starknet.turned at entry
      split at entry
      · cases entry; trivial
      · split at entry
        · cases entry; trivial
        · cases entry
    | ran impossible _ _ => simp [platform, entry] at impossible
  | none =>
    obtain ⟨e, f, found, there, fit⟩ := fits entry
    rcases lookup coverage i with ⟨_, absent⟩ | ⟨k, e', named, found', ready⟩
    · rw [absent] at found; cases found
    cases found.symm.trans found'
    obtain ⟨f', n, x, index, signed, here, sizes, outs, slot, place, funded, carried⟩ := ready
    cases there.symm.trans here
    have len : s.pointers.builtins.length = n := by
      have eq := congrArg List.length (Except.ok.inj (fit.sizes.symm.trans sizes))
      simpa [callArgs] using eq
    subst n
    exact ReplyChain.soundWith (F := F) (a := a) (b := b) ctx coverage.whole
      ⟨_, _, _, _, named, found, index, signed, there, sizes, outs⟩
      conforms fits shown named index slot place (funded _ (gas entry)) carried (chain entry)

private def readyAt (p : Sierra) (A : Artifact) (ctx : Session p A.md) (lower : Decreasing ctx)
    (ceiling : Felt) (k e : Nat) :
    Except String (PLift (Ready A ctx ceiling k e)) := do
  match index : p.funcs[k]? with
  | none => throw s!"HOST-CHAIN: function {k} absent"
  | some f =>
    let n := f.params.length - 3
    match input : p.sizesOf (f.params.map Prod.snd) with
    | .error _ => throw s!"HOST-CHAIN: unknown widths at {k}"
    | .ok sizes =>
      match point : bound (f.params.map Prod.fst) (n + 1) with
      | none => throw s!"HOST-CHAIN: missing System at {k}"
      | some x =>
        if ok : signed p f = true ∧ home p A e = some f ∧
            sizes = List.replicate n 1 ++ [1, 1, 2] ∧ widths p f = List.replicate n 1 ++ [1, 1, 3] ∧
            (ctx.links.plan[f.entry]?).join = some ⟨some x, n + 1⟩ ∧ ctx.opens f n ceiling = true then
          let ⟨carried⟩ ← allCarried p A.md ctx.kinds ctx.links.plans f n
          return ⟨f, n, x, index, ok.1, ok.2.1, by rw [input, ok.2.2.1], ok.2.2.2.1, point,
            ok.2.2.2.2.1, fun _ le => lower le ok.2.2.2.2.2, carried⟩
        else throw s!"HOST-CHAIN: signature, offset or typing of {k}"

private def checkRows (p : Sierra) (A : Artifact) (ctx : Session p A.md) (lower : Decreasing ctx) (ceiling : Felt) :
    (rows : List Point) → Except String (PLift (Rows (Ready A ctx ceiling) (inSierra rows) (inCasm rows)))
  | [] => .ok ⟨.nil⟩
  | (_, k, e) :: rows => do
    let ⟨one⟩ ← readyAt p A ctx lower ceiling k e
    let ⟨more⟩ ← checkRows p A ctx lower ceiling rows
    return ⟨.cons one more⟩

/-- Check both selector tables against a prepared session. No value is
taken from a row before checking that it names an existing signed function,
the exact code offset, and the right input, return and pointer slots. -/
def checkTables (p : Sierra) (costs : Gas.Costs) (A : Artifact) (whole : Whole p costs A)
    (ctx : Session p A.md) (lower : Decreasing ctx) (ceiling : Felt) (external constructor : List Point) :
    Except String (PLift (Covered p ⟨costs, inSierra external, inSierra constructor⟩
      ⟨A, inCasm external, inCasm constructor⟩ ctx ceiling)) := do
  let ⟨methods⟩ ← checkRows p A ctx lower ceiling external
  let ⟨ctor⟩ ← checkRows p A ctx lower ceiling constructor
  if h : ((inSierra external).map Prod.fst).Nodup ∧ ((inSierra constructor).map Prod.fst).Nodup then
    return ⟨whole, h.1, h.2, methods, ctor⟩
  throw "HOST-SPAN: duplicate selector"

/-- Build a single table for both groups. A missing function, an invalid
offset or a failed type check anywhere refuses the entire certificate. -/
def cover (p : Sierra) (costs : Gas.Costs) (A : Artifact) (whole : Whole p costs A)
    (plan : Plan) (ceiling : Felt) (external constructor : List Point) :
    Except String {ctx : Session p A.md // Covered p
      ⟨costs, inSierra external, inSierra constructor⟩ ⟨A, inCasm external, inCasm constructor⟩ ctx ceiling} := do
  let entries ← (external ++ constructor).mapM fun x => do
    let some f := p.funcs[x.2.1]? | throw s!"HOST-SPAN: absent entry {x.2.1}"
    return f
  let ⟨ctx, lower⟩ ← prepareBounded p A.md plan entries
  let ⟨checked⟩ ← checkTables p costs A whole ctx lower ceiling external constructor
  return ⟨ctx, checked⟩

end HairyCairoChecker.V1.Starknet.Span
