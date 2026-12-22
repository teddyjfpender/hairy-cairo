import HairyCairoSpec.Sierra.Libfuncs.Mem
import HairyCairoSpec.Simulation.Sierra
import HairyCairoSpec.Simulation.Validate

/-! # Moving statements and renaming variables

A checker for passes between two statement listings that keep every operation but may place the
statements elsewhere, rename variables, and add or remove silent moves (`jump`, `branch_align`, an
explicit jump to the next block). Linearising blocks is such a pass. The witness pairs statement
numbers and live variables. `relocated` is proved once, for all programs, operations and prover
contexts, recursion included.
-/

namespace HairyCairoSpec.Simulation

open HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Refine.SierraSteps

/-- One statement of a listing. -/
inductive Row where
  /-- An operation. `lib` is its declaration, which fixes what it does. `site` selects the metadata
  that applies there: gas prices and guarantee pairing depend on the place. -/
  | op (lib site : Nat) (args : List Nat) (branches : List (Nat × List Nat))
  /-- A direct call, resuming at the next statement. -/
  | call (entry : Nat) (params args results : List Nat)
  /-- A return. -/
  | ret (args : List Nat)
  /-- Continue elsewhere. Nothing is read, bound or shown. -/
  | skip (to : Nat)
deriving DecidableEq, Repr, Inhabited

/-- What each declaration does at each site. -/
abbrev Operations := Nat → Nat → Option ExecSem

/-- The meaning of one statement. An operation without a relation is stuck. -/
def Row.code (sem : Operations) : Row → Option PStmt
  | .op lib site args brs => (sem lib site).map (.invoke · args brs)
  | .call entry ps args xs => some (.call entry ps args xs)
  | .ret args => some (.ret args)
  | .skip to => some (.invoke (fun _ => nothing) [] [(to, [])])

/-- Statements by number, and functions as entry statement and parameters. -/
structure Listing where
  /-- The statements. -/
  rows : Array Row
  /-- The functions. -/
  funcs : Array (Nat × List Nat)
deriving Repr

namespace Listing

/-- The meaning, given what the declarations do. -/
def code (sem : Operations) (p : Listing) (pc : Nat) : Option PStmt :=
  p.rows[pc]?.bind (·.code sem)

/-- Operations show the events of their declaration. Silent moves show nothing. -/
def emit {E : Type} (ev : Nat → Events E) (p : Listing) : State → State → List E
  | .running pc V _, .select _ b _ outs _ =>
    match p.rows[pc]? with
    | some (.op lib site args _) => match V.get args with
      | some ins => ev lib site ins b outs
      | none => []
    | _ => []
  | _, _ => []

/-- The level of listings. An invocation selects a function by its position. -/
def machine {I E R : Type} (sem : Operations) (inv : I → Nat × List Sierra.Value)
    (enforced reference : I → RunContext → Prop) (sub : ∀ i H, reference i H → enforced i H)
    (ev : Nat → Events E) (decode : List Sierra.Value → R → Prop) : Machine Listing I E R :=
  sierraMachine (fun _ => True) (code sem)
    (fun p i => p.funcs[(inv i).1]?.map fun f => (f.1, Env.ofList f.2 (inv i).2))
    (fun _ => enforced) (fun _ => reference) (sub _ _) (emit ev) fun _ => decode

end Listing

/-- The payload of a node: two statement numbers and the live variables, source first. Variables
that are not listed are not related. -/
structure Place where
  /-- Source statement. -/
  src : Nat
  /-- Target statement. -/
  tgt : Nat
  /-- Pairs of variables with equal values. -/
  live : List (Nat × Nat)
deriving DecidableEq, Repr

namespace Relocate

/-- The operands are paired. -/
def Reads (live : List (Nat × Nat)) (xs ys : List Nat) : Prop :=
  xs.length = ys.length ∧ ∀ q ∈ xs.zip ys, q ∈ live

/-- Binding `xs` and `ys` to the same values treats a pair alike. -/
def Alike (xs ys : List Nat) (q : Nat × Nat) : Prop := ∀ r ∈ xs.zip ys, r.1 = q.1 ↔ r.2 = q.2

/-- After consuming operands and binding results, each pair in `live'` is a pair of results or an
untouched pair of `live`. -/
def Carries (live : List (Nat × Nat)) (args args' xs ys : List Nat) (live' : List (Nat × Nat)) :
    Prop :=
  xs.length = ys.length ∧ ∀ q ∈ live', Alike xs ys q ∧
    (q ∈ xs.zip ys ∨ (q ∈ live ∧ q.1 ∉ args ∧ q.2 ∉ args'))

/-- Parameters of a fresh frame. -/
def Binds (xs ys : List Nat) (live' : List (Nat × Nat)) : Prop :=
  xs.length = ys.length ∧ ∀ q ∈ live', Alike xs ys q

instance (l xs ys) : Decidable (Reads l xs ys) := by unfold Reads; infer_instance
instance (xs ys q) : Decidable (Alike xs ys q) := by unfold Alike; infer_instance
instance (l a a' xs ys l') : Decidable (Carries l a a' xs ys l') := by
  unfold Carries; infer_instance
instance (xs ys l') : Decidable (Binds xs ys l') := by unfold Binds; infer_instance

/-! ## The checker -/

/-- Node `k` stands at these two statements, and its live pairs pass `ok`. -/
def land (w : Witness Place) (k s t : Nat) (ok : List (Nat × Nat) → Prop)
    [∀ l, Decidable (ok l)] : List String :=
  match w.nodes[k]? with
  | some m => require (m.data.src = s ∧ m.data.tgt = t) "OBL-MOVE-TARGET" ++
      require (ok m.data.live) "OBL-MOVE-LIVE"
  | none => ["OBL-MOVE-TARGET"]

/-- One branch of an operation and its edge. -/
def arm (w : Witness Place) (n : Place) (args args' : List Nat)
    (a : (Nat × List Nat) × (Nat × List Nat) × Edge) : List String :=
  match a.2.2 with
  | ⟨.jump k, true, true⟩ => land w k a.1.1 a.2.1.1 (Carries n.live args args' a.1.2 a.2.1.2)
  | _ => ["OBL-MOVE-EDGE"]

/-- The checks at one node. -/
def node (p q : Listing) (w : Witness Place) (_ : Nat) (n : Node Place) :
    List (Option Nat × String) :=
  match n.edges, p.rows[n.data.src]?, q.rows[n.data.tgt]? with
  | [⟨.jump k, true, false⟩], some (.skip t), _ =>
    (land w k t n.data.tgt fun l => ∀ x ∈ l, x ∈ n.data.live).map (some 0, ·)
  | [⟨.jump k, false, true⟩], _, some (.skip t) =>
    (land w k n.data.src t fun l => ∀ x ∈ l, x ∈ n.data.live).map (some 0, ·)
  | [⟨.jump k, true, true⟩], some (.skip s), some (.skip t) =>
    (land w k s t fun l => ∀ x ∈ l, x ∈ n.data.live).map (some 0, ·)
  | es, some (.op l s args brs), some (.op l' s' args' brs') =>
    require (l = l') (none, "OBL-MOVE-OPERATION") ++ (require (s = s') (none, "OBL-MOVE-SITE") ++
    (require (Reads n.data.live args args') (none, "OBL-MOVE-OPERAND") ++
    (require (brs.length = brs'.length ∧ es.length = brs.length) (none, "OBL-MOVE-BRANCHES") ++
    (brs.zip (brs'.zip es)).zipIdx.flatMap fun (a, j) =>
      (arm w n.data args args' a).map (some j, ·))))
  | [⟨.call k r, true, true⟩], some (.call e ps args xs), some (.call e' ps' args' xs') =>
    require (Reads n.data.live args args') (none, "OBL-MOVE-OPERAND") ++
    ((land w k e e' (Binds ps ps')).map (some 0, ·) ++
      (land w r (n.data.src + 1) (n.data.tgt + 1)
        (Carries n.data.live args args' xs xs')).map (some 0, ·))
  | [⟨.ret, true, true⟩], some (.ret args), some (.ret args') =>
    require (Reads n.data.live args args') (none, "OBL-MOVE-OPERAND")
  | _, _, _ => [(none, "OBL-MOVE-STATEMENT")]

/-- Entry nodes are listed in the order of the functions. -/
def whole (p q : Listing) (w : Witness Place) : List String :=
  require (p.funcs.size = q.funcs.size ∧ w.entries.length = p.funcs.size) "OBL-MOVE-FUNCTIONS" ++
  (p.funcs.toList.zip (q.funcs.toList.zip w.entries)).flatMap fun a =>
    land w a.2.2 a.1.1 a.2.1.1 (Binds a.1.2 a.2.1.2)

/-- The executable part of the pass. -/
def checker : Checker Listing Listing Place := ⟨"hc-cert/relocate/v1", whole, node⟩

/-! ## What acceptance means, from either side -/

/-- The statement of one side. -/
def _root_.HairyCairoSpec.Simulation.Place.pc (n : Place) : Side → Nat
  | .source => n.src
  | .target => n.tgt

/-- The live pairs with the variable of the given side first. -/
def _root_.HairyCairoSpec.Simulation.Place.view (n : Place) : Side → List (Nat × Nat)
  | .source => n.live
  | .target => n.live.map Prod.swap

/-- The accepted cases at a node, with side `d` first. -/
inductive Fit (w : Witness Place) (d : Side) (P F : Listing) (n : Node Place) : Prop
  /-- The same operation, branch by branch. -/
  | op {l s : Nat} {args args' : List Nat} {brs brs' : List (Nat × List Nat)} : P.rows[n.data.pc d]? = some (.op l s args brs) →
      F.rows[n.data.pc d.other]? = some (.op l s args' brs') →
      Reads (n.data.view d) args args' → brs.length = brs'.length →
      (∀ (b t : Nat) (xs : List Nat) (t' : Nat) (ys : List Nat), brs[b]? = some (t, xs) →
        brs'[b]? = some (t', ys) → ∃ k m, ⟨.jump k, true, true⟩ ∈ n.edges ∧ w.nodes[k]? = some m ∧ m.data.pc d = t ∧
          m.data.pc d.other = t' ∧ Carries (n.data.view d) args args' xs ys (m.data.view d)) →
      Fit w d P F n
  /-- Matching calls. -/
  | call {e e' ps ps' args args' xs xs' k r m m'} :
      P.rows[n.data.pc d]? = some (.call e ps args xs) →
      F.rows[n.data.pc d.other]? = some (.call e' ps' args' xs') →
      Reads (n.data.view d) args args' → ⟨.call k r, true, true⟩ ∈ n.edges →
      w.nodes[k]? = some m → m.data.pc d = e → m.data.pc d.other = e' →
      Binds ps ps' (m.data.view d) → w.nodes[r]? = some m' → m'.data.pc d = n.data.pc d + 1 →
      m'.data.pc d.other = n.data.pc d.other + 1 →
      Carries (n.data.view d) args args' xs xs' (m'.data.view d) → Fit w d P F n
  /-- Matching returns. -/
  | ret {args args'} : P.rows[n.data.pc d]? = some (.ret args) →
      F.rows[n.data.pc d.other]? = some (.ret args') → Reads (n.data.view d) args args' →
      ⟨.ret, true, true⟩ ∈ n.edges → Fit w d P F n
  /-- Silent moves of either side or of both. -/
  | skip {e k m} : e ∈ n.edges → e.control = .jump k → w.nodes[k]? = some m →
      (if e.moves d then P.rows[n.data.pc d]? = some (.skip (m.data.pc d))
        else m.data.pc d = n.data.pc d) →
      (if e.moves d.other then F.rows[n.data.pc d.other]? = some (.skip (m.data.pc d.other))
        else m.data.pc d.other = n.data.pc d.other) →
      (∀ x ∈ m.data.view d, x ∈ n.data.view d) → Fit w d P F n

section Swap

variable {live live' : List (Nat × Nat)} {args args' xs ys : List Nat}

private theorem mem_swap {q : Nat × Nat} : q ∈ live.map Prod.swap ↔ q.swap ∈ live := by
  simp only [List.mem_map]
  exact ⟨by rintro ⟨r, h, rfl⟩; simpa using h, fun h => ⟨_, h, by simp⟩⟩

private theorem zip_swap {q : Nat × Nat} : q ∈ ys.zip xs ↔ q.swap ∈ xs.zip ys := by
  simp only [List.mem_iff_getElem?, List.getElem?_zip_eq_some, Prod.fst_swap, Prod.snd_swap]
  exact exists_congr fun _ => And.comm

private theorem Reads.swap (h : Reads live args args') :
    Reads (live.map Prod.swap) args' args :=
  ⟨h.1.symm, fun _ m => mem_swap.mpr (h.2 _ (zip_swap.mp m))⟩

private theorem Alike.swap {q : Nat × Nat} (h : Alike xs ys q) : Alike ys xs q.swap :=
  fun _ m => (h _ (zip_swap.mp m)).symm

private theorem Carries.swap (h : Carries live args args' xs ys live') :
    Carries (live.map Prod.swap) args' args ys xs (live'.map Prod.swap) := by
  refine ⟨h.1.symm, fun q m => ?_⟩
  obtain ⟨a, b⟩ := h.2 _ (mem_swap.mp m)
  refine ⟨by simpa using a.swap, b.imp zip_swap.mpr ?_⟩
  exact fun ⟨x, y, z⟩ => ⟨mem_swap.mpr x, z, y⟩

private theorem Binds.swap (h : Binds xs ys live') : Binds ys xs (live'.map Prod.swap) :=
  ⟨h.1.symm, fun q m => by simpa using (h.2 _ (mem_swap.mp m)).swap⟩

end Swap

variable {w : Witness Place} {p q : Listing} {n : Node Place}

/-- The cases are symmetric. -/
theorem Fit.flip (h : Fit w .source p q n) : Fit w .target q p n := by
  cases h with
  | op a b c len arms =>
    refine .op b a c.swap len.symm fun j t xs t' ys h h' => ?_
    obtain ⟨k, m, e, hm, s, t, c⟩ := arms j _ _ _ _ h' h
    exact ⟨k, m, e, hm, t, s, c.swap⟩
  | call a b c e m s t bi m' s' t' ca => exact .call b a c.swap e m t s bi.swap m' t' s' ca.swap
  | ret a b c e => exact .ret b a c.swap e
  | skip e c m a b sub =>
    exact .skip e c m b a fun x h => mem_swap.mpr (sub _ (mem_swap.mp h))

private theorem land_ok {k s t : Nat} {ok : List (Nat × Nat) → Prop} [∀ l, Decidable (ok l)]
    (h : land w k s t ok = []) :
    ∃ m, w.nodes[k]? = some m ∧ m.data.src = s ∧ m.data.tgt = t ∧ ok m.data.live := by
  unfold land at h
  split at h
  · rename_i m hm
    obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp h
    exact ⟨m, hm, (require_nil.mp a).1, (require_nil.mp a).2, require_nil.mp b⟩
  · cases h

/-- Soundness of the executable check. -/
theorem node_fit {k : Nat} (h : node p q w k n = []) : Fit w .source p q n := by
  unfold node at h
  split at h
  · rename_i k t he hp
    obtain ⟨m, hm, s, t, sub⟩ := land_ok (List.map_eq_nil_iff.mp h)
    exact .skip (by rw [he]; exact List.mem_singleton_self _) rfl hm
      (by simpa [Edge.moves, Place.pc, s] using hp) (by simpa [Edge.moves, Side.other, Place.pc]) sub
  · rename_i k t he hq
    obtain ⟨m, hm, s, t, sub⟩ := land_ok (List.map_eq_nil_iff.mp h)
    exact .skip (by rw [he]; exact List.mem_singleton_self _) rfl hm
      (by simpa [Edge.moves, Place.pc]) (by simpa [Edge.moves, Side.other, Place.pc, t] using hq) sub
  · rename_i k s t he hp hq
    obtain ⟨m, hm, s, t, sub⟩ := land_ok (List.map_eq_nil_iff.mp h)
    exact .skip (by rw [he]; exact List.mem_singleton_self _) rfl hm
      (by simpa [Edge.moves, Place.pc, s] using hp)
      (by simpa [Edge.moves, Side.other, Place.pc, t] using hq) sub
  · rename_i l s args brs l' s' args' brs' hp hq
    simp only [List.append_eq_nil_iff, require_nil] at h
    obtain ⟨rfl, rfl, reads, ⟨len, len'⟩, arms⟩ := h
    refine .op hp hq reads len fun b t xs t' ys hb hb' => ?_
    have hj : b < n.edges.length := by
      rw [len']; exact (List.getElem?_eq_some_iff.mp hb).1
    have he : n.edges[b]? = some n.edges[b] := List.getElem?_eq_getElem hj
    have mem : ((((t, xs), (t', ys), n.edges[b]), b)) ∈ (brs.zip (brs'.zip n.edges)).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_zip_eq_some, hb, hb', he]
    have one := List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp arms _ mem)
    unfold arm at one
    split at one
    · rename_i k hk
      obtain ⟨m, hm, s, t, c⟩ := land_ok one
      exact ⟨k, m, hk ▸ List.getElem_mem hj, hm, s, t, c⟩
    · cases one
  · rename_i k r e ps args xs e' ps' args' xs' he hp hq
    simp only [List.append_eq_nil_iff, require_nil, List.map_eq_nil_iff] at h
    obtain ⟨reads, a, b⟩ := h
    obtain ⟨m, hm, s, t, bi⟩ := land_ok a
    obtain ⟨m', hm', s', t', ca⟩ := land_ok b
    exact .call hp hq reads (by rw [he]; exact List.mem_singleton_self _) hm s t bi hm' s' t' ca
  · rename_i args args' he hp hq
    exact .ret hp hq (require_nil.mp h) (by rw [he]; exact List.mem_singleton_self _)
  · cases h

/-- What acceptance says about function `i`. -/
theorem entry_fit (h : whole p q w = []) (i : Nat) :
    (p.funcs[i]? = none ∧ q.funcs[i]? = none) ∨ ∃ f g k m, p.funcs[i]? = some f ∧
      q.funcs[i]? = some g ∧ k ∈ w.entries ∧ w.nodes[k]? = some m ∧ m.data.src = f.1 ∧
      m.data.tgt = g.1 ∧ Binds f.2 g.2 m.data.live := by
  obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp h
  obtain ⟨len, len'⟩ := require_nil.mp a
  by_cases hi : i < p.funcs.size
  · right
    have hf : p.funcs[i]? = some p.funcs[i] := Array.getElem?_eq_getElem hi
    have hg : q.funcs[i]? = some (q.funcs[i]'(len ▸ hi)) := Array.getElem?_eq_getElem _
    have hk : w.entries[i]? = some (w.entries[i]'(len' ▸ hi)) := List.getElem?_eq_getElem _
    have mem : (p.funcs[i], q.funcs[i]'(len ▸ hi), w.entries[i]'(len' ▸ hi)) ∈
        p.funcs.toList.zip (q.funcs.toList.zip w.entries) := by
      refine List.mem_of_getElem? (i := i) ?_
      simp only [List.getElem?_zip_eq_some, Array.getElem?_toList]
      exact ⟨hf, hg, hk⟩
    obtain ⟨m, hm, s, t, bi⟩ := land_ok (List.flatMap_eq_nil_iff.mp b _ mem)
    exact ⟨_, _, _, m, hf, hg, List.getElem_mem _, hm, s, t, bi⟩
  · exact .inl ⟨Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)⟩

end Relocate

end HairyCairoSpec.Simulation
