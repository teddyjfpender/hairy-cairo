import HairyCairoSpec.EndToEnd.Cells

/-!
# What a node says is true

`Settled` gives each used cell of the stack its kind. It grows while a program runs, and a cell never changes its kind.
`Facts` says that an environment tells the truth about it. `arrive_sound` moves the facts of one node to the next.
-/

namespace HairyCairoSpec.EndToEnd.Cells

open HairyCairoSpec.Casm

/-- The kinds of the used cells of the stack, by flat address. -/
abbrev Settled := Nat → Option Kind

/-- One more cell. -/
def Settled.set (K : Settled) (a : Nat) (k : Kind) : Settled := fun b => if b = a then some k else K b

/-- A known value. -/
def Val.is (base : Nat) (x : Felt) : Val → Prop
  | .word n => x.val = n
  | .code o => x.val = base + o

/-- The flat address of a cell. -/
def Key.addr (ap fp : Nat) : Key → Int
  | .fp x => fp + x
  | .ap y => ap + y

/-- The fact is true for the cell at `a`. -/
def Fact.holds (base : Nat) (mem : Memory) (K : Settled) (a : Int) : Fact → Prop
  | .free => 0 ≤ a ∧ K a.toNat = none
  | .held k v => 0 ≤ a ∧ K a.toNat = some k ∧ ∀ v', v = some v' → ∃ x, mem a.toNat = some x ∧ v'.is base x

/-- Whatever a node says is true. -/
structure Facts (base : Nat) (mem : Memory) (K : Settled) (e : Env) (ap fp : Nat) : Prop where
  /-- The frame begins below `ap`. -/
  le : fp ≤ ap
  /-- The static distance. -/
  dist : ∀ d, e.dist = some d → ap = fp + d
  /-- Every listed cell. -/
  cell : ∀ x ∈ e.cells, x.2.holds base mem K (x.1.addr ap fp)
  /-- With an unknown distance, the listed cells of `fp` are below `ap`. -/
  below : e.dist = none → ∀ x f, (Key.fp x, f) ∈ e.cells → (fp : Int) + x < ap
  /-- A used cell from `ap` on is listed. -/
  ahead : ∀ a, ap ≤ a → K a ≠ none → ∃ key k v, (key, Fact.held k v) ∈ e.cells ∧ key.addr ap fp = a

/-- Kinds stay, and only cells from `lo` on get a new one. -/
def Grows (lo : Nat) (K K' : Settled) : Prop := (∀ a k, K a = some k → K' a = some k) ∧ ∀ a, a < lo → K' a = K a

theorem Grows.refl (lo : Nat) (K : Settled) : Grows lo K K := ⟨fun _ _ h => h, fun _ _ => rfl⟩

theorem Grows.trans {lo : Nat} {a b c : Settled} (h : Grows lo a b) (g : Grows lo b c) : Grows lo a c :=
  ⟨fun x k e => g.1 x k (h.1 x k e), fun x lt => (g.2 x lt).trans (h.2 x lt)⟩

theorem Grows.mono {lo lo' : Nat} {a b : Settled} (h : Grows lo a b) (le : lo' ≤ lo) : Grows lo' a b :=
  ⟨h.1, fun x lt => h.2 x (by omega)⟩

theorem Settled.set_grows {K : Settled} {a lo : Nat} {k : Kind} (h : K a = none ∨ K a = some k) (le : K a = none → lo ≤ a) :
    Grows lo K (K.set a k) := by
  constructor
  · intro b k' e
    unfold Settled.set
    split
    · rename_i eq; subst eq; rcases h with h | h <;> simp_all
    · exact e
  · intro b lt
    unfold Settled.set
    split
    · rename_i eq; subst eq
      rcases h with h | h
      · have := le h; omega
      · exact h.symm
    · rfl

theorem Fact.holds_grows {base lo : Nat} {mem : Memory} {K K' : Settled} {a : Int} {k : Kind} {v : Option Val}
    (g : Grows lo K K') (h : (Fact.held k v).holds base mem K a) : (Fact.held k v).holds base mem K' a :=
  ⟨h.1, g.1 _ _ h.2.1, h.2.2⟩

section

variable {base : Nat} {mem : Memory} {K : Settled} {e : Env} {ap fp : Nat}

theorem lookup_mem {cells : List (Key × Fact)} {key : Key} {f : Fact} (h : cells.lookup key = some f) :
    (key, f) ∈ cells := by
  induction cells with
  | nil => cases h
  | cons c cells ih =>
    obtain ⟨key', f'⟩ := c
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq; cases h; rw [beq_iff_eq.mp eq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem canon_addr (dist : ∀ d, e.dist = some d → ap = fp + d) (key : Key) :
    (e.canon key).addr ap fp = key.addr ap fp := by
  unfold Env.canon
  split
  · rfl
  · split
    · rename_i d h; have := dist d h; simp only [Key.addr]; omega
    · rfl

theorem canon_canon (key : Key) : e.canon (e.canon key) = e.canon key := by
  cases key with
  | fp x => rfl
  | ap y => cases h : e.dist <;> simp [Env.canon, h]

theorem pos_addr (dist : ∀ d, e.dist = some d → ap = fp + d) {key : Key} {y : Int} (h : e.pos key = some y) :
    key.addr ap fp = ap + y := by
  cases key with
  | ap z => cases h; rfl
  | fp x =>
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    have := dist n hn
    simp only [Key.addr]; omega

theorem from_pos {n : Nat} {key : Key} (h : e.from n key = true) : ∃ y, e.pos key = some y ∧ (n : Int) ≤ y := by
  unfold Env.from at h
  split at h
  · rename_i y hy; exact ⟨y, hy, of_decide_eq_true h⟩
  · cases h

/-- What `look` finds is a listed cell, or a cell from `ap` on. -/
theorem look_cases {key : Key} {f : Fact} (h : e.look key = some f) :
    (e.canon key, f) ∈ e.cells ∨ f = .free ∧ e.cells.lookup (e.canon key) = none ∧ e.from 0 (e.canon key) = true := by
  unfold Env.look at h
  split at h
  · rename_i g hg; cases h; exact .inl (lookup_mem hg)
  · rename_i none
    split at h
    · rename_i ahead; cases h; exact .inr ⟨rfl, none, ahead⟩
    · cases h

theorem lookup_none {cells : List (Key × Fact)} {key : Key} (h : cells.lookup key = none) (f : Fact) :
    (key, f) ∉ cells := by
  induction cells with
  | nil => simp
  | cons c cells ih =>
    obtain ⟨key', f'⟩ := c
    rw [List.lookup_cons] at h
    split at h
    · cases h
    · rename_i ne
      simp only [List.mem_cons, Prod.mk.injEq, not_or, not_and]
      exact ⟨fun eq => by simp [eq] at ne, ih h⟩

theorem wf_ap (wf : e.wf = true) {y : Int} {f : Fact} (h : (Key.ap y, f) ∈ e.cells) : e.dist = none ∧ f ≠ .free := by
  have := List.all_eq_true.mp wf _ h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at this
  exact this

theorem wf_fp (wf : e.wf = true) {x : Int} (h : (Key.fp x, Fact.free) ∈ e.cells) : 0 ≤ x := by
  have := List.all_eq_true.mp wf _ h
  simpa using this

/-- Two names of one cell. -/
theorem name_unique (wf : e.wf = true) (F : Facts base mem K e ap fp) {a b : Key} {f : Fact}
    (ha : (a, f) ∈ e.cells) (canon : e.canon b = b) (eq : a.addr ap fp = b.addr ap fp)
    (up : ∀ y, b = .ap y → 0 ≤ y) (low : ∀ y, a = .ap y → 0 ≤ y) (known : ∀ x, b = .fp x → e.dist = none → (fp : Int) + x < ap) :
    a = b := by
  cases a with
  | fp x =>
    cases b with
    | fp z => simp only [Key.addr] at eq; congr 1; omega
    | ap y =>
      cases d : e.dist with
      | some n => simp [Env.canon, d] at canon
      | none => have := F.below d x f ha; have := up y rfl; simp only [Key.addr] at eq; omega
  | ap y =>
    cases b with
    | ap z => simp only [Key.addr] at eq; congr 1; omega
    | fp z => have := known z rfl (wf_ap wf ha).1; have := low y rfl; simp only [Key.addr] at eq; omega

theorem look_sound (wf : e.wf = true) (F : Facts base mem K e ap fp) {key : Key} {f : Fact} (h : e.look key = some f) :
    f.holds base mem K (key.addr ap fp) := by
  rw [← canon_addr F.dist key]
  rcases look_cases h with listed | ⟨rfl, none, ahead⟩
  · exact F.cell _ listed
  · obtain ⟨y, hy, le⟩ := from_pos ahead
    have at_ := pos_addr F.dist hy
    refine ⟨by omega, ?_⟩
    apply Classical.byContradiction
    intro used
    obtain ⟨key', k, v, mem', eq⟩ := F.ahead _ (by omega) used
    have same : key' = e.canon key := by
      refine name_unique wf F mem' (canon_canon key) (by omega) ?_ ?_ ?_
      · intro z hz; rw [hz] at hy; cases hy; omega
      · intro z hz; subst hz; have : (Key.ap z).addr ap fp = ap + z := rfl; omega
      · intro x hx d; rw [hx] at hy; simp [Env.pos, d] at hy
    exact lookup_none none _ (same ▸ mem')

theorem held_look {key : Key} {k : Kind} {v : Option Val} (h : e.held key = some (k, v)) : e.look key = some (.held k v) := by
  unfold Env.held at h
  split at h
  · rename_i eq; cases h; exact eq
  · cases h

theorem held_sound (wf : e.wf = true) (F : Facts base mem K e ap fp) {key : Key} {k : Kind} {v : Option Val}
    (h : e.held key = some (k, v)) : (Fact.held k v).holds base mem K (key.addr ap fp) := look_sound wf F (held_look h)

theorem put_wf (wf : e.wf = true) (key : Key) (k : Kind) (v : Option Val) : (e.put key k v).wf = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  simp only [Env.put, List.mem_cons, List.mem_filter] at hx
  rcases hx with rfl | ⟨hx, -⟩
  · cases key with
    | fp x => rfl
    | ap y => cases d : e.dist <;> simp [Env.canon, d, Env.put]
  · exact List.all_eq_true.mp wf x hx

/-- **Record a kind.** -/
theorem put_sound (wf : e.wf = true) (F : Facts base mem K e ap fp) {key : Key} {f : Fact} (h : e.look key = some f)
    {k : Kind} {v : Option Val} (new : f = .free ∨ K (key.addr ap fp).toNat = some k)
    (val : ∀ v', v = some v' → ∃ x, mem (key.addr ap fp).toNat = some x ∧ v'.is base x) :
    Facts base mem (K.set (key.addr ap fp).toNat k) (e.put key k v) ap fp := by
  have here := look_sound wf F h
  have pos : 0 ≤ key.addr ap fp := by cases f <;> exact here.1
  have old : K (key.addr ap fp).toNat = none ∨ K (key.addr ap fp).toNat = some k :=
    new.imp (fun e => by subst e; exact here.2) id
  have grow : Grows 0 K (K.set (key.addr ap fp).toNat k) := Settled.set_grows old fun _ => Nat.zero_le _
  have canon := canon_addr F.dist key
  refine ⟨F.le, F.dist, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Env.put, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at hx
    rcases hx with rfl | ⟨hx, ne⟩
    · rw [canon]
      exact ⟨pos, by simp [Settled.set], val⟩
    · have was := F.cell x hx
      obtain ⟨key', f'⟩ := x
      cases f' with
      | held k' v' => exact Fact.holds_grows grow was
      | free =>
        refine ⟨was.1, ?_⟩
        simp only [Settled.set]
        split
        · rename_i eq
          exfalso
          have none' := was.2
          simp only at none' eq
          rcases new with rfl | some'
          · apply ne
            have low : 0 ≤ key'.addr ap fp := was.1
            have eq : (key'.addr ap fp).toNat = (key.addr ap fp).toNat := eq
            refine name_unique wf F hx (canon_canon key) (by rw [canon]; change key'.addr ap fp = _; omega) ?_ ?_ ?_
            · intro y hy
              rcases look_cases h with listed | ⟨-, -, ahead⟩
              · rw [hy] at listed; exact ((wf_ap wf listed).2 rfl).elim
              · obtain ⟨z, hz, le⟩ := from_pos ahead
                rw [hy] at hz; cases hz; exact le
            · intro y hy; subst hy; exact ((wf_ap wf hx).2 rfl).elim
            · intro x hx d
              rcases look_cases h with listed | ⟨-, -, ahead⟩
              · rw [hx] at listed; exact F.below d _ _ listed
              · obtain ⟨z, hz, le⟩ := from_pos ahead
                rw [hx] at hz; simp [Env.pos, d] at hz
          · rw [eq, some'] at none'; cases none'
        · exact was.2
  · intro d x f' hx
    simp only [Env.put, List.mem_cons, List.mem_filter, Prod.mk.injEq] at hx
    rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩
    · rcases look_cases h with listed | ⟨-, -, ahead⟩
      · rw [← hx] at listed; exact F.below d _ _ listed
      · obtain ⟨z, hz, le⟩ := from_pos ahead
        have d : e.dist = none := d
        rw [← hx] at hz; simp [Env.pos, d] at hz
    · exact F.below d _ _ hx
  · intro a le used
    by_cases eq : a = (key.addr ap fp).toNat
    · exact ⟨e.canon key, k, v, List.mem_cons_self, by omega⟩
    · have used : K a ≠ none := by simpa [Settled.set, eq] using used
      obtain ⟨key', k', v', hx, at_⟩ := F.ahead a le used
      refine ⟨key', k', v', List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, ?_⟩), at_⟩
      simp only [bne_iff_ne, ne_eq]
      intro same
      rw [same, canon] at at_
      omega

end

/-! ## Moving to another node -/

/-- What an address of this kind can be. `low` is the distance that a program reads below an address, and `top`
bounds the addresses. -/
def Kind.fits (base halt low top : Nat) (x : Felt) : Kind → Prop
  | .number => True
  | .code => base ≤ x.val ∧ x.val ≤ top
  | .frame => 1 ≤ x.val ∧ x.val < 2 ^ 63
  | .halt => x.val = halt
  | .region r => (low < x.val ∧ x.val ≤ top) ∧ r < 2 ^ 62

theorem Kind.fits_mono {base halt low top top' : Nat} (le : top ≤ top') {x : Felt} {k : Kind}
    (h : k.fits base halt low top x) : k.fits base halt low top' x := by
  cases k <;> simp only [Kind.fits] at * <;> omega

/-- Every settled cell holds what its kind says. -/
def Good (base halt low top : Nat) (mem : Memory) (K : Settled) : Prop :=
  ∀ a k, K a = some k → 1 ≤ a ∧ ∃ x, mem a = some x ∧ k.fits base halt low top x

theorem Good.set {base halt low top : Nat} {mem : Memory} {K : Settled} (G : Good base halt low top mem K) {a : Nat}
    {k : Kind} (pos : 1 ≤ a) {x : Felt} (cell : mem a = some x) (fits : k.fits base halt low top x) :
    Good base halt low top mem (K.set a k) := by
  intro b k' h
  unfold Settled.set at h
  split at h
  · rename_i eq; subst eq; cases h; exact ⟨pos, x, cell, fits⟩
  · exact G b k' h

section Move

variable {c : Cert} {base halt top : Nat} {mem : Memory} {s : Shift} {at_ ap fp ap' fp' : Nat}

theorem back_addr (up : ap' = ap + s.up) (frame : fp' = if s.fresh then ap' else fp) (key : Key) :
    (s.back key).addr ap fp = key.addr ap' fp' := by
  unfold Shift.back
  cases key with
  | ap y => simp only [Key.addr]; omega
  | fp x => cases h : s.fresh <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at frame ⊢ <;> simp only [Key.addr] <;> omega

/-- The addresses of `Cert.given` at one place are addresses. -/
def Given (c : Cert) (mem : Memory) (at_ ap fp top : Nat) : Prop :=
  ∀ key, (at_, key) ∈ c.given → ∀ x, mem (key.addr ap fp).toNat = some x → c.low < x.val ∧ x.val ≤ top

variable (total : ∀ a, (mem a).isSome) (three : 3 ≤ fp) (up : ap' = ap + s.up) (frame : fp' = if s.fresh then ap' else fp)
  (given : Given c mem at_ ap' fp' top)

include total three up frame given

theorem claim_sound {K : Settled} {e e' : Env} {x : Key × Fact} (wf : e.wf = true) (F : Facts base mem K e ap fp)
    (G : Good base halt c.low top mem K) (h : c.claim at_ s e x = some e') : ∃ K', Grows fp' K K' ∧
      e'.wf = true ∧ Facts base mem K' e' ap fp ∧ Good base halt c.low top mem K' ∧ e'.dist = e.dist ∧
      ∀ k v, x.2 = .held k v → x.2.holds base mem K' (x.1.addr ap' fp') := by
  obtain ⟨key, f⟩ := x
  have back := back_addr up frame key
  unfold Cert.claim at h
  split at h
  · rename_i eq; cases h; exact ⟨K, .refl _ _, wf, F, G, rfl, fun k v h => by simp only at eq; rw [eq] at h; cases h⟩
  · rename_i k v eq
    simp only at eq
    subst eq
    split at h
    · rename_i k' v' look
      split at h
      · rename_i ok
        cases h
        have here := look_sound wf F look
        rw [back] at here
        refine ⟨K, .refl _ _, wf, F, G, rfl, fun _ _ _ => ⟨here.1, ok.1 ▸ here.2.1, ?_⟩⟩
        intro w hw
        rcases ok.2 with none | same
        · rw [none] at hw; cases hw
        · exact here.2.2 w (same ▸ hw)
      · cases h
    · rename_i look
      split at h
      · rename_i ok
        cases h
        obtain ⟨rfl, kind, own⟩ := ok
        have here := look_sound wf F look
        rw [back] at here
        have low : (fp' : Int) ≤ key.addr ap' fp' := by
          rcases own with same | own
          · simp only [same, Bool.false_eq_true, ite_false] at frame
            subst frame
            rw [← back, ← canon_addr F.dist]
            rcases look_cases look with listed | ⟨-, -, ahead⟩
            · simp only at listed
              generalize e.canon (s.back key) = q at listed
              cases q with
              | ap y => exact ((wf_ap wf listed).2 rfl).elim
              | fp x => have := wf_fp wf listed; simp only [Key.addr]; omega
            · obtain ⟨y, hy, le⟩ := from_pos ahead
              rw [pos_addr F.dist hy]
              have := F.le
              omega
          · cases key with
            | ap y => cases own
            | fp x => have := of_decide_eq_true own; simp only [Key.addr]; omega
        have high : 3 ≤ fp' := by have := F.le; split at frame <;> omega
        obtain ⟨x, cell⟩ := Option.isSome_iff_exists.mp (total (key.addr ap' fp').toNat)
        refine ⟨K.set (key.addr ap' fp').toNat k, Settled.set_grows (.inl here.2) fun _ => by omega, put_wf wf _ _ _,
          back ▸ put_sound wf F look (.inl rfl) nofun, G.set (by omega) cell ?_, rfl, ?_⟩
        · rcases kind with rfl | ⟨region, listed⟩
          · trivial
          · cases k <;> simp only [Kind.isRegion, Bool.false_eq_true, decide_eq_true_eq] at region
            exact ⟨given key listed x cell, region⟩
        · intro k' v' eq
          exact ⟨by simp only; omega, by simp [Settled.set], nofun⟩
      · cases h
    · cases h

theorem claims_sound {xs : List (Key × Fact)} : ∀ {K : Settled} {e e' : Env}, e.wf = true → Facts base mem K e ap fp →
    Good base halt c.low top mem K → c.claims at_ s e xs = some e' → ∃ K', Grows fp' K K' ∧
      e'.wf = true ∧ Facts base mem K' e' ap fp ∧ Good base halt c.low top mem K' ∧ e'.dist = e.dist ∧
      ∀ x ∈ xs, ∀ k v, x.2 = .held k v → x.2.holds base mem K' (x.1.addr ap' fp') := by
  induction xs with
  | nil => intro K e e' wf F G h; cases h; exact ⟨K, .refl _ _, wf, F, G, rfl, nofun⟩
  | cons x xs ih =>
    intro K e e' wf F G h
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨K1, g1, wf1, F1, G1, d1, c1⟩ := claim_sound total three up frame given wf F G h1
    obtain ⟨K2, g2, wf2, F2, G2, d2, c2⟩ := ih wf1 F1 G1 h2
    refine ⟨K2, g1.trans g2, wf2, F2, G2, d2.trans d1, fun y hy k v eq => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · have := c1 k v eq
      rw [eq] at this ⊢
      exact Fact.holds_grows g2 this
    · exact c2 y hy k v eq

/-- **Moving to the next node.** Its facts hold, after settling the cells that it names for the first time. -/
theorem arrive_sound {K : Settled} {e : Env} {n : Node} (wf : e.wf = true) (F : Facts base mem K e ap fp)
    (G : Good base halt c.low top mem K) (at' : at_ = n.at_) (h : c.arrive s e n = true) : ∃ K', Grows fp' K K' ∧
      Facts base mem K' n.env ap' fp' ∧ Good base halt c.low top mem K' := by
  subst at'
  simp only [Cert.arrive, Bool.and_eq_true] at h
  obtain ⟨⟨wf', dist⟩, h⟩ := h
  split at h
  · cases h
  rename_i g claims
  obtain ⟨K', grow, wfg, Fg, G', dg, held⟩ := claims_sound total three up frame given wf F G claims
  rw [Bool.and_eq_true] at h
  have cells := List.all_eq_true.mp h.1
  have ahead := List.all_eq_true.mp h.2
  have le : fp' ≤ ap' := by have := F.le; split at frame <;> omega
  have dist' : ∀ d, n.env.dist = some d → ap' = fp' + d := by
    intro d hd
    simp only [Shift.dist, hd] at dist
    cases fresh : s.fresh <;> simp only [fresh, ite_true, Bool.false_eq_true, ite_false, beq_iff_eq, Option.any_eq_true] at dist frame
    · obtain ⟨d', hd', eq⟩ := dist
      have := F.dist d' hd'
      omega
    · omega
  refine ⟨K', grow, ⟨le, dist', ?_, ?_, ?_⟩, G'⟩
  · intro x hx
    cases f : x.2 with
    | held k v => rw [← f]; exact held x hx k v f
    | free =>
      have := cells x hx
      simp only [f, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
      have := look_sound wfg Fg this.1
      rwa [back_addr up frame] at this
  · intro none x f hx
    have := cells _ hx
    simp only [none, Option.isSome_none, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨-, below, listed⟩ := this
    have fresh : s.fresh = false := by simpa [Shift.dist, none] using dist
    simp only [fresh, Bool.false_eq_true, ite_false] at frame
    subst frame
    cases d : g.dist with
    | some n =>
      have := Fg.dist n d
      simp [Env.from, Env.pos, d] at below
      omega
    | none =>
      obtain ⟨f', hf⟩ := Option.isSome_iff_exists.mp listed
      rcases look_cases hf with listed | ⟨-, -, ahead⟩
      · have := Fg.below d x f' listed; omega
      · obtain ⟨y, hy, -⟩ := from_pos ahead
        simp [Env.canon, Env.pos, d] at hy
  · intro a le' used
    obtain ⟨key, k, v, hx, eq⟩ := Fg.ahead a (by omega) used
    have := ahead _ hx
    have pos : ∃ y, g.pos key = some y := by
      cases key with
      | ap y => exact ⟨y, rfl⟩
      | fp x =>
        cases d : g.dist with
        | some d => exact ⟨_, by simp only [Env.pos, d]; rfl⟩
        | none => have := Fg.below d x _ hx; simp only [Key.addr] at eq; omega
    obtain ⟨y, hy⟩ := pos
    have at_ := pos_addr Fg.dist hy
    have from_ : g.from s.up key = true := by
      simp only [Env.from, hy, decide_eq_true_eq]; omega
    simp only [from_, Bool.not_true, Bool.false_or, Option.any_eq_true, Shift.forth, hy, Option.map_some, Option.some.injEq,
      exists_eq_left'] at this
    obtain ⟨⟨k', v'⟩, hk⟩ := Option.isSome_iff_exists.mp this
    rcases look_cases (held_look hk) with listed | ⟨bad, -⟩
    · refine ⟨_, k', v', listed, ?_⟩
      rw [canon_addr dist']
      cases fresh : s.fresh <;> simp only [fresh, ite_true, Bool.false_eq_true, ite_false] at frame ⊢ <;>
        simp only [Key.addr] <;> omega
    · cases bad

end Move

end HairyCairoSpec.EndToEnd.Cells
