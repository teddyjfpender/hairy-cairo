import HairyCairoChecker.Starknet.Class

/-! # Accepted runs of a certified class are runs of its Sierra program

`Certified.sound` is the claim about one class, for every frame: whatever memory a prover commits to,
if the replies in it keep the host contract, then the Sierra program shows the same trace of system
calls and the same outcome. No memory, host or honest prover is assumed.

`Certified.soundOnly` puts it in the form of chapter 21, for the frames at which the source has a
behaviour. `shown_covered` proves that this restriction loses no accepted run. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Casm (Memory Registers Loaded RunS)
open HairyCairoSpec.Sierra (Heap RunContext SystemCall)
open HairyCairoSpec.Target (Layout Abi Accepts maxGrowth atMost SoundOnly)
open HairyCairoChecker.V1.Host (Traced Inst traced_of_returns)
open HairyCairoChecker.V1.Target (Artifact gasOf widths)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

variable {F : Trust.AirFns} {p : Sierra} {A : Artifact} {cap : Nat}

/-! ## The backend theorem with its log -/

/-- A backend run gives a logged execution, or an ill-typed one. -/
theorem Backend.traced (checked : V1.check p A.casm A.cert A.md = .ok A.report)
    (complete : A.cert.complete = true) {f : SFunc} {e : Nat} (entry : (f, some e) ∈ p.funcs.zip A.cert.entries)
    {args : List Value} (sizes : p.sizesOf (f.params.map Prod.snd) = .ok (args.map List.length))
    {m : Memory} {base k : Nat} {s u : Registers} (load : Loaded m base A.casm.bytecode.toList)
    (region : base + A.casm.bytecode.toList.length < 2 ^ 64) (total : ∀ a, (m a).isSome)
    (pc : s.pc = base + e) (ap : s.ap = s.fp)
    (params : (paramCells args.flatten.length).eval m s = some args.flatten)
    (h : Backend p A m base k s u) :
    let H : RunContext := ⟨m, base + A.casm.bytecode.toList.length⟩
    let V := Refine.Env.ofList (f.params.map Prod.fst) args
    (∃ vs L, Traced ((notes p A).seen m true base s) (both p A.md) H f.entry V vs L ∧
      (stackRef vs.flatten.length).eval m u = some vs.flatten) ∨
    IllTyped (strictMeaning p A.md) H f.entry V := by
  intro H V
  obtain ⟨hk, hent⟩ := check_kernelC checked complete
  have hf : f ∈ p.funcs := (List.of_mem_zip entry).1
  rw [entry_pc hent entry] at pc
  have hv := kernelC_valid hk
  have ok := (kernelC_strengthens hk).recorded (append := appendsAt p) (R := AppendStored)
  obtain ⟨hentry, start, fe, hfe', hoff⟩ := entry_state checked complete hf sizes params
  rcases Annot.soundSeen (A := notes p A) (hv.recorded annot_appends) load region total hentry
    pc ap start hfe' hoff h.run h.ret h.fp h.ap h.rc with ⟨vs, ret, stack, -⟩ | bad
  · obtain ⟨L, t⟩ := traced_of_returns (g := both p A.md) ret
    exact .inl ⟨vs, L, t, stack⟩
  · exact .inr (recorded_strict.2 (ok.illTyped bad.unseen))

/-! ## The entry convention -/

private theorem public_cells {b : Class Artifact} {i : Frame cap} {s : Seat} {m : Memory}
    (two : 2 ≤ s.layout.fp) (room : (callArgs s.pointers i).flatten.length + 2 ≤ s.layout.fp) (e : Nat) (f : SFunc)
    (cells : ∀ c ∈ (platform F p cap).cells b i s, m c.1 = some c.2) :
    (Loaded m s.layout.base b.code.casm.bytecode.toList ∧
      (paramCells (callArgs s.pointers i).flatten.length).eval m (s.layout.start e) =
        some (callArgs s.pointers i).flatten ∧
      m (s.layout.fp - 1) = some (Felt.ofNat' s.layout.fin) ∧
      m (s.layout.fp - 2) = some (Felt.ofNat' s.layout.old)) ∧
    Loaded m (s.layout.base + b.code.casm.bytecode.toList.length) retInstr.words ∧
    ∀ c ∈ block s.pointers.data i.calldata.val, m c.1 = some c.2 := by
  simp only [platform, List.mem_append] at cells
  exact ⟨(HairyCairoSpec.Target.cells_iff (abi := callAbi p) (b := b.code) (i := ⟨f, callArgs s.pointers i⟩)
      e two).mp ⟨fun c h => cells c (.inl (.inl h)), room⟩,
    HairyCairoSpec.Target.loaded_iff.mpr fun c h => cells c (.inl (.inr h)), fun c h => cells c (.inr h)⟩

private theorem list_read {H : Heap} : ∀ {xs : List Felt} {a : Nat}, (∀ c ∈ block a xs, H c.1 = some c.2) →
    (List.range xs.length).mapM (fun k => H (a + k)) = some xs
  | [], _, _ => rfl
  | x :: xs, a, h => by
    have first : H a = some x := h _ (block_cell (base := a) (xs := x :: xs) (k := 0) (by simp))
    have rest := list_read (H := H) (xs := xs) (a := a + 1) fun c hc => by
      obtain ⟨k, lt, rfl⟩ := block_mem hc
      have := h _ (block_cell (base := a) (xs := x :: xs) (k := k + 1) (by simpa using lt))
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    have shift : ((fun k => H (a + k)) ∘ Nat.succ) = fun k => H (a + 1 + k) := by
      funext k; simp only [Function.comp]; congr 1; omega
    simp only [Nat.add_zero, first, Option.bind_eq_bind, Option.bind_some, shift, rest, Option.pure_def]

/-- Calldata by content. -/
private theorem calldata_read {H : Heap} {a : Nat} {xs : List Felt} (small : a + xs.length < PRIME)
    (h : ∀ c ∈ block a xs, H c.1 = some c.2) :
    content H [Felt.ofNat' a, Felt.ofNat' (a + xs.length)] = some xs := by
  have start : (Felt.ofNat' a).val = a := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have len : (Felt.ofNat' (a + xs.length) - Felt.ofNat' a).val = xs.length := by
    rw [Felt.ofNat'_add, Felt.add_distance _ (by omega)]
  simp only [content, len, Heap.read, start]
  exact list_read h

private theorem ones : ∀ {n : Nat} {vs : List Value}, vs.map List.length = List.replicate n 1 →
    ∃ bs : List Felt, bs.length = n ∧ vs = bs.map ([·])
  | 0, vs, h => by
    cases vs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons => cases h
  | n + 1, vs, h => by
    cases vs with
    | nil => cases h
    | cons v vs =>
      simp only [List.map_cons, List.replicate_succ, List.cons.injEq] at h
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h.1
      obtain ⟨bs, len, rfl⟩ := ones h.2
      exact ⟨x :: bs, by rw [List.length_cons, len], rfl⟩

/-- Results of the declared widths, cell by cell. -/
private theorem results_shape {n : Nat} {vs : List Value}
    (h : vs.map List.length = List.replicate n 1 ++ [1, 1, 3]) :
    ∃ bs : List Felt, ∃ g s f a b, bs.length = n ∧ vs = bs.map ([·]) ++ [[g], [s], [f, a, b]] := by
  obtain ⟨xs, ys, rfl, hx, hy⟩ := List.map_eq_append_iff.mp h
  obtain ⟨bs, len, rfl⟩ := ones hx
  match ys, hy with
  | [[g], [s], [f, a, b]], _ => exact ⟨bs, g, s, f, a, b, len, rfl⟩

private theorem singles_flatten (bs : List Felt) : (bs.map fun x => [x]).flatten = bs := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem last_five (bs : List Felt) (g s f a b : Felt) :
    let cells := (bs.map ([·]) ++ [[g], [s], [f, a, b]] : List Value).flatten
    cells.drop (cells.length - 5) = [g, s, f, a, b] := by
  simp only [List.flatten_append, singles_flatten]
  simp

private theorem outcome_settled {H : Heap} (total : ∀ a, (H a).isSome) (bs : List Felt) (g s f a b : Felt) :
    (outcomeOf H (bs.map ([·]) ++ [[g], [s], [f, a, b]] : List Value).flatten).Settled := by
  obtain ⟨d, hd⟩ := content_total total [a, b]
  simp only [outcomeOf, last_five, hd]
  unfold Outcome.Settled
  dsimp only
  split <;> trivial

/-! ## One entry point -/

/-- The argument widths, execution safety and result widths used by replay. -/
def TypedInput (p : Sierra) (md : Meta) (f : SFunc) (n : Nat) (system : Felt) (m : Memory)
    (bs : List Felt) (gas a b : Felt) : Prop :=
  bs.length = n → gas.val < 2 ^ 64 → ∀ limit,
    Tabled p md ⟨m, limit⟩ →
    let V := Refine.Env.ofList (f.params.map Prod.fst)
      (bs.map ([·]) ++ [[gas], [system], [a, b]] : List Value)
    ¬ IllTyped (strictMeaning p md) ⟨m, limit⟩ f.entry V ∧
      ∀ vs, Returns (strictMeaning p md) ⟨m, limit⟩ f.entry V vs →
        vs.map List.length = List.replicate n 1 ++ [1, 1, 3]

/-- The ordinary typing conclusion, specialized to one System pointer and one
snapshot. All builtin, gas and calldata operands still range over their usual domains. -/
def TypedAt (p : Sierra) (md : Meta) (f : SFunc) (n : Nat) (system : Felt) (m : Memory) : Prop :=
  ∀ (bs : List Felt) (gas a b : Felt), TypedInput p md f n system m bs gas a b

/-- Typing at one checked post-entry gas value. Builtins, calldata pointers
and the position of the price table remain arbitrary. -/
def TypedAtGas (p : Sierra) (md : Meta) (f : SFunc) (n : Nat) (system : Felt) (m : Memory)
    (gas : Felt) : Prop :=
  ∀ (bs : List Felt) (a b : Felt), TypedInput p md f n system m bs gas a b

/-- Specialize a universal entry-point certificate to one memory and one System pointer. -/
theorem Typed.atMemory {md : Meta} {f : SFunc} {n : Nat} (h : Typed p md f n) (system : Felt) (m : Memory) :
    TypedAt p md f n system m :=
  fun bs gas a b len small limit => h bs gas system a b len small ⟨m, limit⟩

/-- A typed execution at the post-entry gas of this frame suffices for replay. -/
theorem runAtGas {b : Class Artifact} (enclosed : Enclosed p b.code) (small : p.stmts.size < 2 ^ 64)
    {plan : Array (Option Place)} {plans : Plans} (thread : threadOk p b.code.md (port p b.code.md) plan = true)
    (segments : ∀ K, employs p b.code.md K = true → threadOk p b.code.md (portOf p b.code.md K) (plans K) = true)
    {k e : Nat} {i : Frame cap} {s : Seat} {m : Memory} {n : Nat} {z : Registers}
    {f : SFunc} {w x : Nat} (index : p.funcs[k]? = some f) (there : home p b.code e = some f)
    (inputs : p.sizesOf (f.params.map Prod.snd) = .ok (List.replicate w 1 ++ [1, 1, 2]))
    (outputs : widths p f = List.replicate w 1 ++ [1, 1, 3])
    (place : bound (f.params.map Prod.fst) (w + 1) = some x)
    (planned : (plan[f.entry]?).join = some ⟨some x, w + 1⟩)
    (typed : TypedAtGas p b.code.md f w s.pointers.system m (Felt.ofNat' (i.gas.val - entryCost)))
    (carried : ∀ K, employs p b.code.md K = true → Carried p (plans K) K f w)
    (found : b.find i = some e) (fits : ∀ f, home p b.code e = some f → s.Fits p b.code f i)
    (acc : EndToEnd.Accepts (platform F p cap) b i s m n z)
    {t : Trace Request Reply} {o : Outcome} {c : Nat} (shows : (platform F p cap).read b i s m n z = (t, o, c))
    (conforms : (starknet cap).Conforms i [] t) :
    o.Settled ∧ c = n ∧ ∃ f, p.funcs[k]? = some f ∧ Performs F p b.code.md f i t o := by
  obtain ⟨ok, sizes, room, data⟩ := fits f there
  obtain ⟨total, cells, run, done, field, short, air⟩ := acc
  obtain ⟨air, served, tabled⟩ := air e f found there
  obtain ⟨⟨load, params, ret, saved⟩, word, input⟩ := public_cells ok.frame.1 room e f cells
  have at_ : (platform F p cap).start b i s = s.layout.start e := by simp only [platform, found, Option.getD_some]
  rw [at_] at run
  have entry := home_entry there
  have acc' : Accepts (callAbi p) b.code ⟨f, callArgs s.pointers i⟩ s.layout e m n z :=
    ⟨ok, load, params, ret, saved, run, done, (fun _ h => nomatch h), short⟩
  obtain ⟨N, u, le, backend, rfl⟩ := enclosed.backend acc' entry total word air
  have region : s.layout.base + b.code.casm.bytecode.toList.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ (2 ^ 32)) ok.region
  -- The declared arguments are those of `Typed`.
  have count : s.pointers.builtins.length = w := by
    have := Except.ok.inj (sizes.symm.trans inputs)
    have := congrArg List.length this
    simpa [callArgs] using this
  have gas : (Felt.ofNat' (i.gas.val - entryCost)).val < 2 ^ 64 := by
    rw [Felt.val_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.gas.isLt)
  have safe := typed s.pointers.builtins (Felt.ofNat' s.pointers.data)
    (Felt.ofNat' (s.pointers.data + i.calldata.val.length)) count gas (s.layout.base + b.code.casm.bytecode.toList.length)
    tabled
  rcases backend.traced enclosed.checked enclosed.complete entry sizes load region total rfl rfl params with
    ⟨vs, L, seen, stack⟩ | bad
  case inr => exact absurd bad safe.1
  have strong := (kernelC_strengthens (check_kernelC enclosed.checked enclosed.complete).1).recorded
    (append := appendsAt p) (R := AppendStored)
  have steps : (N + 1) * (notes p b.code).n < 2 ^ 128 := by
    have n64 : (notes p b.code).n < 2 ^ 64 := small
    have : N + 1 ≤ 2 ^ 64 := by simp only [maxGrowth] at short; omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ this)
      (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left n64 (by decide)) (by decide))
  have pointer : (Refine.Env.ofList (f.params.map Prod.fst) (callArgs s.pointers i)).find? x =
      some [s.pointers.system] := by
    refine set_at place ?_
    simp [callArgs, ← count]
  have stop : ¬ (notes p b.code).Live m true s.layout.base (s.layout.start e).fp u :=
    fun live => live.2 ⟨backend.ret, backend.fp⟩
  obtain ⟨source, z', tr, tr', last, read, records, alike⟩ := sameTrace thread planned strong backend.run
    stop steps total field (seen.project (both_covers (F := F) (K := .pedersen)).1) pointer
  have widths_eq := safe.2 vs (recorded_strict.1 vs source.returns)
  obtain ⟨bs, g, s', flag, lo, hi, len, rfl⟩ := results_shape widths_eq
  have same : s' = z' := by
    rw [← len] at last
    simpa [List.getElem?_append_right] using last
  subst same
  have width : (widths p f).sum = (bs.map ([·]) ++ [[g], [s'], [flag, lo, hi]] : List Value).flatten.length := by
    rw [outputs, List.length_flatten, widths_eq]
  have stack' : (stackRef (widths p f).sum).eval m ⟨s.layout.fin, u.ap, s.layout.old⟩ =
      some (bs.map ([·]) ++ [[g], [s'], [flag, lo, hi]] : List Value).flatten := by
    rw [width, stackRef_eval_ap (s := u) (t := ⟨s.layout.fin, u.ap, s.layout.old⟩) rfl]; exact stack
  have shown : (platform F p cap).read b i s m n ⟨s.layout.fin, u.ap, s.layout.old⟩ =
      (tr', outcomeOf m (bs.map ([·]) ++ [[g], [s'], [flag, lo, hi]] : List Value).flatten, n) := by
    simp only [platform, found, there, Option.bind_some, stack', Option.getD_some, readRun, systemOf,
      last_five, List.getElem?_cons_succ, List.getElem?_cons_zero, records, ite_true]
  have fixed : Traced (meant F p b.code.md) (both p b.code.md) ⟨m, s.layout.base + b.code.casm.bytecode.toList.length⟩
      f.entry (Refine.Env.ofList (f.params.map Prod.fst) (callArgs s.pointers i))
      (bs.map ([·]) ++ [[g], [s'], [flag, lo, hi]]) L := by
    refine (seen.unseen.strengthen strong).answered (both_covers (F := F) (K := .pedersen)).2.1 fun x x_in G hG => ?_
    obtain ⟨K, on⟩ := results_segment hG
    have used : employs p b.code.md K = true := employs_at on
    obtain ⟨out, way⟩ := carried K used
    refine answers (out := out) (segments K used) strong backend.run stop steps seen ?_ x x_in on G hG
    rcases way with no | ⟨y, j, there', lt, lt', param, inn, outn⟩
    · exact .inl no
    · have inside : j < s.pointers.builtins.length := count ▸ lt
      refine .inr ⟨y, s.pointers.builtins[j]'inside, there', set_at param ?_, fun z hz => ?_⟩
      · simp only [callArgs]
        rw [List.getElem?_append_left (by rw [List.length_map]; exact inside), List.getElem?_map,
          List.getElem?_eq_getElem inside]
        rfl
      · refine served K j out _ z inn outn (List.getElem?_eq_getElem inside) ?_
        have at_ := stack'
        have : ((stackRef (widths p f).sum).eval m ⟨s.layout.fin, u.ap, s.layout.old⟩).getD [] =
            (bs.map ([·]) ++ [[g], [s'], [flag, lo, hi]] : List Value).flatten := by rw [at_]; rfl
        rw [this, List.flatten_append, singles_flatten, List.getElem?_append_left (by omega)]
        rw [List.getElem?_append_left (by simpa using by omega), List.getElem?_map] at hz
        obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp hz
        cases e
        exact hw
  cases shown.symm.trans shows
  obtain rfl := alike.eq conforms
  exact ⟨outcome_settled total .., rfl, f, index, ⟨m, _⟩, s.pointers, _, _, sizes, total, field, tabled,
    calldata_read data input, fixed.project (both_covers (F := F) (K := .pedersen)).1, read, rfl⟩

/-- Replay needs the typing theorem only at the actual memory and System pointer.
Both ordinary certificates and concrete witnesses use the same backend proof. -/
theorem runAt {b : Class Artifact} (enclosed : Enclosed p b.code) (small : p.stmts.size < 2 ^ 64)
    {plan : Array (Option Place)} {plans : Plans} (thread : threadOk p b.code.md (port p b.code.md) plan = true)
    (segments : ∀ K, employs p b.code.md K = true → threadOk p b.code.md (portOf p b.code.md K) (plans K) = true)
    {k e : Nat} {i : Frame cap} {s : Seat} {m : Memory} {n : Nat} {z : Registers}
    {f : SFunc} {w x : Nat} (index : p.funcs[k]? = some f) (there : home p b.code e = some f)
    (inputs : p.sizesOf (f.params.map Prod.snd) = .ok (List.replicate w 1 ++ [1, 1, 2]))
    (outputs : widths p f = List.replicate w 1 ++ [1, 1, 3])
    (place : bound (f.params.map Prod.fst) (w + 1) = some x)
    (planned : (plan[f.entry]?).join = some ⟨some x, w + 1⟩)
    (typed : TypedAt p b.code.md f w s.pointers.system m)
    (carried : ∀ K, employs p b.code.md K = true → Carried p (plans K) K f w)
    (found : b.find i = some e) (fits : ∀ f, home p b.code e = some f → s.Fits p b.code f i)
    (acc : EndToEnd.Accepts (platform F p cap) b i s m n z)
    {t : Trace Request Reply} {o : Outcome} {c : Nat} (shows : (platform F p cap).read b i s m n z = (t, o, c))
    (conforms : (starknet cap).Conforms i [] t) :
    o.Settled ∧ c = n ∧ ∃ f, p.funcs[k]? = some f ∧ Performs F p b.code.md f i t o := by
  exact runAtGas enclosed small thread segments index there inputs outputs place planned
    (fun bs a b => typed bs _ a b) carried found fits acc shows conforms

/-- **Every accepted run of an entry point is an execution of its function**, with the same trace and
the same outcome, if the host kept its contract. -/
theorem Door.run {a : Class Gas.Costs} {b : Class Artifact} (h : Certified p a b)
    {plan : Array (Option Place)} {plans : Plans} (thread : threadOk p b.code.md (port p b.code.md) plan = true)
    (segments : ∀ K, employs p b.code.md K = true → threadOk p b.code.md (portOf p b.code.md K) (plans K) = true)
    {k e : Nat} (door : Door p b.code.md b.code plan plans k e) {i : Frame cap} {s : Seat} {m : Memory} {n : Nat} {z : Registers}
    (found : b.find i = some e) (fits : ∀ f, home p b.code e = some f → s.Fits p b.code f i)
    (acc : EndToEnd.Accepts (platform F p cap) b i s m n z)
    {t : Trace Request Reply} {o : Outcome} {c : Nat} (shows : (platform F p cap).read b i s m n z = (t, o, c))
    (conforms : (starknet cap).Conforms i [] t) :
    o.Settled ∧ c = n ∧ ∃ f, p.funcs[k]? = some f ∧ Performs F p b.code.md f i t o := by
  obtain ⟨f, w, x, index, there, inputs, outputs, place, planned, typed, carried⟩ := door.shape
  exact runAt h.enclosed h.small thread segments index there inputs outputs place planned
    (typed.atMemory _ _) carried found fits acc shows conforms

/-! ## The class -/

variable {a : Class Gas.Costs} {b : Class Artifact}

/-- The two classes have the same entry points. -/
theorem Certified.rows (h : Certified p a b) (i : Frame cap) :
    ∃ plan plans, threadOk p b.code.md (port p b.code.md) plan = true ∧
      (∀ K, employs p b.code.md K = true → threadOk p b.code.md (portOf p b.code.md K) (plans K) = true) ∧ ((a.find i = none ∧ b.find i = none) ∨
      ∃ k e, a.find i = some k ∧ b.find i = some e ∧ Door p b.code.md b.code plan plans k e) := by
  obtain ⟨plan, plans, thread, segments, calls, make⟩ := h.plan
  refine ⟨plan, plans, thread, segments, ?_⟩
  unfold Class.find Class.rows
  cases i.kind
  · exact calls.lookup _
  · exact calls.lookup _
  · exact make.lookup _

/-- Both sides turn away the same frames. -/
theorem Certified.turned (h : Certified p a b) (i : Frame cap) :
    turned (b.find i) i = Starknet.turned (a.find i) i := by
  obtain ⟨_, _, _, _, ⟨x, y⟩ | ⟨_, _, x, y, _⟩⟩ := h.rows i <;> rw [x, y] <;> rfl

private theorem turned_settled {found : Option Nat} {i : Frame cap} {o : Outcome}
    (h : Starknet.turned found i = some o) : o.Settled := by
  unfold Starknet.turned at h
  split at h
  · cases h; trivial
  · split at h
    · cases h; trivial
    · cases h

/-- **Every accepted run of a certified class is a run of its Sierra program.** This holds for every
frame, placement and memory. The only premise about the outside is `conforms`, the host contract. -/
theorem Certified.sound (h : Certified p a b) {i : Frame cap} {s : Seat} {m : Memory}
    {t : Trace Request Reply} {o : Outcome} {c : Nat} (conforms : (starknet cap).Conforms i [] t)
    (fits : (platform F p cap).fits b i s) (shown : EndToEnd.Shows (platform F p cap) b i s m t o c) :
    o.Settled ∧ Accepted F p a i t o ∧ c ≤ 2 ^ 48 := by
  unfold Accepted
  cases shown with
  | refused no =>
    simp only [platform, Option.map_eq_some_iff, Prod.mk.injEq] at no
    obtain ⟨o', no, rfl, rfl⟩ := no
    rw [← h.turned i, no]
    exact ⟨turned_settled no, ⟨rfl, rfl⟩, Nat.zero_le _⟩
  | @ran n z _ _ _ yes acc eq =>
    simp only [platform, Option.map_eq_none_iff] at yes
    obtain ⟨e, _, found, there, _⟩ := fits yes
    obtain ⟨plan, plans, thread, segments, ⟨_, none⟩ | ⟨k, e', own, found', door⟩⟩ := h.rows i
    · rw [none] at found; cases found
    cases found.symm.trans found'
    have places : ∀ f, home p b.code e = some f → s.Fits p b.code f i := by
      intro f hf
      obtain ⟨_, _, found', hf', fit⟩ := fits yes
      cases found.symm.trans found'
      cases hf.symm.trans hf'
      exact fit
    obtain ⟨good, rfl, f, index, performs⟩ := door.run h thread segments found places acc eq conforms
    have short := acc.rules.2.1
    rw [← h.turned i, yes]
    exact ⟨good, ⟨k, f, _, own, index, h.priced, performs⟩, by simp only [maxGrowth] at short; omega⟩

/-- Frames at which the Sierra class can show something to a host that keeps its contract. -/
def Answerable (F : Trust.AirFns) (p : Sierra) (a : Class Gas.Costs) (i : Frame cap) : Prop :=
  ∃ t o, (starknet cap).Conforms i [] t ∧ Accepted F p a i t o

/-- **The restriction to answerable frames loses nothing**: an accepted run shows that its frame is
answerable. -/
theorem Certified.shown_covered (h : Certified p a b) {i : Frame cap} {s : Seat} {m : Memory}
    {t : Trace Request Reply} {o : Outcome} {c : Nat} (conforms : (starknet cap).Conforms i [] t)
    (fits : (platform F p cap).fits b i s) (shown : EndToEnd.Shows (platform F p cap) b i s m t o c) :
    Answerable F p a i := ⟨t, o, conforms, (h.sound conforms fits shown).2.1⟩

/-- **An entry point ran.** The frame is not turned away, and the platform accepts a run of it whose
replies keep the host contract. A frame without gas is always turned away, so it shows nothing about a
class. -/
def Ran (F : Trust.AirFns) (p : Sierra) (b : Class Artifact) (i : Frame cap) : Prop :=
  Starknet.turned (b.find i) i = none ∧ ∃ s m t o c, (starknet cap).Conforms i [] t ∧
    (platform F p cap).fits b i s ∧ EndToEnd.Shows (platform F p cap) b i s m t o c

/-- **The class theorem in the form of chapter 21**, ready for `linked_sound`. It says that accepted
runs are sound, and it bounds steps only by `2 ^ 48`. It needs one accepted run as evidence, so a class
that never runs has no claim of this form. For every other frame it does not say that a run exists. -/
theorem Certified.soundOnly (h : Certified p a b) (one : ∃ i : Frame cap, Ran F p b i) :
    SoundOnly (starknet cap) atMost Outcome.Settled (steps F p cap) (platform F p cap)
      (fun i => Answerable F p a i) a b where
  real := ⟨⟨_, h.priced, h.modelled, h.definite⟩, ⟨h.enclosed.checked, h.enclosed.complete⟩,
    one.imp fun _ ⟨_, _, _, _, _, _, conforms, fits, shown⟩ => h.shown_covered conforms fits shown⟩
  answers d := d
  sound _ conforms fits shown := by
    obtain ⟨good, runs, le⟩ := h.sound conforms fits shown
    exact ⟨good, _, ⟨runs, rfl⟩, le⟩

/-! ## Classes of which only some entry points are certified -/

/-- Two classes with the same code that treat this frame alike. -/
def Class.Same {C : Type} (c c' : Class C) (i : Frame cap) : Prop := c'.code = c.code ∧ c'.find i = c.find i

/-- The platform looks at a class only through its code and the entry point of the frame. -/
theorem platform_same {b b' : Class Artifact} {i : Frame cap} (same : b.Same b' i) {s : Seat} {m : Memory}
    {t : Trace Request Reply} {o : Outcome} {c : Nat}
    (shown : EndToEnd.Shows (platform F p cap) b' i s m t o c) (fits : (platform F p cap).fits b' i s) :
    EndToEnd.Shows (platform F p cap) b i s m t o c ∧ (platform F p cap).fits b i s := by
  obtain ⟨code', calls, make⟩ := b'
  obtain ⟨rfl, found⟩ := same
  refine ⟨?_, by simpa only [platform, found] using fits⟩
  cases shown with
  | refused no => exact .refused (by simpa only [platform, found] using no)
  | ran yes acc eq =>
    obtain ⟨total, cells, run, done, rules⟩ := acc
    exact .ran (by simpa only [platform, found] using yes)
      ⟨total, by simpa only [platform, found] using cells, by simpa only [platform, found] using run, done,
        by simpa only [platform, found] using rules⟩ (by simpa only [platform, found] using eq)

theorem Class.Same.symm {C : Type} {c c' : Class C} {i : Frame cap} (h : c.Same c' i) : c'.Same c i :=
  ⟨h.1.symm, h.2.symm⟩

/-- A run of an entry point is a run in every class that treats the frame alike. -/
theorem Ran.same {b b' : Class Artifact} {i : Frame cap} (h : Ran F p b i) (same : b.Same b' i) : Ran F p b' i := by
  obtain ⟨enters, s, m, t, o, c, conforms, fits, shown⟩ := h
  obtain ⟨shown, fits⟩ := platform_same same.symm shown fits
  exact ⟨by rw [same.2]; exact enters, s, m, t, o, c, conforms, fits, shown⟩

/-- **What the class theorem says about one frame**: whatever hash functions, placement and memory are chosen, if
the platform accepts the memory and its replies keep the host contract, then the Sierra class shows the same
calls and the same outcome. It does not say that such a memory exists. -/
def Sound (p : Sierra) (a : Class Gas.Costs) (b : Class Artifact) (i : Frame cap) : Prop :=
  ∀ (F : Trust.AirFns) (s : Seat) (m : Memory) (t : Trace Request Reply) (o : Outcome) (c : Nat),
    (starknet cap).Conforms i [] t → (platform F p cap).fits b i s →
    EndToEnd.Shows (platform F p cap) b i s m t o c → o.Settled ∧ Accepted F p a i t o ∧ c ≤ 2 ^ 48

/-- **A certificate for some entry points speaks about the real class**, for the frames that both treat alike. -/
theorem Certified.within (h : Certified p a b) {a' : Class Gas.Costs} {b' : Class Artifact} {i : Frame cap}
    (same : a.Same a' i) (same' : b.Same b' i) : Sound p a' b' i := by
  intro F s m t o c conforms fits shown
  obtain ⟨shown, fits⟩ := platform_same same' shown fits
  obtain ⟨good, runs, le⟩ := h.sound conforms fits shown
  refine ⟨good, ?_, le⟩
  unfold Accepted at runs ⊢
  rw [same.1, same.2]; exact runs

/-- **The class theorem for a class with more entry points than the certified ones.** `a` and `b` have the
certified rows only, and `a'` and `b'` are the real classes. The claim covers the frames that both treat
alike, and says nothing about the others. -/
theorem Certified.soundWithin (h : Certified p a b) {a' : Class Gas.Costs} {b' : Class Artifact}
    (one : ∃ i : Frame cap, a.Same a' i ∧ b.Same b' i ∧ Ran F p b' i) :
    SoundOnly (starknet cap) atMost Outcome.Settled (steps F p cap) (platform F p cap)
      (fun i => a.Same a' i ∧ b.Same b' i ∧ Answerable F p a' i) a' b' := by
  obtain ⟨i, same, same', _, s, m, t, o, c, conforms, fits, shown⟩ := one
  refine ⟨⟨⟨_, ?_, h.modelled, h.definite⟩, ?_, i, same, same', ?_⟩, fun d => d.2.2, ?_⟩
  · rw [same.1]; exact h.priced
  · change (callAbi p).legal b'.code
    rw [same'.1]; exact ⟨h.enclosed.checked, h.enclosed.complete⟩
  · exact ⟨t, o, conforms, (h.within same same' F s m t o c conforms fits shown).2.1⟩
  · intro i s m t o c ⟨same, same', _⟩ conforms fits shown
    obtain ⟨good, runs, le⟩ := h.within same same' F s m t o c conforms fits shown
    exact ⟨good, _, ⟨runs, rfl⟩, le⟩

end HairyCairoChecker.V1.Starknet
