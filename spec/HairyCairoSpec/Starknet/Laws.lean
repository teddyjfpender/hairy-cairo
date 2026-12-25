import HairyCairoSpec.Starknet.Host

/-!
# Laws of the Starknet host

`closed` and `nesting` are what the linking theorem of chapter 19 asks of a host. Neither has a
premise about a contract: whatever the frames do, every caller sees allowed replies only, and calls
cannot nest for ever. The rest says what the host does with storage, failures and stops.
-/

namespace HairyCairoSpec.Starknet

open HairyCairoSpec.EndToEnd

variable {cap : Nat} {n : Net}

/-! ## Requests -/

/-- The request that asks for a system call. -/
def Op.request (g : Nat) : Op → Request
  | .read d k => ⟨text "StorageRead", g, [[d], [k]]⟩
  | .write d k v => ⟨text "StorageWrite", g, [[d], [k], [v]]⟩
  | .emit ks ds => ⟨text "EmitEvent", g, [ks, ds]⟩
  | .message to p => ⟨text "SendMessageToL1", g, [[to], p]⟩
  | .info => ⟨text "GetExecutionInfo", g, []⟩
  | .call a s p => ⟨text "CallContract", g, [[a], [s], p]⟩
  | .library c s p => ⟨text "LibraryCall", g, [[c], [s], p]⟩
  | .deploy c s p z => ⟨text "Deploy", g, [[c], [s], p, [if z then 1 else 0]]⟩
  | .replace c => ⟨text "ReplaceClass", g, [[c]]⟩
  | .classAt a => ⟨text "GetClassHashAt", g, [[a]]⟩
  | .blockHash b => ⟨text "GetBlockHash", g, [[Felt.ofNat' b.val]]⟩

section
unseal text

/-- The selectors are pairwise different. -/
theorem names_differ : (["GetBlockHash", "GetClassHashAt", "ReplaceClass",
    "Deploy", "LibraryCall", "CallContract", "GetExecutionInfo", "SendMessageToL1", "EmitEvent",
    "StorageWrite", "StorageRead"].map text).Nodup := by decide

end

/-- **Every system call of the model can be asked for**, and is then understood as itself. -/
theorem decode_request (op : Op) (g : Nat) : decode (op.request g) = some op := by
  have d := names_differ
  simp only [List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at d
  cases op with
  | blockHash b =>
    have small : b.val < PRIME := Nat.lt_trans b.isLt (by decide)
    have eq : (Felt.ofNat' b.val).val = b.val := by
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt small]
    simp [decode, Op.request, d, eq]
  | deploy c s p z =>
    have one : (1 : Felt) ≠ 0 := by decide
    cases z <;> simp [decode, Op.request, d, one]
  | _ => simp [decode, Op.request, d]

/-! ## Moves -/

theorem host_child {i j : Frame cap} {w v : World} {q : Request} :
    (host cap n).child i w q = some (j, v) ↔ step n i w q = .enter j v := by
  simp only [host]
  cases step n i w q <;> simp

/-- What a paid request may lead to: a reply of the right shape with all the gas, or a frame that
gets the gas and its entry charge back. -/
def Move.Good (i : Frame cap) (q : Request) (g : Nat) (op : Op) : Move cap → Prop
  | .answer r _ => r.gas = g ∧ match r.answer with
    | .done d => shape i [] q d
    | .failed why => why.length ≤ cap
    | .garbled => False
  | .enter j _ => j.gas.val = g + entryCost ∧ 61000 ≤ op.price ∧
      ((∃ a s d, op = .call a s d) ∨ (∃ a s d, op = .library a s d) ∨
        ∃ c s d z h, op = .deploy c s d z ∧ Hash.read c = some h)

theorem zero_hash : (0 : Felt) = Hash.felt ⟨0, by decide⟩ := by
  apply Fin.ext
  simp [Hash.felt, Felt.val_ofNat']

/-- `fail` and `quit` are allowed replies, and `enter` starts a good frame or quits. -/
theorem fail_good {i : Frame cap} {q : Request} {g : Nat} {op : Op} {w : World} {why : List String}
    (short : why.length ≤ cap) : (fail g w why : Move cap).Good i q g op :=
  ⟨rfl, by simpa using short⟩

theorem quit_good {i : Frame cap} {q : Request} {g : Nat} {op : Op} {w : World} {why : Stop} :
    (quit g w why : Move cap).Good i q g op := ⟨rfl, Nat.zero_le _⟩

theorem enter_good {i : Frame cap} {q : Request} {g : Nat} {op : Op} {w : World} {k : Kind}
    {c f a : Hash} {s : Felt} {d : List Felt} (dear : 61000 ≤ op.price)
    (which : (∃ a s d, op = .call a s d) ∨ (∃ a s d, op = .library a s d) ∨
      ∃ c s d z h, op = .deploy c s d z ∧ Hash.read c = some h) :
    (enter i w g k c f a s d).Good i q g op := by
  unfold enter
  split
  · exact ⟨rfl, dear, which⟩
  · exact quit_good

theorem Net.find_read {c : Felt} {x : Hash × List Felt × Bool} (h : n.find c = some x) :
    Hash.read c = some x.1 := by
  simp only [Net.find, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, read, _, _, rfl⟩ := h
  exact read

theorem act_good {i : Frame cap} {w : World} {q : Request} {g : Nat} {op : Op} (two : 2 ≤ cap)
    (dec : decode q = some op) : (act n i w g op).Good i q g op := by
  have one : 1 ≤ cap := Nat.le_of_succ_le two
  cases op with
  | deploy c s d z =>
    unfold act
    cases e : n.find c with
    | none =>
      simp only [e]
      exact fail_good (why := [_]) one
    | some x =>
      simp only [e]
      (repeat' split) <;> first
        | exact fail_good (why := [_]) one
        | exact enter_good (by simp [Op.price]) (.inr (.inr ⟨_, _, _, _, _, rfl, Net.find_read e⟩))
        | exact ⟨rfl, by simp only [shape, dec]; exact ⟨_, _, rfl, Nat.zero_le _⟩⟩
  | call a s d =>
    unfold act
    dsimp only
    (repeat' split) <;> first
      | exact fail_good (why := [_, _]) two
      | exact quit_good
      | exact enter_good (by simp [Op.price]) (.inl ⟨_, _, _, rfl⟩)
  | library a s d =>
    unfold act
    dsimp only
    (repeat' split) <;> first
      | exact fail_good (why := [_]) one
      | exact fail_good (why := [_, _]) two
      | exact enter_good (by simp [Op.price]) (.inr (.inl ⟨_, _, _, rfl⟩))
  | classAt a =>
    unfold act
    dsimp only
    split
    · exact ⟨rfl, by simp only [shape, dec]; exact ⟨_, rfl⟩⟩
    · exact ⟨rfl, by simp only [shape, dec]; exact ⟨_, congrArg (fun x => [[x]]) zero_hash⟩⟩
  | _ =>
    unfold act
    dsimp only
    (repeat' split) <;> first
      | exact fail_good (why := [_]) one
      | exact ⟨rfl, by simp [shape, dec]⟩

/-! ## Allowed replies -/

/-- The host's own replies are allowed, in a stopped world as well. -/
theorem serve_ok (two : 2 ≤ cap) {i : Frame cap} {h : Trace Request Reply} {w v : World}
    {q : Request} {r : Reply} (s : step n i w q = .answer r v) : (starknet cap).ok i h q r := by
  have filler : ∀ {u}, (Move.answer ⟨q.gas, .failed []⟩ u : Move cap) = .answer r v →
      (starknet cap).ok i h q r := by
    intro u e
    cases e
    exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  unfold step at s
  split at s
  · exact filler s
  split at s
  · exact filler s
  rename_i op dec
  split at s
  · exact filler s
  split at s
  · cases s
    exact ⟨Nat.le_refl _, by simp only [List.map, List.length]; omega⟩
  · have good := act_good (n := n) (i := i) (w := w) (g := q.gas - op.price) two dec
    rw [s] at good
    exact ⟨by rw [good.1]; exact Nat.sub_le .., good.2⟩

/-- A frame starts only in a world that goes on, from a paid call or deployment, and gets at least
51000 gas less than the request held. -/
theorem enter_cases (two : 2 ≤ cap) {i j : Frame cap} {w v : World} {q : Request}
    (s : step n i w q = .enter j v) :
    w.stop = none ∧ j.gas.val + 51000 ≤ q.gas ∧ q.gas ≤ i.gas.val ∧ ∃ op, decode q = some op ∧
      (Move.enter j v).Good i q (q.gas - op.price) op ∧
      act n i w (q.gas - op.price) op = .enter j v := by
  unfold step at s
  split at s
  · cases s
  rename_i live
  split at s
  · cases s
  rename_i op dec
  split at s
  · cases s
  split at s
  · cases s
  · have good := act_good (n := n) (i := i) (w := w) (g := q.gas - op.price) two dec
    rw [s] at good
    have := good.1
    have := good.2.1
    simp only [entryCost] at *
    exact ⟨by simpa using live, by omega, by omega, op, dec, good, s⟩

/-- A reply built from **any** outcome is allowed: too much gas, too much data and an outcome
without a reply all become a stop. -/
theorem call_ok (two : 2 ≤ cap) {i j : Frame cap} {h : Trace Request Reply} {w u : World}
    {q : Request} (o : Outcome) (s : step n i w q = .enter j u) :
    (starknet cap).ok i h q ((host cap n).reply i q o) := by
  obtain ⟨-, -, -, op, dec, good, -⟩ := enter_cases two s
  simp only [host, answer]
  split
  · exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  rename_i fine
  unfold fault at fine
  split at fine
  · simp at fine
  rename_i gas
  refine ⟨by simp only; omega, ?_⟩
  obtain ⟨-, -, kind⟩ := good
  obtain ⟨en, g⟩ := o
  cases en <;> simp only [Option.isSome_some, not_true_eq_false] at fine
  all_goals
    split at fine
    case isFalse => simp at fine
    rename_i short
    have long := Nat.le_of_lt short
    rcases kind with ⟨a, b, d, rfl⟩ | ⟨a, b, d, rfl⟩ | ⟨c, b, d, z, hh, rfl, rd⟩
    all_goals
      simp only [made, dec, shape, List.length_append, List.length_cons, List.length_nil]
      try simp only [rd, Option.map_some]
      first
        | exact short
        | exact ⟨_, rfl, long⟩
        | exact ⟨_, _, rfl, long⟩

/-- **No premise about the contracts.** Behind this host every caller sees allowed replies only,
whatever its callees do. A limit below two words would not hold the runner's own failure texts
(`Controls.needs_two`). -/
theorem closed (two : 2 ≤ cap) {K : Type} (T : Tally K)
    (f : Frames (Frame cap) Request Reply Outcome K) : Closed (starknet cap) (host cap n) T f :=
  Contracts.closed (Inv := fun _ _ _ _ => True) (G := fun _ _ _ _ => True)
    { start := fun _ _ => trivial
      serve := by
        intro i _ h w q _ free
        refine ⟨?_, trivial⟩
        cases s : step n i w q with
        | enter j v => rw [host_child.mpr s] at free; cases free
        | answer r v =>
          have : (host cap n).serve i w q = (r, v) := by simp [host, s]
          rw [this]
          exact serve_ok two s
      call := fun _ to _ => ⟨call_ok two _ (host_child.mp to), trivial⟩
      frame := fun _ _ _ => trivial }

/-- Calls cannot nest for ever, because each costs gas. No depth counter is needed. -/
theorem nesting (two : 2 ≤ cap) {i j : Frame cap} {w u : World} {q : Request}
    (h : (host cap n).child i w q = some (j, u)) : j.gas.val < i.gas.val := by
  have := enter_cases two (host_child.mp h)
  omega

/-! ## Storage -/

theorem World.read_write (w : World) (a : Hash) (k v : Felt) : (w.write a k v).read a k = v := by
  simp [write, read]

/-- A write changes one cell of one contract. -/
theorem World.read_other (w : World) {a b : Hash} {k j : Felt} (v : Felt)
    (other : (b, j) ≠ (a, k)) : (w.write a k v).read b j = w.read b j := by
  have ne : ((b, j) == (a, k)) = false := by simpa using other
  simp [write, read, List.lookup, ne]

/-! ## Failure -/

theorem remove_assign {w : World} {a c : Hash} (free : w.classes.lookup a = none) :
    (w.assign a c).remove a = w := by
  have keep : w.classes.filter (·.1 ≠ a) = w.classes := by
    rw [List.filter_eq_self]
    intro x mem
    have ne := List.lookup_eq_none_iff.mp free x mem
    simpa using fun e : x.1 = a => by simp [e] at ne
  cases w
  simp only [World.assign, World.remove, ne_eq, decide_not, List.filter_cons, decide_true,
    Bool.not_true, Bool.false_eq_true, ite_false] at keep ⊢
  rw [keep]

theorem enter_eq {i j : Frame cap} {w v : World} {g : Nat} {k : Kind} {c f a : Hash} {s : Felt}
    {d : List Felt} (h : enter i w g k c f a s d = .enter j v) :
    v = w ∧ j.kind = k ∧ j.cls = c ∧ j.caller = f ∧ j.address = a ∧ j.tx = i.tx := by
  unfold enter at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- **A failed frame leaves the world exactly as its caller had it**, with all storage, classes,
events and messages. For a constructor this includes the address that was registered for it. -/
theorem rollback (two : 2 ≤ cap) {i j : Frame cap} {w u v : World} {q : Request} {o : Outcome}
    (to : (host cap n).child i w q = some (j, u)) (live : v.stop = none)
    (fine : fault cap j.gas.val o = none) (failed : ∀ d, o.ending ≠ .returned d) :
    (host cap n).commit j u v o = w := by
  obtain ⟨-, -, -, op, -, -, a⟩ := enter_cases two (host_child.mp to)
  have back : (if j.kind = .constructor then u.remove j.address else u) = w := by
    cases op with
    | deploy c s d z =>
      simp only [act] at a
      split at a
      · cases a
      generalize n.derive _ _ _ _ = new at a
      split at a
      · simp only [fail, reduceCtorEq] at a
      rename_i free
      split at a
      · obtain ⟨rfl, k, -, -, addr, -⟩ := enter_eq a
        rw [k, addr, ite_eq_left rfl]
        exact remove_assign (Option.not_isSome_iff_eq_none.mp free)
      · split at a <;> cases a
    | _ =>
      unfold act at a
      dsimp only at a
      (repeat' split at a) <;> first
        | (cases a; done)
        | (obtain ⟨rfl, k, -⟩ := enter_eq a; simp [k]; done)
  simp only [host, commit, live, fine, Option.isSome_none, Bool.false_eq_true, ite_false]
  cases e : o.ending with
  | returned d => exact absurd e (failed d)
  | _ => exact back

/-! ## Stops -/

/-- A stopped world stays as it is. No request changes it or starts a frame. -/
theorem stopped {i : Frame cap} {w : World} {q : Request} (h : w.stop.isSome) :
    step n i w q = .answer ⟨q.gas, .failed []⟩ w := by
  simp [step, h]

/-- A stop in a callee reaches the caller, whatever the callee did afterwards. -/
theorem stop_survives {i : Frame cap} {w v : World} {o : Outcome} (h : v.stop.isSome) :
    (host cap n).commit i w v o = v := by
  simp [host, commit, h]

mutual

/-- **No code catches a stop.** Once a world is stopped, any linked run leaves it as it is. -/
theorem runs_stopped {K : Type} {T : Tally K} {f : Frames (Frame cap) Request Reply Outcome K}
    {i : Frame cap} {w v : World} {o : Outcome} {k : K} (h : w.stop.isSome) :
    Runs (host cap n) T f i w o v k → v = w
  | .run _ p => by
    rw [play_stopped h p]
    exact stop_survives h

/-- The same for the rest of a frame. -/
theorem play_stopped {K : Type} {T : Tally K} {f : Frames (Frame cap) Request Reply Outcome K}
    {i : Frame cap} {w v : World} {t : Trace Request Reply} {k : K} (h : w.stop.isSome) :
    Play (host cap n) T f i w t v k → v = w
  | .nil => rfl
  | .serve (q := q) _ p => by
    have eq : ((host cap n).serve i w q).2 = w := by simp [host, stopped h]
    have := play_stopped (by rw [eq]; exact h) p
    rw [this, eq]
  | .call (q := q) c _ _ => by
    rw [host_child, stopped h] at c
    cases c

end

end HairyCairoSpec.Starknet
