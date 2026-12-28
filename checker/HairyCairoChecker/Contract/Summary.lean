import HairyCairoChecker.Contract.Calls
import HairyCairoSpec.Calls.Erc20

/-! # The source of an entry point runs a summary

A `Behaviour` is a small program that a person can review (`Calls/Behaviour.lean` of the specification). `Meets` says that whatever
the source shows from some place on, the summary allows. Each lemma here is one step of such a proof: the next part of the source on one
side, and the next part of the summary on the other. `Summarizes.follows` joins them to a statement about whole calls.

This is about the meaning of the source alone. No compiled code occurs here.
-/

namespace HairyCairoChecker.V1.Contract

open HairyCairoSpec HairyCairoSpec.Cairo HairyCairoSpec.Contract
open HairyCairoSpec.Calls (Behaviour Hashes Word)
open HairyCairoChecker.Improve (wordsOf requestOf endedAs codeOf exchangesBy)

variable {H : Hashes} {P : Program} {env : List Val} {inp : List Felt} {next : Act} {B : Behaviour}

/-- **What the source shows from here on, the summary allows.** The frame is `env`, and `inp` are the cells that are still to be read. The
answers of the host have the form that belongs to their requests. -/
def Meets (H : Hashes) (P : Program) (a : Act) (env : List Val) (inp : List Felt) (B : Behaviour) : Prop :=
  ∀ t r xs e, a.Shows (hashIn H) P env inp t r → exchangesIn t = some xs → endedAs r.ending = some e →
    (∀ x ∈ xs, x.Shaped) → Calls.Runs B xs e

/-- **The source runs the summary**, for all calldata. The summary begins with a test of the gas, as every entry point does, and the
source knows nothing about that. -/
def Summarizes (H : Hashes) (P : Program) (a : Act) (program : Hashes → List Word → Behaviour) : Prop :=
  ∃ body : List Word → Behaviour, (program H = fun calldata => .gas (body calldata)) ∧ ∀ calldata, Meets H P a [] calldata (body (wordsOf calldata))

/-- **From the source to the summary, for whole calls.** -/
theorem Summarizes.follows {a : Act} {program : Hashes → List Word → Behaviour} (h : Summarizes H P a program) {call : Calls.Call}
    (whole : call.WellFormed) (allowed : Allows P a H call) : Calls.Erc20.Follows program H call := by
  obtain ⟨body, is, meets⟩ := h
  unfold Calls.Erc20.Follows
  rw [is]
  rcases allowed with ⟨none_, short⟩ | ⟨calldata, t, r, shows, read⟩
  · rw [none_, short]; exact .short
  · unfold readCall at read
    split at read
    · next xs e exchanges ended =>
      cases read
      exact .enough (meets calldata t r xs e shows exchanges ended whole.shaped)
    · cases read

/-! ## Pure expressions -/

/-- The expression has this value and changes nothing. -/
def Gives (P : Program) (env : List Val) (e : Expr) (v : Val) : Prop :=
  ∃ o, den P none e ⟨env, 0⟩ = .ok o ⟨env, 0⟩ ∧ o.force env = some v

/-- The same for each expression of a list. -/
def GivesAll (P : Program) (env : List Val) (es : List Expr) (vs : List Val) : Prop :=
  values (den P none) es ⟨env, 0⟩ = .ok vs ⟨env, 0⟩

/-- An expression without a choice is computed. `rfl` proves both premises. -/
theorem Gives.run {e : Expr} {o : Opd} {v : Val} (run : eval P none 4 e ⟨env, 0⟩ = .ok o ⟨env, 0⟩)
    (read : o.force env = some v) : Gives P env e v := ⟨o, den_of_eval run nofun, read⟩

theorem GivesAll.nil : GivesAll P env [] [] := rfl

theorem GivesAll.cons {e : Expr} {es : List Expr} {v : Val} {vs : List Val} (h : Gives P env e v) (hs : GivesAll P env es vs) :
    GivesAll P env (e :: es) (v :: vs) := by
  obtain ⟨o, run, read⟩ := h
  unfold GivesAll at hs
  simp only [GivesAll, values, value, force, bind, M.seq, getEnv, pure, run, read, lift, hs]

theorem Gives.prim {p : Prim} {es : List Expr} {vs : List Val} {v : Val} (args : GivesAll P env es vs)
    (is : p.eval vs = .value v) : Gives P env (.prim p es) v := by
  refine ⟨.val v, ?_, rfl⟩
  unfold GivesAll at args
  rw [den_unfold]
  simp only [step, bind, M.seq, args, is, Cairo.reply, pure]

/-- An operation that panics. -/
theorem panics {p : Prim} {es : List Expr} {vs : List Val} {d : List Felt} (args : GivesAll P env es vs)
    (is : p.eval vs = .panic d) : den P none (.prim p es) ⟨env, 0⟩ = .halt (.panic d) 0 := by
  unfold GivesAll at args
  rw [den_unfold]
  simp only [step, bind, M.seq, args, is, Cairo.reply, Cairo.panic]

/-- The words of an amount: a `u256` in the frame. -/
def amountVal (n : Nat) : Val := .tup [.int u128 (Calls.low n), .int u128 (Calls.high n)]

/-- An address in the frame. -/
def accountVal (x : Felt) : Val := .tup [.felt x]

/-- A value that the source only computes. The summary does not mention it. -/
theorem Meets.pure {e : Expr} {v : Val} (gives : Gives P env e v) (h : Meets H P next (env ++ [v]) inp B) :
    Meets H P (.letE e next) env inp B := by
  intro t r xs e' shows
  obtain ⟨o, run, read⟩ := gives
  unfold Act.Shows at shows
  rw [run] at shows
  obtain ⟨w, is, more⟩ := shows
  cases read.symm.trans is
  exact h t r xs e' more

/-- A copy of a value. -/
theorem Meets.copy {p : Place} {v : Val} (read : p.read env = some v) (h : Meets H P next (env ++ [v]) inp B) :
    Meets H P (.letE (.place p) next) env inp B := .pure (.run rfl read) h

/-- A constant. -/
theorem Meets.constant {v : Val} (h : Meets H P next (env ++ [v]) inp B) : Meets H P (.letE (.lit v) next) env inp B :=
  .pure (.run rfl rfl) h

/-- A checked operation: a value, or a panic with one word. `assert` is one, with the value `()`. -/
theorem Meets.checked {p : Prim} {es : List Expr} {vs : List Val} {c : Prop} [Decidable c] {v : Val} {m : Felt} {w : Word}
    (args : GivesAll P env es vs) (is : p.eval vs = if c then .value v else .panic [m]) (word : m.val = w)
    (h : c → Meets H P next (env ++ [v]) inp B) : Meets H P (.letE (.prim p es) next) env inp (Behaviour.require c w B) := by
  unfold Behaviour.require
  by_cases ok : c
  · rw [ite_eq_left ok] at is ⊢
    exact .pure (.prim args is) (h ok)
  · rw [ite_eq_right ok] at is ⊢
    intro t r xs e shows exchanges ended _
    unfold Act.Shows at shows
    rw [panics args is] at shows
    obtain ⟨rfl, rfl⟩ := shows
    cases exchanges
    cases ended
    subst word
    exact .stop

/-! ## Operations on addresses and amounts -/

private theorem amount_whole (n : Nat) : whole [.int u128 (Calls.low n), .int u128 (Calls.high n)] = n := by
  simp only [whole, limbSize, Calls.low, Calls.high]
  omega

private theorem amount_limbs {n : Nat} (h : n < 2 ^ 256) : Val.wide 2 n = amountVal n := by
  simp only [Val.wide, limbs, limbSize, amountVal, Calls.low, Calls.high, Val.tup.injEq, List.cons.injEq, Val.int.injEq, true_and,
    and_true]
  omega

private theorem has_low (n : Nat) : u128.has (Calls.low n) = true := by
  rw [u128_has_iff]; simp only [limbSize, Calls.low]; omega

private theorem has_high {n : Nat} (h : n < 2 ^ 256) : u128.has (Calls.high n) = true := by
  rw [u128_has_iff]; simp only [limbSize, Calls.high]; omega

private theorem typed_amount {n : Nat} (h : n < 2 ^ 256) : Ty.has .u256 (amountVal n) = true := by
  simp only [Ty.has, amountVal, Ty.hasAll, has_low, has_high h, decide_true, Bool.and_self]

private theorem typed_amounts {n k : Nat} (h : n < 2 ^ 256) (h' : k < 2 ^ 256) :
    Ty.hasAll [.u256, .u256] [amountVal n, amountVal k] = true := by
  simp only [Ty.hasAll, typed_amount h, typed_amount h', Bool.and_self]

/-- An operation on two amounts. -/
private theorem wide_eval {o : WideOp} {t : Ty} (sig : o.sig = some ([.u256, .u256], t)) {n k : Nat} (hn : n < 2 ^ 256)
    (hk : k < 2 ^ 256) : (Prim.wide o).eval [amountVal n, amountVal k] = o.row [amountVal n, amountVal k] := by
  unfold Prim.eval Prim.sig
  dsimp only
  rw [sig]
  dsimp only
  rw [typed_amounts hn hk]; rfl

private theorem val_zero {x : Felt} : x.val = 0 ↔ x = 0 := ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩

private theorem assert_eval (c : Bool) (m : Felt) :
    Prim.assert.eval [.bool c, .felt m] = if c = true then .value .unit else .panic [m] := by
  cases c <;> rfl

private theorem not_eval (c : Bool) : Prim.not.eval [.bool c] = .value (.bool (!c)) := by cases c <;> rfl

private theorem same_account (x y : Felt) :
    (Prim.eq (.tup [.felt])).eval [accountVal x, accountVal y] = .value (.bool (decide (x = y))) := by
  show Reply.value (.bool (decide (Val.tup [.felt x] = Val.tup [.felt y]))) = _
  simp only [Val.tup.injEq, List.cons.injEq, Val.felt.injEq, and_true]

/-- `assert(!a.is_zero(), m)`. -/
theorem Meets.nonzero {p : Place} {x m : Felt} {w : Word} (read : p.read env = some (accountVal x)) (word : m.val = w)
    (h : x.val ≠ 0 → Meets H P next (env ++ [.unit]) inp B) :
    Meets H P (.letE (.prim .assert [.prim .not [.prim (.eq (.tup [.felt])) [.place p, .struct [(0, .lit (.felt 0))]]],
      .lit (.felt m)]) next) env inp (Behaviour.require (x.val ≠ 0) w B) := by
  have zero : x.val ≠ 0 ↔ (!decide (x = 0)) = true := by rw [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, val_zero]
  refine Meets.checked (m := m)
    (.cons (.prim (.cons (.prim (.cons (.run rfl read) (.cons (.run rfl rfl) .nil)) (same_account x 0)) .nil) (not_eval _))
      (.cons (.run rfl rfl) .nil)) ?_ word h
  rw [assert_eval]
  simp only [zero]

/-- `assert(a >= b, m)`. -/
theorem Meets.enough {p q : Place} {n k : Nat} {m : Felt} {w : Word} (hp : p.read env = some (amountVal n))
    (hq : q.read env = some (amountVal k)) (hn : n < 2 ^ 256) (hk : k < 2 ^ 256) (word : m.val = w)
    (h : k ≤ n → Meets H P next (env ++ [.unit]) inp B) :
    Meets H P (.letE (.prim .assert [.prim (.wide (.cmp .ge)) [.place p, .place q], .lit (.felt m)]) next) env inp
      (Behaviour.require (k ≤ n) w B) := by
  refine Meets.checked (m := m) (.cons (.prim (v := .bool (decide (k ≤ n))) (.cons (.run rfl hp) (.cons (.run rfl hq) .nil)) ?_)
    (.cons (.run rfl rfl) .nil)) ?_ word h
  · rw [wide_eval rfl hn hk]
    simp only [amountVal, WideOp.row, Cmp.eval, amount_whole, Int.ofNat_le]
  · rw [assert_eval]; simp only [decide_eq_true_eq]

/-- `a - b`, behind a check that `b` is not larger. -/
theorem Meets.subtract {p q : Place} {n k : Nat} (hp : p.read env = some (amountVal n)) (hq : q.read env = some (amountVal k))
    (hn : n < 2 ^ 256) (le : k ≤ n) (h : Meets H P next (env ++ [amountVal (n - k)]) inp B) :
    Meets H P (.letE (.prim (.wide (.ar .sub)) [.place p, .place q]) next) env inp B := by
  refine .pure (.prim (.cons (.run rfl hp) (.cons (.run rfl hq) .nil)) ?_) h
  have range : (0 : Int) ≤ (n : Int) - k ∧ (n : Int) - k < limbSize ^ 2 := by simp only [limbSize]; omega
  rw [wide_eval rfl hn (Nat.lt_of_le_of_lt le hn), ← amount_limbs (n := n - k) (by omega), Int.ofNat_sub le]
  simp only [amountVal, WideOp.row, Ar.eval, amount_whole, range, and_self, ite_true]

/-- `a + b`, with the panic of the corelib. -/
theorem Meets.add {p q : Place} {n k : Nat} {w : Word} (hp : p.read env = some (amountVal n)) (hq : q.read env = some (amountVal k))
    (hn : n < 2 ^ 256) (hk : k < 2 ^ 256) (word : (short "u256_add Overflow").val = w)
    (h : n + k < 2 ^ 256 → Meets H P next (env ++ [amountVal (n + k)]) inp B) :
    Meets H P (.letE (.prim (.wide (.ar .add)) [.place p, .place q]) next) env inp (Behaviour.require (n + k < 2 ^ 256) w B) := by
  refine .checked (.cons (.run rfl hp) (.cons (.run rfl hq) .nil)) ?_ word h
  have range : ((0 : Int) ≤ (n : Int) + k ∧ (n : Int) + k < limbSize ^ 2) ↔ n + k < 2 ^ 256 := by simp only [limbSize]; omega
  rw [wide_eval rfl hn hk]
  simp only [amountVal, WideOp.row, Ar.eval, amount_whole, range]
  split
  · next small => rw [← Int.natCast_add, amount_limbs small]; rfl
  · rfl

/-- Two words are put together to an amount. -/
theorem Meets.join {p q : Place} {lo hi : Nat} (hp : p.read env = some (.int u128 lo)) (hq : q.read env = some (.int u128 hi))
    (low : lo < 2 ^ 128) (h : Meets H P next (env ++ [amountVal (lo + 2 ^ 128 * hi)]) inp B) :
    Meets H P (.letE (.struct [(0, .place p), (1, .place q)]) next) env inp B := by
  refine .pure ⟨.val (.tup [.int u128 lo, .int u128 hi]), ?_, ?_⟩ h
  · rw [den_unfold]
    simp only [step, bind, M.seq, fieldValues, value, force, getEnv, Pure.pure, den_unfold, Opd.force, hp, hq, lift]
    rfl
  · simp only [Opd.force, amountVal, Calls.low, Calls.high, Option.some.injEq, Val.tup.injEq, List.cons.injEq, Val.int.injEq, true_and,
      and_true]
    omega

/-- A test whether an address is zero, where it is known that it is not. The other branch is dead. -/
theorem Meets.other {p q : Place} {k : Nat} {x : Felt} {yes no : Act} (hp : p.read env = some (accountVal x))
    (hq : q.read env = some (accountVal 0)) (some_ : x.val ≠ 0) (last : (env ++ [Val.bool false])[k]? = some (.bool false))
    (h : Meets H P no (env ++ [.bool false]) inp B) :
    Meets H P (.letE (.prim (.eq (.tup [.felt])) [.place p, .place q]) (.test ⟨k, []⟩ yes no)) env inp B := by
  have no_ : decide (x = 0) = false := decide_eq_false fun zero => some_ (val_zero.mpr zero)
  refine .pure (.prim (.cons (.run rfl hp) (.cons (.run rfl hq) .nil)) (no_ ▸ same_account x 0)) ?_
  intro t r xs e shows
  unfold Act.Shows at shows
  have at_ : Place.read (env ++ [Val.bool false]) ⟨k, []⟩ = some (.enm 0 .unit) := by
    simp only [Place.read, last, Option.bind_some, Val.get]; rfl
  rw [at_] at shows
  exact h t r xs e shows

/-- A test whether an amount is the largest one, on the negated answer as the source has it. -/
theorem Meets.unlimited {p : Place} {k n : Nat} {yes no : Act} {B' : Behaviour} (hp : p.read env = some (amountVal n)) (hn : n < 2 ^ 256)
    (last : ∀ v, (env ++ [v])[k]? = some v) (h : n = 2 ^ 256 - 1 → Meets H P no (env ++ [.bool false]) inp B)
    (h' : n ≠ 2 ^ 256 - 1 → Meets H P yes (env ++ [.bool true]) inp B') :
    Meets H P (.letE (.prim .not [.prim (.eq .u256) [.place p, .lit (amountVal (2 ^ 256 - 1))]]) (.test ⟨k, []⟩ yes no)) env inp
      (if n = 2 ^ 256 - 1 then B else B') := by
  have same : (Prim.eq .u256).eval [amountVal n, amountVal (2 ^ 256 - 1)] = .value (.bool (decide (n = 2 ^ 256 - 1))) := by
    have typed := typed_amounts hn (show 2 ^ 256 - 1 < 2 ^ 256 by decide)
    have eq : amountVal n = amountVal (2 ^ 256 - 1) ↔ n = 2 ^ 256 - 1 := by
      refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
      have := congrArg (fun | .tup vs => whole vs | _ => 0) h
      simp only [amountVal, amount_whole] at this
      omega
    simp only [Prim.eval, Prim.sig, show Ty.comparable .u256 = true from rfl, ite_true, typed, Prim.row, eq]
  refine .pure (.prim (.cons (.prim (.cons (.run rfl hp) (.cons (.run rfl rfl) .nil)) same) .nil) (not_eval _)) ?_
  intro t r xs e shows
  unfold Act.Shows at shows
  have at_ : ∀ v, Place.read (env ++ [v]) ⟨k, []⟩ = some v := fun v => by
    simp only [Place.read, last, Option.bind_some, Val.get]
  rw [at_] at shows
  by_cases all : n = 2 ^ 256 - 1
  · simp only [all, decide_true, Bool.not_true] at shows
    rw [ite_eq_left all]
    exact h all t r xs e shows
  · simp only [all, decide_false, Bool.not_false] at shows
    rw [ite_eq_right all]
    exact h' all t r xs e shows

/-! ## Calldata -/

private theorem u128_read (x : Felt) : Contract.Kind.read (.int u128) x = if x.val < 2 ^ 128 then some (.int u128 x.val) else none := by
  have low := x.isLt
  simp only [Contract.Kind.read, IntTy.ofFelt]
  by_cases small : x.val < 2 ^ 128
  · rw [ite_eq_left (u128_has_iff.mpr (by simp only [limbSize]; omega)), ite_eq_left small]; rfl
  · rw [ite_eq_right (fun h => small (by have := (u128_has_iff.mp h).2; simp only [limbSize] at this; omega)),
      ite_eq_right (fun h => absurd (u128_has_iff.mp h).1 (by simp only [PRIME] at low ⊢; omega)), ite_eq_right small]; rfl

/-- The panic with one word. -/
private theorem stops {why : Felt} {w : Word} (word : why.val = w) :
    Calls.Runs (Behaviour.panic w) [] (.panicked (wordsOf [why])) := by subst word; exact .stop

/-- One parameter. `v` is its value in the frame. -/
private theorem Meets.param {k : Contract.Kind} {why : Felt} {index limit : Nat} {v : Felt → Val} {goOn : Word → List Word → Behaviour}
    (reads : ∀ x, k.read x = if x.val < limit then some (v x) else none) (word : why.val = Behaviour.badParam index)
    (h : ∀ x rest, x.val < limit → Meets H P next (env ++ [v x]) rest (goOn x.val (wordsOf rest))) :
    Meets H P (.take k why next) env inp (Behaviour.param index limit (wordsOf inp) goOn) := by
  intro t r xs e shows exchanges ended shaped
  unfold Act.Shows at shows
  cases inp with
  | nil =>
    obtain ⟨rfl, rfl⟩ := shows
    cases exchanges
    cases ended
    exact stops word
  | cons x rest =>
    simp only [reads] at shows
    show Calls.Runs (Behaviour.require _ _ _) _ _
    unfold Behaviour.require
    by_cases small : x.val < limit
    · simp only [small, ite_true] at shows ⊢
      exact h x rest small t r xs e shows exchanges ended shaped
    · simp only [small, ite_false] at shows ⊢
      obtain ⟨rfl, rfl⟩ := shows
      cases exchanges
      cases ended
      exact stops word

/-- A parameter that is an address. -/
theorem Meets.addressParam {why : Felt} {index : Nat} {goOn : Word → List Word → Behaviour}
    (word : why.val = Behaviour.badParam index)
    (h : ∀ x rest, x.val < 2 ^ 251 → Meets H P next (env ++ [accountVal x]) rest (goOn x.val (wordsOf rest))) :
    Meets H P (.take .address why next) env inp (Behaviour.addressParam index (wordsOf inp) goOn) :=
  .param (fun _ => rfl) word h

/-- A parameter that is an amount: two words, which the source puts together at once. -/
theorem Meets.amountParam {why : Felt} {index : Nat} {p q : Place} {goOn : Nat → List Word → Behaviour}
    (word : why.val = Behaviour.badParam index) (hp : ∀ lo hi, p.read (env ++ [lo] ++ [hi]) = some lo)
    (hq : ∀ lo hi, q.read (env ++ [lo] ++ [hi]) = some hi)
    (h : ∀ lo hi n rest, n < 2 ^ 256 → Meets H P next (env ++ [lo] ++ [hi] ++ [amountVal n]) rest (goOn n (wordsOf rest))) :
    Meets H P (.take (.int u128) why (.take (.int u128) why (.letE (.struct [(0, .place p), (1, .place q)]) next))) env inp
      (Behaviour.amountParam index (wordsOf inp) goOn) :=
  .param u128_read word fun x _ small => .param u128_read word fun y _ small' =>
    .join (hp _ _) (hq _ _) small (h _ _ _ _ (by omega))

/-- No word is left. -/
theorem Meets.lastParam {why : Felt} (word : why.val = Behaviour.tooLong) (h : Meets H P next env [] B) :
    Meets H P (.over why next) env inp (Behaviour.lastParam (wordsOf inp) B) := by
  intro t r xs e shows exchanges ended shaped
  unfold Act.Shows at shows
  unfold Behaviour.lastParam Behaviour.require
  cases inp with
  | nil => exact h t r xs e shows exchanges ended shaped
  | cons =>
    obtain ⟨rfl, rfl⟩ := shows
    cases exchanges
    cases ended
    rw [ite_eq_right (by simp [Improve.wordsOf])]
    exact stops word

/-! ## Requests -/

/-- One request. If the host answers with data, the source goes on with it. -/
private theorem Meets.ask {op : Sierra.SystemCall} {args : List (List Contract.Arg)} {part : Option Nat} {cells : List (List Felt)}
    {request : Calls.Request} {goOn : List (List Word) → Behaviour} (groups : Contract.Arg.groups (hashIn H) env args = some cells)
    (is : requestOf (Felt.ofInt op.selector) cells = request)
    (h : ∀ data answer, answerIn request (.done data) = some (.done answer) → (Calls.Exchange.mk request (.done answer)).Shaped →
      Meets H P next env (given part data) (goOn answer)) :
    Meets H P (.ask op args part next) env inp (.ask request goOn) := by
  intro t r xs e shows exchanges ended shaped
  unfold Act.Shows at shows
  obtain ⟨cells', gas, left, answer, rest, same, rfl, shows⟩ := shows
  cases groups.symm.trans same
  simp only [exchangesIn, exchangesBy, is] at exchanges
  cases answer with
  | garbled => exact shows.elim
  | failed reason =>
    obtain ⟨rfl, rfl⟩ := shows
    cases exchanges
    cases ended
    exact .failed
  | done data =>
    simp only [answerIn] at exchanges
    split at exchanges
    · next answer more first others =>
      cases first
      cases exchanges
      exact .done (h data _ rfl (shaped _ (List.mem_cons_self ..)) rest r more e shows others ended
        fun x mem => shaped x (List.mem_cons_of_mem _ mem))
    · cases exchanges

/-- The storage address of cell `j` of a map entry. `h` is the hash chain over the keys, on numbers. -/
theorem slot_val {start : Felt} {keys : List Felt} {w : Word} (h : (keys.foldl (hashIn H) start).val = w) {j : Nat} (small : j < 2) :
    (slot (hashIn H) start keys + Felt.ofNat' j).val = Calls.address w + j := by
  have room : (keys.foldl (hashIn H) start).val % (2 ^ 251 - 256) < 2 ^ 251 - 256 := Nat.mod_lt _ (by decide)
  have big : 2 ^ 251 < PRIME := by decide
  simp only [slot, Sierra.storageBound, Calls.address, ← h]
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans room (by omega)), Nat.mod_eq_of_lt (a := j) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The hash of a run gives a word, so nothing is lost when it is taken as a field element. -/
theorem hash_val (small : Small H) (x y : Felt) : (hashIn H x y).val = H.pedersen x.val y.val := by
  simp only [hashIn, Felt.val_ofNat']
  exact Nat.mod_eq_of_lt (small ..)

/-- The same for two keys. -/
theorem hash_val₂ (small : Small H) (x y z : Felt) :
    (hashIn H (hashIn H x y) z).val = H.pedersen (H.pedersen x.val y.val) z.val := by
  rw [hash_val small, hash_val small]

private theorem read_is (a : Felt) : requestOf (Felt.ofInt (Sierra.SystemCall.selector ⟨"StorageRead", [1, 1], [1]⟩)) [[0], [a]] =
    .read a.val := by
  have no : (codeOf "StorageRead" = codeOf "GetExecutionInfo") = False := by decide +kernel
  show requestOf (codeOf "StorageRead") _ = _
  simp only [requestOf, no, false_and, ite_false, ite_true]

private theorem write_is (a v : Felt) :
    requestOf (Felt.ofInt (Sierra.SystemCall.selector ⟨"StorageWrite", [1, 1, 1], []⟩)) [[0], [a], [v]] = .write a.val v.val := by
  have no : (codeOf "StorageWrite" = codeOf "GetExecutionInfo") = False ∧ (codeOf "StorageWrite" = codeOf "StorageRead") = False := by
    decide +kernel
  show requestOf (codeOf "StorageWrite") _ = _
  simp only [requestOf, no, false_and, ite_false, ite_true]

private theorem emit_is (keys data : List Felt) :
    requestOf (Felt.ofInt (Sierra.SystemCall.selector ⟨"EmitEvent", [2, 2], []⟩)) [keys, data] = .emit (wordsOf keys) (wordsOf data) := by
  have no : (codeOf "EmitEvent" = codeOf "GetExecutionInfo") = False ∧ (codeOf "EmitEvent" = codeOf "StorageRead") = False ∧
      (codeOf "EmitEvent" = codeOf "StorageWrite") = False := by decide +kernel
  show requestOf (codeOf "EmitEvent") _ = _
  simp only [requestOf, no, false_and, ite_false, ite_true]

private theorem one_word {data : List (List Felt)} (h : (data.map wordsOf).map List.length = [1]) : ∃ x, data = [[x]] := by
  match data, h with
  | [[x]], _ => exact ⟨x, rfl⟩

/-- Read half of an amount. -/
private theorem Meets.readHalf {address : Contract.Arg} {a why : Felt} {w : Word} {goOn : Nat → Behaviour}
    (cell : address.cell (hashIn H) env = some a) (is : a.val = w) (word : why.val = Behaviour.notSmall)
    (h : ∀ lo : Nat, lo < 2 ^ 128 → Meets H P next (env ++ [.int u128 lo]) [] (goOn lo)) :
    Meets H P (.ask ⟨"StorageRead", [1, 1], [1]⟩ [[.word 0], [address]] none (.take (.int u128) why next)) env inp
      (Behaviour.readHalf w goOn) := by
  refine .ask (cells := [[0], [a]]) (by simp only [Contract.Arg.groups, Contract.Arg.cells, cell]; rfl) (is ▸ read_is a) fun data answer is shaped => ?_
  cases is
  obtain ⟨x, rfl⟩ := one_word shaped
  intro t r xs e shows exchanges ended shaped
  unfold Act.Shows at shows
  show Calls.Runs (Behaviour.require (x.val < 2 ^ 128) _ _) _ _
  unfold Behaviour.require
  simp only [show given none [[x]] = [x] from rfl, u128_read] at shows
  by_cases small : x.val < 2 ^ 128
  · simp only [small, ite_true] at shows ⊢
    exact h x.val small t r xs e shows exchanges ended shaped
  · simp only [small, ite_false] at shows ⊢
    obtain ⟨rfl, rfl⟩ := shows
    cases exchanges
    cases ended
    exact stops word

/-- **Read an amount from a map.** The source reads the low half, then the high one, and puts them together. -/
theorem Meets.readAmount {start why : Felt} {keys : List (Place × Contract.Kind)} {ks : List Felt} {w : Word} {p q : Place}
    {goOn : Nat → Behaviour} (cells : ∀ more, cellsOf (env ++ more) keys = some ks) (is : (ks.foldl (hashIn H) start).val = w)
    (word : why.val = Behaviour.notSmall) (hp : ∀ lo hi, p.read (env ++ [lo] ++ [hi]) = some lo)
    (hq : ∀ lo hi, q.read (env ++ [lo] ++ [hi]) = some hi)
    (h : ∀ lo hi n, n < 2 ^ 256 → Meets H P next (env ++ [lo] ++ [hi] ++ [amountVal n]) [] (goOn n)) :
    Meets H P (.ask ⟨"StorageRead", [1, 1], [1]⟩ [[.word 0], [.slot start keys 0]] none (.take (.int u128) why
      (.ask ⟨"StorageRead", [1, 1], [1]⟩ [[.word 0], [.slot start keys 1]] none (.take (.int u128) why
        (.letE (.struct [(0, .place p), (1, .place q)]) next))))) env inp (Behaviour.readAmount (Calls.address w) goOn) := by
  have none_ : cellsOf env keys = some ks := by simpa using cells []
  refine .readHalf (by simp only [Contract.Arg.cell, none_, Option.map_some]) (slot_val is (j := 0) (by decide)) word fun lo small => ?_
  refine .readHalf (by simp only [Contract.Arg.cell, cells, Option.map_some]) (slot_val is (j := 1) (by decide)) word fun hi small' => ?_
  exact .join (hp _ _) (hq _ _) small (h _ _ _ (by omega))

private theorem Meets.write {address value : Contract.Arg} {a v : Felt} {w x : Word} (cell : address.cell (hashIn H) env = some a)
    (cell' : value.cell (hashIn H) env = some v) (is : a.val = w) (is' : v.val = x) (h : Meets H P next env [] B) :
    Meets H P (.ask ⟨"StorageWrite", [1, 1, 1], []⟩ [[.word 0], [address], [value]] none next) env inp (Behaviour.write w x B) := by
  refine .ask (cells := [[0], [a], [v]]) (by simp only [Contract.Arg.groups, Contract.Arg.cells, cell, cell']; rfl) (is ▸ is' ▸ write_is a v)
    fun data answer is shaped => ?_
  cases is
  cases data with
  | nil => exact h
  | cons => cases shaped

private theorem half_val {n : Nat} (h : n < 2 ^ 128) : (Felt.ofInt n).val = n := by
  rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem high_small {n : Nat} (h : n < 2 ^ 256) : Calls.high n < 2 ^ 128 := by simp only [Calls.high]; omega

private theorem halves {p : Place} {s n : Nat} (hp : p = ⟨s, []⟩) (read : p.read env = some (amountVal n)) :
    Place.read env ⟨s, [0]⟩ = some (.int u128 (Calls.low n)) ∧ Place.read env ⟨s, [1]⟩ = some (.int u128 (Calls.high n)) := by
  subst hp
  simp only [Place.read] at read ⊢
  cases there : env[s]? with
  | none => rw [there] at read; cases read
  | some v => rw [there] at read; cases read; exact ⟨rfl, rfl⟩

/-- **Write an amount to a map**, the low half first. -/
theorem Meets.writeAmount {start : Felt} {keys : List (Place × Contract.Kind)} {ks : List Felt} {w : Word} {s n : Nat}
    (cells : cellsOf env keys = some ks) (is : (ks.foldl (hashIn H) start).val = w)
    (value : Place.read env ⟨s, []⟩ = some (amountVal n)) (small : n < 2 ^ 256) (h : Meets H P next env [] B) :
    Meets H P (.ask ⟨"StorageWrite", [1, 1, 1], []⟩ [[.word 0], [.slot start keys 0], [.at ⟨s, [0]⟩ (.int u128)]] none
      (.ask ⟨"StorageWrite", [1, 1, 1], []⟩ [[.word 0], [.slot start keys 1], [.at ⟨s, [1]⟩ (.int u128)]] none next)) env inp
      (Behaviour.writeAmount (Calls.address w) n B) := by
  obtain ⟨lo, hi⟩ := halves rfl value
  exact .write (by simp only [Contract.Arg.cell, cells, Option.map_some]) (by simp only [Contract.Arg.cell, cellOf, lo]; rfl) (slot_val is (j := 0) (by decide))
    (half_val (Nat.mod_lt _ (by decide))) <|
    .write (by simp only [Contract.Arg.cell, cells, Option.map_some]) (by simp only [Contract.Arg.cell, cellOf, hi]; rfl) (slot_val is (j := 1) (by decide))
      (half_val (high_small small)) h

/-- **Emit an event** with an amount as its data. -/
theorem Meets.emitAmount {keys : List Contract.Arg} {ks : List Felt} {ws : List Word} {s n : Nat}
    (cells : Contract.Arg.cells (hashIn H) env keys = some ks) (is : wordsOf ks = ws)
    (value : Place.read env ⟨s, []⟩ = some (amountVal n)) (small : n < 2 ^ 256) (h : Meets H P next env [] B) :
    Meets H P (.ask ⟨"EmitEvent", [2, 2], []⟩ [keys, [.at ⟨s, [0]⟩ (.int u128), .at ⟨s, [1]⟩ (.int u128)]] none next) env inp
      (Behaviour.emit ws [Calls.low n, Calls.high n] B) := by
  obtain ⟨lo, hi⟩ := halves rfl value
  refine .ask (cells := [ks, [Felt.ofInt (Calls.low n), Felt.ofInt (Calls.high n)]])
    (by simp only [Contract.Arg.groups, Contract.Arg.cells, cells, Contract.Arg.cell, cellOf, lo, hi]; rfl) ?_ fun data answer is shaped => ?_
  · rw [emit_is, is]
    simp only [wordsOf, List.map_cons, List.map_nil, half_val (show Calls.low n < 2 ^ 128 from Nat.mod_lt _ (by decide)),
      half_val (show Calls.high n < 2 ^ 128 from high_small small)]
  · cases is
    cases data with
    | nil => exact h
    | cons => cases shaped

/-- **Ask who calls.** The source takes the first word of the last list of the execution information. -/
theorem Meets.caller {goOn : Word → Behaviour} {why : Felt} {p : Place} (hp : ∀ v, p.read (env ++ [v]) = some v)
    (h : ∀ x rest, Meets H P next (env ++ [.felt x] ++ [accountVal x]) rest (goOn x.val)) :
    Meets H P (.ask ⟨"GetExecutionInfo", [], [1]⟩ [] (some 10) (.take .felt why (.letE (.struct [(0, .place p)]) next))) env inp
      (Behaviour.caller goOn) := by
  refine .ask (cells := []) rfl (by decide +kernel) fun data answer is shaped => ?_
  cases is
  simp only [Calls.Exchange.Shaped, Calls.Request.sizes, ite_true, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    wordsOf, List.length_map] at shaped
  match three : data.getD 10 [], shaped with
  | [x, y, z], _ =>
    simp only [given, three, ite_true]
    intro t r xs e shows
    unfold Act.Shows at shows
    refine (Meets.pure (v := accountVal x) ⟨.val (accountVal x), ?_, rfl⟩ (h x [y, z])) t r xs e shows
    rw [den_unfold]
    simp only [step, bind, M.seq, fieldValues, value, force, getEnv, Pure.pure, den_unfold, Opd.force, hp, lift]
    rfl

/-- Return `true`. -/
theorem Meets.yes {p : Place} (read : p.read env = some (.bool true)) (is : B = .stop (.returned [1])) :
    Meets H P (.ret [.at p .bool]) env inp B := by
  subst is
  intro t r xs e shows exchanges ended _
  unfold Act.Shows at shows
  obtain ⟨cells, same, rfl, rfl⟩ := shows
  cases (show Contract.Arg.cells (hashIn H) env [.at p .bool] = some [1] by simp only [Contract.Arg.cells, Contract.Arg.cell, cellOf, read]; rfl).symm.trans same
  cases exchanges
  cases ended
  exact .stop

/-! ## Comparing two sources -/

deriving instance DecidableEq for Contract.Arg

/-- The two sources are equal. The compiled checker computes it. -/
def sameAct : Act → Act → Bool
  | .take k w a, .take l v b => decide (k = l ∧ w = v) && sameAct a b
  | .over w a, .over v b => decide (w = v) && sameAct a b
  | .letE e a, .letE f b => e.same f && sameAct a b
  | .ask o xs i a, .ask q ys j b => decide (o = q ∧ xs = ys ∧ i = j) && sameAct a b
  | .test p a c, .test q b d => decide (p = q) && sameAct a b && sameAct c d
  | .ret xs, .ret ys => decide (xs = ys)
  | _, _ => false

theorem eq_of_sameAct : ∀ {a b : Act}, sameAct a b = true → a = b := by
  intro a b h
  induction a generalizing b <;> cases b <;>
    simp only [sameAct, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  case take.take ih _ _ _ => rw [h.1.1, h.1.2, ih h.2]
  case over.over ih _ _ => rw [h.1, ih h.2]
  case letE.letE ih _ _ => rw [Expr.eq_of_same h.1, ih h.2]
  case ask.ask ih _ _ _ _ => rw [h.1.1, h.1.2.1, h.1.2.2, ih h.2]
  case test.test ih ih' _ _ _ => rw [h.1.1, ih h.1.2, ih' h.2]
  case ret.ret => rw [h]

end HairyCairoChecker.V1.Contract
