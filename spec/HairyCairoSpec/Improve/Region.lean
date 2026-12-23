import HairyCairoSpec.Improve.Lockstep
import HairyCairoSpec.Improve.Operations

/-!
# Symbolic execution of a loop-free function

`explore` turns a function without gas, host requests, calls and loops into a decision tree over
its arguments. `tree_computes` proves once that the tree is what the function computes, for
every caller, price, host and prover. Two functions with trees that agree can replace each other.

A multiplication claim is accepted only when the next statement checks it. Between the two a
dishonest prover may hold any product, so nothing may use it there.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Row Listing Lts)

/-! ## Terms -/

/-- Arithmetic over the limbs of the arguments. Division by zero gives zero. -/
inductive Tm where
  /-- Limb `j` of argument `i`, reduced below `2^128`. -/
  | limb (i j : Nat)
  /-- Argument `i` as a number, zero if it is none. -/
  | raw (i : Nat)
  /-- A constant. -/
  | lit (n : Nat)
  /-- Sum. -/
  | add (a b : Tm)
  /-- Truncated difference. -/
  | sub (a b : Tm)
  /-- Product. -/
  | mul (a b : Tm)
  /-- Quotient. -/
  | div (a b : Tm)
  /-- Remainder. -/
  | mod (a b : Tm)
  /-- Common bits. -/
  | and (a b : Tm)
  /-- Different bits. -/
  | xor (a b : Tm)
  /-- All bits. -/
  | or (a b : Tm)
deriving DecidableEq, Repr, Inhabited

/-- The arguments of a call. -/
abbrev Actuals := List Val

/-- Argument `i`. -/
def Actuals.at (ρ : Actuals) (i : Nat) : Val := (ρ[i]?).getD .token

/-- Limb `j` of a value, zero if there is none. -/
def Val.limb (v : Val) (j : Nat) : Nat :=
  match v with
  | .cons (.word lo) (.cons (.word hi) .nil) => (if j = 0 then lo else hi) % wordBound
  | _ => 0

/-- A number, zero for any other value. -/
def Val.num : Val → Nat
  | .word n => n
  | _ => 0

/-- The value of a term. -/
def Tm.eval (ρ : Actuals) : Tm → Nat
  | .limb i j => (ρ.at i).limb j
  | .raw i => (ρ.at i).num
  | .lit n => n
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .div a b => a.eval ρ / b.eval ρ
  | .mod a b => a.eval ρ % b.eval ρ
  | .and a b => a.eval ρ &&& b.eval ρ
  | .xor a b => a.eval ρ ^^^ b.eval ρ
  | .or a b => a.eval ρ ||| b.eval ρ

/-- Terms that are below `2^128` by their form. -/
def Tm.small : Tm → Bool
  | .limb _ _ => true
  | .lit n => n < wordBound
  | .mod _ b => b = .lit wordBound
  | .div (.mul a b) c => c = .lit wordBound && a.small && b.small
  | _ => false

theorem Tm.small_lt (ρ : Actuals) : ∀ {t : Tm}, t.small = true → t.eval ρ < wordBound
  | .limb i j, _ => by
    unfold eval Val.limb
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  | .lit n, h => by simpa [small, eval] using h
  | .mod a b, h => by
    simp only [small, decide_eq_true_eq] at h
    subst h; exact Nat.mod_lt _ (show 0 < wordBound by decide)
  | .div (.mul a b) c, h => by
    simp only [small, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt (small_lt ρ ha) (small_lt ρ hb))
  | .div (.limb ..) _, h | .div (.lit _) _, h | .div (.add ..) _, h | .div (.sub ..) _, h
  | .div (.div ..) _, h | .div (.mod ..) _, h | .div (.raw _) _, h | .div (.and ..) _, h
  | .div (.xor ..) _, h | .div (.or ..) _, h | .raw _, h | .and .., h | .xor .., h | .or .., h
  | .add .., h | .sub .., h | .mul .., h => by
    simp [small] at h

/-- Terms that are field elements by their form. -/
def Tm.felt : Tm → Bool
  | .mod _ b => b = .lit PRIME ∨ b = .lit wordBound
  | t => t.small

theorem Tm.felt_lt (ρ : Actuals) {t : Tm} (h : t.felt = true) : t.eval ρ < PRIME := by
  have wide : wordBound < PRIME := by decide
  unfold felt at h
  split at h
  · rename_i a b
    simp only [decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact Nat.mod_lt _ (show 0 < PRIME by decide)
    · exact Nat.lt_trans (Nat.mod_lt _ (show 0 < wordBound by decide)) wide
  · exact Nat.lt_trans (small_lt ρ h) wide

/-- A value with symbolic words. -/
inductive Sv where
  /-- An argument as it came. -/
  | param (i : Nat)
  /-- A word. -/
  | word (t : Tm)
  /-- `Val.nil`. -/
  | nil
  /-- `Val.cons`. -/
  | cons (head tail : Sv)
  /-- `Val.variant`. -/
  | variant (index : Nat) (value : Sv)
  /-- A claim with the products that make it true. -/
  | due (a b : Tm)
deriving DecidableEq, Repr, Inhabited

/-- The value. -/
def Sv.eval (ρ : Actuals) : Sv → Val
  | .param i => ρ.at i
  | .word t => .word (t.eval ρ)
  | .nil => .nil
  | .cons x y => .cons (x.eval ρ) (y.eval ρ)
  | .variant i x => .variant i (x.eval ρ)
  | .due a b => .due (a.eval ρ) (b.eval ρ) (a.eval ρ * b.eval ρ / wordBound)
      (a.eval ρ * b.eval ρ % wordBound)

/-- Symbolic members of a struct. -/
def Sv.list : List Sv → Sv
  | [] => .nil
  | x :: xs => .cons x (.list xs)

theorem Sv.eval_list (ρ : Actuals) : ∀ xs : List Sv, (Sv.list xs).eval ρ = .list (xs.map (·.eval ρ))
  | [] => rfl
  | x :: xs => by simp only [list, eval, eval_list ρ xs, List.map_cons, Val.list]

/-- A constant as a symbolic value. -/
def Sv.ofVal : Val → Option Sv
  | .word n => some (.word (.lit n))
  | .nil => some .nil
  | .cons x y => do return .cons (← ofVal x) (← ofVal y)
  | .variant i x => do return .variant i (← ofVal x)
  | _ => none

theorem Sv.eval_ofVal (ρ : Actuals) : ∀ {v : Val} {s : Sv}, Sv.ofVal v = some s → s.eval ρ = v
  | .word _, _, h => by cases h; rfl
  | .nil, _, h => by cases h; rfl
  | .cons x y, _, h => by
    simp only [ofVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    cases h; simp only [eval, eval_ofVal ρ ha, eval_ofVal ρ hb]
  | .variant i x, _, h => by
    simp only [ofVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    cases h; simp only [eval, eval_ofVal ρ ha]
  | .due .., _, h => by cases h
  | .token, _, h => by cases h

/-! ## One operation -/

/-- What a symbolic operation does. -/
inductive Out where
  /-- One branch. -/
  | go (b : Nat) (outs : List Sv)
  /-- Branch 0 if `x < y`, else branch 1, with these results. -/
  | fork (x y : Tm) (yes no : Nat × List Sv)
  /-- Continue if argument `i` is a well-typed `u256`, else stuck. -/
  | need (i : Nat) (outs : List Sv)

/-- Its value. -/
def Out.eval (ρ : Actuals) : Out → Option (Nat × List Val)
  | .go b outs => some (b, outs.map (·.eval ρ))
  | .fork x y yes no => if x.eval ρ < y.eval ρ then some (yes.1, yes.2.map (·.eval ρ))
      else some (no.1, no.2.map (·.eval ρ))
  | .need i outs => (ρ.at i).limbs.map fun _ => (0, outs.map (·.eval ρ))

/-- `2^128` as a term. -/
abbrev Tm.bound : Tm := .lit wordBound

/-- Run one operation. `none` means that the explorer refuses, not that the program is stuck. -/
def Op.sym : Op → List Sv → Option Out
  | .keep, [x] => some (.go 0 [x])
  | .dup, [x] => some (.go 0 [x, x])
  | .drop, [_] => some (.go 0 [])
  | .nothing, [] => some (.go 0 [])
  | .const v, [] => (Sv.ofVal v).map fun s => .go 0 [s]
  | .build n, xs => if xs.length = n then some (.go 0 [.list xs]) else none
  | .limbs, [.param i] => some (.need i [.word (.limb i 0), .word (.limb i 1)])
  | .init i, [x] => some (.go 0 [.variant i x])
  | .pick n, [.variant i x] => if i < n then some (.go i [x]) else none
  | .not, [.variant 0 x] => some (.go 0 [.variant 1 x])
  | .not, [.variant 1 x] => some (.go 0 [.variant 0 x])
  | .addOver, [rc, .word a, .word b] => if a.small && b.small then
      some (.fork (.add a b) .bound (0, [rc, .word (.mod (.add a b) .bound)])
        (1, [rc, .word (.mod (.add a b) .bound)])) else none
  | .subOver, [rc, .word a, .word b] => if a.small && b.small then
      some (.fork a b (1, [rc, .word (.mod (.sub (.add .bound a) b) .bound)])
        (0, [rc, .word (.mod (.sub (.add .bound a) b) .bound)])) else none
  | .isZero, [.word a] => if a.small then some (.fork a (.lit 1) (0, []) (1, [.word a])) else none
  | .feltAdd, [.word a, .word b] => some (.go 0 [.word (.mod (.add a b) (.lit PRIME))])
  | .feltMul, [.word a, .word b] => some (.go 0 [.word (.mod (.mul a b) (.lit PRIME))])
  | .feltSplit, [rc, .word a] => if a.felt then some (.fork a .bound (0, [rc, .word a])
      (1, [rc, .word (.div a .bound), .word (.mod a .bound)])) else none
  | _, _ => none

theorem Op.sym_run {op : Op} {xs : List Sv} {o : Out} (ρ : Actuals) (h : op.sym xs = some o) :
    op.run (xs.map (·.eval ρ)) = o.eval ρ := by
  unfold sym at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Out.eval, List.map_cons, List.map_nil, Sv.eval_ofVal ρ hs, run]
  · split at h
    · cases h; rename_i len
      simp only [run, List.length_map, len, ite_true, Out.eval, List.map_cons, List.map_nil,
        Sv.eval_list]
    · cases h
  · cases h
    simp only [run, Out.eval, List.map_cons, List.map_nil, Sv.eval, Tm.eval]
    cases hl : (ρ.at _).limbs with
    | none => rfl
    | some l =>
      obtain ⟨lo, hi⟩ := l
      obtain ⟨eq, a, b⟩ := Val.limbs_iff.mp hl
      simp only [eq, Val.limb, ite_true, Nat.one_ne_zero, ite_false, Nat.mod_eq_of_lt a,
        Nat.mod_eq_of_lt b, Option.map_some]
  · cases h; rfl
  · split at h
    · cases h; rename_i lt; simp [run, Sv.eval, lt, Out.eval]
    · cases h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rename_i s
      simp only [Bool.and_eq_true] at s
      have a := Tm.small_lt ρ s.1; have b := Tm.small_lt ρ s.2
      simp only [run, List.map_cons, List.map_nil, Sv.eval, a, b, and_self, ite_true, Out.eval, Tm.eval]
      split <;> rfl
    · cases h
  · split at h
    · cases h; rename_i s
      simp only [Bool.and_eq_true] at s
      have a := Tm.small_lt ρ s.1; have b := Tm.small_lt ρ s.2
      simp only [run, List.map_cons, List.map_nil, Sv.eval, a, b, and_self, ite_true, Out.eval, Tm.eval]
      split <;> rfl
    · cases h
  · split at h
    · cases h; rename_i s
      have a := Tm.small_lt ρ s
      simp only [run, List.map_cons, List.map_nil, Sv.eval, a, ite_true, Out.eval, Tm.eval,
        Nat.lt_one_iff]
      split <;> rfl
    · cases h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rename_i s
      have a := Tm.felt_lt ρ s
      simp only [run, List.map_cons, List.map_nil, Sv.eval, a, ite_true, Out.eval, Tm.eval]
      split <;> rfl
    · cases h
  · cases h

/-- These operations leave the prover no choice. -/
theorem Op.sym_accept {op : Op} {xs : List Sv} {o : Out} (h : op.sym xs = some o) :
    op.act = .pure (fun vs b outs => op.run vs = some (b, outs)) op.run id := by
  cases op <;> first | rfl | (simp [sym] at h)

/-! ## Decision trees -/

/-- What a function computes. -/
inductive Dec where
  /-- Return these values. -/
  | leaf (outs : List Sv)
  /-- `yes` if `x < y`, else `no`. -/
  | br (x y : Tm) (yes no : Dec)
  /-- Continue if argument `i` is a well-typed `u256`, else stuck. -/
  | need (i : Nat) (next : Dec)
deriving DecidableEq, Repr

/-- The results, or `none` if the function gets stuck. -/
def Dec.eval (ρ : Actuals) : Dec → Option (List Val)
  | .leaf outs => some (outs.map (·.eval ρ))
  | .br x y yes no => if x.eval ρ < y.eval ρ then yes.eval ρ else no.eval ρ
  | .need i next => match (ρ.at i).limbs with
    | some _ => next.eval ρ
    | none => none

/-- Every leaf returns `n` values. -/
def Dec.width (n : Nat) : Dec → Bool
  | .leaf outs => outs.length = n
  | .br _ _ yes no => yes.width n && no.width n
  | .need _ next => next.width n

theorem Dec.eval_width {ρ : Actuals} {n : Nat} : ∀ {d : Dec} {outs : List Val}, d.width n = true →
    d.eval ρ = some outs → outs.length = n
  | .leaf xs, _, w, h => by
    cases h; simpa [width] using w
  | .br x y yes no, _, w, h => by
    simp only [width, Bool.and_eq_true] at w
    simp only [eval] at h
    split at h
    · exact eval_width w.1 h
    · exact eval_width w.2 h
  | .need i next, _, w, h => by
    simp only [eval] at h
    split at h
    · exact eval_width (by simpa [width] using w) h
    · cases h

/-! ## The explorer -/

variable (ops : Nat → Option Op) (p : Listing)

/-- Symbolic variables. -/
abbrev Vars := Refine.Env Sv

/-- Bind the results of branch `b` and go on. -/
def follow (go : Nat → Vars → Option Dec) (brs : List (Nat × List Nat)) (env : Vars)
    (args : List Nat) (r : Nat × List Sv) : Option Dec :=
  match brs[r.1]? with
  | some (t, xs) => if r.2.length = xs.length then go t ((env.drop args).setAll xs r.2) else none
  | none => none

/-- The tree of the statements from `pc`, following at most `fuel` of them on each path. -/
def explore : Nat → Nat → Vars → Option Dec
  | 0, _, _ => none
  | fuel + 1, pc, env =>
    match p.rows[pc]? with
    | some (.ret args) => (env.get args).map .leaf
    | some (.skip to) => explore fuel to env
    | some (.op lib _ args brs) =>
      match ops lib, env.get args with
      | some .mulClaim, some [.word a, .word b] =>
        -- The next statement has to check exactly this claim.
        match brs with
        | [(t, [h, l, g])] => match p.rows[t]? with
          | some (.op lib' _ [rc, g'] [(t', [rc'])]) =>
            if ops lib' = some .mulCheck ∧ g' = g ∧ a.small ∧ b.small
            then match ((env.drop args).setAll [h, l, g] [.word (.div (.mul a b) .bound),
                .word (.mod (.mul a b) .bound), .due a b]) with
              | env' => match env'.find? rc with
                | some r => explore fuel t' ((env'.drop [rc, g]).setAll [rc'] [r])
                | none => none
            else none
          | _ => none
        | _ => none
      | some op, some xs => match op.sym xs with
        | some (.go b outs) => follow (explore fuel) brs env args (b, outs)
        | some (.fork x y yes no) => do
          return .br x y (← follow (explore fuel) brs env args yes)
            (← follow (explore fuel) brs env args no)
        | some (.need i outs) => (follow (explore fuel) brs env args (0, outs)).map (.need i)
        | none => none
      | _, _ => none
    | _ => none

/-- The tree of the function at `entry`. -/
def tree (fuel entry : Nat) (params : List Nat) : Option Dec :=
  explore ops p fuel entry (.ofList params ((List.range params.length).map .param))

/-! ## Soundness -/

section Environments

variable {α β : Type}

theorem map_drop (f : α → β) (e : Refine.Env α) (xs : List Nat) :
    (e.drop xs).map f = (e.map f).drop xs := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    simp only [Refine.Env.drop, Refine.Env.map, List.filter_cons, List.map_cons] at ih ⊢
    split <;> simp_all

theorem map_setAll (f : α → β) : ∀ (xs : List Nat) (as : List α) (e : Refine.Env α),
    (e.setAll xs as).map f = (e.map f).setAll xs (as.map f)
  | [], _, _ => by simp [Refine.Env.setAll]
  | _ :: _, [], _ => by simp [Refine.Env.setAll]
  | x :: xs, a :: as, e => by
    simp only [Refine.Env.setAll, List.map_cons, map_setAll f xs as]; rfl

theorem get_map (f : α → β) (e : Refine.Env α) : ∀ {xs : List Nat} {as : List α},
    e.get xs = some as → (e.map f).get xs = some (as.map f)
  | [], as, h => by cases h; rfl
  | x :: xs, as, h => by
    simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, bs, hbs, eq⟩ := h
    cases eq
    exact ⟨f a, by rw [Refine.Env.find?_map, ha]; rfl, _, get_map f e hbs, rfl⟩

end Environments

variable {ops p} {M : Model Val} {decode : List Val → Ending}

/-- What the value `r` of a tree says about a state. -/
def Says (decode : List Val → Ending) (M : Model Val) (p : Listing) (m : Mode)
    (host : EndToEnd.Env Request Reply) (price : Nat → Nat)
    (s : State Val) : Option (List Val) → Prop
  | some outs => Quiet (values M decode m host price p) p m.honest (· = outs) s
  | none => Quiet (values M decode m host price p) p false (fun _ => False) s ∧
    (m.honest = true → ∃ n t, (values M decode m host price p).Steps n s [] t ∧
      (values M decode m host price p).Stuck t)

section Sound

variable {m : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat}

/-- Silent moves that all lead to states with the value `r`. The reference prover has one. -/
theorem Says.any {s : State Val} {r : Option (List Val)}
    (one : m.honest = true → ∃ t, (values M decode m host price p).step s [] t)
    (only : ∀ e u, (values M decode m host price p).step s e u →
      e = [] ∧ u.stack = s.stack ∧ u.wallet = s.wallet ∧ Says decode M p m host price u r) :
    Says decode M p m host price s r := by
  have silent e u a := let ⟨h1, h2, h3, _⟩ := only e u a; And.intro h1 (And.intro h2 h3)
  cases r with
  | some outs =>
    exact Quiet.move (fun h => let ⟨t, a⟩ := one h; ⟨_, t, a⟩) silent fun e u a =>
      (only e u a).2.2.2
  | none =>
    refine ⟨Quiet.move nofun silent fun e u a => (only e u a).2.2.2.1, fun hon => ?_⟩
    obtain ⟨t, a⟩ := one hon
    obtain ⟨n, u, run, bad⟩ := (only _ _ a).2.2.2.2 hon
    exact ⟨n + 1, u, by simpa using Lts.Steps.cons a run, bad⟩

/-- One forced silent move. -/
theorem Says.move {s t : State Val} {r : Option (List Val)}
    (one : (values M decode m host price p).step s [] t)
    (only : ∀ e u, (values M decode m host price p).step s e u → e = [] ∧ u = t)
    (stack : t.stack = s.stack) (wallet : t.wallet = s.wallet)
    (h : Says decode M p m host price t r) : Says decode M p m host price s r :=
  .any (fun _ => ⟨t, one⟩) fun e u a => by
    obtain ⟨rfl, rfl⟩ := only e u a
    exact ⟨rfl, stack, wallet, h⟩

/-- A state that cannot move. -/
theorem Says.stuck {s : State Val} (row : ∀ args, p.rows[s.pc]? ≠ some (.ret args))
    (none : ∀ e u, ¬ (values M decode m host price p).step s e u) :
    Says decode M p m host price s .none :=
  ⟨Quiet.move nofun (fun e u a => (none e u a).elim) (fun e u a => (none e u a).elim), fun _ =>
    ⟨0, s, .refl s, fun _ ⟨args, _, h, _⟩ => row args h, none⟩⟩

/-- An operation without a choice, with the value `r`. -/
theorem Says.op {pc lib site : Nat} {args : List Nat} {brs : List (Nat × List Nat)}
    {env : Refine.Env Val} {vs : List Val} {op : Op} {xs : List Sv} {o : Out}
    {k : List (Frame Val)} {w : Wallet} (row : p.rows[pc]? = some (.op lib site args brs))
    (hop : M lib = some op.act) (hs : op.sym xs = some o) (get : env.get args = some vs)
    {r : Option (Nat × List Val)} (hr : op.run vs = r) {q : Option (List Val)}
    (next : match (generalizing := false) r with
      | none => q = none
      | some (b, outs) => ∃ t ys, brs[b]? = some (t, ys) ∧ outs.length = ys.length ∧
          Says decode M p m host price ⟨t, (env.drop args).setAll ys outs, k, w⟩ q) :
    Says decode M p m host price ⟨pc, env, k, w⟩ q := by
  have act := Op.sym_accept hs
  -- Every move is the one that `run` gives.
  have inv : ∀ e u, Step M m host price p ⟨pc, env, k, w⟩ e u → ∃ b outs t ys, r = some (b, outs) ∧
      brs[b]? = some (t, ys) ∧ outs.length = ys.length ∧ e = [] ∧
      u = ⟨t, (env.drop args).setAll ys outs, k, w⟩ := by
    intro e u a
    cases a with
    | op row' hact get' does br len =>
      cases Option.some.inj (row.symm.trans row')
      rw [hop, act] at hact
      cases Option.some.inj hact
      cases Option.some.inj (get.symm.trans get')
      cases does with
      | pure h => exact ⟨_, _, _, _, hr ▸ (by split at h <;> exact h), br, len, rfl, rfl⟩
    | call row' | ret row' | skip row' => cases row.symm.trans row'
  cases r with
  | none =>
    subst next
    exact .stuck (fun _ h => by cases row.symm.trans h) fun e u a => by
      obtain ⟨_, _, _, _, no, _⟩ := inv e u a; cases no
  | some r =>
    obtain ⟨b, outs⟩ := r
    obtain ⟨t, ys, br, len, next⟩ := next
    refine .move (.op row (hop.trans (congrArg some act)) get (.pure ?_) br len) (fun e u a => ?_) rfl rfl next
    · split <;> exact hr
    · obtain ⟨_, _, _, _, e1, e2, _, e3, e4⟩ := inv e u a
      cases e1
      cases Option.some.inj (br.symm.trans e2)
      exact ⟨e3, e4⟩

theorem find_two {α : Type} {e : Refine.Env α} {x y : Nat} {as : List α}
    (h : e.get [x, y] = some as) : ∃ a b, as = [a, b] ∧ e.find? x = some a ∧ e.find? y = some b := by
  simp only [Refine.Env.get, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, bs, ⟨b, hb, cs, hc, h2⟩, h1⟩ := h
  cases hc; cases h2; cases h1
  exact ⟨a, b, rfl, ha, hb⟩

/-- A claim and its check. A dishonest prover may claim any product, but only the true one passes. -/
theorem claimed (known : ∀ lib op, ops lib = some op → M lib = some op.act)
    {pc lib site lib' site' t t' hh l g rc rc' a b : Nat} {args : List Nat}
    {env : Refine.Env Val} {k : List (Frame Val)} {w : Wallet} {r : Val} {q : Option (List Val)}
    (row : p.rows[pc]? = some (.op lib site args [(t, [hh, l, g])]))
    (claim : ops lib = some .mulClaim) (get : env.get args = some [.word a, .word b])
    (ha : a < wordBound) (hb : b < wordBound)
    (row' : p.rows[t]? = some (.op lib' site' [rc, g] [(t', [rc'])]))
    (check : ops lib' = some .mulCheck)
    (find : ((env.drop args).setAll [hh, l, g] [.word (a * b / wordBound), .word (a * b % wordBound),
      .due a b (a * b / wordBound) (a * b % wordBound)]).find? rc = some r)
    (next : Says decode M p m host price ⟨t', (((env.drop args).setAll [hh, l, g]
      [.word (a * b / wordBound), .word (a * b % wordBound),
        .due a b (a * b / wordBound) (a * b % wordBound)]).drop [rc, g]).setAll [rc'] [r], k, w⟩ q) :
    Says decode M p m host price ⟨pc, env, k, w⟩ q := by
  have look (x y : Nat) : ((env.drop args).setAll [hh, l, g] [.word x, .word y, .due a b x y]).find? g =
      some (.due a b x y) := by
    simp [Refine.Env.setAll, Refine.Env.find?_set]
  refine .any (fun hon => ⟨_, .op (b := 0) (outs := [.word (a * b / wordBound),
    .word (a * b % wordBound), .due a b (a * b / wordBound) (a * b % wordBound)]) row
    (known _ _ claim) get (.pure ?_) rfl rfl⟩) fun e u s => ?_
  · have ran : Op.run .mulClaim [.word a, .word b] = some (0, [.word (a * b / wordBound),
        .word (a * b % wordBound), .due a b (a * b / wordBound) (a * b % wordBound)]) := by
      simp [Op.run, ha, hb]
    rw [ite_eq_left hon]
    exact ran
  · -- Whatever was claimed, only the true product goes on.
    have main : ∀ x y, (m.honest = true → x = a * b / wordBound ∧ y = a * b % wordBound) →
        Says decode M p m host price ⟨t, (env.drop args).setAll [hh, l, g]
          [.word x, .word y, .due a b x y], k, w⟩ q := by
      intro x y right
      refine .any (fun hon => ?_) fun e u s => ?_
      · obtain ⟨rfl, rfl⟩ := right hon
        refine ⟨_, .op (outs := [r]) (b := 0) row' (known _ _ check) (vs := [r, _])
          (by simp only [Refine.Env.get, List.mapM_cons, find, look]; rfl) (.pure ?_) rfl rfl⟩
        rw [ite_eq_left hon]
        exact ite_eq_left ⟨(Nat.div_add_mod' (a * b) wordBound).symm,
          Nat.mod_lt _ (show 0 < wordBound by decide)⟩
      · cases s with
        | @op _ _ _ _ _ _ _ b2 outs2 _ _ _ row2 hact get2 does br len =>
          cases Option.some.inj (row'.symm.trans row2)
          cases Option.some.inj ((known _ _ check).symm.trans hact)
          obtain ⟨c, d, rfl, fc, fd⟩ := find_two get2
          cases Option.some.inj ((look x y).symm.trans fd)
          cases does with
          | pure h =>
            have ran : Op.run .mulCheck [c, .due a b x y] = some (b2, outs2) := by
              by_cases hon : m.honest = true
              · rwa [ite_eq_left hon] at h
              · rwa [ite_eq_right hon] at h
            clear h
            simp only [Op.run] at ran
            split at ran
            · rename_i ok
              have : x = a * b / wordBound ∧ y = a * b % wordBound := by
                generalize a * b = z at ok ⊢; unfold wordBound at *; omega
              obtain ⟨rfl, rfl⟩ := this
              cases ran
              cases Option.some.inj (find.symm.trans fc)
              cases br
              exact ⟨rfl, rfl, rfl, next⟩
            · cases ran
        | call row2 | ret row2 | skip row2 => cases row'.symm.trans row2
    cases s with
    | op row2 hact get2 does br len =>
      cases Option.some.inj (row.symm.trans row2)
      cases Option.some.inj ((known _ _ claim).symm.trans hact)
      cases Option.some.inj (get.symm.trans get2)
      cases does with
      | pure h =>
        split at h
        · simp only [Op.run, ha, hb, and_self, ite_true] at h
          cases h; cases br
          exact ⟨rfl, rfl, rfl, main _ _ fun _ => ⟨rfl, rfl⟩⟩
        · rename_i dis
          simp only [Op.accept] at h
          obtain ⟨_, _, x, y, e, _, _, rfl, rfl⟩ := h
          cases e; cases br
          exact ⟨rfl, rfl, rfl, main _ _ fun hon => absurd hon dis⟩
    | call row2 | ret row2 | skip row2 => cases row.symm.trans row2

/-- The explorer describes the program. `M` has to give each explored declaration its meaning. -/
theorem explore_says (known : ∀ lib op, ops lib = some op → M lib = some op.act) (ρ : Actuals) :
    ∀ (fuel pc : Nat) (env : Vars) (d : Dec), explore ops p fuel pc env = some d →
      ∀ (k : List (Frame Val)) (w : Wallet),
        Says decode M p m host price ⟨pc, env.map (Sv.eval ρ), k, w⟩ (d.eval ρ) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
  intro pc env d h k w
  have step {lib site args brs op xs o} (row : p.rows[pc]? = some (.op lib site args brs))
      (hop : ops lib = some op) (get : env.get args = some xs) (hs : op.sym xs = some o)
      {q : Option (List Val)}
      (next : match o.eval ρ with
        | none => q = none
        | some (b, outs) => ∃ t ys, brs[b]? = some (t, ys) ∧ outs.length = ys.length ∧
            Says decode M p m host price ⟨t, ((env.map (Sv.eval ρ)).drop args).setAll ys outs, k, w⟩ q) :
      Says decode M p m host price ⟨pc, env.map (Sv.eval ρ), k, w⟩ q :=
    .op row (known _ _ hop) hs (get_map (Sv.eval ρ) env get) (Op.sym_run ρ hs) next
  have on {brs args r d} (h : follow (explore ops p fuel) brs env args r = some d) :
      ∃ t ys, brs[r.1]? = some (t, ys) ∧ (r.2.map (Sv.eval ρ)).length = ys.length ∧
        Says decode M p m host price ⟨t, ((env.map (Sv.eval ρ)).drop args).setAll ys
          (r.2.map (Sv.eval ρ)), k, w⟩ (d.eval ρ) := by
    unfold follow at h
    split at h
    · rename_i t ys br
      split at h
      · rename_i len
        refine ⟨t, ys, br, by simpa using len, ?_⟩
        have := ih _ _ _ h k w
        rwa [map_setAll, map_drop] at this
      · cases h
    · cases h
  unfold explore at h
  split at h
  · -- return
    rename_i args row
    obtain ⟨outs, get, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .ret row (get_map (Sv.eval ρ) env get) rfl
  · -- silent move
    rename_i to row
    refine .move (.skip row) (fun e u a => ?_) rfl rfl (ih _ _ _ h k w)
    cases a with
    | skip row' => cases Option.some.inj (row.symm.trans row'); exact ⟨rfl, rfl⟩
    | op row' | call row' | ret row' => cases row.symm.trans row'
  · rename_i lib site args brs row
    split at h
    · -- a claim and its check
      rename_i a b hop get
      split at h
      · rename_i t hh l g
        split at h
        · rename_i lib' site' rc g' t' rc' row'
          split at h
          · rename_i c
            obtain ⟨check, rfl, sa, sb⟩ := c
            simp only at h
            split at h
            · rename_i r find
              refine claimed known row hop (get_map (Sv.eval ρ) env get) (Tm.small_lt ρ sa)
                (Tm.small_lt ρ sb) row' check (r := r.eval ρ) ?_ ?_
              · have := Refine.Env.find?_map (Sv.eval ρ) _ rc |>.trans (congrArg (Option.map _) find)
                rwa [map_setAll, map_drop] at this
              · have := ih _ _ _ h k w
                rwa [map_setAll, map_drop, map_setAll, map_drop] at this
            · cases h
          · cases h
        · cases h
      · cases h
    · rename_i op xs notClaim hop get
      split at h
      · rename_i b outs hs
        exact step row hop get hs (on h)
      · rename_i x y yes no hs
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨d1, h1, d2, h2, h⟩ := h
        cases h
        refine step row hop get hs ?_
        simp only [Out.eval, Dec.eval]
        by_cases c : x.eval ρ < y.eval ρ
        · simp only [c, ite_true]; exact on h1
        · simp only [c, ite_false]; exact on h2
      · rename_i i outs hs
        obtain ⟨d1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        refine step row hop get hs ?_
        simp only [Out.eval, Dec.eval]
        cases (ρ.at i).limbs with
        | none => rfl
        | some _ => exact on h1
      · cases h
    · cases h
  · cases h

end Sound

/-- **The tree of a function is what it computes**, for every caller, price, host and prover. -/
theorem tree_computes (known : ∀ lib op, ops lib = some op → M lib = some op.act)
    {fuel entry : Nat} {params : List Nat} {d : Dec} (h : tree ops p fuel entry params = some d)
    {vs : List Val} (len : vs.length = params.length) :
    Computes M decode p entry params vs (d.eval vs) := by
  have env : (Refine.Env.ofList params ((List.range params.length).map Sv.param)).map (Sv.eval vs) =
      .ofList params vs := by
    unfold Refine.Env.ofList
    rw [map_setAll]
    congr 1
    refine List.ext_getElem? fun i => ?_
    simp only [List.map_map, List.getElem?_map]
    by_cases lt : i < params.length
    · simp [List.getElem?_range lt, Sv.eval, Actuals.at, List.getElem?_eq_getElem (len ▸ lt)]
    · have h1 : params.length ≤ i := Nat.le_of_not_lt lt
      rw [List.getElem?_eq_none (by simpa using h1), List.getElem?_eq_none (len ▸ h1)]; rfl
  have all m host price f k w := explore_says (m := m) (host := host) (price := price)
    (decode := decode) known vs fuel entry _ d h (f :: k) w
  rw [env] at all
  constructor
  · intro outs eq m host price f k w
    have := all m host price f k w
    rw [eq] at this; exact this
  · intro eq m host price f k w
    have := all m host price f k w
    rw [eq] at this; exact this

end HairyCairoSpec.Improve
