import HairyCairoSpec.Refine.Soundness
import HairyCairoSpec.Sierra.Libfuncs.Locals
import HairyCairoSpec.Sierra.Libfuncs.Squash

/-! # Which dictionary is which, along a whole execution

A `Felt252Dict` is one cell: the pointer to its next record. The value does not
say which dictionary it belongs to, and neither does the memory. This file
derives the identity from the program: a static check follows the cells that
hold dictionary and arena pointers through every statement, call, branch and
loop, and a ledger records what happened to each dictionary.

* `Traced` is `Returns` with the list of invocations it performs, in order.
* `Shape` says which cells of a value hold a dictionary pointer (`dict`), the
  pointer of an open entry (`entry`) or the arena pointer (`arena`). `tokens`
  reads those pointers. A value of an enum has the tokens of the variant its
  selector names.
* `Move` lists the ways a statement passes tokens on, and `Move.sound` proves
  that no token is lost, made or copied by any of them.
* `Plan.Ok` is a decidable check of a program: each statement takes exactly the
  live variables it names, and every branch and call hands the same tokens to
  its target.
* `Ledger` has, per dictionary, its start, its finished accesses in order, and
  whether it is idle, inside an entry or squashed. `Track` applies the
  invocations to a ledger. Each `felt252_dict_entry_get` belongs to the
  dictionary whose pointer it was given.
* `Plan.track`: every execution of a program that passes `Plan.Ok` tracks. It
  needs no premise about memory, addresses or the prover.
-/

namespace HairyCairoSpec.Refine.DictFlow

open HairyCairoSpec.Sierra HairyCairoSpec.Refine

/-! ## Executions with their invocations -/

/-- One libfunc invocation of an execution. -/
structure Call where
  /-- The statement. -/
  site : Nat
  /-- The input values. -/
  ins : List Value
  /-- The output values. -/
  outs : List Value

/-- `Returns`, with every invocation it performs, in order, callees included. -/
inductive Traced (P : Nat → Option PStmt) (H : RunContext) :
    Nat → Env Value → List Value → List Call → Prop where
  /-- `return(args)`. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → Traced P H i V vs []
  /-- An invocation, then the rest. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} {es : List Call} :
      P i = some (.invoke sem args brs) → V.get args = some vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Traced P H t ((V.drop args).setAll xs outs) vs es → Traced P H i V vs (⟨i, vals, outs⟩ :: es)
  /-- A call: the callee's invocations, then the rest of the caller's. -/
  | call {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals rets : List Value}
      {vs : List Value} {es₁ es₂ : List Call} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Traced P H entry (Env.ofList ps vals) rets es₁ → rets.length = xs.length →
      Traced P H (i + 1) ((V.drop args).setAll xs rets) vs es₂ → Traced P H i V vs (es₁ ++ es₂)

/-- Every returning execution has its list of invocations. -/
theorem traced {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value} {vs : List Value}
    (h : Returns P H i V vs) : ∃ es, Traced P H i V vs es := by
  induction h with
  | ret hp hv => exact ⟨_, .ret hp hv⟩
  | invoke hp hv _ rel br len _ ih => exact ⟨_, .invoke hp hv rel br len ih.choose_spec⟩
  | call hp hv _ len _ l r => exact ⟨_, .call hp hv l.choose_spec len r.choose_spec⟩

/-! ## Tokens -/

/-- What a pointer cell is. -/
inductive Kind where
  /-- The segment arena pointer. -/
  | arena
  /-- A dictionary: the pointer to its next record. -/
  | dict
  /-- A dictionary inside an entry: the pointer past the record that is open. -/
  | entry
  deriving DecidableEq, Repr

/-- A pointer that must be used exactly once. -/
abbrev Token := Kind × Felt

/-- Which cells of a value are tokens. -/
inductive Shape where
  /-- No token, whatever the cells are. -/
  | plain
  /-- One cell, which is a token. -/
  | cell (k : Kind)
  /-- The first `n` cells, then the rest. -/
  | pair (n : Nat) (a b : Shape)
  /-- An enum value. With selector `sel` the payload follows `pad` cells of
  padding and has shape `a`. With another selector the value has shape `b`. -/
  | variant (sel : Felt) (pad : Nat) (a b : Shape)
  deriving DecidableEq, Repr

/-- The tokens of a value. -/
def Shape.tokens : Shape → Value → List Token
  | .plain, _ => []
  | .cell k, [x] => [(k, x)]
  | .cell _, _ => []
  | .pair n a b, v => a.tokens (v.take n) ++ b.tokens (v.drop n)
  | .variant sel pad a b, v => if v.head? = some sel then a.tokens (v.drop (pad + 1)) else b.tokens v

/-- The width and the shape of a variable. -/
abbrev Slot := Nat × Shape

/-- The values have the widths of the slots. -/
def Fits : List Slot → List Value → Prop
  | [], [] => True
  | s :: ss, v :: vs => v.length = s.1 ∧ Fits ss vs
  | _, _ => False

/-- The tokens of several values. -/
def toks : List Slot → List Value → List Token
  | s :: ss, v :: vs => s.2.tokens v ++ toks ss vs
  | _, _ => []

/-- A slot without tokens. -/
def tokenless (s : Slot) : Bool := s.2 == .plain

theorem toks_plain : ∀ {ss : List Slot} {vs : List Value}, ss.all tokenless = true → toks ss vs = []
  | [], _, _ => by simp [toks]
  | _ :: _, [], _ => rfl
  | (n, s) :: ss, v :: vs, h => by
    simp only [List.all_cons, tokenless, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simpa [toks, Shape.tokens] using toks_plain h

theorem Fits.length : ∀ {ss : List Slot} {vs : List Value}, Fits ss vs → vs.length = ss.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Fits.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem fits_of_widths : ∀ {ss : List Slot} {vs : List Value}, ss.map Prod.fst = vs.map List.length → Fits ss vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1.symm, fits_of_widths h.2⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## Moving tokens -/

/-- How a statement that is not a dictionary operation passes its values on. -/
inductive Move where
  /-- It takes no token and gives none. -/
  | other
  /-- The outputs are the inputs. -/
  | keep
  /-- The output is the second input. -/
  | store
  /-- The output has the cells of all inputs. -/
  | join
  /-- The outputs are the input, cut into these widths. -/
  | cut (sizes : List Nat)
  /-- The output is an enum value with this selector and padding, of this shape. -/
  | inject (sel : Felt) (pad : Nat) (shape : Shape)
  /-- Branch `b` takes selector `cases[b].1` and gives the payload after `cases[b].2` cells. -/
  | select (cases : List (Felt × Nat))
  deriving DecidableEq, Repr

/-- What the outputs of a move are. -/
def Move.Meaning : Move → Nat → List Value → List Value → Prop
  | .other, _, _, _ => True
  | .keep, _, vals, outs => outs = vals
  | .store, _, vals, outs => ∃ u v, vals = [u, v] ∧ outs = [v]
  | .join, _, vals, outs => outs = [vals.flatten]
  | .cut sizes, _, vals, outs => ∃ v, vals = [v] ∧ outs = splitBy sizes v
  | .inject sel pad _, _, vals, outs => ∃ v, vals = [v] ∧ outs = [sel :: (List.replicate pad 0 ++ v)]
  | .select cases, b, vals, outs => ∃ sel pad inner, cases[b]? = some (sel, pad) ∧
      vals = [sel :: inner] ∧ outs = [inner.drop pad]

/-- The first slot, then the others, without tokens if neither has any. -/
def pairShape (s : Slot) (rest : Shape) : Shape :=
  if s.2 = .plain ∧ rest = .plain then .plain else .pair s.1 s.2 rest

/-- The shape of consecutive slots. -/
def joinShape : List Slot → Shape
  | [] => .plain
  | s :: ss => pairShape s (joinShape ss)

/-- Cut a shape into widths. -/
def cutShape : List Nat → Shape → Option (List Slot)
  | [], .plain => some []
  | n :: ns, .plain => (cutShape ns .plain).map ((n, .plain) :: ·)
  | n :: ns, .pair m a b => if n = m then (cutShape ns b).map ((n, a) :: ·) else none
  | _, _ => none

/-- The payload of the variant with selector `sel`. -/
def Shape.payload (sel : Felt) (pad : Nat) : Shape → Option Shape
  | .plain => some .plain
  | .variant s p a b => if s = sel then if p = pad then some a else none else b.payload sel pad
  | _ => none

/-- The output slots of a move, per branch, for these input slots and output widths. -/
def Move.outs (m : Move) (ins : List Slot) (widths : List (List Nat)) : Option (List (List Slot)) :=
  match m, ins, widths with
  | .other, _, _ => if ins.all tokenless then some (widths.map (·.map (·, .plain))) else none
  | .keep, _, [w] => if ins.map Prod.fst = w then some [ins] else none
  | .store, [u, v], [[w]] => if tokenless u ∧ v.1 = w then some [[v]] else none
  | .join, _, [[w]] => if (ins.map Prod.fst).sum = w then some [[(w, joinShape ins)]] else none
  | .cut sizes, [(_, s)], [w] => if sizes = w then (cutShape sizes s).map ([·]) else none
  | .inject sel pad shape, [(n, s)], [[w]] =>
    if w = pad + n + 1 ∧ shape.payload sel pad = some s then some [[(w, shape)]] else none
  | .select cases, [(_, s)], ws =>
    if cases.length = ws.length then
      (cases.zip ws).mapM fun (c, w) => match w with
        | [k] => (s.payload c.1 c.2).map fun a => [(k, a)]
        | _ => none
    else none
  | _, _, _ => none

theorem pair_tokens {s : Slot} {rest : Shape} (v w : Value) (h : v.length = s.1) :
    (pairShape s rest).tokens (v ++ w) = s.2.tokens v ++ rest.tokens w := by
  unfold pairShape
  split
  · next e => simp [e.1, e.2, Shape.tokens]
  · simp [Shape.tokens, ← h]

theorem join_tokens : ∀ {ss : List Slot} {vs : List Value}, Fits ss vs →
    (joinShape ss).tokens vs.flatten = toks ss vs
  | [], [], _ => rfl
  | s :: ss, v :: vs, h => by
    rw [List.flatten_cons, joinShape, pair_tokens v _ h.1, join_tokens h.2, toks]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem cutShape_widths : ∀ {ns : List Nat} {s : Shape} {ss : List Slot}, cutShape ns s = some ss →
    ss.map Prod.fst = ns
  | [], .plain, ss, h => by cases h; rfl
  | n :: ns, .plain, ss, h => by
    simp only [cutShape, Option.map_eq_some_iff] at h
    obtain ⟨ss, h, rfl⟩ := h
    simp [cutShape_widths h]
  | n :: ns, .pair m a b, ss, h => by
    simp only [cutShape] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ss, h, rfl⟩ := h
      simp [cutShape_widths h]
    · cases h
  | [], .cell _, _, h => by simp [cutShape] at h
  | [], .pair .., _, h => by simp [cutShape] at h
  | [], .variant .., _, h => by simp [cutShape] at h
  | _ :: _, .cell _, _, h => by simp [cutShape] at h
  | _ :: _, .variant .., _, h => by simp [cutShape] at h

theorem cut_tokens : ∀ {ns : List Nat} {s : Shape} {ss : List Slot} {v : Value}, cutShape ns s = some ss →
    toks ss (splitBy ns v) = s.tokens v
  | [], .plain, ss, v, h => by cases h; rfl
  | n :: ns, .plain, ss, v, h => by
    simp only [cutShape, Option.map_eq_some_iff] at h
    obtain ⟨ss, h, rfl⟩ := h
    simp [splitBy, toks, Shape.tokens, cut_tokens (v := v.drop n) h]
  | n :: ns, .pair m a b, ss, v, h => by
    simp only [cutShape] at h
    split at h
    · next e =>
      subst e
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ss, h, rfl⟩ := h
      simp [splitBy, toks, Shape.tokens, cut_tokens (v := v.drop n) h]
    · cases h
  | [], .cell _, _, _, h => by simp [cutShape] at h
  | [], .pair .., _, _, h => by simp [cutShape] at h
  | [], .variant .., _, _, h => by simp [cutShape] at h
  | _ :: _, .cell _, _, _, h => by simp [cutShape] at h
  | _ :: _, .variant .., _, _, h => by simp [cutShape] at h

theorem payload_tokens {sel : Felt} {pad : Nat} {v : Value} : ∀ {s a : Shape},
    s.payload sel pad = some a → s.tokens (sel :: v) = a.tokens (v.drop pad)
  | .plain, a, h => by cases h; rfl
  | .variant s p x y, a, h => by
    simp only [Shape.payload] at h
    split at h
    · next e =>
      subst e
      split at h
      · next e => cases h; subst e; simp [Shape.tokens]
      · cases h
    · next ne =>
      have : ¬(sel = s) := fun e => ne e.symm
      simp [Shape.tokens, this, payload_tokens h]
  | .cell _, _, h => by simp [Shape.payload] at h
  | .pair .., _, h => by simp [Shape.payload] at h

private theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → ∀ {b : Nat} {y : β}, ys[b]? = some y → ∃ x, xs[b]? = some x ∧ f x = some y
  | [], ys, h, b, y, hy => by simp at h; subst h; simp at hy
  | x :: xs, ys, h, b, y, hy => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    cases b with
    | zero => simp at hy; subst hy; exact ⟨x, rfl, hz⟩
    | succ b => simpa using mapM_get hzs (by simpa using hy)

/-- **No move loses, makes or copies a token.** -/
theorem Move.sound {m : Move} {ins : List Slot} {widths : List (List Nat)} {O : List (List Slot)}
    {b : Nat} {sl : List Slot} {vals outs : List Value} (ok : m.outs ins widths = some O)
    (hb : O[b]? = some sl) (mean : m.Meaning b vals outs) (fit : Fits ins vals)
    (sized : widths[b]? = some (outs.map List.length)) :
    Fits sl outs ∧ toks sl outs = toks ins vals := by
  cases m with
  | other =>
    simp only [Move.outs] at ok
    split at ok
    · next pl =>
      cases ok
      simp only [List.getElem?_map, sized, Option.map_some, Option.some.injEq] at hb
      subst hb
      refine ⟨fits_of_widths ?_, ?_⟩
      · simp [Function.comp_def]
      · rw [toks_plain pl, toks_plain]; simp [tokenless]
    · cases ok
  | keep =>
    simp only [Move.outs] at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok
    cases mean
    cases b with
    | zero => cases hb; exact ⟨fit, rfl⟩
    | succ => simp at hb
  | store =>
    simp only [Move.outs] at ok
    split at ok <;> try contradiction
    rename_i heq
    cases heq
    split at ok <;> cases ok
    next h =>
    obtain ⟨u, v, rfl, rfl⟩ := mean
    cases b with
    | zero =>
      cases hb
      obtain ⟨_, fv, -⟩ := fit
      have pl := h.1
      simp only [tokenless, beq_iff_eq] at pl
      exact ⟨⟨fv, trivial⟩, by simp [toks, pl, Shape.tokens]⟩
    | succ => simp at hb
  | join =>
    simp only [Move.outs] at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok
    cases mean
    cases b with
    | zero =>
      cases hb
      simp only [List.getElem?_cons_zero, List.map_cons, List.map_nil, Option.some.injEq,
        List.cons.injEq, and_true] at sized
      exact ⟨⟨sized.symm, trivial⟩, by simp [toks, join_tokens fit]⟩
    | succ => simp at hb
  | cut sizes =>
    simp only [Move.outs] at ok
    split at ok <;> try contradiction
    rename_i heq
    cases heq
    split at ok <;> try contradiction
    next e =>
    subst e
    obtain ⟨ss, hs, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨v, rfl, rfl⟩ := mean
    cases b with
    | zero =>
      cases hb
      simp only [List.getElem?_cons_zero, Option.some.injEq] at sized
      refine ⟨fits_of_widths ?_, by simp [toks, cut_tokens hs]⟩
      rw [← sized, cutShape_widths hs]
    | succ => simp at hb
  | inject sel pad shape =>
    simp only [Move.outs] at ok
    split at ok <;> try contradiction
    rename_i heq
    cases heq
    split at ok <;> cases ok
    next h =>
    obtain ⟨v, rfl, rfl⟩ := mean
    cases b with
    | zero =>
      cases hb
      obtain ⟨fv, -⟩ := fit
      have fv : v.length = _ := fv
      refine ⟨⟨by simp [fv, h.1], trivial⟩, ?_⟩
      simp [toks, payload_tokens h.2]
    | succ => simp at hb
  | select cs =>
    simp only [Move.outs] at ok
    split at ok <;> try contradiction
    rename_i heq
    cases heq
    split at ok <;> try contradiction
    obtain ⟨sel, pad, inner, hc, rfl, rfl⟩ := mean
    obtain ⟨⟨c, w⟩, hz, hf⟩ := mapM_get ok hb
    rw [List.getElem?_zip_eq_some] at hz
    cases hc.symm.trans hz.1
    cases sized.symm.trans hz.2
    simp only [List.map_nil, Option.map_eq_some_iff] at hf
    obtain ⟨a, ha, rfl⟩ := hf
    exact ⟨⟨rfl, trivial⟩, by simp [toks, payload_tokens ha]⟩

/-! ## The ledger -/

/-- One finished access: `entry_get` and its `entry_finalize`. -/
structure Access where
  /-- The key. -/
  key : Felt
  /-- What the read returned. -/
  previous : Felt
  /-- What was written. -/
  value : Felt

/-- Where a dictionary is in its life. -/
inductive Status where
  /-- Between accesses. -/
  | idle
  /-- Between `entry_get`, with this key and result, and `entry_finalize`. -/
  | inside (key previous : Felt)
  /-- Finished by this squash. -/
  | done (squash : Nat)

/-- What happened to one dictionary. -/
structure Dict where
  /-- The pointer `felt252_dict_new` returned. -/
  start : Felt
  /-- The finished accesses, in order. -/
  log : List Access
  /-- Its status. -/
  status : Status

/-- The pointer after `n` records. -/
def Dict.at (d : Dict) (n : Nat) : Felt := d.start + Felt.ofNat' (n * 3)

/-- The pointer a dictionary is held by. -/
def Dict.tokens (d : Dict) : List Token :=
  match d.status with
  | .idle => [(.dict, d.at d.log.length)]
  | .inside .. => [(.entry, d.at (d.log.length + 1))]
  | .done _ => []

/-- What happened to the arena and to every dictionary. -/
structure Ledger where
  /-- The arena pointer. -/
  arena : Felt
  /-- The dictionaries, in the order they were made. -/
  dicts : List Dict
  /-- The arena pointer and the dictionary pointer of each squash. -/
  ends : List (Felt × Felt)

/-- Every pointer the program holds. -/
def Ledger.tokens (L : Ledger) : List Token := (.arena, L.arena) :: L.dicts.flatMap Dict.tokens

/-- A libfunc, as the ledger sees it. -/
inductive Op where
  /-- Not a dictionary operation. -/
  | move (m : Move)
  /-- `felt252_dict_new`. -/
  | new
  /-- `felt252_dict_entry_get`. -/
  | get
  /-- `felt252_dict_entry_finalize`. -/
  | finalize
  /-- `felt252_dict_squash`. -/
  | squash
  deriving DecidableEq, Repr

/-- What the relation of a libfunc must say for its `Op`. -/
def Op.Meaning (H : Heap) : Op → Nat → List Value → List Value → Prop
  | .move m => m.Meaning
  | .new => (dictNew H).rel
  | .get => (dictGet H).rel
  | .finalize => (dictFinalize H).rel
  | .squash => (dictSquash H).rel

/-- The output slots of each branch. -/
def Op.outs (op : Op) (ins : List Slot) (widths : List (List Nat)) : Option (List (List Slot)) :=
  match op with
  | .move m => m.outs ins widths
  | .new => if ins = [(1, .cell .arena)] then some [[(1, .cell .arena), (1, .cell .dict)]] else none
  | .get => if ins = [(1, .cell .dict), (1, .plain)] then some [[(1, .cell .entry), (1, .plain)]] else none
  | .finalize => if ins = [(1, .cell .entry), (1, .plain)] then some [[(1, .cell .dict)]] else none
  | .squash => if ins = [(1, .plain), (1, .plain), (1, .cell .arena), (1, .cell .dict)] then
      some [[(1, .plain), (1, .plain), (1, .cell .arena), (2, .plain)]] else none

/-- One invocation applied to the ledger. -/
inductive Step (H : Heap) : Op → List Value → List Value → Ledger → Ledger → Prop where
  /-- Not a dictionary operation. -/
  | move {m : Move} {vals outs : List Value} {L : Ledger} : Step H (.move m) vals outs L L
  /-- A new dictionary, from the arena pointer the program holds. -/
  | new {L : Ledger} {start : Felt} : (dictNew H).rel 0 [[L.arena]] [[L.arena + Felt.ofNat' 3], [start]] →
      Step H .new [[L.arena]] [[L.arena + Felt.ofNat' 3], [start]] L
        { L with arena := L.arena + Felt.ofNat' 3, dicts := L.dicts ++ [⟨start, [], .idle⟩] }
  /-- A read of dictionary `d`, at its own pointer. -/
  | get {L : Ledger} {d : Nat} {D : Dict} {key previous : Felt} :
      L.dicts[d]? = some D → D.status = .idle →
      (dictGet H).rel 0 [[D.at D.log.length], [key]] [[D.at (D.log.length + 1)], [previous]] →
      Step H .get [[D.at D.log.length], [key]] [[D.at (D.log.length + 1)], [previous]] L
        { L with dicts := L.dicts.set d { D with status := .inside key previous } }
  /-- The write that ends the open access of dictionary `d`. -/
  | finalize {L : Ledger} {d : Nat} {D : Dict} {key previous value : Felt} :
      L.dicts[d]? = some D → D.status = .inside key previous →
      (dictFinalize H).rel 0 [[D.at (D.log.length + 1)], [value]] [[D.at (D.log.length + 1)]] →
      Step H .finalize [[D.at (D.log.length + 1)], [value]] [[D.at (D.log.length + 1)]] L
        { L with dicts := L.dicts.set d ⟨D.start, D.log ++ [⟨key, previous, value⟩], .idle⟩ }
  /-- The squash of dictionary `d`, at its own pointer. -/
  | squash {L : Ledger} {d : Nat} {D : Dict} {rc gas rc' gas' q out stop : Felt} :
      L.dicts[d]? = some D → D.status = .idle →
      (dictSquash H).rel 0 [[rc], [gas], [L.arena], [D.at D.log.length]] [[rc'], [gas'], [q], [out, stop]] →
      Step H .squash [[rc], [gas], [L.arena], [D.at D.log.length]] [[rc'], [gas'], [q], [out, stop]] L
        ⟨q, L.dicts.set d { D with status := .done L.ends.length }, L.ends ++ [(L.arena, D.at D.log.length)]⟩

/-- A list of invocations applied to the ledger. `op` names the libfunc of each statement. -/
inductive Track (op : Nat → Option Op) (H : Heap) : List Call → Ledger → Ledger → Prop where
  /-- Nothing happened. -/
  | nil {L : Ledger} : Track op H [] L L
  /-- One invocation, then the rest. -/
  | cons {e : Call} {es : List Call} {o : Op} {L M N : Ledger} : op e.site = some o →
      Step H o e.ins e.outs L M → Track op H es M N → Track op H (e :: es) L N

theorem Track.append {op : Nat → Option Op} {H : Heap} {es fs : List Call} {L M N : Ledger}
    (h : Track op H es L M) (g : Track op H fs M N) : Track op H (es ++ fs) L N := by
  induction h with
  | nil => exact g
  | cons ho st _ ih => exact .cons ho st (ih g)

private theorem focus : ∀ {ds : List Dict} {d : Nat} {D : Dict}, ds[d]? = some D →
    ∃ rest, (ds.flatMap Dict.tokens).Perm (D.tokens ++ rest) ∧
      ∀ E, ((ds.set d E).flatMap Dict.tokens).Perm (E.tokens ++ rest)
  | [], _, _, h => by simp at h
  | C :: ds, 0, D, h => by
    cases h
    exact ⟨ds.flatMap Dict.tokens, by simp, fun E => by simp⟩
  | C :: ds, d + 1, D, h => by
    obtain ⟨rest, one, all⟩ := focus (ds := ds) (d := d) (by simpa using h)
    have swap : ∀ xs, (C.tokens ++ (xs ++ rest)).Perm (xs ++ (C.tokens ++ rest)) := fun xs => by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right rest
    refine ⟨C.tokens ++ rest, ?_, fun E => ?_⟩
    · exact (one.append_left C.tokens).trans (swap _)
    · exact ((all E).append_left C.tokens).trans (swap _)

private theorem dict_token {d : Dict} {k : Kind} {p : Felt} (h : (k, p) ∈ d.tokens) :
    d.tokens = [(k, p)] ∧ (k = .dict ∧ d.status = .idle ∧ p = d.at d.log.length ∨
      k = .entry ∧ (∃ key prev, d.status = .inside key prev) ∧ p = d.at (d.log.length + 1)) := by
  obtain ⟨start, log, status⟩ := d
  cases status <;> simp_all [Dict.tokens]

/-- The dictionary a pointer in the ledger belongs to. -/
private theorem find {L : Ledger} {k : Kind} {p : Felt} (ne : k ≠ .arena) (h : (k, p) ∈ L.tokens) :
    ∃ (d : Nat) (D : Dict), L.dicts[d]? = some D ∧ (k, p) ∈ D.tokens := by
  simp only [Ledger.tokens, List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at h
  rcases h with ⟨e, -⟩ | ⟨D, hD, hp⟩
  · exact absurd e ne
  · obtain ⟨d, hd⟩ := List.getElem?_of_mem hD
    exact ⟨d, D, hd, hp⟩

private theorem arena_token {L : Ledger} {p : Felt} (h : (Kind.arena, p) ∈ L.tokens) : p = L.arena := by
  simp only [Ledger.tokens, List.mem_cons, Prod.mk.injEq, true_and, List.mem_flatMap] at h
  rcases h with e | ⟨D, _, hp⟩
  · exact e
  · obtain ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩ := dict_token hp <;> cases e

private theorem at_next (D : Dict) (n : Nat) : D.at n + Felt.ofNat' 3 = D.at (n + 1) := by
  unfold Dict.at
  have : Felt.ofNat' ((n + 1) * 3) = Felt.ofNat' (n * 3) + Felt.ofNat' 3 := by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.add_mod]
    congr 1; omega
  rw [this]; grind

/-- **Every invocation acts on the ledger**, on the dictionary whose pointer it
was given, and the program holds the ledger's pointers afterwards. -/
theorem Op.step {H : Heap} {op : Op} {ins sl : List Slot} {widths : List (List Nat)} {O : List (List Slot)}
    {b : Nat} {vals outs : List Value} {L : Ledger} {R : List Token} (ok : op.outs ins widths = some O)
    (hb : O[b]? = some sl) (mean : op.Meaning H b vals outs) (fit : Fits ins vals)
    (sized : widths[b]? = some (outs.map List.length)) (held : (toks ins vals ++ R).Perm L.tokens) :
    ∃ M, Step H op vals outs L M ∧ Fits sl outs ∧ (toks sl outs ++ R).Perm M.tokens := by
  cases op with
  | move m =>
    obtain ⟨fit', same⟩ := Move.sound ok hb mean fit sized
    exact ⟨L, .move, fit', by rw [same]; exact held⟩
  | new =>
    simp only [Op.outs] at ok
    split at ok <;> cases ok
    next e =>
    subst e
    obtain ⟨rfl, p, a, info, count, closed, start, rfl, rest⟩ := id mean
    obtain ⟨-, -, rfl⟩ := id rest
    cases hb
    simp only [toks, Shape.tokens, List.append_nil, List.singleton_append] at held ⊢
    cases arena_token (held.subset List.mem_cons_self)
    refine ⟨_, .new mean, ⟨rfl, rfl, trivial⟩, ?_⟩
    have tail := (List.perm_cons _).mp held
    simp only [Ledger.tokens, List.flatMap_append]
    refine .cons _ ?_
    refine .trans ?_ List.perm_append_comm
    simpa [Dict.tokens, Dict.at, show Felt.ofNat' 0 = 0 from rfl, Fin.add_zero] using tail
  | get =>
    simp only [Op.outs] at ok
    split at ok <;> cases ok
    next e =>
    subst e
    obtain ⟨rfl, p, key, a, previous, rfl, -, -, rfl⟩ := id mean
    cases hb
    simp only [toks, Shape.tokens, List.append_nil, List.singleton_append] at held ⊢
    obtain ⟨d, D, hd, hp⟩ := find (by decide) (held.subset List.mem_cons_self)
    obtain ⟨own, ⟨-, idle, rfl⟩ | ⟨e, -⟩⟩ := dict_token hp
    · obtain ⟨rest, one, all⟩ := focus hd
      rw [at_next] at mean ⊢
      refine ⟨_, .get hd idle mean, ⟨rfl, rfl, trivial⟩, ?_⟩
      rw [own] at one
      have tail := held.trans ((one.cons _).trans (.swap _ _ _))
      have tail := (List.perm_cons _).mp tail
      refine .trans ?_ ((all _).cons _).symm
      simp only [Dict.tokens, List.singleton_append]
      exact (tail.cons _).trans (.swap ..)
    · cases e
  | finalize =>
    simp only [Op.outs] at ok
    split at ok <;> cases ok
    next e =>
    subst e
    obtain ⟨rfl, p, value, a, rfl, -, -, rfl⟩ := id mean
    cases hb
    simp only [toks, Shape.tokens, List.append_nil, List.singleton_append] at held ⊢
    obtain ⟨d, D, hd, hp⟩ := find (by decide) (held.subset List.mem_cons_self)
    obtain ⟨own, ⟨e, -⟩ | ⟨-, ⟨key, previous, inside⟩, rfl⟩⟩ := dict_token hp
    · cases e
    · obtain ⟨rest, one, all⟩ := focus hd
      refine ⟨_, .finalize hd inside mean, ⟨rfl, trivial⟩, ?_⟩
      rw [own] at one
      have tail := held.trans ((one.cons _).trans (.swap _ _ _))
      have tail := (List.perm_cons _).mp tail
      refine .trans ?_ ((all _).cons _).symm
      simp only [Dict.tokens, List.singleton_append, List.length_append, List.length_singleton]
      exact (tail.cons _).trans (.swap ..)
  | squash =>
    simp only [Op.outs] at ok
    split at ok <;> cases ok
    next e =>
    subst e
    obtain ⟨rfl, rc, gas, p, last, rc', gas', q, out, stop, u, rfl, rfl, -⟩ := id mean
    cases hb
    simp only [toks, Shape.tokens, List.append_nil, List.singleton_append, List.nil_append] at held ⊢
    cases arena_token (held.subset List.mem_cons_self)
    have held := (List.perm_cons _).mp held
    have mem : (Kind.dict, last) ∈ L.tokens := List.mem_cons_of_mem _ (held.subset List.mem_cons_self)
    obtain ⟨d, D, hd, hp⟩ := find (by decide) mem
    obtain ⟨own, ⟨-, idle, rfl⟩ | ⟨e, -⟩⟩ := dict_token hp
    · obtain ⟨rest, one, all⟩ := focus hd
      refine ⟨_, .squash hd idle mean, ⟨rfl, rfl, rfl, rfl, trivial⟩, ?_⟩
      have tail := (List.perm_cons _).mp (held.trans (by rw [own] at one; exact one))
      refine .cons _ (tail.trans ?_)
      simpa [Dict.tokens] using (all { D with status := .done L.ends.length }).symm
    · cases e

/-! ## The check -/

/-- A proposed analysis of a program. Nothing about it is trusted. -/
structure Plan where
  /-- The operation of each invocation. -/
  op : Nat → Option Op
  /-- The widths of the outputs of each branch of each invocation. -/
  widths : Nat → List (List Nat)
  /-- The live variables at each statement. `none` where the analysis makes no claim. -/
  ctx : Nat → Option (Env Slot)
  /-- What the function around each statement returns. -/
  ret : Nat → List Slot

/-- The live variables `c` are those claimed at statement `i`, once each, in a function returning `r`. -/
def Plan.lands (F : Plan) (c : Env Slot) (i : Nat) (r : List Slot) : Bool :=
  match F.ctx i with
  | some c' => c.isPerm c' && decide (List.map Prod.fst c').Nodup && F.ret i == r
  | none => false

/-- The check of one statement with live variables `c`. -/
def Plan.stmtOk (F : Plan) (i : Nat) (c : Env Slot) : PStmt → Bool
  | .ret args => args.length == (F.ret i).length && c.isPerm (args.zip (F.ret i))
  | .invoke _ args brs =>
    match c.get args, F.op i with
    | some ins, some op =>
      match op.outs ins (F.widths i) with
      | some O => decide args.Nodup && O.length == brs.length && (O.zip brs).all fun (sl, t, xs) =>
          sl.length == xs.length && F.lands (c.drop args ++ xs.zip sl) t (F.ret i)
      | none => false
    | _, _ => false
  | .call entry ps args xs =>
    match c.get args with
    | some ins => decide args.Nodup && ps.length == ins.length && F.lands (ps.zip ins) entry (F.ret entry) &&
        xs.length == (F.ret entry).length && F.lands (c.drop args ++ xs.zip (F.ret entry)) (i + 1) (F.ret i)
    | none => false

/-- Every statement with a claim passes. -/
def Plan.Ok (F : Plan) (P : Nat → Option PStmt) : Prop :=
  ∀ i c s, F.ctx i = some c → P i = some s → F.stmtOk i c s = true

/-- The relations of the program mean what `op` and `widths` say. -/
def Plan.Sound (F : Plan) (P : Nat → Option PStmt) (H : RunContext) : Prop :=
  ∀ i sem args brs op, P i = some (.invoke sem args brs) → F.op i = some op →
    ∀ b vals outs, (sem H).rel b vals outs →
      op.Meaning H.heap b vals outs ∧ (F.widths i)[b]? = some (outs.map List.length)

/-! ## Environments -/

/-- The live variables have values of their widths. -/
def Holds (c : Env Slot) (V : Env Value) : Prop :=
  ∀ e ∈ c, ∃ v, V.find? e.1 = some v ∧ v.length = e.2.1

/-- The tokens of the live variables. -/
def ctoks (c : Env Slot) (V : Env Value) : List Token :=
  c.flatMap fun e => e.2.2.tokens ((V.find? e.1).getD [])

theorem Holds.perm {c d : Env Slot} {V : Env Value} (h : Holds c V) (p : c.Perm d) : Holds d V :=
  fun e he => h e (p.symm.subset he)

theorem ctoks_congr {c : Env Slot} {V W : Env Value} (h : ∀ e ∈ c, V.find? e.1 = W.find? e.1) :
    ctoks c V = ctoks c W := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [ctoks, List.flatMap_cons] at ih ⊢
    rw [h e List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem _ he)]

private theorem mem_of_find {α : Type} {c : Env α} {x : Nat} {a : α} (h : c.find? x = some a) : (x, a) ∈ c :=
  Env.mem_of_find? h

private theorem get_cons {α : Type} {c : Env α} {x : Nat} {xs : List Nat} {as : List α}
    (h : c.get (x :: xs) = some as) : ∃ a bs, as = a :: bs ∧ c.find? x = some a ∧ c.get xs = some bs := by
  simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, bs, hb, rfl⟩ := h
  exact ⟨a, bs, rfl, ha, hb⟩

private theorem take_one {x : Nat} {s : Slot} {xs : List Nat} (nin : x ∉ xs) : ∀ {c : Env Slot},
    (List.map Prod.fst c).Nodup → c.find? x = some s → (c.drop xs).Perm ((x, s) :: c.drop (x :: xs))
  | [], _, h => by cases h
  | (y, t) :: c, nd, h => by
    have nd := List.nodup_cons.mp nd
    simp only [Env.find?] at h
    split at h
    · next eq =>
      cases h; subst eq
      have gone : Env.drop c (x :: xs) = Env.drop c xs := by
        refine List.filter_congr fun f hf => ?_
        have : f.1 ≠ x := fun e => nd.1 (List.mem_map.mpr ⟨f, hf, e⟩)
        simp [this]
      have keep : (Env.drop ((x, s) :: c) xs) = (x, s) :: Env.drop c xs := by simp [Env.drop, nin]
      have cut : Env.drop ((x, s) :: c) (x :: xs) = Env.drop c (x :: xs) := by simp [Env.drop]
      rw [keep, cut, gone]
    · next ne =>
      have ih := take_one nin nd.2 h
      by_cases hy : y ∈ xs
      · have a : Env.drop ((y, t) :: c) xs = Env.drop c xs := by simp [Env.drop, hy]
        have b : Env.drop ((y, t) :: c) (x :: xs) = Env.drop c (x :: xs) := by simp [Env.drop, hy]
        rw [a, b]; exact ih
      · have a : Env.drop ((y, t) :: c) xs = (y, t) :: Env.drop c xs := by simp [Env.drop, hy]
        have b : Env.drop ((y, t) :: c) (x :: xs) = (y, t) :: Env.drop c (x :: xs) := by
          simp [Env.drop, hy, Ne.symm ne]
        rw [a, b]; exact (ih.cons _).trans (.swap ..)

/-- Taking variables out of the context. -/
private theorem take_perm {c : Env Slot} (nd : (List.map Prod.fst c).Nodup) : ∀ {xs : List Nat} {ss : List Slot},
    xs.Nodup → c.get xs = some ss → c.Perm (xs.zip ss ++ c.drop xs)
  | [], ss, _, h => by
    cases h
    have : Env.drop c [] = c := List.filter_eq_self.mpr fun _ _ => rfl
    rw [this]; exact .refl _
  | x :: xs, ss, nx, h => by
    obtain ⟨s, ss, rfl, hs, h⟩ := get_cons h
    obtain ⟨nin, nx⟩ := List.nodup_cons.mp nx
    refine (take_perm nd nx h).trans ?_
    simp only [List.zip_cons_cons, List.cons_append]
    exact (List.Perm.append_left _ (take_one nin nd hs)).trans List.perm_middle

private theorem get_tokens {V : Env Value} : ∀ {xs : List Nat} {ss : List Slot} {vs : List Value},
    xs.length = ss.length → Holds (xs.zip ss) V → V.get xs = some vs →
      Fits ss vs ∧ ctoks (xs.zip ss) V = toks ss vs
  | [], [], vs, _, _, h => by cases h; exact ⟨trivial, rfl⟩
  | x :: xs, s :: ss, vs, len, held, h => by
    obtain ⟨v, vs, rfl, hv, h⟩ := get_cons h
    obtain ⟨w, hw, wide⟩ := held (x, s) (by simp)
    cases hv.symm.trans hw
    obtain ⟨fit, eq⟩ := get_tokens (ss := ss) (by simpa using len)
      (fun e he => held e (by simp [he])) h
    refine ⟨⟨wide, fit⟩, ?_⟩
    simp only [ctoks, List.zip_cons_cons, List.flatMap_cons, toks] at eq ⊢
    rw [hv, eq]; rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h

private theorem get_length {α : Type} {c : Env α} {xs : List Nat} {as : List α} (h : c.get xs = some as) :
    as.length = xs.length := mapM_length h

private theorem setAll_other {V : Env Value} {x : Nat} : ∀ {xs : List Nat} {vs : List Value}, x ∉ xs →
    (V.setAll xs vs).find? x = V.find? x := by
  intro xs
  induction xs generalizing V with
  | nil => intro vs _; cases vs <;> rfl
  | cons y ys ih =>
    intro vs h
    simp only [List.mem_cons, not_or] at h
    cases vs with
    | nil => rfl
    | cons v vs => rw [Env.setAll, ih h.2, Env.find?_set, ite_eq_right h.1]

private theorem setAll_get {V : Env Value} : ∀ {xs : List Nat} {vs : List Value}, xs.Nodup →
    xs.length = vs.length → (V.setAll xs vs).get xs = some vs := by
  intro xs
  induction xs generalizing V with
  | nil => intro vs _ h; cases vs with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih =>
    intro vs nd h
    obtain ⟨nin, nd⟩ := List.nodup_cons.mp nd
    cases vs with
    | nil => simp at h
    | cons v vs =>
      have rest := ih (V := V.set x v) nd (by simpa using h)
      simp only [Env.get] at rest
      simp [Env.get, Env.setAll, setAll_other nin, Env.find?_set, rest]

private theorem holds_zip {V : Env Value} : ∀ {xs : List Nat} {ss : List Slot} {vs : List Value},
    V.get xs = some vs → Fits ss vs → Holds (xs.zip ss) V
  | [], _, _, _, _ => by intro e he; simp at he
  | _ :: _, [], _, _, _ => by intro e he; simp at he
  | x :: xs, s :: ss, vs, h, fit => by
    obtain ⟨v, vs, rfl, hv, h⟩ := get_cons h
    intro e he
    simp only [List.zip_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨v, hv, fit.1⟩
    · exact holds_zip h fit.2 e he

/-- The context at a function's entry. -/
theorem entry_ctx {ps : List Nat} {ss : List Slot} {vals : List Value} (nd : ps.Nodup)
    (len : ps.length = ss.length) (fit : Fits ss vals) : Holds (ps.zip ss) (Env.ofList ps vals) ∧
      ctoks (ps.zip ss) (Env.ofList ps vals) = toks ss vals := by
  have got : (Env.ofList ps vals).get ps = some vals := setAll_get nd (by rw [fit.length]; exact len)
  exact ⟨holds_zip got fit, (get_tokens len (holds_zip got fit) got).2⟩

/-- The context after an invocation or a call. -/
private theorem next_ctx {c : Env Slot} {V : Env Value} {args xs : List Nat} {sl : List Slot} {outs : List Value}
    (held : Holds c V) (fit : Fits sl outs) (len : sl.length = xs.length)
    (nd : (List.map Prod.fst (c.drop args ++ xs.zip sl)).Nodup) :
    Holds (c.drop args ++ xs.zip sl) ((V.drop args).setAll xs outs) ∧
      ctoks (c.drop args ++ xs.zip sl) ((V.drop args).setAll xs outs) = ctoks (c.drop args) V ++ toks sl outs := by
  rw [List.map_append, show (xs.zip sl).map Prod.fst = xs by
    rw [List.map_fst_zip]; omega, List.nodup_append] at nd
  obtain ⟨-, nx, apart⟩ := nd
  have got := setAll_get (V := V.drop args) nx (by rw [fit.length]; omega : xs.length = outs.length)
  have rest : ∀ e ∈ c.drop args, V.find? e.1 = ((V.drop args).setAll xs outs).find? e.1 := by
    intro e he
    have hx : e.1 ∉ xs := fun h => apart e.1 (List.mem_map_of_mem he) e.1 h rfl
    have ha : args.contains e.1 = false := by
      have := (List.mem_filter.mp he).2
      simpa using this
    rw [setAll_other hx, Env.find?_drop, ha]; rfl
  have hz := holds_zip got fit
  constructor
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [← rest e he]; exact held e ((List.mem_filter.mp he).1)
    · exact hz e he
  · show List.flatMap _ _ = _
    rw [List.flatMap_append]
    exact congr (congrArg _ (ctoks_congr rest).symm) (get_tokens len.symm hz got).2

theorem Plan.lands_ok {F : Plan} {c : Env Slot} {i : Nat} {r : List Slot} (h : F.lands c i r = true) :
    ∃ c', F.ctx i = some c' ∧ c.Perm c' ∧ (List.map Prod.fst c').Nodup ∧ F.ret i = r := by
  unfold Plan.lands at h
  split at h
  · next c' hc =>
    simp only [Bool.and_eq_true, List.isPerm_iff, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨c', hc, h.1.1, h.1.2, h.2⟩
  · cases h

theorem ctoks_perm {c d : Env Slot} {V : Env Value} (h : c.Perm d) : (ctoks c V).Perm (ctoks d V) :=
  h.flatMap_right _

/-- **A checked program keeps its dictionaries apart.** Every returning
execution applies its invocations to the ledger, and the pointers it returns
are what is left. `R` are the pointers held by the callers. -/
theorem Plan.track {F : Plan} {P : Nat → Option PStmt} {H : RunContext} (ok : F.Ok P) (sound : F.Sound P H)
    {i : Nat} {V : Env Value} {vs : List Value} {es : List Call} (run : Traced P H i V vs es) :
    ∀ c, F.ctx i = some c → (List.map Prod.fst c).Nodup → Holds c V → ∀ L R, (ctoks c V ++ R).Perm L.tokens →
      ∃ M, Track F.op H.heap es L M ∧ Fits (F.ret i) vs ∧ (toks (F.ret i) vs ++ R).Perm M.tokens := by
  induction run with
  | @ret i V args vs hp hv =>
    intro c hc nd held L R own
    have chk := ok i c _ hc hp
    simp only [Plan.stmtOk, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff] at chk
    obtain ⟨fit, eq⟩ := get_tokens chk.1 (held.perm chk.2) hv
    exact ⟨L, .nil, fit, by rw [← eq]; exact ((ctoks_perm chk.2).symm.append_right R).trans own⟩
  | @invoke i V sem args brs b vals outs t xs vs es hp hv rel hb len _ ih =>
    intro c hc nd held L R own
    have chk := ok i c _ hc hp
    simp only [Plan.stmtOk] at chk
    split at chk <;> try contradiction
    next ins op hins hop =>
    split at chk <;> try contradiction
    next O hO =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at chk
    obtain ⟨⟨na, lenO⟩, all⟩ := chk
    obtain ⟨sl, hsl⟩ : ∃ sl, O[b]? = some sl := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have here := all (sl, t, xs) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hsl, hb⟩))
    obtain ⟨lens, land⟩ := here
    obtain ⟨mean, sized⟩ := sound i sem args brs op hp hop b vals outs rel
    have cut := take_perm nd na hins
    have held' := held.perm cut
    obtain ⟨fit, eq⟩ := get_tokens (get_length hins).symm (fun e he => held' e (List.mem_append_left _ he)) hv
    have own' : (toks ins vals ++ (ctoks (c.drop args) V ++ R)).Perm L.tokens := by
      rw [← eq, ← List.append_assoc]
      refine .trans (.append_right R ?_) own
      have := (ctoks_perm (V := V) cut).symm
      simpa only [ctoks, List.flatMap_append] using this
    obtain ⟨M, st, fit', own''⟩ := Op.step hO hsl mean fit sized own'
    obtain ⟨c', hc', perm, nd', hr⟩ := Plan.lands_ok land
    obtain ⟨hh, ht⟩ := next_ctx held fit' lens ((perm.map Prod.fst).nodup_iff.mpr nd')
    obtain ⟨N, tr, fin, left⟩ := ih c' hc' nd' (hh.perm perm) M R (by
      refine .trans (.append_right R (ctoks_perm perm).symm) ?_
      rw [ht]
      refine .trans ?_ own''
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right R)
    rw [hr] at fin left
    exact ⟨N, .cons hop st tr, fin, left⟩
  | @call i V entry ps args xs vals rets vs es₁ es₂ hp hv _ len _ ih₁ ih₂ =>
    intro c hc nd held L R own
    have chk := ok i c _ hc hp
    simp only [Plan.stmtOk] at chk
    split at chk <;> try contradiction
    next ins hins =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at chk
    obtain ⟨⟨⟨⟨na, lenp⟩, landIn⟩, lenx⟩, landOut⟩ := chk
    have cut := take_perm nd na hins
    have held' := held.perm cut
    obtain ⟨fit, eq⟩ := get_tokens (get_length hins).symm (fun e he => held' e (List.mem_append_left _ he)) hv
    obtain ⟨c₁, hc₁, perm₁, nd₁, -⟩ := Plan.lands_ok landIn
    have np : ps.Nodup := by
      have := (perm₁.map Prod.fst).nodup_iff.mpr nd₁
      rwa [List.map_fst_zip (by omega)] at this
    have got : (Env.ofList ps vals).get ps = some vals := setAll_get np (by rw [fit.length]; exact lenp)
    have hz := holds_zip got fit
    obtain ⟨M, tr₁, fit₁, own₁⟩ := ih₁ c₁ hc₁ nd₁ (hz.perm perm₁) L (ctoks (c.drop args) V ++ R) (by
      refine .trans (.append_right _ (ctoks_perm perm₁).symm) ?_
      rw [(get_tokens lenp hz got).2, ← eq, ← List.append_assoc]
      refine .trans (.append_right R ?_) own
      have := (ctoks_perm (V := V) cut).symm
      simpa only [ctoks, List.flatMap_append] using this)
    obtain ⟨c₂, hc₂, perm₂, nd₂, hr⟩ := Plan.lands_ok landOut
    obtain ⟨hh, ht⟩ := next_ctx held fit₁ lenx.symm ((perm₂.map Prod.fst).nodup_iff.mpr nd₂)
    obtain ⟨N, tr₂, fin, left⟩ := ih₂ c₂ hc₂ nd₂ (hh.perm perm₂) M R (by
      refine .trans (.append_right R (ctoks_perm perm₂).symm) ?_
      rw [ht]
      refine .trans ?_ own₁
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right R)
    rw [hr] at fin left
    exact ⟨N, tr₁.append tr₂, fin, left⟩

end HairyCairoSpec.Refine.DictFlow
