import HairyCairoSpec.Cairo.Laws
import HairyCairoSpec.Starknet.Reader

/-!
# Entry points as requests to a host

The core language of `Core.lean` has no system calls. An entry point of a contract is an `Act`: pure
expressions of that language, and between them requests to the host. `Act.Shows` says which trace of
requests and replies an entry point can have and how it ends. The trace is that of
docs/spec/26-starknet-host.md, so it can be compared with the trace of compiled code event by event.

A value from outside is read cell by cell. There is one input at a time: first the calldata, and after
a system call its result. `take` reads the next cell as a typed value, and panics if that fails.

The source does not fix gas. `Shows` allows any gas in a request and in a reply, and an entry point
that ran out of gas is not among its endings. Trusted specification, except for the theorems; see
docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoSpec.Contract

open HairyCairoSpec.Cairo hiding Reply
open HairyCairoSpec.EndToEnd (Request Reply Answer Event Trace)
open HairyCairoSpec.Sierra (SystemCall)

/-! ## Cells -/

/-- The types that stand in one cell of calldata, of storage and of an event. `Serde`, `Store` and `Event`
of the corelib write each of them in the same way. -/
inductive Kind where
  /-- `felt252`. -/
  | felt
  /-- An integer. -/
  | int (t : IntTy)
  /-- `bool`. Every cell but zero is read as `true`. -/
  | bool
  /-- `ContractAddress`: a struct with one felt below `2 ^ 251`. -/
  | address
  deriving DecidableEq, Repr

/-- The type in the core. -/
def Kind.ty : Kind → Ty
  | .felt => .felt
  | .int t => .int t
  | .bool => .bool
  | .address => .tup [.felt]

/-- The value of a cell, if it is one. -/
def Kind.read : Kind → Felt → Option Val
  | .felt, x => some (.felt x)
  | .int t, x => (t.ofFelt x).map (.int t)
  | .bool, x => some (.bool (x ≠ 0))
  | .address, x => if x.val < 2 ^ 251 then some (.tup [.felt x]) else none

/-- The cell of a value. -/
def Kind.cell : Kind → Val → Option Felt
  | .felt, .felt x => some x
  | .int t, .int s z => if t = s then some (Felt.ofInt z) else none
  | .bool, .enm k _ => if k < 2 then some (Felt.ofNat' k) else none
  | .address, .tup [.felt x] => some x
  | _, _ => none

/-- A cell of a request or of a result. -/
inductive Arg where
  /-- A constant. -/
  | word (x : Felt)
  /-- The value at a place. -/
  | at (p : Place) (k : Kind)

/-- The cell in a frame. -/
def Arg.cell (env : List Val) : Arg → Option Felt
  | .word x => some x
  | .at p k => (p.read env).bind k.cell

/-- The cells in a frame. -/
def Arg.cells (env : List Val) : List Arg → Option (List Felt)
  | [] => some []
  | a :: as => do some ((← a.cell env) :: (← Arg.cells env as))

/-- The arguments of a request. Each one is a list of cells. -/
def Arg.groups (env : List Val) : List (List Arg) → Option (List (List Felt))
  | [] => some []
  | g :: gs => do some ((← Arg.cells env g) :: (← Arg.groups env gs))

/-! ## Actions -/

/-- What an entry point does. It has a frame of values, as in the core, and an input of cells. -/
inductive Act where
  /-- Read the next cell of the input into a new slot. Without a next cell, or if it is no value of the
  type, panic with `why`. -/
  | take (k : Kind) (why : Felt) (next : Act)
  /-- Panic with `why` if a cell of the input is left. -/
  | over (why : Felt) (next : Act)
  /-- Evaluate a pure expression into a new slot. A panic of it ends the run. -/
  | letE (e : Expr) (next : Act)
  /-- A system call. The cells of its result are the next input. If it fails, panic with the data of the
  host. -/
  | ask (op : SystemCall) (args : List (List Arg)) (next : Act)
  /-- Choose by the `bool` at a place. -/
  | test (p : Place) (yes no : Act)
  /-- Return these cells. -/
  | ret (out : List Arg)

/-- How the source of an entry point ends. -/
inductive Final where
  /-- A return with this data. -/
  | returned (data : List Felt)
  /-- A panic with this data. -/
  | panicked (data : List Felt)
  deriving DecidableEq, Repr

/-- The ending of chapter 19. -/
def Final.ending : Final → EndToEnd.Ending
  | .returned d => .returned d
  | .panicked d => .panicked d

/-- **What an entry point shows** from a frame `env` with the input `inp`: the exchanges with the host and
the ending. The host may reply anything that is a reply. -/
def Act.Shows (P : Program) : Act → List Val → List Felt → Trace Request Reply → Final → Prop
  | .take k why next, env, inp, t, r => match inp with
    | [] => t = [] ∧ r = .panicked [why]
    | x :: rest => match k.read x with
      | some v => next.Shows P (env ++ [v]) rest t r
      | none => t = [] ∧ r = .panicked [why]
  | .over why next, env, inp, t, r => match inp with
    | [] => next.Shows P env [] t r
    | _ :: _ => t = [] ∧ r = .panicked [why]
  | .letE e next, env, inp, t, r => match den P none e ⟨env, 0⟩ with
    | .ok o s => ∃ v, o.force s.env = some v ∧ next.Shows P (s.env ++ [v]) inp t r
    | .halt (.panic d) _ => t = [] ∧ r = .panicked d
    | _ => False
  | .ask op args next, env, _, t, r => ∃ cells gas left answer rest, Arg.groups env args = some cells ∧
      t = ⟨⟨Felt.ofInt op.selector, gas, cells⟩, ⟨left, answer⟩⟩ :: rest ∧ match answer with
        | .done data => next.Shows P env data.flatten rest r
        | .failed reason => rest = [] ∧ r = .panicked reason
        | .garbled => False
  | .test p yes no, env, inp, t, r => match p.read env with
    | some (.enm 1 _) => yes.Shows P env inp t r
    | some (.enm 0 _) => no.Shows P env inp t r
    | _ => False
  | .ret out, env, _, t, r => ∃ cells, Arg.cells env out = some cells ∧ t = [] ∧ r = .returned cells

/-! ## The host decides everything else -/

/-- The same call: the selector and the arguments. The gas of a request may differ. -/
def Same (a b : Request) : Prop := a.selector = b.selector ∧ a.args = b.args

/-- Two traces with their endings agree up to the first reply that differs. -/
inductive Twin : Trace Request Reply → Final → Trace Request Reply → Final → Prop where
  /-- Both ended, and in the same way. -/
  | done {r : Final} : Twin [] r [] r
  /-- The same request got the same answer. -/
  | same {a b : Event Request Reply} {s t : Trace Request Reply} {q r : Final} : Same a.request b.request →
      a.response.answer = b.response.answer → Twin s q t r → Twin (a :: s) q (b :: t) r
  /-- The same request got another answer. From here on they may differ. -/
  | split {a b : Event Request Reply} {s t : Trace Request Reply} {q r : Final} : Same a.request b.request →
      a.response.answer ≠ b.response.answer → Twin (a :: s) q (b :: t) r

/-- **The source fixes every request and the ending.** Two runs with the same input make the same
requests in the same order until the host answers differently. If it never does, they end alike. -/
theorem Act.Shows.twin {P : Program} : ∀ {a : Act} {env : List Val} {inp : List Felt}
    {s t : Trace Request Reply} {q r : Final}, a.Shows P env inp s q → a.Shows P env inp t r → Twin s q t r
  | .take k why next, env, inp, s, t, q, r, h, h' => by
    unfold Shows at h h'
    split at h
    · obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'; exact .done
    · simp only at h'
      split at h
      · next e => simp only [e] at h'; exact h.twin h'
      · next e =>
        simp only [e] at h'
        obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'; exact .done
  | .over why next, env, inp, s, t, q, r, h, h' => by
    unfold Shows at h h'
    split at h
    · exact h.twin h'
    · obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'; exact .done
  | .letE e next, env, inp, s, t, q, r, h, h' => by
    unfold Shows at h h'
    split at h
    · next e =>
      simp only [e] at h'
      obtain ⟨v, f, h⟩ := h
      obtain ⟨v', f', h'⟩ := h'
      cases f.symm.trans f'
      exact h.twin h'
    · next e =>
      simp only [e] at h'
      obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'; exact .done
    · cases h
  | .ask op args next, env, inp, s, t, q, r, h, h' => by
    obtain ⟨cells, _, _, answer, _, c, rfl, h⟩ := h
    obtain ⟨cells', _, _, answer', _, c', rfl, h'⟩ := h'
    cases c.symm.trans c'
    by_cases same : answer = answer'
    · subst same
      refine .same ⟨rfl, rfl⟩ rfl ?_
      cases answer with
      | done => exact Shows.twin h h'
      | failed => obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'; exact .done
      | garbled => cases h
    · exact .split ⟨rfl, rfl⟩ same
  | .test p yes no, env, inp, s, t, q, r, h, h' => by
    unfold Shows at h h'
    split at h
    · next e => simp only [e] at h'; exact h.twin h'
    · next e => simp only [e] at h'; exact h.twin h'
    · cases h
  | .ret out, env, inp, s, t, q, r, h, h' => by
    obtain ⟨c, e, rfl, rfl⟩ := h
    obtain ⟨c', e', rfl, rfl⟩ := h'
    cases e.symm.trans e'
    exact .done

/-! ## Running it -/

/-- A host with a state. -/
abbrev Host (σ : Type) := σ → SystemCall → List (List Felt) → Answer × σ

/-- Runs an entry point against a host. `fuel` bounds the pure expressions. `none` means that the fuel was
too small or that no rule applies. All gas is written as 0. -/
def Act.run {σ : Type} (P : Program) (fuel : Nat) (host : Host σ) : Act → List Val → List Felt → σ →
    Option (Trace Request Reply × Final × σ)
  | .take k why next, env, inp, w => match inp with
    | [] => some ([], .panicked [why], w)
    | x :: rest => match k.read x with
      | some v => next.run P fuel host (env ++ [v]) rest w
      | none => some ([], .panicked [why], w)
  | .over why next, env, inp, w => match inp with
    | [] => next.run P fuel host env [] w
    | _ :: _ => some ([], .panicked [why], w)
  | .letE e next, env, inp, w => match eval P none fuel e ⟨env, 0⟩ with
    | .ok o s => match o.force s.env with
      | some v => next.run P fuel host (s.env ++ [v]) inp w
      | none => none
    | .halt (.panic d) _ => some ([], .panicked d, w)
    | _ => none
  | .ask op args next, env, _, w => match Arg.groups env args with
    | none => none
    | some cells =>
      let (answer, w) := host w op cells
      let event : Event Request Reply := ⟨⟨Felt.ofInt op.selector, 0, cells⟩, ⟨0, answer⟩⟩
      match answer with
      | .done data => (next.run P fuel host env data.flatten w).map fun (t, r, w) => (event :: t, r, w)
      | .failed reason => some ([event], .panicked reason, w)
      | .garbled => none
  | .test p yes no, env, inp, w => match p.read env with
    | some (.enm 1 _) => yes.run P fuel host env inp w
    | some (.enm 0 _) => no.run P fuel host env inp w
    | _ => none
  | .ret out, env, _, w => (Arg.cells env out).map fun cells => ([], .returned cells, w)

/-- **What the interpreter shows, the entry point shows.** -/
theorem Act.run_shows {σ : Type} {P : Program} {fuel : Nat} {host : Host σ} : ∀ {a : Act} {env : List Val}
    {inp : List Felt} {w w' : σ} {t : Trace Request Reply} {r : Final},
    a.run P fuel host env inp w = some (t, r, w') → a.Shows P env inp t r
  | .take k why next, env, inp, w, w', t, r, h => by
    unfold run at h
    unfold Shows
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · split at h
      · exact run_shows h
      · cases h; exact ⟨rfl, rfl⟩
  | .over why next, env, inp, w, w', t, r, h => by
    unfold run at h
    unfold Shows
    split at h
    · exact run_shows h
    · cases h; exact ⟨rfl, rfl⟩
  | .letE e next, env, inp, w, w', t, r, h => by
    unfold run at h
    unfold Shows
    split at h
    · next e =>
      rw [den_of_eval e nofun]
      split at h
      · next f => exact ⟨_, f, run_shows h⟩
      · cases h
    · next e => rw [den_of_eval e nofun]; cases h; exact ⟨rfl, rfl⟩
    · cases h
  | .ask op args next, env, inp, w, w', t, r, h => by
    unfold run at h
    split at h
    · cases h
    · next cells c =>
      simp only at h
      split at h
      · next data e =>
        obtain ⟨⟨t', r', w''⟩, more, same⟩ := Option.map_eq_some_iff.mp h
        cases same
        exact ⟨cells, 0, 0, _, t', c, rfl, by simp only [e]; exact run_shows more⟩
      · next reason e =>
        cases h
        exact ⟨cells, 0, 0, _, [], c, rfl, by simp only [e, true_and]⟩
      · cases h
  | .test p yes no, env, inp, w, w', t, r, h => by
    unfold run at h
    unfold Shows
    split at h
    · exact run_shows h
    · exact run_shows h
    · cases h
  | .ret out, env, inp, w, w', t, r, h => by
    obtain ⟨cells, e, same⟩ := Option.map_eq_some_iff.mp h
    cases same
    exact ⟨cells, e, rfl, rfl⟩

/-! ## Controls -/

private def read : SystemCall := ⟨"StorageRead", [1, 1], [1]⟩
private def write : SystemCall := ⟨"StorageWrite", [1, 1, 1], []⟩
private def cell (n : Nat) : Arg := .at ⟨n, []⟩ (.int u128)

/-- One cell of storage grows by the only argument. -/
private def grow : Act :=
  .take (.int u128) 1 (.over 2 (.ask read [[.word 0], [.word 5]] (.take (.int u128) 3
    (.letE (.prim (.ar .add u128) [.place ⟨1, []⟩, .place ⟨0, []⟩])
      (.ask write [[.word 0], [.word 5], [cell 2]] (.ret []))))))

/-- A host with one cell that forgets addresses. -/
private def one : Host Felt := fun w op args => match op.name, args with
  | "StorageRead", _ => (.done [[w]], w)
  | "StorageWrite", [_, _, [x]] => (.done [], x)
  | _, _ => (.garbled, w)

/-- It reads and then writes the sum. A cell too many, a missing cell and a stored word that is no `u128`
end with their own data, and only the last of them asks the host. -/
example : ((grow.run [] 9 one [] [7] 30).map fun (t, r, w) => (t.map (·.request.args), r, w)) =
      some ([[[0], [5]], [[0], [5], [37]]], .returned [], 37) ∧
    ((grow.run [] 9 one [] [7, 7] 30).map fun (t, r, w) => (t.length, r, w)) =
      some (0, .panicked [2], 30) ∧
    ((grow.run [] 9 one [] [] 30).map fun (t, r, w) => (t.length, r, w)) = some (0, .panicked [1], 30) ∧
    ((grow.run [] 9 one [] [7] (-1)).map fun (t, r, w) => (t.length, r, w)) =
      some (1, .panicked [3], -1) := by decide +kernel

/-- **The meaning excludes something.** From this source no run may leave out the write. -/
theorem write_needed {gas left : Nat} {r : Final} : ¬ grow.Shows [] [] [7]
    [⟨⟨Felt.ofInt read.selector, gas, [[0], [5]]⟩, ⟨left, .done [[30]]⟩⟩] r := by
  intro h
  have full : ((grow.run [] 9 one [] [7] 30).map fun (t, _, _) => t.length) = some 2 := by decide +kernel
  have first : ((grow.run [] 9 one [] [7] 30).map fun (t, _, _) => t.map fun e => e.response.answer) =
      some [.done [[30]], .done []] := by decide +kernel
  obtain ⟨⟨t, q, w⟩, run, len⟩ := Option.map_eq_some_iff.mp full
  rw [run] at first
  have w := h.twin (Act.run_shows run)
  simp only [Option.map_some, Option.some.injEq] at first
  match t, first, w with
  | [a, b], first, w =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at first
    cases w with
    | same _ _ w => cases w
    | split _ no => exact no first.1.symm

end HairyCairoSpec.Contract
