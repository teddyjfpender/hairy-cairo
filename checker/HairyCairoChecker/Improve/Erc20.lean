import HairyCairoChecker.Improve.Erc20Code

/-! # A property of a token, proved once

The class is `erc20__erc_20.contract_class.json` of the Cairo 2.22.0 release, an ERC-20 token without any protection.
`hc optimize --contract` changes the statements of its `transfer`. `Transferred` says what a call of `transfer` does,
and `transfer_paths` proves it on the statements of the **original** class. `transfer_kept` gives it for the CASM of any
class that `hc certify NEW --original OLD` accepts, and `transfer_both` for the CASM of the original and that of
the optimized class.

Who checks what:

* The kernel of Lean runs all paths of `transfer` on the literal `transferCode` and checks each of them
  (`transfer_checked`), and it checks every theorem here.
* Compiled or interpreted Lean, and not the kernel, checks the files: `accept` for each pair, and `Join.reads`, which
  compares the literal with the statements and declarations of the original. `make test-property` does both.
* `hc certify --original` checks that the selector of `transfer` leads to the same function in both classes.
-/

namespace HairyCairoChecker.Improve.Erc20

open HairyCairoChecker.V1 (Casm Cert Sierra)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Opt.Limbs (pack)
open HairyCairoSpec.Trust (AirFns)
open HairyCairoChecker.Improve.Paths

/-! ## The property -/

/-- `selector!("balances")`, the name of the storage variable. -/
def balances : Nat := 1065622543624526936256554561967983185612257046533136611876836524258158810564

/-- Where the contract keeps the low half of the balance of `who`. The high half is in the next cell. -/
def slot (F : AirFns) (who : Felt) : Felt := baseOf (hashOf F (Felt.ofNat' balances) who)

/-- Ask who calls, and in which block and transaction. -/
def info : SystemCall := ⟨"GetExecutionInfo", [], [1]⟩
/-- Read a storage cell. -/
def load : SystemCall := ⟨"StorageRead", [1, 1], [1]⟩
/-- Write a storage cell. -/
def store : SystemCall := ⟨"StorageWrite", [1, 1, 1], []⟩
/-- Emit an event. -/
def emit : SystemCall := ⟨"EmitEvent", [2, 2], []⟩

/-- The number that Starknet gets for a system call. -/
def code (op : SystemCall) : Felt := Felt.ofInt op.selector

/-- The low half of a 256-bit number. -/
def low (n : Nat) : Felt := Felt.ofNat' (n % 2 ^ 128)
/-- The high half. -/
def high (n : Nat) : Felt := Felt.ofNat' (n / 2 ^ 128)

/-- **What one call of `transfer(recipient, amount)` does.** The calldata starts at `first`. `caller` is the caller that
Starknet reports, and the balances are what Starknet answers when the contract reads them.

* `kinds`: it only asks for the execution info, reads and writes storage, and emits events. So it calls no other contract
  and does not replace its class.
* `writes`: it only writes to the two cells of the balance of the caller and the two of the recipient. This also holds
  for a call that panics later.
* `ending`: it panics, or it returns. If it returns, neither address is zero, the caller had enough, the new balance of
  the recipient fits in 256 bits, and these are all its requests: it takes `amount` from the caller, gives `amount` to
  the recipient, and emits one event. The property does not say what is in the event. -/
structure Transferred (F : AirFns) (R : RunContext) (decode : List Val → Ending) (first : Felt)
    (calls : List (Felt × List (List Felt) × Answer)) (ending : Ending) : Prop where
  /-- Only these system calls. -/
  kinds : ∀ e ∈ calls, e.1 ∈ [code info, code load, code store, code emit]
  /-- Only these storage cells. -/
  writes : let C : Scene := ⟨F, R.heap, first, first, calls.map (·.2.2)⟩
    ∀ e ∈ calls, e.1 = code store → ∃ cell value, e.2.1 = [[0], [cell], [value]] ∧
      cell ∈ [slot F (C.told 0 0 2), slot F (C.told 0 0 2) + 1, slot F (C.word 0), slot F (C.word 0) + 1]
  /-- A panic, or a transfer. -/
  ending : let C : Scene := ⟨F, R.heap, first, first, calls.map (·.2.2)⟩
    let caller := C.told 0 0 2
    let recipient := C.word 0
    let amount := pack (C.word 1).val (C.word 2).val
    let mine := pack (C.told 1 0 0).val (C.told 2 0 0).val
    let theirs := pack (C.told 5 0 0).val (C.told 6 0 0).val
    ∃ vs, ending = decode vs ∧ ((∃ data, vs.getLast? = some (.variant 1 data)) ∨
      (∃ data, vs.getLast? = some (.variant 0 data)) ∧
      caller ≠ 0 ∧ recipient ≠ 0 ∧ amount ≤ mine ∧ theirs + amount < 2 ^ 256 ∧
      ∃ event, calls.map (fun e => (e.1, e.2.1)) = [
        (code info, []),
        (code load, [[0], [slot F caller]]),
        (code load, [[0], [slot F caller + 1]]),
        (code store, [[0], [slot F caller], [low (mine - amount)]]),
        (code store, [[0], [slot F caller + 1], [high (mine - amount)]]),
        (code load, [[0], [slot F recipient]]),
        (code load, [[0], [slot F recipient + 1]]),
        (code store, [[0], [slot F recipient], [low (theirs + amount)]]),
        (code store, [[0], [slot F recipient + 1], [high (theirs + amount)]]),
        (code emit, event)])

/-- The property as `on_paths` takes it. It looks at a call without its gas. -/
def Transfer : OnCalldata := fun F R decode _ first _ z => Transferred F R decode first (content z).1 (content z).2

/-! ## The check of a path -/

/-- `caller` on a path. -/
private def callerN : Num := .told 0 0 2
private def slotN (who : Num) : Num := .base (.hash (.lit balances) who)
private def nextN (cell : Num) : Num := .add cell (.lit 1)

/-- The requests of a transfer. `borrow` and `carry` say what the 128-bit halves do. -/
private def requests (borrow carry : Bool) : List (SystemCall × List (Option (List Num))) :=
  let at_ (cell : Num) (more : List Num) : List (Option (List Num)) := (Num.lit 0 :: cell :: more).map fun n => some [n]
  let mine := slotN callerN
  let theirs := slotN (.word 0)
  let less := Num.subWord (.told 2 0 0) (.word 2)
  let more := Num.addWord (.told 6 0 0) (.word 2)
  [(info, []), (load, at_ mine []), (load, at_ (nextN mine) []),
    (store, at_ mine [.subWord (.told 1 0 0) (.word 1)]),
    (store, at_ (nextN mine) [if borrow then .sub less (.lit 1) else less]),
    (load, at_ theirs []), (load, at_ (nextN theirs) []),
    (store, at_ theirs [.addWord (.told 5 0 0) (.word 1)]),
    (store, at_ (nextN theirs) [if carry then .add more (.lit 1) else more]),
    (emit, [none, none])]

/-- What the tests have shown on that path. -/
private def shown (borrow carry : Bool) : List Found :=
  let bound := Num.lit wordBound
  [.lt (.word 1) bound, .lt (.word 2) bound, .lt (.told 1 0 0) bound, .lt (.told 2 0 0) bound,
    .lt (.told 5 0 0) bound, .lt (.told 6 0 0) bound, .ne callerN (.lit 0), .ne (.word 0) (.lit 0),
    .le (.word 2) (.told 2 0 0), .fits (.told 6 0 0) (.word 2)] ++
  (if borrow then [.lt (.told 1 0 0) (.word 1), .ne (.subWord (.told 2 0 0) (.word 2)) (.lit 0)]
    else [.le (.word 1) (.told 1 0 0)]) ++
  if carry then [.over (.told 5 0 0) (.word 1), .ne (.addWord (.told 6 0 0) (.word 2)) (.lit (wordBound - 1))]
    else [.fits (.told 5 0 0) (.word 1)]

private def lastIs (n : Nat) (p : Path) : Bool := match p.result.getLast? with
  | some (.variant i _) => i == n
  | _ => false

/-- The arguments that the property is about. It does not say what is in the event. -/
private def stated (a : Ask) : List (Option (List Num)) := if a.op == emit then a.args.map fun _ => none else a.args

private def transfers (p : Path) (borrow carry : Bool) : Bool :=
  p.asks.map (fun a => (a.op, stated a)) == requests borrow carry && (shown borrow carry).all p.facts.contains

/-- One path does what `Transferred` says. -/
private def good (p : Path) : Bool :=
  (p.asks.all fun a => [info, load, store, emit].contains a.op && (code a.op != code store || match a.args with
    | [some [.lit 0], some [cell], some [_]] =>
      [slotN callerN, nextN (slotN callerN), slotN (.word 0), nextN (slotN (.word 0))].contains cell
    | _ => false)) &&
  (lastIs 1 p || lastIs 0 p && (transfers p false false || transfers p false true || transfers p true false ||
    transfers p true true))

/-- The arguments of the entry point: two cursors, the gas counter, the system pointer, and the calldata. -/
def arguments : List Term := [.any, .any, .any, .any, .cons (.rest 0) .nil]

/-- **All paths of the entry point are good.** It answers for any contract, and `good` is about this one. -/
def checks (P : Excerpt) : Bool := match P.paths 3000 arguments with
  | some ps => ps.all good
  | none => false

/-- **The kernel runs `transfer` on all paths and finds each of them good.** -/
theorem transfer_checked : checks transferCode = true := by decide +kernel

/-! ## From a good path to the property -/

variable {C : Scene}

private theorem back (c : Felt) : Felt.ofNat' c.val = c :=
  Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt c.isLt])

private theorem slot_eval {n : Num} {who : Felt} (h : n.eval C = who.val) :
    Felt.ofNat' ((slotN n).eval C) = slot C.air who := by
  simp only [slotN, Num.eval, h, back]; rfl

private theorem next_eval {n : Num} {cell : Felt} (h : Felt.ofNat' (n.eval C) = cell) :
    Felt.ofNat' ((nextN n).eval C) = cell + 1 := by
  simp only [nextN, Num.eval, h, back]; rfl

/-- These are requests of the list, where it says what the arguments are. -/
private def Asked (C : Scene) : List (SystemCall × List (Option (List Num))) → List (Felt × List (List Felt)) → Prop
  | [], [] => True
  | w :: ws, r :: rs => (r.1 = code w.1 ∧ Sent C w.2 r.2) ∧ Asked C ws rs
  | _, _ => False

private theorem sent_none : ∀ {ns : List (Option (List Num))} {args : List (List Felt)}, Sent C ns args →
    Sent C (ns.map fun _ => none) args
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨nofun, sent_none h.2⟩

private theorem asked_of : ∀ {as : List Ask} {es : List (EndToEnd.Event Request Reply)}, AskIs C as es →
    Asked C (as.map fun a => (a.op, stated a)) (es.map fun e => (e.request.selector, e.request.args))
  | [], [], _ => trivial
  | _ :: _, _ :: _, is => ⟨⟨is.1.op, by dsimp only [stated]; split <;> first | exact is.1.args | exact sent_none is.1.args⟩, asked_of is.2⟩

private theorem asked_cons {w : SystemCall × List (Option (List Num))} {ws} {rs : List (Felt × List (List Felt))}
    (h : Asked C (w :: ws) rs) : ∃ args rest, rs = (code w.1, args) :: rest ∧ Sent C w.2 args ∧ Asked C ws rest := by
  cases rs with
  | nil => exact h.elim
  | cons r rest => obtain ⟨sel, args⟩ := r; obtain ⟨⟨rfl, sent⟩, more⟩ := h; exact ⟨args, rest, rfl, sent, more⟩

private theorem sent_known : ∀ {ns : List Num} {args : List (List Felt)}, Sent C (ns.map fun n => some [n]) args →
    args = ns.map fun n => [Felt.ofNat' (n.eval C)]
  | [], [], _ => rfl
  | n :: ns, a :: args, h => by rw [List.map_cons, ← sent_known h.2, h.1 _ rfl]; rfl

private theorem asked_mem : ∀ {as : List Ask} {es : List (EndToEnd.Event Request Reply)}, AskIs C as es → ∀ e ∈ es,
    ∃ a ∈ as, a.Is C e
  | [], [], _, _, mem => by cases mem
  | _ :: _, _ :: _, is, e, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, List.mem_cons_self .., is.1⟩
    · obtain ⟨a, mem, is⟩ := asked_mem is.2 e mem
      exact ⟨a, List.mem_cons_of_mem _ mem, is⟩

/-- The halves of a difference and of a sum. -/
private theorem halves {t1 t2 t5 t6 a1 a2 : Nat} (h1 : a1 < wordBound) (h2 : a2 < wordBound) (h3 : t1 < wordBound)
    (h4 : t2 < wordBound) (h5 : t5 < wordBound) (h6 : t6 < wordBound) (enough : a2 ≤ t2) (room : t6 + a2 < wordBound)
    {borrow carry : Bool}
    (hb : if borrow then t1 < a1 ∧ (wordBound + t2 - a2) % wordBound ≠ 0 else a1 ≤ t1)
    (hc : if carry then wordBound ≤ t5 + a1 ∧ (t6 + a2) % wordBound ≠ wordBound - 1 else t5 + a1 < wordBound) :
    pack a1 a2 ≤ pack t1 t2 ∧ pack t5 t6 + pack a1 a2 < 2 ^ 256 ∧
    Felt.ofNat' ((wordBound + t1 - a1) % wordBound) = low (pack t1 t2 - pack a1 a2) ∧
    Felt.ofNat' (if borrow then (Felt.ofNat' ((wordBound + t2 - a2) % wordBound) - Felt.ofNat' 1).val
      else (wordBound + t2 - a2) % wordBound) = high (pack t1 t2 - pack a1 a2) ∧
    Felt.ofNat' ((t5 + a1) % wordBound) = low (pack t5 t6 + pack a1 a2) ∧
    Felt.ofNat' (if carry then (Felt.ofNat' ((t6 + a2) % wordBound) + Felt.ofNat' 1).val
      else (t6 + a2) % wordBound) = high (pack t5 t6 + pack a1 a2) := by
  have p : PRIME = 3618502788666131213697322783095070105623107215331596699973092056135872020481 := by decide
  simp only [low, high, pack, wordBound] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases borrow <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hb <;> omega
  · cases carry <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hc <;> omega
  · congr 1
    cases borrow <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hb <;> omega
  · congr 1
    cases borrow <;> simp only [Bool.false_eq_true, ite_true, ite_false, Felt.val_sub, Felt.val_ofNat', p] at hb ⊢ <;> omega
  · congr 1; omega
  · congr 1
    cases carry <;> simp only [Bool.false_eq_true, ite_true, ite_false, Felt.val_add, Felt.val_ofNat', p] at hc ⊢ <;> omega

private theorem last_of {p : Path} {n : Nat} {vs : List Val} (h : lastIs n p = true) (is : AllIs C p.result vs) :
    ∃ data, vs.getLast? = some (.variant n data) := by
  have find : ∀ {ts : List Term} {vs : List Val} {t : Term}, AllIs C ts vs → ts.getLast? = some t →
      ∃ v, vs.getLast? = some v ∧ t.Is C v := by
    intro ts
    induction ts with
    | nil => intro vs t _ h; cases h
    | cons a ts ih =>
      intro vs t all h
      cases vs with
      | nil => exact all.elim
      | cons v vs =>
        cases ts with
        | nil =>
          cases vs with
          | nil => cases h; exact ⟨v, rfl, all.1⟩
          | cons => exact all.2.elim
        | cons b ts =>
          cases vs with
          | nil => exact all.2.elim
          | cons w vs => simpa [List.getLast?_cons_cons] using ih all.2 (by simpa [List.getLast?_cons_cons] using h)
  unfold lastIs at h
  split at h
  · rename_i i t eq
    cases beq_iff_eq.mp h
    obtain ⟨v, last, data, rfl, -⟩ := find is eq
    exact ⟨data, last⟩
  · cases h

private theorem transfer_ending {p : Path} {borrow carry : Bool} (h : transfers p borrow carry = true)
    {es : List (EndToEnd.Event Request Reply)} {vs : List Val} (is : p.Is C es vs) :
    let caller := C.told 0 0 2
    let recipient := C.word 0
    let amount := pack (C.word 1).val (C.word 2).val
    let mine := pack (C.told 1 0 0).val (C.told 2 0 0).val
    let theirs := pack (C.told 5 0 0).val (C.told 6 0 0).val
    caller ≠ 0 ∧ recipient ≠ 0 ∧ amount ≤ mine ∧ theirs + amount < 2 ^ 256 ∧
      ∃ event, es.map (fun e => (e.request.selector, e.request.args)) = [
        (code info, []),
        (code load, [[0], [slot C.air caller]]),
        (code load, [[0], [slot C.air caller + 1]]),
        (code store, [[0], [slot C.air caller], [low (mine - amount)]]),
        (code store, [[0], [slot C.air caller + 1], [high (mine - amount)]]),
        (code load, [[0], [slot C.air recipient]]),
        (code load, [[0], [slot C.air recipient + 1]]),
        (code store, [[0], [slot C.air recipient], [low (theirs + amount)]]),
        (code store, [[0], [slot C.air recipient + 1], [high (theirs + amount)]]),
        (code emit, event)] := by
  simp only [transfers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨same, known⟩ := h
  have fact : ∀ f ∈ shown borrow carry, f.Holds C := fun f mem => is.facts f (known f mem)
  have asked := asked_of is.asks
  rw [same] at asked
  have get (f : Found) (mem : f ∈ shown borrow carry) := fact f mem
  have b1 := get (.lt (.word 1) (.lit wordBound)) (by simp [shown])
  have b2 := get (.lt (.word 2) (.lit wordBound)) (by simp [shown])
  have b3 := get (.lt (.told 1 0 0) (.lit wordBound)) (by simp [shown])
  have b4 := get (.lt (.told 2 0 0) (.lit wordBound)) (by simp [shown])
  have b5 := get (.lt (.told 5 0 0) (.lit wordBound)) (by simp [shown])
  have b6 := get (.lt (.told 6 0 0) (.lit wordBound)) (by simp [shown])
  have n1 := get (.ne callerN (.lit 0)) (by simp [shown])
  have n2 := get (.ne (.word 0) (.lit 0)) (by simp [shown])
  have le := get (.le (.word 2) (.told 2 0 0)) (by simp [shown])
  have fits := get (.fits (.told 6 0 0) (.word 2)) (by simp [shown])
  have hb : if borrow then (C.told 1 0 0).val < (C.word 1).val ∧
      (wordBound + (C.told 2 0 0).val - (C.word 2).val) % wordBound ≠ 0 else (C.word 1).val ≤ (C.told 1 0 0).val := by
    cases borrow
    · exact get (.le (.word 1) (.told 1 0 0)) (by simp [shown])
    · exact ⟨get (.lt (.told 1 0 0) (.word 1)) (by simp [shown]),
        get (.ne (.subWord (.told 2 0 0) (.word 2)) (.lit 0)) (by simp [shown])⟩
  have hc : if carry then wordBound ≤ (C.told 5 0 0).val + (C.word 1).val ∧
      ((C.told 6 0 0).val + (C.word 2).val) % wordBound ≠ wordBound - 1
      else (C.told 5 0 0).val + (C.word 1).val < wordBound := by
    cases carry
    · exact get (.fits (.told 5 0 0) (.word 1)) (by simp [shown])
    · exact ⟨get (.over (.told 5 0 0) (.word 1)) (by simp [shown]),
        get (.ne (.addWord (.told 6 0 0) (.word 2)) (.lit (wordBound - 1))) (by simp [shown])⟩
  obtain ⟨enough, room, w1, w2, w3, w4⟩ :=
    halves (t1 := (C.told 1 0 0).val) (t2 := (C.told 2 0 0).val) (t5 := (C.told 5 0 0).val) (t6 := (C.told 6 0 0).val)
      (a1 := (C.word 1).val) (a2 := (C.word 2).val) b1 b2 b3 b4 b5 b6 le fits hb hc
  refine ⟨fun zero => n1 (congrArg Fin.val zero), fun zero => n2 (congrArg Fin.val zero), enough, room, ?_⟩
  simp only [requests] at asked
  obtain ⟨a0, _, e0, s0, asked⟩ := asked_cons asked
  obtain ⟨a1, _, e1, s1, asked⟩ := asked_cons asked
  obtain ⟨a2, _, e2, s2, asked⟩ := asked_cons asked
  obtain ⟨a3, _, e3, s3, asked⟩ := asked_cons asked
  obtain ⟨a4, _, e4, s4, asked⟩ := asked_cons asked
  obtain ⟨a5, _, e5, s5, asked⟩ := asked_cons asked
  obtain ⟨a6, _, e6, s6, asked⟩ := asked_cons asked
  obtain ⟨a7, _, e7, s7, asked⟩ := asked_cons asked
  obtain ⟨a8, _, e8, s8, asked⟩ := asked_cons asked
  obtain ⟨a9, rest, e9, -, asked⟩ := asked_cons asked
  have none_ : rest = [] := by cases rest with | nil => rfl | cons => exact asked.elim
  have own := slot_eval (C := C) (n := callerN) (who := C.told 0 0 2) rfl
  have other := slot_eval (C := C) (n := .word 0) (who := C.word 0) rfl
  have zero : Felt.ofNat' ((Num.lit 0).eval C) = 0 := rfl
  refine ⟨a9, ?_⟩
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, none_, sent_known (ns := []) s0, sent_known s1, sent_known s2, sent_known s3,
    sent_known s4, sent_known s5, sent_known s6, sent_known s7, sent_known s8]
  simp only [List.map_cons, List.map_nil, own, other, next_eval own, next_eval other, zero]
  have v4 : Num.eval C (if borrow then Num.sub (.subWord (.told 2 0 0) (.word 2)) (.lit 1) else .subWord (.told 2 0 0) (.word 2)) =
      if borrow then (Felt.ofNat' ((wordBound + (C.told 2 0 0).val - (C.word 2).val) % wordBound) - Felt.ofNat' 1).val
      else (wordBound + (C.told 2 0 0).val - (C.word 2).val) % wordBound := by cases borrow <;> rfl
  have v8 : Num.eval C (if carry then Num.add (.addWord (.told 6 0 0) (.word 2)) (.lit 1) else .addWord (.told 6 0 0) (.word 2)) =
      if carry then (Felt.ofNat' (((C.told 6 0 0).val + (C.word 2).val) % wordBound) + Felt.ofNat' 1).val
      else ((C.told 6 0 0).val + (C.word 2).val) % wordBound := by cases carry <;> rfl
  rw [v4, v8, w2, w4, show Felt.ofNat' (Num.eval C (.subWord (.told 1 0 0) (.word 1))) = _ from w1,
    show Felt.ofNat' (Num.eval C (.addWord (.told 5 0 0) (.word 1))) = _ from w3]

private theorem good_transferred {p : Path} (h : good p = true) {F : AirFns} {R : RunContext} {decode : List Val → Ending}
    {first last : Felt} {z : Observation} {vs : List Val} (is : p.Is ⟨F, R.heap, first, last, z.1.map (·.response.answer)⟩ z.1 vs)
    (ending : z.2.ending = decode vs) : Transferred F R decode first (content z).1 (content z).2 := by
  have answers : (content z).1.map (·.2.2) = z.1.map (·.response.answer) := by simp [content]
  have calls : (content z).1.map (fun e => (e.1, e.2.1)) = z.1.map fun e => (e.request.selector, e.request.args) := by
    simp [content]
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true] at h
  obtain ⟨each, final⟩ := h
  refine ⟨fun e mem => ?_, fun e mem same => ?_, ?_⟩
  · obtain ⟨e', mem', rfl⟩ := List.mem_map.mp mem
    obtain ⟨a, inside, fits⟩ := asked_mem is.asks e' mem'
    show e'.request.selector ∈ _
    rw [fits.op]
    exact List.mem_map_of_mem (f := code) (each a inside).1
  · obtain ⟨e', mem', rfl⟩ := List.mem_map.mp mem
    obtain ⟨a, inside, fits⟩ := asked_mem is.asks e' mem'
    have write := (each a inside).2
    rw [show code a.op = code store from fits.op.symm.trans same] at write
    simp only [bne_self_eq_false, Bool.false_eq_true, false_or] at write
    split at write
    · rename_i cell value eq
      have sent := fits.args
      rw [eq] at sent
      have args := sent_known (ns := [.lit 0, cell, value]) sent
      refine ⟨_, _, args, ?_⟩
      have own := slot_eval (C := ⟨F, R.heap, first, last, z.1.map (·.response.answer)⟩) (n := callerN) rfl
      have other := slot_eval (C := ⟨F, R.heap, first, last, z.1.map (·.response.answer)⟩) (n := .word 0) rfl
      rw [answers]
      have write := List.contains_iff_mem.mp write
      simp only [List.mem_cons, List.not_mem_nil, or_false] at write ⊢
      rcases write with rfl | rfl | rfl | rfl
      · exact .inl own
      · exact .inr (.inl (next_eval own))
      · exact .inr (.inr (.inl other))
      · exact .inr (.inr (.inr (next_eval other)))
    · cases write
  · refine ⟨vs, ending, ?_⟩
    rw [answers, calls]
    rcases final with panic | ⟨fine, ((h | h) | h) | h⟩
    · exact .inl (last_of panic is.result)
    all_goals
      have done := transfer_ending h is
      exact .inr ⟨last_of fine is.result, done⟩

/-! ## The theorems -/

private theorem all_good {P : Excerpt} (h : checks P = true) :
    ∃ ps, P.paths 3000 arguments = some ps ∧ ∀ p ∈ ps, good p = true := by
  unfold checks at h
  split at h
  · rename_i ps eq; exact ⟨ps, eq, List.all_eq_true.mp h⟩
  · cases h

/-- **`transfer` of the original class does what `Transferred` says**, in every finished run of any prover, at any gas,
with any answers of Starknet. The memory of the run has to be one of field addresses (`field`): an address and its remainder by the
prime are the same cell. This is about the statements of the original Sierra file and proved once. -/
theorem transfer_paths {J : Join} (reads : J.reads transferCode = true) {F : AirFns} {R : RunContext}
    {refund : Nat → List Val → Nat} {decode : List Val → Ending} (field : Refine.FieldMemory R.heap) {i : Input Val}
    (here : i.entry = transferCode.entry)
    {first last : Felt} (fits : ∀ answers, AllIs ⟨F, R.heap, first, last, answers⟩ arguments i.args) {y : Shown}
    (run : (J.original F R refund decode).free J.pair.old.listing ⟨i, trivial⟩ (y.1, some y.2)) :
    Transfer F R decode i first last (observed y) := by
  obtain ⟨ps, paths, all⟩ := all_good transfer_checked
  obtain ⟨q, mem, vs, is, ending⟩ := explore_sound field (Paths.reads_sound reads) paths here (fits _) run
  exact good_transferred (all q mem) is ending

/-- **The CASM of every accepted class keeps it.** `new` is any program that `accept` accepted for the original. Every
run that `Join.EveryRun` covers and that calls `transfer` does what `Transferred` says, also where the original would have
run out of gas. Nothing here looks at `new`. -/
theorem transfer_kept {x : Optimized} {old new : Sierra} {c : Casm} {cert : Cert} (h : x.Valid old new c cert)
    (reads : x.join.reads transferCode = true) :
    x.join.EveryRun x.types c cert x.report fun F R _ decode i y =>
      Transfer.at transferCode arguments F R decode i (observed y) := by
  obtain ⟨ps, paths, all⟩ := all_good transfer_checked
  exact h.on_paths reads paths (fun F R decode _ first _ y z same has => by unfold Transfer at *; rwa [← same])
    fun F R decode i first last z vs _ q mem is ending => good_transferred (all q mem) is ending

/-- **Proved once, and true for both.** `c₀` is the CASM of the original class, accepted as its own successor, and `c` is the
CASM of the optimized class. -/
theorem transfer_both {x₀ x : Optimized} {old new : Sierra} {c₀ c : Casm} {cert₀ cert : Cert}
    (original : x₀.Valid old old c₀ cert₀) (optimized : x.Valid old new c cert)
    (reads₀ : x₀.join.reads transferCode = true) (reads : x.join.reads transferCode = true) :
    (x₀.join.EveryRun x₀.types c₀ cert₀ x₀.report fun F R _ decode i y =>
      Transfer.at transferCode arguments F R decode i (observed y)) ∧
    x.join.EveryRun x.types c cert x.report fun F R _ decode i y =>
      Transfer.at transferCode arguments F R decode i (observed y) :=
  ⟨transfer_kept original reads₀, transfer_kept optimized reads⟩

/-! ## A control -/

/-- The same statements, where the token subtracts its balance from the amount and not the other way round. Statements 1776
and 1795 are the two 128-bit subtractions. -/
def swappedCode : Excerpt :=
  { transferCode with code := transferCode.code.map fun
    | .op 145 site [rc, x, y] brs => .op 145 site [rc, y, x] brs
    | r => r }

/-- **The check refuses that token**, and rightly: one of its paths returns although both halves of the balance of the
caller are at most those of the amount. So a caller who has too little can pay. -/
theorem swapped_refused : checks swappedCode = false ∧
    ((swappedCode.paths 3000 arguments).any fun ps => ps.any fun p => lastIs 0 p &&
      p.facts.contains (.le (.told 1 0 0) (.word 1)) && p.facts.contains (.le (.told 2 0 0) (.word 2))) = true := by
  decide +kernel

end HairyCairoChecker.Improve.Erc20
