import MeteredCounterSource

/-!
# Source behavior of the original four counter entries

These proofs use the expression denotation via finite evaluations. The gas fields
of the exchanges are parameters here. The metered composition fixes both fields
from the VM history, as well as the remaining gas of the call.
-/

namespace MeteredCounter.Source

open HairyCairoSpec HairyCairoSpec.Contract
open HairyCairoSpec.Cairo hiding Reply
open HairyCairoSpec.EndToEnd (Trace Event Request Reply Answer)

def word (n : Nat) : Felt := Felt.ofInt n

abbrev History := Trace Request Reply

def event (op : Sierra.SystemCall) (args : List (List Felt)) (g left : Nat) (answer : Answer) :
    Event Request Reply := ⟨⟨word op.selector, g, args⟩, ⟨left, answer⟩⟩

def readArg (k : Felt) := [[0], [k]]
def writeArg (k : Felt) (n : Nat) := [[0], [k], [word n]]
def eventArg (n : Nat) := [[increased], [word n]]
def callArg (a : Nat) := [[word a], [callback], []]

private def number (n : Nat) : Val := .int unsigned n
private def address (n : Nat) : Val := .tup [.felt (word n)]

private theorem in_range {n : Nat} (h : n < 2^128) : unsigned.has n := by
  change decide (0 ≤ (n : Int) ∧ (n : Int) ≤ ((2^128 : Nat) : Int) - 1) = true
  exact decide_eq_true (by omega)

private theorem word_val {n : Nat} (h : n < 2^251) : (word n).val = n := by
  rw [word, Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

variable {storageHash : Contract.Hash} {a : Act} {env : List Val} {input : List Felt} {t : History} {r : Final}
  {why : Felt} {n : Nat}

private theorem take_number (small : n < 2^128)
    (rest : a.Shows storageHash [] (env ++ [number n]) input t r) :
    (Act.take (.int unsigned) why a).Shows storageHash [] env (word n :: input) t r := by
  have h : (Kind.int unsigned).read (word n) = some (number n) := by
    rw [Kind.read, IntTy.ofFelt, word_val (Nat.lt_trans small (by decide)), in_range small]
    rfl
  rw [Act.Shows, h]
  exact rest

private theorem take_address (small : n < 2^251)
    (rest : a.Shows storageHash [] (env ++ [address n]) input t r) :
    (Act.take .address why a).Shows storageHash [] env (word n :: input) t r := by
  have h : Kind.address.read (word n) = some (address n) := by
    simp only [Kind.read, word_val small, small, ↓reduceIte]
    rfl
  rw [Act.Shows, h]
  exact rest

private theorem over (rest : a.Shows storageHash [] env [] t r) :
    (Act.over why a).Shows storageHash [] env [] t r := by
  rw [Act.Shows]
  exact rest

private theorem bind_value {e : Expr} (o : Opd) (v : Val)
    (ev : eval [] none 2 e ⟨env,0⟩ = .ok o ⟨env,0⟩)
    (forced : o.force env = some v)
    (rest : a.Shows storageHash [] (env ++ [v]) input t r) :
    (Act.letE e a).Shows storageHash [] env input t r := by
  rw [Act.Shows, den_of_eval ev (by intro h; cases h)]
  exact ⟨v, forced, rest⟩

private theorem bind_unit (rest : a.Shows storageHash [] (env ++ [.tup []]) input t r) :
    (Act.letE unitExpr a).Shows storageHash [] env input t r :=
  bind_value (.val (.tup [])) (.tup []) rfl rfl rest

private theorem bind_slot {i : Nat} (v : Val) (h : (slot i).read env = some v)
    (rest : a.Shows storageHash [] (env ++ [v]) input t r) :
    (Act.letE (.place (slot i)) a).Shows storageHash [] env input t r :=
  bind_value (.place (slot i)) v rfl h rest

variable {op : Sierra.SystemCall} {args : List (List Contract.Arg)} {cells data : List (List Felt)}
  {g left : Nat} {reason : List Felt}

private theorem done (ok : Contract.Arg.groups storageHash env args = some cells)
    (rest : a.Shows storageHash [] env data.flatten t r) :
    (Act.ask op args none a).Shows storageHash [] env input (event op cells g left (.done data) :: t) r := by
  rw [Act.Shows]
  exact ⟨cells, g, left, .done data, t, ok, rfl, rest⟩

private theorem failed (ok : Contract.Arg.groups storageHash env args = some cells) :
    (Act.ask op args none a).Shows storageHash [] env input [event op cells g left (.failed reason)]
      (.panicked reason) := by
  rw [Act.Shows]
  exact ⟨cells, g, left, .failed reason, [], ok, rfl, rfl, rfl⟩

private theorem finish {args : List Contract.Arg} {cells : List Felt}
    (ok : Contract.Arg.cells storageHash env args = some cells) :
    (Act.ret args).Shows storageHash [] env input [] (.returned cells) := by
  rw [Act.Shows]
  exact ⟨cells, ok, rfl, rfl⟩

theorem read_refused :
    readAction.Shows storageHash [] [] [] [event storageRead (readArg countKey) g left (.failed reason)]
      (.panicked reason) :=
  over (failed rfl)

theorem read_ok (small : n < 2^128) :
    readAction.Shows storageHash [] [] [] [event storageRead (readArg countKey) g left (.done [[word n]])]
      (.returned [word n]) := by
  apply over
  apply done rfl
  apply take_number small
  apply bind_slot (number n) rfl
  exact finish rfl

variable {other g₂ left₂ : Nat}

theorem create_refused (small : n < 2^128) (addr : other < 2^251) :
    createAction.Shows storageHash [] [] [word n, word other]
      [event storageWrite (writeArg countKey n) g left (.failed reason)] (.panicked reason) := by
  apply take_number small
  apply take_address addr
  apply over
  apply bind_slot (number n) rfl
  exact failed rfl

theorem create_partial (small : n < 2^128) (addr : other < 2^251) :
    createAction.Shows storageHash [] [] [word n, word other]
      [event storageWrite (writeArg countKey n) g left (.done []),
       event storageWrite (writeArg targetKey other) g₂ left₂ (.failed reason)] (.panicked reason) := by
  apply take_number small
  apply take_address addr
  apply over
  apply bind_slot (number n) rfl
  apply done rfl
  apply bind_unit
  apply bind_value (.val (.tup [address other])) (.tup [address other]) rfl rfl
  exact failed rfl

theorem create_ok (small : n < 2^128) (addr : other < 2^251) :
    createAction.Shows storageHash [] [] [word n, word other]
      [event storageWrite (writeArg countKey n) g left (.done []),
       event storageWrite (writeArg targetKey other) g₂ left₂ (.done [])] (.returned []) := by
  apply take_number small
  apply take_address addr
  apply over
  apply bind_slot (number n) rfl
  apply done rfl
  apply bind_unit
  apply bind_value (.val (.tup [address other])) (.tup [address other]) rfl rfl
  apply done rfl
  apply bind_unit
  apply bind_unit
  exact finish rfl

theorem dec_refused (small : n < 2^128) :
    decAction.Shows storageHash [] [] [word n]
      [event storageRead (readArg targetKey) g left (.failed reason)] (.panicked reason) := by
  apply take_number small
  apply over
  exact failed rfl

theorem dec_failed (small : n < 2^128) (addr : other < 2^251) :
    decAction.Shows storageHash [] [] [word n]
      [event storageRead (readArg targetKey) g left (.done [[word other]]),
       event callContract (callArg other) g₂ left₂ (.failed reason)] (.panicked reason) := by
  apply take_number small
  apply over
  apply done rfl
  apply take_address addr
  apply bind_value (.val (.tup [address other])) (.tup [address other]) rfl rfl
  apply bind_slot (.tup [address other]) rfl
  exact failed rfl

theorem inc_refused (small : n < 2^128) :
    incAction.Shows storageHash [] [] [word n]
      [event storageRead (readArg countKey) g left (.failed reason)] (.panicked reason) := by
  apply take_number small
  apply over
  exact failed rfl

variable {old g₃ left₃ : Nat}

private def addition : Expr :=
  .prim (.ar .add unsigned) [.place (slot 2), .place (slot 0)]

private def locals (n old : Nat) := [number n, number old, number old]

private theorem sum_reply (small : n < 2^128) (prev : old < 2^128) :
    (Prim.ar .add unsigned).eval [number old, number n] =
      if old+n < 2^128 then .value (number (old+n))
      else .panic [short "u128_add Overflow"] := by
  change (if Ty.hasAll [.int unsigned, .int unsigned] [number old, number n]
    then checked unsigned ((old:Int)+n) (Ar.add.message unsigned ((old:Int)+n))
    else .stuck) = _
  have valid : Ty.hasAll [.int unsigned, .int unsigned] [number old, number n] = true := by
    simp [Ty.hasAll, Ty.has, number, in_range small, in_range prev]
  rw [valid]
  by_cases fit : old+n < 2^128
  · have inside := in_range fit
    rw [Int.natCast_add] at inside
    simp [checked, inside, fit, number]
  · have outside : unsigned.has ((old:Int)+n) = false := by
      change decide (0 ≤ (old:Int)+n ∧ (old:Int)+n ≤ ((2^128 : Nat) : Int) - 1) = false
      exact decide_eq_false (by omega)
    simp only [checked, outside, fit, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem add_eval :
    eval [] none 2 addition ⟨locals n old,0⟩ =
      (do pure (.val (← reply ((Prim.ar .add unsigned).eval [number old, number n]))) : M Opd)
        ⟨locals n old,0⟩ := rfl

theorem inc_overflow (small : n < 2^128) (prev : old < 2^128) (large : 2^128 ≤ old+n) :
    incAction.Shows storageHash [] [] [word n]
      [event storageRead (readArg countKey) g left (.done [[word old]])]
      (.panicked [short "u128_add Overflow"]) := by
  apply take_number small
  apply over
  apply done rfl
  apply take_number prev
  apply bind_slot (number old) rfl
  have ev : eval [] none 2 addition ⟨locals n old,0⟩ =
      .halt (.panic [short "u128_add Overflow"]) 0 := by
    rw [add_eval, sum_reply small prev]
    simp only [Nat.not_lt.mpr large, ↓reduceIte]
    rfl
  change (Act.letE addition _).Shows storageHash [] (locals n old) _ _ _
  rw [Act.Shows, den_of_eval ev (by intro h; cases h)]
  exact ⟨rfl, rfl⟩

private theorem add_sum (small : n < 2^128) (prev : old < 2^128) (fit : old+n < 2^128)
    (rest : a.Shows storageHash [] (locals n old ++ [number (old+n)]) input t r) :
    (Act.letE addition a).Shows storageHash [] (locals n old) input t r := by
  apply bind_value (.val (number (old+n))) (number (old+n)) _ rfl rest
  rw [add_eval, sum_reply small prev]
  simp only [fit, ↓reduceIte]
  rfl

theorem inc_no_write (small : n < 2^128) (prev : old < 2^128) (fit : old+n < 2^128) :
    incAction.Shows storageHash [] [] [word n]
      [event storageRead (readArg countKey) g left (.done [[word old]]),
       event storageWrite (writeArg countKey (old+n)) g₂ left₂ (.failed reason)]
      (.panicked reason) := by
  apply take_number small
  apply over
  apply done rfl
  apply take_number prev
  apply bind_slot (number old) rfl
  apply add_sum small prev fit
  exact failed rfl

theorem inc_no_event (small : n < 2^128) (prev : old < 2^128) (fit : old+n < 2^128) :
    incAction.Shows storageHash [] [] [word n]
      [event storageRead (readArg countKey) g left (.done [[word old]]),
       event storageWrite (writeArg countKey (old+n)) g₂ left₂ (.done []),
       event emitEvent (eventArg n) g₃ left₃ (.failed reason)] (.panicked reason) := by
  apply take_number small
  apply over
  apply done rfl
  apply take_number prev
  apply bind_slot (number old) rfl
  apply add_sum small prev fit
  apply done rfl
  apply bind_unit
  apply bind_slot (number n) rfl
  exact failed rfl

theorem inc_ok (small : n < 2^128) (prev : old < 2^128) (fit : old+n < 2^128) :
    incAction.Shows storageHash [] [] [word n]
      [event storageRead (readArg countKey) g left (.done [[word old]]),
       event storageWrite (writeArg countKey (old+n)) g₂ left₂ (.done []),
       event emitEvent (eventArg n) g₃ left₃ (.done [])] (.returned []) := by
  apply take_number small
  apply over
  apply done rfl
  apply take_number prev
  apply bind_slot (number old) rfl
  apply add_sum small prev fit
  apply done rfl
  apply bind_unit
  apply bind_slot (number n) rfl
  apply done rfl
  apply bind_unit
  apply bind_unit
  exact finish rfl

/-! A deployed callback is a different policy from the empty registry.
Work with actual source actions. Only a one-bit reply belongs to this
interface. The caller can make a write and then fail to emit an event. -/
namespace Live

def decreaseArgs (amount : Nat) :=
  [[word 364451368385661037075321874576483508309644891427381190745986300576661518140], [word amount]]

def asked (target gas replyGas : Nat) (allowed : Bool) : History :=
  [event storageRead (readArg targetKey) gas (gas-5000) (.done [[word target]]),
   event callContract (callArg target) (gas-5000) replyGas (.done [[word allowed.toNat]])]

def readCount (value left : Nat) :=
  event storageRead (readArg countKey) (left+100) (left+100-5000) (.done [[word value]])

def writeCount (value left : Nat) :=
  event storageWrite (writeArg countKey value) (left+100-5000) (left+100-5000-5000) (.done [])

def emitDebit (amount left : Nat) :=
  event emitEvent (decreaseArgs amount) (left+100-5000-5000) (left+100-5000-5000-1000) (.done [])

private def localsBefore (amount other : Nat) :=
  [number amount, address other, .tup [address other], .tup [address other],
   Val.bool true, Val.bool true, Val.bool true]

private def subtraction : Expr :=
  .prim (.ar .sub unsigned) [.place (slot 8), .place (slot 0)]

private def ready (amount other old : Nat) :=
  localsBefore amount other ++ [number old, number old]

private theorem sub_reply (small : n < 2^128) (prev : old < 2^128) :
    (Prim.ar .sub unsigned).eval [number old, number n] =
      if n ≤ old then .value (number (old-n))
      else .panic [short "u128_sub Overflow"] := by
  change (if Ty.hasAll [.int unsigned, .int unsigned] [number old, number n]
    then checked unsigned ((old:Int)-n) (Ar.sub.message unsigned ((old:Int)-n))
    else .stuck) = _
  have valid : Ty.hasAll [.int unsigned, .int unsigned] [number old, number n] = true := by
    simp [Ty.hasAll, Ty.has, number, in_range small, in_range prev]
  rw [valid]
  by_cases fit : n ≤ old
  · have inside := in_range (n := old-n) (by omega)
    rw [Int.ofNat_sub fit] at inside
    simp [checked, inside, fit, number, Int.ofNat_sub fit]
  · have outside : unsigned.has ((old:Int)-n) = false := by
      change decide (0 ≤ (old:Int)-n ∧ (old:Int)-n ≤ ((2^128 : Nat) : Int) - 1) = false
      exact decide_eq_false (by omega)
    simp only [checked, outside, fit, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem sub_eval :
    eval [] none 2 subtraction ⟨ready n other old,0⟩ =
      (do pure (.val (← reply ((Prim.ar .sub unsigned).eval [number old, number n]))) : M Opd)
        ⟨ready n other old,0⟩ := rfl

private theorem bind_difference (small : n < 2^128) (prev : old < 2^128) (fit : n ≤ old)
    (rest : a.Shows storageHash [] (ready n other old ++ [number (old-n)]) input t r) :
    (Act.letE subtraction a).Shows storageHash [] (ready n other old) input t r := by
  apply bind_value (.val (number (old-n))) (number (old-n)) _ rfl rest
  rw [sub_eval, sub_reply small prev]
  simp only [fit, ↓reduceIte]
  rfl

private def debit := changeAction .sub 7
  364451368385661037075321874576483508309644891427381190745986300576661518140

private theorem take_bit (bit : Bool)
    (rest : a.Shows storageHash [] (env ++ [Val.bool bit]) [] t r) :
    (Act.take .bool why a).Shows storageHash [] env [word bit.toNat] t r := by
  rw [Act.Shows]
  cases bit <;> exact rest

private theorem allow (small : n < 2^128) (addr : other < 2^251)
    (rest : debit.Shows storageHash [] (localsBefore n other) [] t r) :
    decAction.Shows storageHash [] [] [word n] (asked other g left true ++ t) r := by
  apply take_number small
  apply over
  apply done rfl
  apply take_address addr
  apply bind_value (.val (.tup [address other])) (.tup [address other]) rfl rfl
  apply bind_slot (.tup [address other]) rfl
  apply done rfl
  apply take_bit true
  apply bind_slot (Val.bool true) rfl
  apply bind_slot (Val.bool true) rfl
  rw [Act.Shows.eq_def]
  exact rest

theorem denied (small : n < 2^128) (addr : other < 2^251) :
    decAction.Shows storageHash [] [] [word n] (asked other g left false) (.returned []) := by
  apply take_number small
  apply over
  apply done rfl
  apply take_address addr
  apply bind_value (.val (.tup [address other])) (.tup [address other]) rfl rfl
  apply bind_slot (.tup [address other]) rfl
  apply done rfl
  apply take_bit false
  apply bind_slot (Val.bool false) rfl
  apply bind_slot (Val.bool false) rfl
  rw [Act.Shows.eq_def]
  apply bind_unit
  exact finish rfl

theorem shortfall (small : n < 2^128) (addr : other < 2^251) (prev : old < 2^128)
    (shorter : old < n) :
    decAction.Shows storageHash [] [] [word n] (asked other g left true ++ [readCount old left])
      (.panicked [short "u128_sub Overflow"]) := by
  apply allow small addr
  apply done rfl
  apply take_number prev
  apply bind_slot (number old) rfl
  have ev : eval [] none 2 subtraction ⟨ready n other old,0⟩ =
      .halt (.panic [short "u128_sub Overflow"]) 0 := by
    rw [sub_eval, sub_reply small prev]
    simp only [Nat.not_le.mpr shorter, ↓reduceIte]
    rfl
  change (Act.letE subtraction _).Shows storageHash [] (ready n other old) _ _ _
  rw [Act.Shows, den_of_eval ev (by intro h; cases h)]
  exact ⟨rfl,rfl⟩

theorem no_write (small : n < 2^128) (addr : other < 2^251) (prev : old < 2^128)
    (fit : n ≤ old) :
    decAction.Shows storageHash [] [] [word n] (asked other g left true ++
      [readCount old left, event storageWrite (writeArg countKey (old-n))
        (left+100-5000) (left+100-5000) (.failed reason)]) (.panicked reason) := by
  apply allow small addr
  apply done rfl
  apply take_number prev
  apply bind_slot (number old) rfl
  apply bind_difference (other := other) small prev fit
  exact failed rfl

theorem no_event (small : n < 2^128) (addr : other < 2^251) (prev : old < 2^128)
    (fit : n ≤ old) :
    decAction.Shows storageHash [] [] [word n] (asked other g left true ++
      [readCount old left, writeCount (old-n) left, event emitEvent (decreaseArgs n)
        (left+100-5000-5000) (left+100-5000-5000) (.failed reason)]) (.panicked reason) := by
  apply allow small addr
  apply done rfl
  apply take_number prev
  apply bind_slot (number old) rfl
  apply bind_difference (other := other) small prev fit
  apply done rfl
  apply bind_unit
  apply bind_slot (number n) rfl
  exact failed rfl

theorem allowed (small : n < 2^128) (addr : other < 2^251) (prev : old < 2^128)
    (fit : n ≤ old) :
    decAction.Shows storageHash [] [] [word n] (asked other g left true ++
      [readCount old left, writeCount (old-n) left, emitDebit n left]) (.returned []) := by
  apply allow small addr
  apply done rfl
  apply take_number prev
  apply bind_slot (number old) rfl
  apply bind_difference (other := other) small prev fit
  apply done rfl
  apply bind_unit
  apply bind_slot (number n) rfl
  apply done rfl
  apply bind_unit
  apply bind_unit
  exact finish rfl

end Live


#print axioms Live.denied
#print axioms Live.allowed
#print axioms Live.shortfall
#print axioms Live.no_write
#print axioms Live.no_event
#print axioms read_refused
#print axioms read_ok
#print axioms create_refused
#print axioms create_partial
#print axioms create_ok
#print axioms dec_refused
#print axioms dec_failed
#print axioms inc_refused
#print axioms inc_overflow
#print axioms inc_no_write
#print axioms inc_no_event
#print axioms inc_ok

end MeteredCounter.Source
