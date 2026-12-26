import MeteredCounterIncreaseResult
import MeteredCounterIncreaseAbort
import MeteredCounterUpdateWalk

/-! Constructive plans after a paid counter read. The overflow arm
has a fresh single-felt panic buffer. Emitting an event uses separate
one-word key and data buffers, including when the event is rejected. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase

def over (old amount left : Nat) : Route :=
  let sum := old+amount
  let low := sum-2^128
  { stack := ([word 1,word 0,word sum,word low] ++ List.replicate 12 (word 0) ++
      [ptr 1 21,ptr 0 743,word overflowWord,ptr 1 44,ptr 0 1156,ptr 32 0,ptr 32 0,ptr 32 1] ++
      Update.returns 4 left 7 1).toArray
    checks := #[old,low]
    sys := #[]
    path := [reg 597 27 21,reg 598 27 21,reg 599 28 21,reg 601 29 21,reg 603 30 21,
      reg 604 30 21,reg 739 30 21,reg 741 42 21,reg 1152 44 44,reg 1154 45 44,reg 1145 47 47,
      reg 1147 48 47,reg 1148 48 47,reg 1149 49 47,reg 1151 50 47,reg 1156 50 44,
      reg 743 50 21,reg 745 51 21,reg 746 52 21,reg 748 53 21,reg 750 54 21,reg 751 55 21,
      reg 752 56 21] ++ Update.increase.finalPanic }

def toWrite (old amount left : Nat) : Route.Piece :=
  let sum := old+amount
  { stack := [word 1,word 1,word sum,word left,word 0,word key,word (ascii "StorageWrite")]
    checks := [old,sum]
    sys := [word (ascii "StorageWrite"),word left,word 0,word key,word sum]
    path := [reg 597 27 21,reg 598 27 21,reg 599 28 21,reg 606 29 21,reg 607 29 21,
      reg 608 30 21,reg 610 31 21,reg 612 32 21,reg 614 33 21,reg 615 33 21,reg 616 33 21,
      reg 617 33 21,reg 618 33 21,reg 619 33 21] }

def toEvent (amount left : Nat) : Route.Piece :=
  { stack := [word 0,ptr 33 0,ptr 34 0,word 5,word amount,word 1,word 0,word left,word increasedKey,
      word left,ptr 33 0,ptr 33 1,ptr 34 0,ptr 34 1,word (ascii "EmitEvent")]
    checks := []
    sys := [word left,word 0,word (ascii "EmitEvent"),word left,ptr 33 0,ptr 33 1,ptr 34 0,ptr 34 1]
    path := [reg 620 34 21,reg 622 34 21,reg 624 35 21,reg 626 36 21,reg 628 37 21,reg 629 38 21,
      reg 641 39 21,reg 643 40 21,reg 645 40 21,reg 651 40 21,reg 652 41 21,reg 654 42 21,
      reg 655 42 21,reg 656 42 21,reg 657 43 21,reg 658 44 21,reg 660 45 21,reg 661 46 21,
      reg 663 47 21,reg 690 47 21,reg 692 48 21,reg 693 48 21,reg 694 48 21,reg 695 48 21,
      reg 696 48 21,reg 697 48 21,reg 698 48 21] }

def error (u : Attempt) (left : Nat) : Route :=
  let a := u.denied
  { stack := ([word 1] ++ List.replicate u.padding (word 0) ++ Update.returns 4 left (u.cursor+4) 1).toArray
    checks := #[]
    sys := #[word left,word 1,ptr 32 0,ptr 32 1]
    path := [reg (u.pc+1) (u.ap+1) 21,reg a (u.ap+1) 21,reg (a+2) 50 21,
      reg (a+4) 51 21,reg (a+5) 52 21,reg (a+7) 53 21,reg (a+9) 54 21,
      reg (a+10) 55 21,reg (a+11) 56 21] ++ Update.increase.finalPanic }

def finish (left : Nat) : Route :=
  { stack := #[word 0,word left,ptr 2 4,word (left+10),ptr 3 22,word 0,word 0,word 0,ptr 32 0,
      ptr 2 4,word (left+10),ptr 3 22,word 0,ptr 32 0,ptr 32 0]
    checks := #[]
    sys := #[word left,word 0]
    path := [reg 699 49 21,reg 701 49 21,reg 702 50 21,reg 704 51 21,reg 706 52 21,reg 708 53 21,
      reg 710 54 21,reg 712 55 21,reg 714 56 21,reg 177 56 7,reg 179 56 7,reg 181 57 7,
      reg 182 58 7,reg 183 59 7,reg 184 60 7,reg 186 61 7,reg 187 62 7,reg 188 63 7,exitReg 63] }

def begin (amount old g : Nat) (t : Route) : Route :=
  (Update.increase.start amount g).before ((Update.increase.paid old (g-5000)).before t)

def emitPlan (amount left : Nat) (t : Route) : Route :=
  (toEvent amount left).before {t with keys := #[increasedKey], data := #[amount]}

inductive Stage where
  | overflow
  | write
  | event
  | success

def Stage.tail (kind : Stage) (amount old g : Nat) : Route :=
  let fee := g-5000
  let left := fee-5000
  let write := toWrite old amount fee
  match kind with
  | .overflow => over old amount fee
  | .write => write.before (error .write fee)
  | .event => write.before (emitPlan amount left (error .event left))
  | .success => write.before (emitPlan amount left (finish (left-1000)))

def Stage.plan (kind : Stage) (s : World) (amount g : Nat) : Route :=
  begin amount (s.get key) g (kind.tail amount (s.get key) g)

def Stage.receipt (kind : Stage) (s : World) (amount g : Nat) : Receipt :=
  match kind with
  | .overflow => tooLarge s g
  | .write => noWrite s amount g
  | .event => noEvent s amount g
  | .success => accepted s amount g

def Stage.covers (kind : Stage) (amount old g : Nat) : Prop :=
  match kind with
  | .overflow => 5000 ≤ g ∧ 2^128 ≤ old+amount
  | .write => 5000 ≤ g ∧ g < 10000 ∧ old+amount < 2^128
  | .event => 10000 ≤ g ∧ g < 11000 ∧ old+amount < 2^128
  | .success => 11000 ≤ g ∧ old+amount < 2^128

end MeteredCounter.Increase
