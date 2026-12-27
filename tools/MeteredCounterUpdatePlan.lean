import MeteredCounterUpdate
import MeteredCounterSlice

/-! Honest private data for the first read and a shared outer panic
epilogue. None of this witness data appears in the uniqueness proof. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Update

def start (u : Update) (amount g : Nat) : Route.Piece :=
  let a := u.pc
  let b := u.child
  { stack := [ptr 2 0,word (u.meth.fee+g),ptr 3 0,ptr 4 0,ptr 4 1,ptr 1 0,ptr 5 0,
      word 1,word g,word 1,word amount,word 1,ptr 4 1,ptr 4 1,word 0,ptr 2 2,word g,ptr 3 0,
      word amount,ptr 1 7,ptr 0 u.resume,word 0,word u.slot,word (ascii "StorageRead")]
    checks := [g,amount]
    sys := [word (ascii "StorageRead"),word g,word 0,word u.slot]
    path := [reg (a+7) 8 7,reg (a+9) 9 7,reg (a+10) 9 7,reg (a+11) 10 7,reg (a+15) 10 7,
      reg (a+16) 11 7,reg (a+38) 12 7,reg (a+39) 12 7,reg (a+41) 13 7,reg (a+42) 14 7,
      reg (a+43) 15 7,reg (a+45) 15 7,reg (a+58) 15 7,reg (a+60) 16 7,reg (a+61) 17 7,
      reg (a+62) 18 7,reg (a+63) 19 7,reg b 21 21,reg (b+2) 22 21,reg (b+4) 23 21,reg (b+6) 24 21,
      reg (b+7) 24 21,reg (b+8) 24 21,reg (b+9) 24 21,reg (b+10) 24 21] }

def returns (rc left stop len : Nat) : List Value :=
  let words := [ptr 2 rc,word left,ptr 3 stop,word 1,ptr 32 0,ptr 32 len]
  words ++ words

def finalPanic (u : Update) : List Registers :=
  let i := u.halt
  let a := u.resume
  [reg a (i+6) 7,reg (a+12) (i+6) 7,reg (a+13) (i+7) 7,reg (a+14) (i+8) 7,
   reg (a+15) (i+9) 7,reg (a+17) (i+10) 7,reg (a+18) (i+11) 7,reg (a+19) (i+12) 7,exitReg (i+12)]

/-- Unread padding in a local frame is filled with zero solely in the
constructive proof. The last 12 words do get consumed by the CPU. -/
def denied (u : Update) (g : Nat) : Route :=
  let a := u.refused
  let i := u.halt
  { stack := ([word 1] ++ List.replicate (i-25) (word 0) ++ returns 2 g 8 1).toArray
    checks := #[]
    sys := #[word g,word 1,ptr 32 0,ptr 32 1]
    path := [reg (u.child+11) 25 21,reg a 25 21,reg (a+2) i 21,reg (a+3) (i+1) 21,
      reg (a+4) (i+2) 21,reg (a+6) (i+3) 21,reg (a+8) (i+4) 21,reg (a+9) (i+5) 21,
      reg (a+10) (i+6) 21] ++ u.finalPanic }

def paid (u : Update) (stored left : Nat) : Route.Piece :=
  { stack := [word 0,word stored]
    checks := []
    sys := [word left,word 0,word stored]
    path := [reg (u.child+11) 25 21,reg (u.child+13) 25 21,reg (u.child+14) 26 21] }

end MeteredCounter.Update
