import MeteredCounterConstructorSound
import MeteredCounterSlice

/-! Shared witness fragments for the original constructor. The first
fragment ends at the first SystemCall site and the second at the next one.
Each failed write returns a one-word span in the private segment 32. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Constructor

def invoke (caller owner : Nat) (s : World) (counter account budget : Nat) : Request :=
  let q := request caller owner s budget
  {q with kind := .constructor, ctx := {q.ctx with selector := constructorEntry.selector}
          args := calldata counter account}

private abbrev unit := AddressTest.unit

def beginWrite (counter account g : Nat) : Route.Piece :=
  let h := account / unit
  let l := account % unit
  { stack := [ptr 2 0,word (15750+g),ptr 3 0,ptr 4 0,ptr 4 2,ptr 1 0,ptr 5 0,
      word 1,word g,word 2,word counter,word 1,ptr 4 1,ptr 4 2,word 1,word account,
      word h,word l,word (h*unit),word ((2^128-unit)+l),word 1,ptr 4 2,ptr 4 2,word 0,
      word 0,word key,word (ascii "StorageWrite")]
    checks := [g,counter,h,l,(2^128-unit)+l]
    sys := [word (ascii "StorageWrite"),word g,word 0,word key,word counter]
    path := [reg 351 8 7,reg 353 9 7,reg 354 9 7,reg 355 10 7,reg 359 10 7,reg 360 11 7,
      reg 382 12 7,reg 383 12 7,reg 385 13 7,reg 386 14 7,reg 387 15 7,reg 391 15 7,
      reg 392 16 7,reg 406 17 7,reg 408 18 7,reg 409 19 7,reg 410 20 7,reg 411 21 7,
      reg 413 21 7,reg 414 21 7,reg 416 22 7,reg 417 23 7,reg 418 24 7,reg 420 24 7,
      reg 433 24 7,reg 435 25 7,reg 437 26 7,reg 439 27 7,reg 440 27 7,reg 441 27 7,
      reg 442 27 7,reg 443 27 7,reg 444 27 7] }

def nextWrite (account left : Nat) : Route.Piece :=
  { stack := [word 0,word left,word 0,word ownerKey,word (ascii "StorageWrite")]
    checks := []
    sys := [word left,word 0,word (ascii "StorageWrite"),word left,word 0,word ownerKey,word account]
    path := [reg 445 28 7,reg 447 28 7,reg 448 29 7,reg 450 30 7,reg 452 31 7,
      reg 454 32 7,reg 455 32 7,reg 456 32 7,reg 457 32 7,reg 458 32 7,reg 459 32 7] }

def rejectWrite (atCall : Write) (left : Nat) : Route :=
  { stack := #[word 1,ptr 2 5,word left,ptr 3 (atCall.offset+9),word 1,ptr 32 0,ptr 32 1]
    checks := #[]
    sys := #[word left,word 1,ptr 32 0,ptr 32 1]
    path := match atCall with
      | .counter => [reg 445 28 7,reg 485 28 7,reg 487 29 7,reg 488 30 7,reg 490 31 7,
          reg 492 32 7,reg 493 33 7,reg 494 34 7,exitReg 34]
      | .owner => [reg 460 33 7,reg 475 33 7,reg 477 34 7,reg 478 35 7,reg 480 36 7,
          reg 482 37 7,reg 483 38 7,reg 484 39 7,exitReg 39] }

def finishWrite (left : Nat) : Route :=
  { stack := #[word 0,word left,ptr 32 0,ptr 2 5,word left,ptr 3 14,word 0,ptr 32 0,ptr 32 0]
    checks := #[]
    sys := #[word left,word 0]
    path := [reg 460 33 7,reg 462 33 7,reg 463 34 7,reg 465 35 7,reg 467 36 7,reg 468 37 7,
      reg 470 38 7,reg 472 39 7,reg 473 40 7,reg 474 41 7,exitReg 41] }

inductive RouteKind where
  | firstFails
  | secondFails
  | writes

def RouteKind.plan (stage : RouteKind) (counter account g : Nat) : Route :=
  let start := beginWrite counter account g
  let second := nextWrite account (g-5000)
  match stage with
  | .firstFails => start.before (rejectWrite .counter g)
  | .secondFails => start.before (second.before (rejectWrite .owner (g-5000)))
  | .writes => start.before (second.before (finishWrite (g-5000-5000)))

def RouteKind.receipt (stage : RouteKind) (s : World) (counter account g : Nat) : Receipt :=
  match stage with
  | .firstFails => deniedFirst s counter g
  | .secondFails => deniedSecond s counter account g
  | .writes => accepted s counter account g

def RouteKind.covers (stage : RouteKind) (g : Nat) : Prop :=
  match stage with
  | .firstFails => g < 5000
  | .secondFails => 5000 ≤ g ∧ g < 10000
  | .writes => 10000 ≤ g

end MeteredCounter.Constructor
