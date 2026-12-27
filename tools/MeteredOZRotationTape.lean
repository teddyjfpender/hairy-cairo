import MeteredOZRotation
import MeteredOZProgress

/-! Constructive witnesses for ownership rotation. A track fixes the
proposed public address. The old owner, caller, contract address and gas
remain symbolic. Segment 32 starts at offset two, leaving the unsupported
transaction and block fields genuinely absent. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress

namespace MeteredOZ.Rotation
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

inductive Route where
  | success | late | denied
  deriving DecidableEq, Repr

structure Track where
  route : Route
  replacement : Nat

def Track.minimum (p : Track) : Nat := match p.route with
  | .success => 98220
  | .late => 97510
  | .denied => 82510

def Track.cost (p : Track) : Nat := match p.route with
  | .success => 98210
  | .late => 97220
  | .denied => 82510

/-- Translate the symbolic Payment step checker's coordinate system only.
The class, calls, world and actual prices are always those of the test runner. -/
def Track.shift (p : Track) := 145500 - p.minimum
def Track.law (p : Track) : Path := if p.route = .denied then .wrong else .success
def Track.height (p : Track) := if p.route = .success then 110 else 109
def Track.used (p : Track) := if p.route = .denied then 7 else 10
def Track.stop (p : Track) : Nat := match p.route with
  | .success => 41
  | .late => 43
  | .denied => 12
def Track.steps (p : Track) : Nat := match p.route with
  | .success => 156
  | .late => 155
  | .denied => 76
def Track.answer (p : Track) : List Nat := match p.route with
  | .success => []
  | .late => [ascii "Syscall out of gas"]
  | .denied => [ascii "Caller is not the owner"]

private def guardSteps : List (Nat × Nat × Nat) :=
  [(233,8,7), (235,9,7), (236,9,7), (237,10,7), (241,10,7), (242,11,7), (256,12,7),
   (258,13,7), (259,14,7), (260,15,7), (261,16,7), (263,16,7), (264,16,7), (266,17,7),
   (267,18,7), (268,19,7), (270,19,7), (283,19,7), (285,20,7), (286,21,7), (287,22,7),
   (288,23,7), (3797,25,25), (3811,25,25), (3813,26,25), (3815,27,25), (3817,28,25), (3818,28,25),
   (3819,28,25), (3820,28,25), (3821,28,25), (3822,29,25), (3824,29,25), (3825,30,25), (3839,31,25),
   (3841,32,25), (3842,33,25), (3843,34,25), (3844,35,25), (3846,35,25), (3847,35,25), (3848,36,25),
   (3850,37,25), (3851,37,25), (3852,37,25), (3853,38,25), (3855,38,25), (3856,39,25), (3857,40,25),
   (3858,41,25)]

private def writeSteps : List (Nat × Nat × Nat) :=
  [(3860,41,25), (3861,42,25), (3863,43,25), (3864,44,25), (3866,45,25), (3867,46,25), (6658,48,48),
   (6660,49,48), (6662,50,48), (6664,51,48), (6666,52,48), (6667,52,48), (6668,52,48), (6669,52,48),
   (6670,52,48), (6671,52,48), (6672,53,48), (6674,53,48), (6675,54,48), (6677,55,48), (6679,56,48),
   (6681,57,48), (6682,57,48), (6683,57,48), (6684,57,48), (6685,57,48), (6686,58,48), (6688,58,48),
   (6689,59,48), (6703,60,48), (6705,61,48), (6706,62,48), (6707,63,48), (6708,64,48), (6710,64,48),
   (6711,64,48), (6712,65,48), (6714,66,48), (6716,67,48), (6718,68,48), (6719,68,48), (6720,68,48),
   (6721,68,48), (6722,68,48), (6723,68,48), (6724,69,48), (6726,69,48), (6727,70,48), (6729,71,48),
   (6731,72,48), (6733,73,48), (6735,74,48), (6737,75,48), (6738,76,48), (6739,77,48), (6519,79,79),
   (6521,80,79), (6523,81,79), (6535,82,79), (6537,82,79), (6539,83,79), (6541,83,79), (6543,84,79),
   (6544,84,79), (6545,84,79), (6546,84,79), (6548,85,79), (6549,86,79), (6551,87,79), (6552,88,79),
   (6553,89,79), (6615,89,79), (6617,90,79), (6618,90,79), (6619,90,79), (6620,90,79), (6621,90,79),
   (6622,90,79), (6623,90,79), (6624,91,79)]

private def committedSteps : List (Nat × Nat × Nat) :=
  [(6626,91,79), (6627,92,79), (6629,93,79), (6631,94,79), (6633,95,79), (6635,96,79), (6637,97,79),
   (6741,97,48), (6743,97,48), (6745,98,48), (6746,99,48), (6747,100,48), (6749,101,48), (6751,102,48),
   (6753,103,48), (3869,103,25), (290,103,7), (292,103,7), (294,104,7), (295,105,7), (296,106,7),
   (297,107,7), (299,108,7), (300,109,7), (301,110,7)]

private def failedSteps : List (Nat × Nat × Nat) :=
  [(6638,91,79), (6640,92,79), (6641,93,79), (6643,94,79), (6645,95,79), (6646,96,79), (6647,97,79),
   (6741,97,48), (6754,97,48), (6756,98,48), (6757,99,48), (6758,100,48), (6760,101,48), (6761,102,48),
   (6762,103,48), (3869,103,25), (290,103,7), (302,103,7), (303,104,7), (304,105,7), (305,106,7),
   (307,107,7), (308,108,7), (309,109,7)]

private def deniedSteps : List (Nat × Nat × Nat) :=
  [(3870,41,25), (3872,89,25), (6648,91,91), (6650,92,91), (6507,94,94), (6509,95,94), (6510,95,94),
   (6511,96,94), (6513,97,94), (6652,97,91), (3874,97,25), (3876,98,25), (3877,99,25), (3879,100,25),
   (3881,101,25), (3882,102,25), (3883,103,25), (290,103,7), (302,103,7), (303,104,7), (304,105,7),
   (305,106,7), (307,107,7), (308,108,7), (309,109,7)]

def Track.rows (p : Track) : List Registers :=
  let body := match p.route with
    | .success => writeSteps ++ committedSteps
    | .late => writeSteps ++ failedSteps
    | .denied => deniedSteps
  ((guardSteps ++ body).map fun (pc,ap,f) => reg pc ap f) ++ [exitReg p.height]

theorem rowCount (p : Track) : p.rows.length = p.steps := by
  rcases p with ⟨_|_|_,n⟩ <;> rfl

private def k (n : Nat) := Cell.fixed (word n)
private def a (s : Int) (i : Nat) := Cell.fixed (ptr s i)
private def g (p : Track) (n : Nat) := Cell.sym (.spent (p.shift+n))
private def v := Cell.sym
private def get := k (ascii "StorageRead")
private def put := k (ascii "StorageWrite")
private def info := k (ascii "GetExecutionInfo")
private def emit := k (ascii "EmitEvent")

private def start (p : Track) : List Cell :=
  let n := p.replacement
  [a 2 0,g p 10000,a 3 0,a 4 0,a 4 1,a 1 0,a 5 0,k 1,g p 76510,k 1,
   k n,k (n/limb),k (n%limb),k (n/limb*limb),k (n%limb+bias),k 1,
   a 4 1,a 4 1,k 0,a 2 4,g p 76510,a 3 0,k n,a 1 7,a 0 290,k 0,k ownerKey,
   get,k 0,v .spender,v .high,v .low,v .scaled,v .biased,k 1,g p 81510,info,k 0,
   a 32 0,v .caller,v .gap]

private def mutate (p : Track) : List Cell :=
  [g p 82510,a 2 7,g p 82510,a 3 12,k p.replacement,a 1 25,a 0 3869,
   k 0,k pendingKey,k 0,put,k 0,g p 87510,k 0,k ownerKey,get,k 0,
   v .spender,v .high,v .low,v .scaled,v .biased,k 1,g p 92510,k 0,k ownerKey,
   put,k 0,g p 97510,a 3 33,k 5,k 0,k 0,k 0,v .spender,k p.replacement,a 1 48,
   a 0 6741,a 33 0,a 34 0,k 1,k 0,k topic,g p 97220,a 33 0,a 33 3,a 34 0,a 34 0,emit]

def Track.stack (p : Track) : List Cell :=
  let ret := [a 2 p.used,g p p.cost,a 3 p.stop,k 1,a 35 0,a 35 1]
  start p ++ match p.route with
  | .success => mutate p ++
    [k 0,g p 98220,g p 98210,a 3 41,k 0,k 0,k 0,a 2 10,g p 98210,a 3 41,
     k 0,k 0,k 0,a 35 0,a 2 10,g p 98210,a 3 41,k 0,a 35 0,a 35 0]
  | .late => mutate p ++ [k 1,k 0,g p 97220,a 3 43,k 1,a 35 0,a 35 1] ++ ret ++ ret
  | .denied => List.replicate 48 (k 0) ++
    [a 1 25,a 0 3874,k (ascii "Caller is not the owner"),a 1 91,a 0 6652,a 35 0,a 35 0,a 35 1]
    ++ ret ++ ret

def Track.range (p : Track) : List Cell :=
  let n := p.replacement
  let split := [v .high,v .low,v .biased]
  [g p 76510,k (n/limb),k (n%limb),k (n%limb+bias)] ++ split ++
    (if p.route = .denied then [] else split)

def Track.system (p : Track) : List Cell :=
  let readOwner := [get,g p 76510,k 0,k ownerKey,g p 81510,k 0,v .spender,
                 info,g p 81510,g p 82510,k 0,a 32 0]
  let changes := [put,g p 82510,k 0,k pendingKey,k 0,g p 87510,k 0,
                  get,g p 87510,k 0,k ownerKey,g p 92510,k 0,v .spender,
                  put,g p 92510,k 0,k ownerKey,k p.replacement,g p 97510,k 0,
                  emit,g p 97220,a 33 0,a 33 3,a 34 0,a 34 0]
  match p.route with
  | .success => readOwner ++ changes ++ [g p 98220,k 0]
  | .late => readOwner ++ changes ++ [g p 97220,k 1,a 35 0,a 35 1]
  | .denied => readOwner

def Track.payload (p : Track) (s : Int) : List Cell :=
  if s = 1 then p.stack
  else if s = 2 then p.range
  else if s = 3 then p.system
  else if s = 4 then [k p.replacement]
  else if s = 6 then Profile.cairoTesting222.costs.toList.map k
  else if s = 32 then [v .caller,v .owner,k entry.selector]
  else if s = 33 ∧ p.route ≠ .denied then [k topic,v .spender,k p.replacement]
  else if s = 35 then p.answer.map k
  else []

def Track.segment (p : Track) (cls : Class) (s : Int) : Array Cell :=
  if s = 0 then ((image cls).map (fun u => Cell.fixed (.felt u))).push (a 6 0)
  else (p.payload s).toArray

def Track.tape (p : Track) (cls : Class) : Tape := fun addr =>
  if base addr.segment ≤ addr.offset then
    (p.segment cls addr.segment)[addr.offset - base addr.segment]?
  else none

#print axioms rowCount
end MeteredOZ.Rotation
