import MeteredOZGoals

/-! Independent candidate trajectories and symbolic memory for the original
OZ class. Validation uses the same register transitions and field-equation
checker as the Payment balances path. Its internal gas coordinate starts at
53920. Add a fixed offset to every symbolic debit on a given route so that
each evaluated counter is exactly the test runner's public counter. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open MeteredPayment.Progress

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def View.prepay (v : View) : Nat := if v = .owner then 19280 else 37850
def View.cost (v : View) : Nat := if v = .owner then 18480 else 35770
def View.shift (v : View) := 53920 - v.prepay
def View.height (v : View) : Nat := if v = .owner then 28 else 58
def View.steps (v : View) : Nat := if v = .owner then 33 else 55
def View.used (v : View) : Nat := if v = .owner then 4 else 3

private def ownerSteps : List (Nat × Nat × Nat) :=
  [(122,8,7), (124,9,7), (125,9,7), (126,10,7), (128,10,7), (141,10,7), (143,11,7),
   (145,12,7), (147,13,7), (148,13,7), (149,13,7), (150,13,7), (151,13,7), (152,14,7),
   (154,14,7), (155,15,7), (169,16,7), (171,17,7), (172,18,7), (173,19,7), (174,20,7),
   (176,20,7), (177,20,7), (178,21,7), (180,22,7), (181,22,7), (183,23,7), (185,24,7),
   (187,25,7), (189,26,7), (190,27,7), (192,28,7)]

private def supplySteps : List (Nat × Nat × Nat) :=
  [(589,8,7), (591,9,7), (592,9,7), (593,10,7), (595,10,7), (608,10,7), (610,11,7),
   (611,12,7), (612,13,7), (614,14,7), (4179,16,16), (4181,17,16), (4183,18,16), (4184,18,16),
   (4185,18,16), (4186,18,16), (4187,18,16), (4188,19,16), (4190,19,16), (4191,20,16), (4213,21,16),
   (4214,21,16), (4215,22,16), (4217,23,16), (4219,24,16), (4221,25,16), (4222,25,16), (4223,25,16),
   (4224,25,16), (4225,25,16), (4226,26,16), (4228,26,16), (4229,27,16), (4251,28,16), (4252,28,16),
   (4254,44,16), (4255,45,16), (4257,46,16), (4259,47,16), (4261,48,16), (4263,49,16), (4264,50,16),
   (4265,51,16), (616,51,7), (618,51,7), (620,52,7), (621,52,7), (622,52,7), (623,53,7),
   (624,54,7), (625,55,7), (627,56,7), (628,57,7), (630,58,7)]

def View.rows (v : View) : List Registers :=
  let pcs := if v = .owner then ownerSteps else supplySteps
  (pcs.map fun (pc,ap,f) =>
    reg (if v = .alias ∧ pc < 1000 then pc+1881 else pc) ap f) ++ [exitReg v.height]

theorem rowCount (v : View) : v.rows.length = v.steps := by cases v <;> rfl

private def k (n : Nat) := Cell.fixed (word n)
private def a (s : Int) (i : Nat) := Cell.fixed (ptr s i)
private def g (v : View) (n : Nat) := Cell.sym (.spent (v.shift+n))
private def t := Cell.sym

def View.stack (v : View) : List Cell :=
  if v = .owner then
    [a 2 0,g v 10000,a 3 0,a 4 0,a 4 0,a 1 0,a 5 0,k 1,
     g v 14280,k 0,k 0,k ownerKey,k (ascii "StorageRead"),k 0,t .spender,
     t .high,t .low,t .scaled,t .biased,k 1,g v 19280,a 35 0,
     a 2 4,g v 18480,a 3 7,k 0,a 35 0,a 35 1]
  else
    [a 2 0,g v 10000,a 3 0,a 4 0,a 4 0,a 1 0,a 5 0,k 1,
     g v 27850,k 0,a 2 1,g v 27850,a 3 0,k supplyKey,a 1 7,
     a 0 (if v = .alias then 2497 else 616),k 0,k (ascii "StorageRead"),k 0,
     t .payer,k 1,g v 32850,k 0,k (supplyKey+1),k (ascii "StorageRead"),k 0,
     t .recipient,k 1] ++ List.replicate 16 (k 0) ++
    [g v 37850,a 2 3,g v 35770,a 3 14,k 0,t .payer,t .recipient,a 35 0,
     a 2 3,g v 35770,a 3 14,k 0,a 35 0,a 35 2]

def View.rangeTerms (v : View) : List Term :=
  if v = .owner then [.spent (v.shift+14280),.high,.low,.biased]
  else [.spent (v.shift+27850),.payer,.recipient]

def View.range (v : View) := v.rangeTerms.map t

private def load (v : View) (slot gas : Nat) (value : Term) :=
  [k (ascii "StorageRead"),g v gas,k 0,k slot,g v (gas+5000),k 0,t value]

def View.system (v : View) :=
  if v = .owner then load v ownerKey 14280 .spender
  else load v supplyKey 27850 .payer ++ load v (supplyKey+1) 32850 .recipient

def View.payload (v : View) (s : Int) : List Cell :=
  if s = 1 then v.stack
  else if s = 2 then v.range
  else if s = 3 then v.system
  else if s = 6 then Profile.cairoTesting222.costs.toList.map k
  else if s = 35 then if v = .owner then [t .spender] else [t .payer,t .recipient]
  else []

def View.segment (v : View) (cls : Class) (s : Int) : Array Cell :=
  if s = 0 then ((image cls).map (fun u => Cell.fixed (.felt u))).push (a 6 0)
  else (v.payload s).toArray

def tape (v : View) (cls : Class) : Tape := fun addr =>
  (v.segment cls addr.segment)[addr.offset]?

def cpu (v : View) (cls : Class) :=
  (validate .balances (tape v cls) (image cls).size (exitReg v.height)
    (initial v.entry) v.rows).isSome

theorem cpu_sound {v : View} {cls : Class} (h : cpu v cls) :
    Chain .balances (tape v cls) (image cls).size (exitReg v.height) (initial v.entry) v.rows :=
  sound h

#print axioms rowCount
#print axioms cpu_sound
end MeteredOZ
