import MeteredCounterPolicyPair

/-! Construct finite assigned traces for both independently checked
frames. These candidate registers, cells and hints are never premises
of the soundness proof. The caller uses disjoint private
spans 33:0..1 and 33:1..2 for an event key and a one-word reply. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

namespace Plan

private abbrev width := AddressTest.unit

def invokeChild (target fee left raw : Nat) : Route.Piece :=
  let hi := target / width
  let lo := target % width
  { stack := [word hi,word lo,word (hi*width),word ((2^128-width)+lo),word 1,ptr 4 0,
      word fee,word delegatedSelector,word (ascii "CallContract"),word 0,ptr 33 1,ptr 33 2,
      word 1,word raw]
    checks := [hi,lo,(2^128-width)+lo]
    sys := [word (ascii "CallContract"),word fee,word target,word delegatedSelector,
      ptr 4 0,ptr 4 0,word left,word 0,ptr 33 1,ptr 33 2]
    path := [reg 811 27 21,reg 813 28 21,reg 814 29 21,reg 815 30 21,reg 816 31 21,reg 818 31 21,
      reg 819 31 21,reg 821 32 21,reg 822 33 21,reg 824 34 21,reg 826 35 21,reg 827 35 21,
      reg 828 35 21,reg 829 35 21,reg 830 35 21,reg 831 35 21,reg 832 35 21,reg 833 36 21,
      reg 835 36 21,reg 836 37 21,reg 837 38 21,reg 838 39 21,reg 842 39 21,reg 843 40 21] }

def ok (count left stop : Nat) : List Value :=
  [ptr 2 count,word left,ptr 3 stop,word 0,word 0,word 0,ptr 32 0,
   ptr 2 count,word left,ptr 3 stop,word 0,ptr 32 0,ptr 32 0]

def denied (left : Nat) : Route :=
  { stack := ([word left,word left,word 1,word 1,word 0] ++
      List.replicate 29 (word 0) ++ ok 5 (left+35060) 17).toArray
    checks := #[]
    sys := #[]
    path := [reg 845 40 21,reg 846 41 21,reg 847 42 21,reg 849 43 21,reg 856 43 21,reg 858 44 21,
      reg 859 45 21,reg 861 45 21,reg 863 74 21,reg 865 75 21,reg 867 76 21,reg 869 77 21,
      reg 1018 77 21,reg 1020 78 21,reg 1022 79 21,reg 1024 80 21,reg 293 80 7,reg 295 80 7,
      reg 297 81 7,reg 298 82 7,reg 299 83 7,reg 300 84 7,reg 302 85 7,reg 303 86 7,
      reg 304 87 7,exitReg 87] }

def allowed (left value : Nat) : Route.Piece :=
  let g := left+100
  { stack := [word left,word g,word 0,word 1,word 1,word 0,word key,word (ascii "StorageRead"),
      word 0,word value,word 1]
    checks := [value]
    sys := [word (ascii "StorageRead"),word g,word 0,word key,word (g-5000),word 0,word value]
    path := [reg 851 40 21,reg 852 41 21,reg 854 42 21,reg 856 43 21,reg 858 44 21,reg 859 45 21,
      reg 871 45 21,reg 873 46 21,reg 875 47 21,reg 877 48 21,reg 878 48 21,reg 879 48 21,
      reg 880 48 21,reg 881 48 21,reg 882 49 21,reg 884 49 21,reg 885 50 21,reg 907 51 21,
      reg 908 51 21] }

def underflow (amount value fee : Nat) : Route :=
  let shifted := (value+2^128)-amount
  { stack := ([word 0,word (value+feltModulus-amount),word shifted] ++
      List.replicate 12 (word 0) ++ [ptr 1 21,ptr 0 1053,word underflowWord,ptr 1 68,ptr 0 1161,
      ptr 32 0,ptr 32 0,ptr 32 1] ++ Update.returns 7 fee 24 1).toArray
    checks := #[shifted]
    sys := #[]
    path := [reg 909 52 21,reg 911 53 21,reg 913 54 21,reg 914 54 21,reg 1049 54 21,reg 1051 66 21,reg 1157 68 68,
      reg 1159 69 68,reg 1145 71 71,reg 1147 72 71,reg 1148 72 71,reg 1149 73 71,reg 1151 74 71,
      reg 1161 74 68,reg 1053 74 21,reg 1055 75 21,reg 1056 76 21,reg 1058 77 21,reg 1060 78 21,
      reg 1061 79 21,reg 1062 80 21] ++ Update.decrease.finalPanic }

def write (value g : Nat) : Route.Piece :=
  { stack := [word 1,word value,word g,word 0,word key,word (ascii "StorageWrite")]
    checks := [value]
    sys := [word (ascii "StorageWrite"),word g,word 0,word key,word value]
    path := [reg 909 52 21,reg 916 53 21,reg 917 53 21,reg 918 54 21,reg 920 55 21,reg 922 56 21,reg 924 57 21,
      reg 925 57 21,reg 926 57 21,reg 927 57 21,reg 928 57 21,reg 929 57 21] }

def emit (amount g : Nat) : Route.Piece :=
  { stack := [word 0,ptr 33 0,ptr 34 0,word 3,word amount,word 0,word 1,
      word g,word decreasedKey,word g,ptr 33 0,ptr 33 1,ptr 34 0,ptr 34 1,word (ascii "EmitEvent")]
    checks := []
    sys := [word g,word 0,word (ascii "EmitEvent"),word g,ptr 33 0,ptr 33 1,ptr 34 0,ptr 34 1]
    path := [reg 930 58 21,reg 932 58 21,reg 934 59 21,reg 936 60 21,reg 938 61 21,reg 939 62 21,
      reg 941 63 21,reg 947 64 21,reg 949 64 21,reg 975 64 21,reg 976 65 21,reg 978 66 21,
      reg 979 66 21,reg 980 66 21,reg 981 67 21,reg 982 68 21,reg 984 69 21,reg 985 70 21,
      reg 987 71 21,reg 1000 71 21,reg 1002 72 21,reg 1003 72 21,reg 1004 72 21,reg 1005 72 21,
      reg 1006 72 21,reg 1007 72 21,reg 1008 72 21] }

def failedWrite (g : Nat) : Route :=
  { stack := ([word 1] ++ List.replicate 16 (word 0) ++ Update.returns 7 g 33 1).toArray
    checks := #[]
    sys := #[word g,word 1,ptr 32 0,ptr 32 1]
    path := [reg 930 58 21,reg 1037 58 21,reg 1039 74 21,reg 1041 75 21,reg 1042 76 21,reg 1044 77 21,
      reg 1046 78 21,reg 1047 79 21,reg 1048 80 21] ++ Update.decrease.finalPanic }

def failedEvent (g : Nat) : Route :=
  { stack := ([word 1,word 0] ++ Update.returns 7 g 41 1).toArray
    checks := #[]
    sys := #[word g,word 1,ptr 32 0,ptr 32 1]
    path := [reg 1009 73 21,reg 1025 73 21,reg 1027 74 21,reg 1029 75 21,reg 1030 76 21,reg 1032 77 21,
      reg 1034 78 21,reg 1035 79 21,reg 1036 80 21] ++ Update.decrease.finalPanic }

def finish (g : Nat) : Route :=
  { stack := ([word 0,word (g-1000)] ++ ok 7 (g-1000+10) 39).toArray
    checks := #[]
    sys := #[word (g-1000),word 0]
    path := [reg 1009 73 21,reg 1011 73 21,reg 1012 74 21,reg 1014 75 21,reg 1016 76 21,reg 1018 77 21,
      reg 1020 78 21,reg 1022 79 21,reg 1024 80 21,reg 293 80 7,reg 295 80 7,reg 297 81 7,
      reg 298 82 7,reg 299 83 7,reg 300 84 7,reg 302 85 7,reg 303 86 7,reg 304 87 7,
      exitReg 87] }

def debit (amount old left : Nat) : Route :=
  let fee := left+100-5000
  if old < amount then underflow amount old fee
  else (write (old-amount) fee).before <|
    if left < 9900 then failedWrite fee
    else (emit amount (fee-5000)).before
      {(if left < 10900 then failedEvent (fee-5000) else finish (fee-5000))
        with data := #[amount]}

/-- The host reply and the optional event occupy disjoint private cells.
Do not assume any arrangement of a third-party witness. -/
def prefixPlan (amount target g left raw : Nat) (t : Route) : Route :=
  (Update.decrease.start amount g).before <|
    (Update.decrease.paid target (g-5000)).before <|
    (invokeChild target (g-5000) left raw).before {t with keys := #[decreasedKey,raw]}

def main (j : Job) (left raw : Nat) : Route :=
  let old := j.before.get key
  prefixPlan j.amount (j.before.get ownerKey) (j.budget-63400) left raw <|
    if raw = 0 then denied left else (allowed left old).before (debit j.amount old left)

def child (g bit : Nat) : Route :=
  { stack := #[ptr 2 0,word g,ptr 3 0,ptr 4 0,ptr 4 0,ptr 1 0,ptr 5 0,word 1,
      word g,word 0,ptr 32 0,word bit,ptr 2 1,word (g+8430),ptr 3 0,word 0,ptr 32 0,ptr 32 1]
    checks := #[g]
    sys := #[]
    path := [reg 7 8 7,reg 9 9 7,reg 10 9 7,reg 11 10 7,reg 13 10 7,reg 26 10 7,
      reg 28 11 7,reg 30 12 7,reg 31 12 7,reg 33 13 7,reg 35 14 7,reg 36 15 7,
      reg 38 16 7,reg 39 17 7,reg 41 18 7,exitReg 18] }

/-- The child uses its own code segment. -/
def memory (q : Request) (r : Receipt) (t : Route) (seg : Int) : Array Value :=
  if seg = 0 then ((image q.cls).toList.map Value.felt ++ [ptr 6 0]).toArray
  else t.memory q r seg

def witness (q : Request) (e : Entry) (r : Receipt) (t : Route) : Witness :=
  let f : Trace.Fixture := ⟨⟨"starknet",by decide⟩,#[Port.rc.name],.base,⟨0,0⟩,
    image q.cls,initial e,t.path.toArray,Segments.cells (memory q r t) Route.ids,
    inputs q e,#[],.executed⟩
  let w : Witness := ⟨f,⟨32,0⟩,⟨32,r.outcome.words.length⟩⟩
  {w with fixture := {f with publicOutput := outputs e r w}}

end Plan

/-- Produce a candidate. Always run verify against the expected public
inputs and bit. The procedure does not decide the validity of a pair. -/
def proposal (j : Job) (allow : Bool) : Execution :=
  let q := invoke j.caller j.owner j.before j.amount j.budget
  let a := Policy.query allow j.owner (j.before.get ownerKey) j.policyBefore (childBudget j.budget)
  let child := Policy.response allow j.policyBefore a.budget
  let r := expected j.before j.amount j.budget allow
  ⟨r,child,j.policyBefore,
   (Plan.main j child.remaining allow.toNat).fixture q external228 r,
   Plan.witness a Policy.method child (Plan.child a.gas allow.toNat)⟩

end MeteredCounter.Callback
