import MeteredOZSpendAmount

/-! The static obligations come from the original 2.22.0 program. Indices
are absolute execution-segment slots, translated by the stack displacement
of each shared subroutine. A mismatch on any reachable route rejects the
class before a witness or a storage state is provided. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredTrace MeteredPayment

namespace MeteredOZ.Spend

def sendEntry : Entry :=
  ⟨.external,232670485425082704932579856502088130646006032362877466777181098476241604910,
    1091,spendPorts⟩

def approveEntry : Entry :=
  ⟨.external,949021990203918389843157787496164629863144228991510976554585288817234167820,
    1857,spendPorts⟩

def spendEntry : Entry :=
  ⟨.external,1555377517929037318987687899825758707538299441176447799544473656894800517992,
    1431,spendPorts⟩

def infoRows (i who : Nat) : List Fact :=
  [.lit i (ascii "GetExecutionInfo"),.load i 3 0,.load (i+2) 3 4,.load who (i+2) 2]

def singleRows : List Fact :=
  [.load 18 4 0,.plus 24 4 1,.load 27 24 0,.plus 29 24 1,.load 32 29 0]

def sendHead : Need :=
  .equations singleRows ⋏ₛ .equations (infoRows 37 40) ⋏ₛ .nonzero 40 ⋏ₛ .nonzero 18 ⋏ₛ
  .equations [.plus 41 1 6,.copy 43 0,.plus 44 3 5,.copy 45 40,.copy 46 18,
    .copy 47 27,.copy 48 32]

def rawBalance (d hash offset who : Nat) : List Fact :=
  [.lit d balanceBase,.load d hash offset,.load who hash (offset+1),.load (d+1) hash (offset+2)]

def rawGrant (d hash who spender : Nat) : List Fact :=
  [.lit d grantBase,.load d hash 0,.load who hash 1,.load (d+1) hash 2,
   .load (d+1) hash 3,.load spender hash 4,.load (d+2) hash 5]

def storageRows (sys key data cmd tag cursor : Nat) (write : Bool) : List Fact :=
  [.lit cmd (ascii (if write then "StorageWrite" else "StorageRead")),
   .load cmd sys cursor,.load key sys (cursor+3),
   .lit tag 0,.load tag sys (cursor + if write then 6 else 5),
   .load data sys (cursor + if write then 4 else 6)]

def readPair (i : Nat) : Need :=
  .equations (storageRows (i+2) (i+3) (i+9) (i+7) (i+8) 0 false) ⋏ₛ
  .equations (storageRows (i+2) (i+13) (i+16) (i+14) (i+15) 7 false) ⋏ₛ
  .equations [.load (i+9) i 0,.load (i+16) i 1,.plus (i+13) (i+3) 1,
    .plus (i+35) i 2,.plus (i+37) (i+2) 14,.copy (i+39) (i+9),.copy (i+40) (i+16)]

def writePair (i sys key lo hi : Nat) : Need :=
  .equations (storageRows sys key lo (i+1) (i+2) 0 true) ⋏ₛ
  .equations [.plus (i+5) key 1] ⋏ₛ
  .equations (storageRows sys (i+5) hi (i+6) (i+7) 7 true)

def eventRows (i sys topic a b lo hi : Nat) : List Fact :=
  [.copy i a,.copy (i+1) b,.copy (i+2) lo,.copy (i+3) hi,
   .lit (i+10) topic,.load (i+10) (i+6) 0,.load i (i+6) 1,.load (i+1) (i+6) 2,
   .load (i+2) (i+7) 0,.load (i+3) (i+7) 1,
   .copy (i+12) (i+6),.plus (i+13) (i+6) 3,.copy (i+14) (i+7),.plus (i+15) (i+7) 2,
   .lit (i+16) (ascii "EmitEvent"),.load (i+16) sys 0,
   .load (i+12) sys 2,.load (i+13) sys 3,.load (i+14) sys 4,.load (i+15) sys 5,
   .lit (i+17) 0,.load (i+17) sys 7,.plus (i+20) sys 8]

def resultRows (i sys : Nat) : List Fact :=
  [.lit (i+1) 1,.load (i+1) i 0,.copy (i+7) i,.plus (i+8) i 1,.copy (i+5) sys]

/-- Debit and credit both use the same map normalization before reading
and before writing. A second access to the same key is still checked. -/
def takeRows (b : Nat) : Need :=
  .equations (rawBalance (b+52) (b+43) 0 (b+45)) ⋏ₛ normalize (b+53) (b+41) ⋏ₛ
  .equations [.plus (b+61) (b+41) 3,.copy (b+63) (b+44),.copy (b+64) (b+60)] ⋏ₛ
  readPair (b+61) ⋏ₛ debit (b+96) (b+100) (b+101) (b+47) (b+48) (b+107) ⋏ₛ
  .equations (rawBalance (b+123) (b+43) 3 (b+45)) ⋏ₛ normalize (b+124) (b+119) ⋏ₛ
  writePair (b+132) (b+98) (b+131) (b+121) (b+122) ⋏ₛ
  .equations [.plus (b+141) (b+119) 3,.plus (b+143) (b+43) 6,.plus (b+144) (b+98) 14]

def giveRows (b : Nat) : Need :=
  .equations (rawBalance (b+146) (b+143) 0 (b+46)) ⋏ₛ normalize (b+147) (b+141) ⋏ₛ
  .equations [.plus (b+155) (b+141) 3,.copy (b+157) (b+144),.copy (b+158) (b+154)] ⋏ₛ
  readPair (b+155) ⋏ₛ credit (b+190) (b+194) (b+195) (b+47) (b+48) (b+196) ⋏ₛ
  .equations (rawBalance (b+211) (b+143) 3 (b+46)) ⋏ₛ normalize (b+212) (b+207) ⋏ₛ
  writePair (b+220) (b+192) (b+219) (b+209) (b+210) ⋏ₛ
  .equations [.plus (b+232) (b+192) 14,.copy (b+234) (b+232),.copy (b+264) (b+257)] ⋏ₛ
  .equations (eventRows (b+237) (b+234) sent (b+45) (b+46) (b+47) (b+48)) ⋏ₛ
  .equations (resultRows (b+268) (b+264))

def permitRows (b : Nat) : Need :=
  .nonzero (b+44) ⋏ₛ .nonzero (b+45) ⋏ₛ
  .equations (rawGrant (b+50) (b+42) (b+44) (b+45)) ⋏ₛ normalize (b+52) (b+40) ⋏ₛ
  writePair (b+60) (b+43) (b+59) (b+46) (b+47) ⋏ₛ
  .equations [.plus (b+69) (b+43) 14,.plus (b+96) (b+40) 3,
    .plus (b+98) (b+42) 6,.copy (b+99) (b+92)] ⋏ₛ
  .equations (eventRows (b+72) (b+69) approved (b+44) (b+45) (b+46) (b+47))

def approveGoal : Need :=
  .equations singleRows ⋏ₛ .equations (infoRows 37 44) ⋏ₛ
  .equations [.plus 40 1 6,.copy 42 0,.plus 43 3 5,.copy 45 18,.copy 46 27,.copy 47 32] ⋏ₛ
  permitRows 0 ⋏ₛ .equations (resultRows 103 99)

def finite : Need :=
  (.nonzero 110 ⋎ₛ (.equations [.plus 109 111 (limb-1)] ⋏ₛ .nonzero 111)) ⋏ₛ
  debit 104 108 109 55 56 118 ⋏ₛ
  .equations [.copy 134 130,.plus 136 51 6,.copy 137 106,.copy 138 53,.copy 139 54,
    .copy 140 132,.copy 141 133] ⋏ₛ permitRows 94

def unlimited : Need :=
  .equations [.lit 110 0,.plus 109 111 (limb-1),.lit 111 0,.copy 190 104,
    .plus 192 51 6,.copy 193 106]

def delegatedHead : Need :=
  .equations [.load 18 4 0,.plus 24 4 1,.load 27 24 0,.plus 33 24 1,.load 36 33 0,
    .plus 38 33 1,.load 41 38 0] ⋏ₛ .equations (infoRows 46 54) ⋏ₛ
  .equations [.plus 49 1 9,.copy 51 0,.plus 52 3 5,.copy 53 18,.copy 55 36,.copy 56 41] ⋏ₛ
  .equations (rawGrant 59 51 53 54) ⋏ₛ normalize 61 49 ⋏ₛ
  .equations [.plus 69 49 3,.copy 71 52,.copy 72 68,.plus 108 110 (limb-1)] ⋏ₛ
  readPair 69 ⋏ₛ (finite ⋎ₛ unlimited) ⋏ₛ .nonzero 18 ⋏ₛ .nonzero 27 ⋏ₛ
  .equations [.copy 197 190,.copy 199 192,.copy 200 193,.copy 201 18,.copy 202 27,
    .copy 203 55,.copy 204 56]

def body (pc b : Nat) : Point := ⟨pc,b+49,8,[]⟩
def midway (pc b : Nat) : Point := ⟨4754,b+145,b+51,[(pc+2,8)]⟩

def transfers (cls : Class) (pc b : Nat) :=
  covers cls (body pc b) [b+45] (.next (midway pc b)) (takeRows b) &&
  covers cls (midway pc b) [b+46] (.exit (b+277)) (giveRows b)

def sends (cls : Class) :=
  covers cls ⟨sendEntry.offset,8,8,[]⟩ [] (.next (body 1272 0)) sendHead && transfers cls 1272 0

def permits (cls : Class) := covers cls ⟨approveEntry.offset,8,8,[]⟩ [] (.exit 112) approveGoal

def spends (cls : Class) :=
  covers cls ⟨spendEntry.offset,8,8,[]⟩ [] (.next (body 1650 156)) delegatedHead &&
    transfers cls 1650 156

def target (table : Table) (cls : Class) : Bool :=
  MeteredABI.validate table && decide (cls.entries = table.map Prod.fst) &&
  decide (sendEntry ∈ cls.entries ∧ approveEntry ∈ cls.entries ∧ spendEntry ∈ cls.entries) &&
  sends cls && permits cls && spends cls

end MeteredOZ.Spend
