import HairyCairoChecker.Source.Invert
import HairyCairoChecker.Sha256
import HairyCairoChecker.TokenMachine

/-! # ERC20 decimals at the two compiled entry offsets -/

namespace HairyCairoChecker.TokenTrace.Decimals

open HairyCairoSpec HairyCairoSpec.Casm

open HairyCairoChecker.Source.Invert

/-- Run to the caller sentinel, with arbitrary immutable witness cells. -/
abbrev Halt := HairyCairoChecker.Source.Invert.Halt

/-- Empty calldata, no inherited frame and the one required range check.
Gas is the counter after reserving the entry cost. -/
def Input (m : Nat → Felt) (g sys data : Felt) : Prop :=
  m 9993 = 12000 ∧ m 9994 = g ∧ m 9995 = sys ∧ m 9996 = data ∧ m 9997 = data ∧
  m 9998 = 0 ∧ m 9999 = 0 ∧ g.val < 2^128 ∧ (m 12000).val < 2^128

private theorem disjoint {x y : Felt} (a : x.val < 2^128) (b : y.val < 2^128) :
    x + 340282366920938463463374607431768211456 ≠ y := by
  intro eq
  have h := congrArg Fin.val eq
  rw [Felt.val_add_of_lt (by
    change x.val + 340282366920938463463374607431768211456 < PRIME
    have := PRIME_eq; omega)] at h
  change x.val + 340282366920938463463374607431768211456 = y.val at h
  omega

private theorem diff {x y : Felt} : x + y = y ↔ x = 0 := by
  constructor
  · intro h
    apply Fin.ext
    have := congrArg Fin.val h
    have hx := x.isLt
    have hy := y.isLt
    rw [Felt.val_add] at this
    change x.val = 0
    simp only [PRIME_eq] at *
    omega
  · rintro rfl; simp

/-- Exact constraints on the witness, including the unconstrained
choice of the return buffer and any nonzero true hint. -/
def Shape (m : Nat → Felt) (g sys : Felt) (t : Registers) : Prop :=
  m 10000 ≠ 0 ∧ m 10001 = g ∧ m 12000 = m 10001 ∧ m 10002 = 0 ∧
  18 = m 10004 ∧ m (m 10003).val = m 10004 ∧
  12001 = m 10005 ∧ m 10001 + 8430 = m 10006 ∧ sys = m 10007 ∧ 0 = m 10008 ∧
  m 10003 = m 10009 ∧ m 10003 + 1 = m 10010 ∧ t = ⟨0,10011,0⟩

private def refSites : List (Nat × Nat) :=
  [(2411,722405534170316800),
   (2412,7),
   (2413,5198983563776262144),
   (2414,340282366920938463463374607431768211456),
   (2415,4612389708016222207),
   (2418,5198702088799944698),
   (2419,0),
   (2420,4612389708016222207),
   (2421,5199827967231950845),
   (2422,145944781866893311),
   (2423,4),
   (2424,74168662805676031),
   (2425,13),
   (2437,290341444919459839),
   (2438,1),
   (2439,5189976364521848832),
   (2440,18),
   (2441,4611826758063128575),
   (2442,5198983563776196608),
   (2443,1),
   (2444,5198420613822906368),
   (2445,8430),
   (2446,5191102238658887680),
   (2447,5189976364521848832),
   (2448,0),
   (2449,5193354034177605632),
   (2450,5198420613822775296),
   (2451,1),
   (2452,2345108766317314046)]

private def optSites : List (Nat × Nat) :=
  [(2283,722405534170316800),
   (2284,16),
   (2285,5198983563776262144),
   (2286,340282366920938463463374607431768211456),
   (2287,4612389708016222207),
   (2299,5198702088799944698),
   (2300,0),
   (2301,4612389708016222207),
   (2302,5199827967231950845),
   (2303,145944781866893311),
   (2304,16),
   (2305,5189976364521848833),
   (2306,18),
   (2307,5188287510366617600),
   (2308,5198983563776196608),
   (2309,1),
   (2310,5198420613822906368),
   (2311,8430),
   (2312,5191102238658887680),
   (2313,5189976364521848832),
   (2314,0),
   (2315,5193354034177605632),
   (2316,5198420613822775296),
   (2317,1),
   (2318,2345108766317314046)]

/-- The two known machine layouts. -/
inductive Layout where
  /-- Stock class. -/
  | stock
  /-- Optimizer output. -/
  | optimized

private def sites : Layout → List (Nat × Nat)
  | .stock => refSites
  | .optimized => optSites

/-- Entry PC including the one-word relocation. -/
def entry : Layout → Nat
  | .stock => 2411
  | .optimized => 2283

/-- Selector from the pinned ERC20 ABI. -/
def selector : Nat :=
  134830404806214277570220174593674215737759987247891306080029841794115377321

/-- Unique selector, exact name, builtin order and checked words.
Includes the alternative withdrawal path up to its contradiction. -/
def accepts (l : Layout) (p : Program) : Bool :=
  p.words.size < 9993 && p.words.all (· < PRIME) &&
  (match p.entries.filter (fun e => e.selector == selector || e.name == "decimals") with
   | [e] => e.selector == selector && e.name == "decimals" && e.offset + 1 == entry l &&
      e.builtins == ["range_check"]
   | _ => false) &&
  (sites l).all fun q => q.1 > 0 && p.words[q.1 - 1]? == some q.2

/-- Load the entire class at the relocation used by the checker. -/
def Resident (p : Program) (m : Nat → Felt) : Prop :=
  Loaded (mem m) 1 (p.words.toList.map Int.ofNat)

private theorem matchesCode {l : Layout} {p : Program} {m : Cells}
    (a : accepts l p) (load : Resident p m) : Matches m (sites l) := by
  intro q h
  have used := List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).2 q h
  obtain ⟨positive,hw⟩ := Bool.and_eq_true_iff.mp used
  have pos : q.1 > 0 := of_decide_eq_true positive
  have found : p.words[q.1 - 1]? = some q.2 := eq_of_beq hw
  obtain ⟨bound,word⟩ := Array.getElem?_eq_some_iff.mp found
  have read := load (q.1 - 1) (by simpa)
  have addr : 1 + (q.1 - 1) = q.1 := by omega
  simpa [mem,addr,Felt.ofInt_natCast,word] using read

-- Both layouts must derive this same formula. The two unexamined tails
-- remain arbitrary propositions until their prefixes are proved impossible.
private def constraints (m : Cells) (t : Registers) (low extra : Prop) : Prop :=
  if m 10000 = 0 then
    m 9994 + 340282366920938463463374607431768211456 = m 10001 ∧
    m (m 9993).val = m 10001 ∧ low
  else
    m 10001 + 0 = m 9994 ∧ m (m 9993).val = m 10001 ∧ m 10002 + m 9996 = m 9997 ∧
    if m 10002 = 0 then
      18 = m 10004 ∧ m (m 10003).val = m 10004 ∧
      m 9993 + 1 = m 10005 ∧ m 10001 + 8430 = m 10006 ∧ m 9995 = m 10007 ∧ 0 = m 10008 ∧
      m 10003 = m 10009 ∧ m 10003 + 1 = m 10010 ∧ Halt m ⟨(m 9999).val,10011,(m 9998).val⟩ t
    else extra

private theorem discharge (m : Cells) (g sys data : Felt) (t : Registers)
    (inputs : Input m g sys data) (low extra : Prop) :
    constraints m t low extra ↔ Shape m g sys t := by
  obtain ⟨rc,gas,system,lo,hi,fp,pc,hg,hr⟩ := inputs
  unfold constraints Halt
  rw [gas,rc,system,lo,hi,fp,pc,diff,Fin.add_zero,haltZero m ⟨(0 : Felt).val,10011,(0 : Felt).val⟩ t (by decide)]
  by_cases flag : m 10000 = 0
  · rw [ite_eq_left flag]
    exact iff_of_false (fun h => disjoint hg hr (h.1.trans h.2.1.symm)) (fun h => h.1 flag)
  rw [ite_eq_right flag]
  by_cases empty : m 10002 = 0
  · rw [ite_eq_left empty]
    exact ⟨fun h => ⟨flag,h⟩,fun h => h.2⟩
  · exact iff_of_false (fun h => empty h.2.2.1) (fun h => empty h.2.2.2.1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem generated {m : Cells} (l : Layout) (t : Registers)
    (h : Matches m (sites l)) :
    ∃ low extra, Halt m ⟨entry l,10000,10000⟩ t ↔ constraints m t low extra := by
  cases l <;> refine ⟨_,_,(expand h t 32 _).property.trans Iff.rfl⟩

/-- Exact characterization of all returning witness assignments. -/
theorem exactPath {l : Layout} {p : Program} {m : Nat → Felt} {g sys data : Felt}
    (a : accepts l p) (load : Resident p m) (args : Input m g sys data) (t : Registers) :
    Halt m ⟨entry l,10000,10000⟩ t ↔ Shape m g sys t := by
  obtain ⟨low,extra,path⟩ := generated l t (matchesCode a load)
  exact path.trans (discharge m g sys data t args low extra)

/-- Empty calldata returns a one-word success, the same system pointer
and one consumed range cell. Gas is measured after the 10,000 entry reserve. -/
def Result (m : Nat → Felt) (g sys : Felt) (t : Registers) : Prop :=
  t = ⟨0,10011,0⟩ ∧ m 10005 = 12001 ∧ (m 10006).val = g.val + 8430 ∧
  m 10007 = sys ∧ m 10008 = 0 ∧ m 10010 = m 10009 + 1 ∧ m (m 10009).val = 18

/-- With a physical output address the field successor is also the
ordinary one-word span. Include the entry reserve in the gas budget. -/
theorem Result.accounting {m : Nat → Felt} {g sys : Felt} {t : Registers}
    (h : Result m g sys t) (address : (m 10009).val < 2^64) :
    (m 10010).val = (m 10009).val + 1 ∧ g.val + 10000 = (m 10006).val + 1570 := by
  obtain ⟨_,_,gas,_,_,span,_⟩ := h
  constructor
  · rw [span,Felt.val_add_of_lt]
    · rfl
    · change (m 10009).val + 1 < PRIME
      have := PRIME_eq
      omega
  · omega

/-- Soundness for arbitrary alternative hint and memory assignments,
assuming the loaded code, entry frame and checked range cell. -/
theorem sound {l : Layout} {p : Program} {m : Nat → Felt} {g sys data : Felt} {t : Registers}
    (a : accepts l p) (load : Resident p m) (args : Input m g sys data)
    (run : Halt m ⟨entry l,10000,10000⟩ t) : Result m g sys t := by
  obtain ⟨_,cost,_,_,v,ptr,rc,gas,sysout,tag,first,last,exit⟩ :=
    (exactPath a load args t).mp run
  refine ⟨exit,rc.symm,?_,sysout.symm,tag.symm,?_,?_⟩
  · rw [← gas,cost,Felt.val_add_of_lt]
    · rfl
    · have hg := args.2.2.2.2.2.2.2.1
      change g.val + 8430 < PRIME
      have := PRIME_eq
      omega
  · rw [← first,last]
  · rw [← first,ptr,v]

private def assign (p : Program) (g sys data : Felt) (i : Nat) : Felt :=
  if i < 9993 then Felt.ofNat' (p.words[i-1]?.getD 0)
  else if i == 9993 then 12000
  else if i == 9994 || i == 10001 || i == 12000 then g
  else if i == 9995 || i == 10007 then sys
  else if i == 9996 || i == 9997 then data
  else if i == 10000 then 1
  else if i == 10003 || i == 10009 then 15000
  else if i == 10004 || i == 15000 then 18
  else if i == 10005 then 12001
  else if i == 10006 then g + 8430
  else if i == 10010 then 15001
  else 0

/-- Construct the entire execution for any admissible gas and context pointers.
Neither the hint answers nor an existing CPU trace are premises. -/
theorem construct {l : Layout} {p : Program} (a : accepts l p) (g sys data : Felt)
    (hg : g.val < 2^128) :
    ∃ m : Nat → Felt, Resident p m ∧ Input m g sys data ∧
      Halt m ⟨entry l,10000,10000⟩ ⟨0,10011,0⟩ ∧ Result m g sys ⟨0,10011,0⟩ := by
  let m := assign p g sys data
  have bound : p.words.size < 9993 := by
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at a
    exact a.1.1.1
  have code : Resident p m := by
    intro i hi
    have ib : i < p.words.size := by simpa using hi
    have addr : 1 + i < 9993 := by omega
    simp [mem,m,assign,addr,show 1+i-1 = i by omega,Array.getElem?_eq_getElem ib,Felt.ofInt_natCast]
  have args : Input m g sys data := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hg,hg⟩
  have run := (exactPath a code args ⟨0,10011,0⟩).mpr
    ⟨by change (1 : Felt) ≠ 0; decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨m, code, args, run, sound a code args run⟩


open HairyCairoSpec.Host.Token

/-- Logical call of the default getter. -/
def observation (token caller : Nat) : Call :=
  ⟨"decimals",[],token,caller,true,[18],[]⟩

/-- Two directions of the contract at the fixed relocation. Every admissible
entry has a witness. All returning witnesses agree on the logical getter,
including when the allocation choice differs. -/
theorem preservation {l : Layout} {p : Program} (a : accepts l p)
    (k : Keys) (s : HairyCairoSpec.Host.Token.Cells.State) (token caller : Nat) (g sys data : Felt) (hg : g.val < 2^128) :
    call k s (observation token caller) = .ok s ∧
    (∃ m : Nat → Felt, Resident p m ∧ Input m g sys data ∧
      Halt m ⟨entry l,10000,10000⟩ ⟨0,10011,0⟩ ∧ Result m g sys ⟨0,10011,0⟩) ∧
    ∀ (m : Nat → Felt) (t : Registers), Resident p m → Input m g sys data →
      Halt m ⟨entry l,10000,10000⟩ t →
      Result m g sys t ∧ (observation token caller).output = [(m (m 10009).val).val] := by
  obtain ⟨m,loaded,input,path,result⟩ := construct a g sys data hg
  refine ⟨rfl,⟨m,loaded,input,path,result⟩,fun w t hw hi hr => ?_⟩
  have agree := sound a hw hi hr
  exact ⟨agree, by rw [agree.2.2.2.2.2.2]; rfl⟩


/-- Interpret the reviewed constant-return chain at this exact source revision.
The preset selects DefaultConfig and embeds the mixin. The mixin delegates
to the metadata implementation, whose constant resolves to DEFAULT_DECIMALS.
Recognize only the pinned modules. This is a specialized reader and assumes
the reviewed trait resolution and macro expansion. -/
def sourceValue (preset component : String) : Option Nat := do
  guard (Sha256.hexDigest preset.toUTF8 ==
    "afff39c4f74734bd36c1d37f1d5e83d65f723e5706339dbfe6b1b4a201d33966")
  guard (Sha256.hexDigest component.toUTF8 ==
    "a880f52fc3b05e3990b894537cdfc867b4aeddbad04baf908d46fe7d82194b61")
  let root := (preset.splitOn "\n").toArray
  let code := (component.splitOn "\n").toArray
  guard (root[15]?.any (·.contains "DefaultConfig") &&
    root[30]?.any (·.contains "ERC20Component::ERC20MixinImpl<ContractState>"))
  guard (code[295]?.any (·.trimAscii == "ERC20Metadata::decimals(self)".toSlice) &&
    code[215]?.any (·.trimAscii == "Immutable::DECIMALS".toSlice) &&
    code[573]?.any (·.trimAscii == "const DECIMALS: u8 = ERC20Component::DEFAULT_DECIMALS;".toSlice))
  let line ← code[33]?
  let ["pub const DEFAULT_DECIMALS: u8", literal] := line.trimAscii.toString.splitOn " = " | none
  guard (literal.endsWith ";")
  let n ← (literal.dropEnd 1).toString.toNat?
  guard (n < 256)
  return n

/-- A single check ties the interpreted getter to the selected image. -/
def bound (preset component : String) (l : Layout) (p : Program) : Bool :=
  sourceValue preset component == some 18 && accepts l p

/-- A run exists and every returning run agrees with the interpreted source
literal, on the admitted frame and gas domain. -/
theorem getter {preset component : String} {l : Layout} {p : Program}
    (binding : bound preset component l p) (g sys data : Felt) (hg : g.val < 2^128) :
    (∃ m : Nat → Felt, Resident p m ∧ Input m g sys data ∧
      Halt m ⟨entry l,10000,10000⟩ ⟨0,10011,0⟩) ∧
    ∀ (m : Nat → Felt) (t : Registers), Resident p m → Input m g sys data →
      Halt m ⟨entry l,10000,10000⟩ t →
      Result m g sys t ∧ sourceValue preset component = some (m (m 10009).val).val := by
  obtain ⟨value,ok⟩ := Bool.and_eq_true_iff.mp binding
  obtain ⟨m,code,args,path,_⟩ := construct ok g sys data hg
  refine ⟨⟨m,code,args,path⟩,fun w t hw hi hr => ?_⟩
  have agree := sound ok hw hi hr
  exact ⟨agree, by rw [agree.2.2.2.2.2.2]; exact eq_of_beq value⟩

end HairyCairoChecker.TokenTrace.Decimals
