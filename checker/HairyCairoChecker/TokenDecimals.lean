import HairyCairoChecker.Sha256
import HairyCairoChecker.TokenMachine

/-! # ERC20 decimals at the two compiled entry offsets -/

namespace HairyCairoChecker.TokenTrace.Decimals

open HairyCairoSpec HairyCairoSpec.Casm

private abbrev Cells := Nat → Felt
private def mem (m : Cells) : Memory := fun i => some (m i)

private theorem rule (m : Cells) {s t : Registers} {w : Felt} {i : Instruction}
    {d a b : Nat} (fetch : m s.pc = w) (dec : decode w.val = some i)
    (base : i.opcodeExtension = .stone)
    (dst : addr (s.base i.dstRegister) i.off0.val = some d)
    (op0 : addr (s.base i.op0Register) i.off1.val = some a)
    (op1 : op1Address i s (m a) = some b) :
    let o : Operands := ⟨m d,m a,m b,computeRes i.res (m a) (m b)⟩
    Step (mem m) s t ↔ opcodeHolds i s o ∧ nextPc i s o = some t.pc ∧
      nextAp i s o = some t.ap ∧ nextFp i s o = t.fp := by
  constructor
  · intro step
    cases step with
    | @mk _ _ o _ _ _ get decode' _ dst' op0' hd ha op1' hb res ok pc ap fp =>
      simp only [mem,fetch,Option.some.injEq] at get
      subst_vars
      rw [dec] at decode'
      cases decode'
      rw [dst] at dst'; cases dst'
      rw [op0] at op0'; cases op0'
      cases o
      simp only [mem,Option.some.injEq] at hd ha
      subst_vars
      rw [op1] at op1'; cases op1'
      simp only [mem,Option.some.injEq] at hb
      subst_vars
      simp only [vmRes,base] at res
      subst_vars
      exact ⟨ok,pc,ap,fp⟩
  · rintro ⟨ok,pc,ap,fp⟩
    exact .mk (congrArg some fetch) dec (by simp [extensionHolds,base]) dst op0 rfl rfl op1
      rfl (by simp [vmRes,base]) ok pc ap fp

private theorem zeroAddr (n : Nat) : addr n 0 = some n := by simp [addr]

private abbrev reg (pc ap : Nat) : Registers := ⟨pc,ap,10000⟩

/-- Run up to the first execution of the caller's sentinel. -/
def Halt (m : Nat → Felt) (s t : Registers) : Prop :=
  ∃ n, RunIn (mem m) (fun pc => pc ≠ 0) n s t ∧ t.pc = 0

private theorem haltZero (m : Cells) (s t : Registers) (z : s.pc = 0) :
    Halt m s t ↔ t = s := by
  constructor
  · rintro ⟨n,path,_⟩
    exact (path.stop fun h => h z).2
  · rintro rfl
    exact ⟨0, .done _, z⟩

private theorem follow {m : Cells} {s : Registers} {cond : Prop}
    {pc ap fp : Nat} (live : s.pc ≠ 0)
    (effect : ∀ u, Step (mem m) s u ↔ cond ∧ some pc = some u.pc ∧ some ap = some u.ap ∧ fp = u.fp)
    (t : Registers) : Halt m s t ↔ cond ∧ Halt m ⟨pc,ap,fp⟩ t := by
  constructor
  · rintro ⟨n,path,z⟩
    cases path with
    | done => exact (live z).elim
    | @step n _ u _ _ h tail =>
      obtain ⟨ok,hp,ha,hf⟩ := (effect u).mp h
      have eq : u = ⟨pc,ap,fp⟩ := by
        cases u; simp_all
      exact ⟨ok,n,eq ▸ tail,z⟩
  · rintro ⟨ok,n,tail,z⟩
    exact ⟨n+1,.step live ((effect _).mpr ⟨ok,rfl,rfl,rfl⟩) tail,z⟩

set_option maxRecDepth 4096
private theorem ref0 (m : Cells) (t : Registers) (h : m 2411 = 722405534170316800) :
    Halt m (reg 2411 10000) t ↔ True ∧ Halt m ⟨(if m 10000 = 0 then 2413 else (2411 + (m 2412).val) % PRIME),10001,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2411 10000) (t := u)
    (i := (decode (722405534170316800 : Felt).val).get (by decide))
    (d := 10000) (a := 9999) (b := 2412) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2411 1 = some 2412; decide)
  exact step

private theorem ref2 (m : Cells) (t : Registers) (h : m 2413 = 5198983563776262144) :
    Halt m (reg 2413 10001) t ↔ m 9994 + m 2414 = m 10001 ∧ Halt m ⟨2415,10002,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2413 10001) (t := u)
    (i := (decode (5198983563776262144 : Felt).val).get (by decide))
    (d := 10001) (a := 9994) (b := 2414) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2413 1 = some 2414; decide)
  change Step _ _ _ ↔ some (m 9994 + m 2414) = some (m 10001) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref4 (m : Cells) (t : Registers) (h : m 2415 = 4612389708016222207) :
    Halt m (reg 2415 10002) t ↔ m (m 9993).val = m 10001 ∧ Halt m ⟨2416,10002,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2415 10002) (t := u)
    (i := (decode (4612389708016222207 : Felt).val).get (by decide))
    (d := 10001) (a := 9993) (b := (m 9993).val) h (by decide) (by decide) (by decide) (by decide)
    (by change addr (m 9993).val 0 = some (m 9993).val; exact zeroAddr _)
  change Step _ _ _ ↔ some (m (m 9993).val) = some (m 10001) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref7 (m : Cells) (t : Registers) (h : m 2418 = 5198702088799944698) :
    Halt m (reg 2418 10001) t ↔ m 10001 + m 2419 = m 9994 ∧ Halt m ⟨2420,10002,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2418 10001) (t := u)
    (i := (decode (5198702088799944698 : Felt).val).get (by decide))
    (d := 9994) (a := 10001) (b := 2419) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2418 1 = some 2419; decide)
  change Step _ _ _ ↔ some (m 10001 + m 2419) = some (m 9994) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref9 (m : Cells) (t : Registers) (h : m 2420 = 4612389708016222207) :
    Halt m (reg 2420 10002) t ↔ m (m 9993).val = m 10001 ∧ Halt m ⟨2421,10002,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2420 10002) (t := u)
    (i := (decode (4612389708016222207 : Felt).val).get (by decide))
    (d := 10001) (a := 9993) (b := (m 9993).val) h (by decide) (by decide) (by decide) (by decide)
    (by change addr (m 9993).val 0 = some (m 9993).val; exact zeroAddr _)
  change Step _ _ _ ↔ some (m (m 9993).val) = some (m 10001) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref10 (m : Cells) (t : Registers) (h : m 2421 = 5199827967231950845) :
    Halt m (reg 2421 10002) t ↔ m 10002 + m 9996 = m 9997 ∧ Halt m ⟨2422,10003,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2421 10002) (t := u)
    (i := (decode (5199827967231950845 : Felt).val).get (by decide))
    (d := 9997) (a := 10002) (b := 9996) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 10000 (-4) = some 9996; decide)
  change Step _ _ _ ↔ some (m 10002 + m 9996) = some (m 9997) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref11 (m : Cells) (t : Registers) (h : m 2422 = 145944781866893311) :
    Halt m (reg 2422 10003) t ↔ True ∧ Halt m ⟨(if m 10002 = 0 then 2424 else (2422 + (m 2423).val) % PRIME),10003,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2422 10003) (t := u)
    (i := (decode (145944781866893311 : Felt).val).get (by decide))
    (d := 10002) (a := 9999) (b := 2423) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2422 1 = some 2423; decide)
  exact step

private theorem ref13 (m : Cells) (t : Registers) (h : m 2424 = 74168662805676031) :
    Halt m (reg 2424 10003) t ↔ True ∧ Halt m ⟨((2424 + (m 2425).val) % PRIME),10003,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2424 10003) (t := u)
    (i := (decode (74168662805676031 : Felt).val).get (by decide))
    (d := 9999) (a := 9999) (b := 2425) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2424 1 = some 2425; decide)
  exact step

private theorem ref26 (m : Cells) (t : Registers) (h : m 2437 = 290341444919459839) :
    Halt m (reg 2437 10003) t ↔ True ∧ Halt m ⟨2439,((10003 + (m 2438).val) % PRIME),10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2437 10003) (t := u)
    (i := (decode (290341444919459839 : Felt).val).get (by decide))
    (d := 9999) (a := 9999) (b := 2438) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2437 1 = some 2438; decide)
  exact step

private theorem ref28 (m : Cells) (t : Registers) (h : m 2439 = 5189976364521848832) :
    Halt m (reg 2439 10004) t ↔ m 2440 = m 10004 ∧ Halt m ⟨2441,10005,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2439 10004) (t := u)
    (i := (decode (5189976364521848832 : Felt).val).get (by decide))
    (d := 10004) (a := 9999) (b := 2440) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2439 1 = some 2440; decide)
  change Step _ _ _ ↔ some (m 2440) = some (m 10004) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref30 (m : Cells) (t : Registers) (h : m 2441 = 4611826758063128575) :
    Halt m (reg 2441 10005) t ↔ m (m 10003).val = m 10004 ∧ Halt m ⟨2442,10005,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2441 10005) (t := u)
    (i := (decode (4611826758063128575 : Felt).val).get (by decide))
    (d := 10004) (a := 10003) (b := (m 10003).val) h (by decide) (by decide) (by decide) (by decide)
    (by change addr (m 10003).val 0 = some (m 10003).val; exact zeroAddr _)
  change Step _ _ _ ↔ some (m (m 10003).val) = some (m 10004) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref31 (m : Cells) (t : Registers) (h : m 2442 = 5198983563776196608) :
    Halt m (reg 2442 10005) t ↔ m 9993 + m 2443 = m 10005 ∧ Halt m ⟨2444,10006,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2442 10005) (t := u)
    (i := (decode (5198983563776196608 : Felt).val).get (by decide))
    (d := 10005) (a := 9993) (b := 2443) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2442 1 = some 2443; decide)
  change Step _ _ _ ↔ some (m 9993 + m 2443) = some (m 10005) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref33 (m : Cells) (t : Registers) (h : m 2444 = 5198420613822906368) :
    Halt m (reg 2444 10006) t ↔ m 10001 + m 2445 = m 10006 ∧ Halt m ⟨2446,10007,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2444 10006) (t := u)
    (i := (decode (5198420613822906368 : Felt).val).get (by decide))
    (d := 10006) (a := 10001) (b := 2445) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2444 1 = some 2445; decide)
  change Step _ _ _ ↔ some (m 10001 + m 2445) = some (m 10006) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref35 (m : Cells) (t : Registers) (h : m 2446 = 5191102238658887680) :
    Halt m (reg 2446 10007) t ↔ m 9995 = m 10007 ∧ Halt m ⟨2447,10008,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2446 10007) (t := u)
    (i := (decode (5191102238658887680 : Felt).val).get (by decide))
    (d := 10007) (a := 9999) (b := 9995) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 10000 (-5) = some 9995; decide)
  change Step _ _ _ ↔ some (m 9995) = some (m 10007) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref36 (m : Cells) (t : Registers) (h : m 2447 = 5189976364521848832) :
    Halt m (reg 2447 10008) t ↔ m 2448 = m 10008 ∧ Halt m ⟨2449,10009,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2447 10008) (t := u)
    (i := (decode (5189976364521848832 : Felt).val).get (by decide))
    (d := 10008) (a := 9999) (b := 2448) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2447 1 = some 2448; decide)
  change Step _ _ _ ↔ some (m 2448) = some (m 10008) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref38 (m : Cells) (t : Registers) (h : m 2449 = 5193354034177605632) :
    Halt m (reg 2449 10009) t ↔ m 10003 = m 10009 ∧ Halt m ⟨2450,10010,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2449 10009) (t := u)
    (i := (decode (5193354034177605632 : Felt).val).get (by decide))
    (d := 10009) (a := 9999) (b := 10003) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 10009 (-6) = some 10003; decide)
  change Step _ _ _ ↔ some (m 10003) = some (m 10009) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref39 (m : Cells) (t : Registers) (h : m 2450 = 5198420613822775296) :
    Halt m (reg 2450 10010) t ↔ m 10003 + m 2451 = m 10010 ∧ Halt m ⟨2452,10011,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2450 10010) (t := u)
    (i := (decode (5198420613822775296 : Felt).val).get (by decide))
    (d := 10010) (a := 10003) (b := 2451) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2450 1 = some 2451; decide)
  change Step _ _ _ ↔ some (m 10003 + m 2451) = some (m 10010) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem ref41 (m : Cells) (t : Registers) (h : m 2452 = 2345108766317314046) :
    Halt m (reg 2452 10011) t ↔ True ∧ Halt m ⟨(m 9999).val,10011,(m 9998).val⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2452 10011) (t := u)
    (i := (decode (2345108766317314046 : Felt).val).get (by decide))
    (d := 9998) (a := 9999) (b := 9999) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 10000 (-1) = some 9999; decide)
  exact step

private theorem opt0 (m : Cells) (t : Registers) (h : m 2283 = 722405534170316800) :
    Halt m (reg 2283 10000) t ↔ True ∧ Halt m ⟨(if m 10000 = 0 then 2285 else (2283 + (m 2284).val) % PRIME),10001,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2283 10000) (t := u)
    (i := (decode (722405534170316800 : Felt).val).get (by decide))
    (d := 10000) (a := 9999) (b := 2284) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2283 1 = some 2284; decide)
  exact step

private theorem opt2 (m : Cells) (t : Registers) (h : m 2285 = 5198983563776262144) :
    Halt m (reg 2285 10001) t ↔ m 9994 + m 2286 = m 10001 ∧ Halt m ⟨2287,10002,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2285 10001) (t := u)
    (i := (decode (5198983563776262144 : Felt).val).get (by decide))
    (d := 10001) (a := 9994) (b := 2286) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2285 1 = some 2286; decide)
  change Step _ _ _ ↔ some (m 9994 + m 2286) = some (m 10001) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt4 (m : Cells) (t : Registers) (h : m 2287 = 4612389708016222207) :
    Halt m (reg 2287 10002) t ↔ m (m 9993).val = m 10001 ∧ Halt m ⟨2288,10002,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2287 10002) (t := u)
    (i := (decode (4612389708016222207 : Felt).val).get (by decide))
    (d := 10001) (a := 9993) (b := (m 9993).val) h (by decide) (by decide) (by decide) (by decide)
    (by change addr (m 9993).val 0 = some (m 9993).val; exact zeroAddr _)
  change Step _ _ _ ↔ some (m (m 9993).val) = some (m 10001) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt16 (m : Cells) (t : Registers) (h : m 2299 = 5198702088799944698) :
    Halt m (reg 2299 10001) t ↔ m 10001 + m 2300 = m 9994 ∧ Halt m ⟨2301,10002,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2299 10001) (t := u)
    (i := (decode (5198702088799944698 : Felt).val).get (by decide))
    (d := 9994) (a := 10001) (b := 2300) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2299 1 = some 2300; decide)
  change Step _ _ _ ↔ some (m 10001 + m 2300) = some (m 9994) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt18 (m : Cells) (t : Registers) (h : m 2301 = 4612389708016222207) :
    Halt m (reg 2301 10002) t ↔ m (m 9993).val = m 10001 ∧ Halt m ⟨2302,10002,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2301 10002) (t := u)
    (i := (decode (4612389708016222207 : Felt).val).get (by decide))
    (d := 10001) (a := 9993) (b := (m 9993).val) h (by decide) (by decide) (by decide) (by decide)
    (by change addr (m 9993).val 0 = some (m 9993).val; exact zeroAddr _)
  change Step _ _ _ ↔ some (m (m 9993).val) = some (m 10001) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt19 (m : Cells) (t : Registers) (h : m 2302 = 5199827967231950845) :
    Halt m (reg 2302 10002) t ↔ m 10002 + m 9996 = m 9997 ∧ Halt m ⟨2303,10003,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2302 10002) (t := u)
    (i := (decode (5199827967231950845 : Felt).val).get (by decide))
    (d := 9997) (a := 10002) (b := 9996) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 10000 (-4) = some 9996; decide)
  change Step _ _ _ ↔ some (m 10002 + m 9996) = some (m 9997) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt20 (m : Cells) (t : Registers) (h : m 2303 = 145944781866893311) :
    Halt m (reg 2303 10003) t ↔ True ∧ Halt m ⟨(if m 10002 = 0 then 2305 else (2303 + (m 2304).val) % PRIME),10003,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2303 10003) (t := u)
    (i := (decode (145944781866893311 : Felt).val).get (by decide))
    (d := 10002) (a := 9999) (b := 2304) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2303 1 = some 2304; decide)
  exact step

private theorem opt22 (m : Cells) (t : Registers) (h : m 2305 = 5189976364521848833) :
    Halt m (reg 2305 10003) t ↔ m 2306 = m 10004 ∧ Halt m ⟨2307,10004,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2305 10003) (t := u)
    (i := (decode (5189976364521848833 : Felt).val).get (by decide))
    (d := 10004) (a := 9999) (b := 2306) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2305 1 = some 2306; decide)
  change Step _ _ _ ↔ some (m 2306) = some (m 10004) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt24 (m : Cells) (t : Registers) (h : m 2307 = 5188287510366617600) :
    Halt m (reg 2307 10004) t ↔ m (m 10003).val = m 10004 ∧ Halt m ⟨2308,10005,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2307 10004) (t := u)
    (i := (decode (5188287510366617600 : Felt).val).get (by decide))
    (d := 10004) (a := 10003) (b := (m 10003).val) h (by decide) (by decide) (by decide) (by decide)
    (by change addr (m 10003).val 0 = some (m 10003).val; exact zeroAddr _)
  change Step _ _ _ ↔ some (m (m 10003).val) = some (m 10004) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt25 (m : Cells) (t : Registers) (h : m 2308 = 5198983563776196608) :
    Halt m (reg 2308 10005) t ↔ m 9993 + m 2309 = m 10005 ∧ Halt m ⟨2310,10006,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2308 10005) (t := u)
    (i := (decode (5198983563776196608 : Felt).val).get (by decide))
    (d := 10005) (a := 9993) (b := 2309) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2308 1 = some 2309; decide)
  change Step _ _ _ ↔ some (m 9993 + m 2309) = some (m 10005) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt27 (m : Cells) (t : Registers) (h : m 2310 = 5198420613822906368) :
    Halt m (reg 2310 10006) t ↔ m 10001 + m 2311 = m 10006 ∧ Halt m ⟨2312,10007,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2310 10006) (t := u)
    (i := (decode (5198420613822906368 : Felt).val).get (by decide))
    (d := 10006) (a := 10001) (b := 2311) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2310 1 = some 2311; decide)
  change Step _ _ _ ↔ some (m 10001 + m 2311) = some (m 10006) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt29 (m : Cells) (t : Registers) (h : m 2312 = 5191102238658887680) :
    Halt m (reg 2312 10007) t ↔ m 9995 = m 10007 ∧ Halt m ⟨2313,10008,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2312 10007) (t := u)
    (i := (decode (5191102238658887680 : Felt).val).get (by decide))
    (d := 10007) (a := 9999) (b := 9995) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 10000 (-5) = some 9995; decide)
  change Step _ _ _ ↔ some (m 9995) = some (m 10007) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt30 (m : Cells) (t : Registers) (h : m 2313 = 5189976364521848832) :
    Halt m (reg 2313 10008) t ↔ m 2314 = m 10008 ∧ Halt m ⟨2315,10009,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2313 10008) (t := u)
    (i := (decode (5189976364521848832 : Felt).val).get (by decide))
    (d := 10008) (a := 9999) (b := 2314) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2313 1 = some 2314; decide)
  change Step _ _ _ ↔ some (m 2314) = some (m 10008) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt32 (m : Cells) (t : Registers) (h : m 2315 = 5193354034177605632) :
    Halt m (reg 2315 10009) t ↔ m 10003 = m 10009 ∧ Halt m ⟨2316,10010,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2315 10009) (t := u)
    (i := (decode (5193354034177605632 : Felt).val).get (by decide))
    (d := 10009) (a := 9999) (b := 10003) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 10009 (-6) = some 10003; decide)
  change Step _ _ _ ↔ some (m 10003) = some (m 10009) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt33 (m : Cells) (t : Registers) (h : m 2316 = 5198420613822775296) :
    Halt m (reg 2316 10010) t ↔ m 10003 + m 2317 = m 10010 ∧ Halt m ⟨2318,10011,10000⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2316 10010) (t := u)
    (i := (decode (5198420613822775296 : Felt).val).get (by decide))
    (d := 10010) (a := 10003) (b := 2317) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 2316 1 = some 2317; decide)
  change Step _ _ _ ↔ some (m 10003 + m 2317) = some (m 10010) ∧ _ at step
  rw [Option.some.injEq] at step; exact step

private theorem opt35 (m : Cells) (t : Registers) (h : m 2318 = 2345108766317314046) :
    Halt m (reg 2318 10011) t ↔ True ∧ Halt m ⟨(m 9999).val,10011,(m 9998).val⟩ t := by
  apply follow (by decide)
  intro u
  have step := rule m (s := reg 2318 10011) (t := u)
    (i := (decode (2345108766317314046 : Felt).val).get (by decide))
    (d := 9998) (a := 9999) (b := 9999) h (by decide) (by decide) (by decide) (by decide)
    (by change addr 10000 (-1) = some 9999; decide)
  exact step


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

private def Matches (m : Cells) (xs : List (Nat × Nat)) :=
  ∀ q ∈ xs, m q.1 = Felt.ofNat' q.2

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

set_option maxHeartbeats 1500000 in
private theorem refPath (m : Cells) (g sys data : Felt) (t : Registers)
    (h : Matches m refSites) (inputs : Input m g sys data) :
    Halt m (reg 2411 10000) t ↔ Shape m g sys t := by
  obtain ⟨rc,gas,system,lo,hi,fp,pc,hg,hr⟩ := inputs
  have word2411 : m 2411 = 722405534170316800 := h (2411,722405534170316800) (by decide)
  have word2412 : m 2412 = 7 := h (2412,7) (by decide)
  have word2413 : m 2413 = 5198983563776262144 := h (2413,5198983563776262144) (by decide)
  have word2414 : m 2414 = 340282366920938463463374607431768211456 := h (2414,340282366920938463463374607431768211456) (by decide)
  have word2415 : m 2415 = 4612389708016222207 := h (2415,4612389708016222207) (by decide)
  have word2418 : m 2418 = 5198702088799944698 := h (2418,5198702088799944698) (by decide)
  have word2419 : m 2419 = 0 := h (2419,0) (by decide)
  have word2420 : m 2420 = 4612389708016222207 := h (2420,4612389708016222207) (by decide)
  have word2421 : m 2421 = 5199827967231950845 := h (2421,5199827967231950845) (by decide)
  have word2422 : m 2422 = 145944781866893311 := h (2422,145944781866893311) (by decide)
  have word2423 : m 2423 = 4 := h (2423,4) (by decide)
  have word2424 : m 2424 = 74168662805676031 := h (2424,74168662805676031) (by decide)
  have word2425 : m 2425 = 13 := h (2425,13) (by decide)
  have word2437 : m 2437 = 290341444919459839 := h (2437,290341444919459839) (by decide)
  have word2438 : m 2438 = 1 := h (2438,1) (by decide)
  have word2439 : m 2439 = 5189976364521848832 := h (2439,5189976364521848832) (by decide)
  have word2440 : m 2440 = 18 := h (2440,18) (by decide)
  have word2441 : m 2441 = 4611826758063128575 := h (2441,4611826758063128575) (by decide)
  have word2442 : m 2442 = 5198983563776196608 := h (2442,5198983563776196608) (by decide)
  have word2443 : m 2443 = 1 := h (2443,1) (by decide)
  have word2444 : m 2444 = 5198420613822906368 := h (2444,5198420613822906368) (by decide)
  have word2445 : m 2445 = 8430 := h (2445,8430) (by decide)
  have word2446 : m 2446 = 5191102238658887680 := h (2446,5191102238658887680) (by decide)
  have word2447 : m 2447 = 5189976364521848832 := h (2447,5189976364521848832) (by decide)
  have word2448 : m 2448 = 0 := h (2448,0) (by decide)
  have word2449 : m 2449 = 5193354034177605632 := h (2449,5193354034177605632) (by decide)
  have word2450 : m 2450 = 5198420613822775296 := h (2450,5198420613822775296) (by decide)
  have word2451 : m 2451 = 1 := h (2451,1) (by decide)
  have word2452 : m 2452 = 2345108766317314046 := h (2452,2345108766317314046) (by decide)
  rw [ref0 m t word2411,true_and,word2412]
  by_cases flag : m 10000 = 0
  · rw [ite_eq_left flag,ref2 m t word2413,ref4 m t word2415,gas,word2414,rc]
    constructor
    · rintro ⟨a,b,_⟩
      exact (disjoint hg hr (a.trans b.symm)).elim
    · exact fun shape => (shape.1 flag).elim
  erw [ite_eq_right flag,ref7 m t word2418,ref9 m t word2420,ref10 m t word2421,ref11 m t word2422,
    word2419,gas,rc,lo,hi,diff]
  by_cases empty : m 10002 = 0
  · erw [ite_eq_left empty,
      ref13 m t word2424,
      word2425,
      ref26 m t word2437,
      word2438,
      ref28 m t word2439,
      word2440,
      ref30 m t word2441,
      ref31 m t word2442,
      word2443,
      ref33 m t word2444,
      word2445,
      ref35 m t word2446,
      ref36 m t word2447,
      word2448,
      ref38 m t word2449,
      ref39 m t word2450,
      word2451,
      ref41 m t word2452,
      fp,
      pc,
      haltZero _ _ _ (by decide)]
    simp only [Shape,system,rc,empty,true_and,Fin.add_zero]
    exact ⟨fun a => ⟨flag,a⟩,fun a => a.2⟩
  · exact iff_of_false (fun h => empty h.2.2.1) (fun h => empty h.2.2.2.1)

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

set_option maxHeartbeats 1500000 in
private theorem optPath (m : Cells) (g sys data : Felt) (t : Registers)
    (h : Matches m optSites) (inputs : Input m g sys data) :
    Halt m (reg 2283 10000) t ↔ Shape m g sys t := by
  obtain ⟨rc,gas,system,lo,hi,fp,pc,hg,hr⟩ := inputs
  have word2283 : m 2283 = 722405534170316800 := h (2283,722405534170316800) (by decide)
  have word2284 : m 2284 = 16 := h (2284,16) (by decide)
  have word2285 : m 2285 = 5198983563776262144 := h (2285,5198983563776262144) (by decide)
  have word2286 : m 2286 = 340282366920938463463374607431768211456 := h (2286,340282366920938463463374607431768211456) (by decide)
  have word2287 : m 2287 = 4612389708016222207 := h (2287,4612389708016222207) (by decide)
  have word2299 : m 2299 = 5198702088799944698 := h (2299,5198702088799944698) (by decide)
  have word2300 : m 2300 = 0 := h (2300,0) (by decide)
  have word2301 : m 2301 = 4612389708016222207 := h (2301,4612389708016222207) (by decide)
  have word2302 : m 2302 = 5199827967231950845 := h (2302,5199827967231950845) (by decide)
  have word2303 : m 2303 = 145944781866893311 := h (2303,145944781866893311) (by decide)
  have word2304 : m 2304 = 16 := h (2304,16) (by decide)
  have word2305 : m 2305 = 5189976364521848833 := h (2305,5189976364521848833) (by decide)
  have word2306 : m 2306 = 18 := h (2306,18) (by decide)
  have word2307 : m 2307 = 5188287510366617600 := h (2307,5188287510366617600) (by decide)
  have word2308 : m 2308 = 5198983563776196608 := h (2308,5198983563776196608) (by decide)
  have word2309 : m 2309 = 1 := h (2309,1) (by decide)
  have word2310 : m 2310 = 5198420613822906368 := h (2310,5198420613822906368) (by decide)
  have word2311 : m 2311 = 8430 := h (2311,8430) (by decide)
  have word2312 : m 2312 = 5191102238658887680 := h (2312,5191102238658887680) (by decide)
  have word2313 : m 2313 = 5189976364521848832 := h (2313,5189976364521848832) (by decide)
  have word2314 : m 2314 = 0 := h (2314,0) (by decide)
  have word2315 : m 2315 = 5193354034177605632 := h (2315,5193354034177605632) (by decide)
  have word2316 : m 2316 = 5198420613822775296 := h (2316,5198420613822775296) (by decide)
  have word2317 : m 2317 = 1 := h (2317,1) (by decide)
  have word2318 : m 2318 = 2345108766317314046 := h (2318,2345108766317314046) (by decide)
  rw [opt0 m t word2283,true_and,word2284]
  by_cases flag : m 10000 = 0
  · rw [ite_eq_left flag,opt2 m t word2285,opt4 m t word2287,gas,word2286,rc]
    constructor
    · rintro ⟨a,b,_⟩
      exact (disjoint hg hr (a.trans b.symm)).elim
    · exact fun shape => (shape.1 flag).elim
  erw [ite_eq_right flag,opt16 m t word2299,opt18 m t word2301,opt19 m t word2302,opt20 m t word2303,
    word2300,gas,rc,lo,hi,diff]
  by_cases empty : m 10002 = 0
  · erw [ite_eq_left empty,
      opt22 m t word2305,
      word2306,
      opt24 m t word2307,
      opt25 m t word2308,
      word2309,
      opt27 m t word2310,
      word2311,
      opt29 m t word2312,
      opt30 m t word2313,
      word2314,
      opt32 m t word2315,
      opt33 m t word2316,
      word2317,
      opt35 m t word2318,
      fp,
      pc,
      haltZero _ _ _ (by decide)]
    simp only [Shape,system,rc,empty,true_and,Fin.add_zero]
    exact ⟨fun a => ⟨flag,a⟩,fun a => a.2⟩
  · exact iff_of_false (fun h => empty h.2.2.1) (fun h => empty h.2.2.2.1)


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

/-- Exact characterization of all returning witness assignments. -/
theorem exactPath {l : Layout} {p : Program} {m : Nat → Felt} {g sys data : Felt}
    (a : accepts l p) (load : Resident p m) (args : Input m g sys data) (t : Registers) :
    Halt m ⟨entry l,10000,10000⟩ t ↔ Shape m g sys t := by
  have code := matchesCode a load
  cases l
  · exact refPath m g sys data t code args
  · exact optPath m g sys data t code args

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
