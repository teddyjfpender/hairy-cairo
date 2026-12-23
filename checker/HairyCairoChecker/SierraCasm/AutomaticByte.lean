import HairyCairoChecker.SierraCasm.AutomaticOutcome
import HairyCairoSpec.Refine.AutomaticByte

/-! # A separate heap-dependent check for the byte caller

The helper entries have exact total outcomes in every context. The caller
reads three records on success. Its check never certifies totality in
arbitrary heaps or promotes the artifact into the ordinary outcome policy.
-/

namespace HairyCairoChecker.V1.AutomaticByte

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Byte

private def reject {α : Type} (why : String) : Except String α :=
  .error s!"OBL-AUTO-BYTE: {why}"

private def named (name : String) (ids : List Nat) (d : Decl) : Bool :=
  d.generic == name && d.args.mapM typeArg == some ids

private def init (id : Nat) (tag : Int) (d : Decl) : Bool :=
  d.generic == "enum_init" && match d.args with
    | [a,b] => typeArg a == some id && valueArg b == some tag
    | _ => false

private def step (p : Sierra) (md : Meta) (i : Nat) (op : Impl)
    (args xs : List Nat) (allowed : Decl → Bool) :
    Except String (PLift (strictMeaning p md i = some (.invoke op.sem args [(i+1,xs)]))) := do
  let some (.invoke lf _ _) := p.stmts[i]? | reject s!"expected invocation at {i}"
  let some d := p.libfuncs.lookup lf | reject s!"missing declaration at {i}"
  unless allowed d do reject s!"declaration at {i}"
  match src : sourceAt p md i with
  | some (actual,inputs,[⟨none,outputs⟩]) =>
    if h : actual = op ∧ inputs = args ∧ outputs = xs ∧ deferredAt p md i = none ∧ actual ≠ .inverse then
      return ⟨by
        obtain ⟨rfl,rfl,rfl,hd,hi⟩ := h
        exact Automatic.ordinary src hd hi⟩
    else reject s!"implementation or bindings at {i}"
  | _ => reject s!"expected fallthrough at {i}"

private def storeAt (p : Sierra) (md : Meta) (i id x : Nat) :
    Except String (PLift (Next (strictMeaning p md) i identity [x] [x])) :=
  step p md i .storeTemp [x] [x] (named "store_temp" [id])

private def literalAt (p : Sierra) (md : Meta) (i ty x : Nat) :
    Except String {k : Int // Next (strictMeaning p md) i (felt252Const k) [] [x] ∧
      (Cell.word 8).ok (Felt.ofInt k)} := do
  let some (.const k,_,_) := sourceAt p md i | reject s!"expected byte literal at {i}"
  let allowed := fun d => (do
    guard (d.generic == "const_as_immediate")
    let [id] ← d.args.mapM typeArg | none
    let target ← p.types.lookup id
    let [word,value] := target.args | none
    guard (target.generic == "Const" && typeArg word == some ty && valueArg value == some k)
    let rule ← Automatic.ruleFor p d (.const k)
    guard (rule.inputs.isEmpty && rule.outputs == [[scalar (.word 8)]])
    return true).getD false
  let ⟨lit⟩ ← step p md i (.const k) [] [x] allowed
  if h : (Cell.word 8).ok (Felt.ofInt k) then return ⟨k,lit,h⟩
  else reject s!"invalid byte literal at {i}"

private def stageAt (p : Sierra) (md : Meta) (i ty ptr x y r a z b : Nat) :
    Except String (PLift (TypedFlow.Byte.Stage (strictMeaning p md) i ptr x y r a z b)) := do
  let ⟨read⟩ ← step p md i (.builtin .bitwise) [ptr,x,y] [r,a,z,b] (named "u8_bitwise" [])
  let ⟨left⟩ ← step p md (i+1) .drop [a] [] (named "drop" [ty])
  let ⟨right⟩ ← step p md (i+2) .drop [b] [] (named "drop" [ty])
  return ⟨read,left,right⟩

private def callAt (p : Sierra) (md : Meta) (i : Nat) (mix : SFunc) :
    Except String (PLift (strictMeaning p md i =
      some (.call mix.entry [0,1,2] [0,2,3] [4,5]))) := do
  match src : sourceAt p md i, call : directCallAt p md i with
  | none, some (f,args,xs) =>
    unless f.id == mix.id do reject "wrong callee identifier"
    if h : f.entry = mix.entry ∧ f.params.map Prod.fst = [0,1,2] ∧ args = [0,2,3] ∧ xs = [4,5] then
      return ⟨by rw [Automatic.direct src call,h.1,h.2.1,h.2.2.1,h.2.2.2]⟩
    else reject "wrong callee or bindings"
  | _, _ => reject "expected direct byte calculation"

private def bodyAt (p : Sierra) (md : Meta) (i : Nat) (mix : SFunc)
    (rc word bit child childOk tuple parent parentOk : Nat) :
    Except String {ab : Int × Int // Body (strictMeaning p md) i mix.entry ab.1 ab.2 ∧
      (Cell.word 8).ok (Felt.ofInt ab.1) ∧ (Cell.word 8).ok (Felt.ofInt ab.2)} := do
  let ⟨a,ca,ha⟩ ← literalAt p md i word 2
  let ⟨b,cb,hb⟩ ← literalAt p md (i+1) word 3
  let ⟨sr⟩ ← storeAt p md (i+2) rc 0
  let ⟨sa⟩ ← storeAt p md (i+3) word 2
  let ⟨sb⟩ ← storeAt p md (i+4) word 3
  let ⟨call⟩ ← callAt p md (i+5) mix
  let ⟨(good,j,bad),test⟩ ← AutomaticOutcome.matchAt p md (i+6) child 5 4
  let ⟨align⟩ ← AutomaticOutcome.alignAt p md (i+7)
  let ⟨one⟩ ← step p md (i+8) (.structDeconstruct [4]) [6] [8] (named "struct_deconstruct" [childOk])
  let ⟨four⟩ ← step p md (i+9) (.structDeconstruct [1,1,1,1]) [8] [9,10,11,12]
    (named "struct_deconstruct" [tuple])
  let ⟨first⟩ ← stageAt p md (i+10) word 1 9 10 13 14 15 16
  let ⟨s15⟩ ← storeAt p md (i+13) word 15
  let ⟨second⟩ ← stageAt p md (i+14) word 13 15 11 17 18 19 20
  let ⟨s19⟩ ← storeAt p md (i+17) word 19
  let ⟨third⟩ ← stageAt p md (i+18) word 17 19 12 21 22 23 24
  let ⟨pack⟩ ← step p md (i+21) .structConstruct [23] [25] (named "struct_construct" [parentOk])
  let ⟨zero⟩ ← step p md (i+22) (.enumInit 0 1) [25] [26] (init parent 0)
  let ⟨s4⟩ ← storeAt p md (i+23) rc 4
  let ⟨s21⟩ ← storeAt p md (i+24) bit 21
  let ⟨s26⟩ ← storeAt p md (i+25) parent 26
  let ⟨ret⟩ ← AutomaticOutcome.retAt p md (i+26) [4,21,26]
  let ⟨fail⟩ ← AutomaticOutcome.alignAt p md (i+27)
  let ⟨err⟩ ← step p md (i+28) (.enumInit 1 0) [7] [27] (init parent 1)
  let ⟨e4⟩ ← storeAt p md (i+29) rc 4
  let ⟨e1⟩ ← storeAt p md (i+30) bit 1
  let ⟨e27⟩ ← storeAt p md (i+31) parent 27
  let ⟨last⟩ ← AutomaticOutcome.retAt p md (i+32) [4,1,27]
  if valid : good = 6 ∧ j = i+27 ∧ bad = 7 then
    have exactMatch : ResultMatch (strictMeaning p md) (i+6) 5 6 (i+27) 7 4 := by
      obtain ⟨rfl,rfl,rfl⟩ := valid
      exact test
    return ⟨(a,b),⟨ca,cb,sr,sa,sb,call,exactMatch,align,one,four,first,s15,second,s19,third,
      pack,zero,s4,s21,s26,ret,fail,err,e4,e1,e27,last⟩,ha,hb⟩
  else reject "wrong success or failure continuation"

/-- Caller and child recovered from the actual declarations and instructions. -/
structure Description where
  /-- Arithmetic child, standard result policy. -/
  mix : SFunc
  /-- Entry reading the three bitwise records. -/
  caller : SFunc
  /-- The linear type identifier of the bitwise segment. -/
  bit : Nat
  /-- Concrete child panic result. -/
  result : Nat
  /-- Concrete child success tuple. -/
  tuple : Nat
  /-- First caller literal. -/
  left : Int
  /-- Second caller literal. -/
  right : Int

/-- The extra pointer is linear. Its only ordinary domain is the opaque Bitwise
handle, which no generic rule can copy, drop, construct or read through. -/
def properties (p : Sierra) (bit n : Nat) : Bool :=
  if bit == n then Automatic.uniqueType p "Bitwise" typeArg [] == some bit &&
    (p.declared.lookup n).all (· == [true,false,false,false]) &&
    Automatic.domain p n == some (scalar (.handle .bitwise))
  else Automatic.propertiesMatch p n

private structure Valid (p : Sierra) (md : Meta) (d : Description) : Prop where
  positions : p.funcs[0]? = some d.mix ∧ p.funcs[1]? = some d.caller
  remaining : ∀ f ∈ p.funcs, f = d.caller ∨ AutomaticOutcome.entryValid p md f
  types : ∀ t ∈ p.types, properties p d.bit t.1
  ready : AutomaticOutcome.entryValid p md d.mix
  params : d.mix.params.map Prod.fst = [0,1,2] ∧ d.caller.params.map Prod.fst = [0,1]
  sizes : p.sizesOf (d.caller.params.map Prod.snd) = .ok [1,1]
  inputs : Automatic.inputDomains p d.mix = some [scalar .rc,scalar (.word 8),scalar (.word 8)]
  output : AutomaticOutcome.post p d.mix = some (.result d.result (fourBytes d.tuple) true)
  bytes : (Cell.word 8).ok (Felt.ofInt d.left) ∧ (Cell.word 8).ok (Felt.ofInt d.right)
  body : Body (strictMeaning p md) d.caller.entry d.mix.entry d.left d.right

private def sizesAt (p : Sierra) (f : SFunc) :
    Except String (PLift (p.sizesOf (f.params.map Prod.snd) = .ok [1,1])) := do
  match hs : p.sizesOf (f.params.map Prod.snd) with
  | .ok [1,1] => return ⟨hs⟩
  | _ => reject "caller input widths"

private def analyse (p : Sierra) (md : Meta) : Except String {d // Valid p md d} := do
  unless decide (p.funcs.map SFunc.id).Nodup && decide (p.funcs.map SFunc.entry).Nodup &&
      decide (p.types.map Prod.fst).Nodup && decide (p.libfuncs.map Prod.fst).Nodup do
    reject "duplicate declarations or overlapping entries"
  let some rc := Automatic.uniqueType p "RangeCheck" typeArg [] | reject "range pointer"
  let some word := Automatic.uniqueType p "u8" typeArg [] | reject "byte"
  let some bit := Automatic.uniqueType p "Bitwise" typeArg [] | reject "bitwise pointer"
  match hf : p.funcs with
  | [mix,caller,wrapper,helper] =>
    let [_,child] := mix.rets | reject "child results"
    let [_,_,parent] := caller.rets | reject "caller results"
    let some (childData,err,arr) := Automatic.successLayout p child | reject "child layout"
    let some (parentData,e,a) := Automatic.successLayout p parent | reject "caller layout"
    let some childOk := childData.tag | reject "child payload"
    let some parentOk := parentData.tag | reject "caller payload"
    let some childDecl := p.types.lookup childOk | reject "child declaration"
    let some parentDecl := p.types.lookup parentOk | reject "caller declaration"
    let some [tuple] := Automatic.members childDecl "Struct" | reject "child tuple"
    let some items := p.types.lookup tuple | reject "missing four-byte tuple"
    unless mix.params.map Prod.snd == [rc,word,word] && mix.rets == [rc,child] &&
        caller.params.map Prod.snd == [rc,bit] && caller.rets == [rc,bit,parent] &&
        wrapper.params.isEmpty && wrapper.rets == [err] && helper.rets == [err] &&
        child != parent && err == e && arr == a &&
        Automatic.members parentDecl "Struct" == some [word] &&
        Automatic.members items "Struct" == some [word,word,word,word] do reject "nominal signatures"
    let ⟨(left,right),body,bytes⟩ ← bodyAt p md caller.entry mix rc word bit child childOk tuple parent parentOk
    let ⟨hsize⟩ ← sizesAt p caller
    if flags : p.types.all (fun t => properties p bit t.1) then
      if ok : AutomaticOutcome.entryValid p md mix ∧ AutomaticOutcome.entryValid p md wrapper ∧
          AutomaticOutcome.entryValid p md helper then
        if ht : (mix.params.map Prod.fst = [0,1,2] ∧ caller.params.map Prod.fst = [0,1]) ∧
            Automatic.inputDomains p mix = some [scalar .rc,scalar (.word 8),scalar (.word 8)] ∧
            AutomaticOutcome.post p mix = some (.result child (fourBytes childOk) true) then
          have all : ∀ f ∈ p.funcs, f = caller ∨ AutomaticOutcome.entryValid p md f := by
            rw [hf]
            intro f mem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
            rcases mem with rfl | rfl | rfl | rfl
            · exact .inr ok.1
            · exact .inl rfl
            · exact .inr ok.2.1
            · exact .inr ok.2.2
          return ⟨⟨mix,caller,bit,child,childOk,left,right⟩,
            by rw [hf]; exact ⟨rfl,rfl⟩,all,List.all_eq_true.mp flags,ok.1,
            ht.1,hsize,ht.2.1,ht.2.2,bytes,body⟩
        else reject "wrong child or caller domains"
      else reject "entry failed semantic analysis"
    else reject "inconsistent type properties"
  | _ => reject "expected caller, child and both panic helpers"

/-- Check the complete source-side byte profile without issuing a backend claim. -/
def inspect (p : Sierra) (md : Meta) : Except String Description := (analyse p md).map (·.val)

/-- Bind every source-side obligation to the exact complete checked backend. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Except String (Description × Report) := do
  let report ← checkComplete p c cert md
  let d ← inspect p md
  return (d,report)

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {d : Description} {r : Report}

theorem components (h : check p c cert md = .ok (d,r)) :
    checkComplete p c cert md = .ok r ∧ inspect p md = .ok d := by
  unfold check at h
  cases hc : checkComplete p c cert md with
  | error e => rw [hc] at h; cases h
  | ok report =>
    cases hi : inspect p md with
    | error e => rw [hc,hi] at h; cases h
    | ok desc => rw [hc,hi] at h; cases h; exact ⟨rfl,rfl⟩

private theorem accepted (h : check p c cert md = .ok (d,r)) : Valid p md d :=
  Automatic.evidence (analyse p md) (components h).2

theorem entries (h : check p c cert md = .ok (d,r)) :
    (p.funcs[0]? = some d.mix ∧ p.funcs[1]? = some d.caller) ∧
    (∀ t ∈ p.types, properties p d.bit t.1) ∧
    ∀ f ∈ p.funcs, f = d.caller ∨ AutomaticOutcome.entryValid p md f :=
  ⟨(accepted h).positions,(accepted h).types,(accepted h).remaining⟩

/-- The child's actual argument values with an arbitrary initial range pointer. -/
def inputs (d : Description) (rc : Felt) : List Sierra.Value :=
  [[rc],[Felt.ofInt d.left],[Felt.ofInt d.right]]

theorem progress (h : check p c cert md = .ok (d,r)) (rc ptr : Felt) (H : RunContext) :
    p.sizesOf (d.caller.params.map Prod.snd) = .ok [1,1] ∧
    ∃ o, AutomaticOutcome.evaluate p md d.mix (inputs d rc) = .ok o ∧
      Answers (strictMeaning p md) H d.caller.entry
        (Refine.Env.ofList (d.caller.params.map Prod.fst) [[rc],[ptr]]) (TypedFlow.Byte.Result H.heap ptr o) := by
  have valid := accepted h
  have admitted : Automatic.Admissible p d.mix (inputs d rc) :=
    ⟨_,valid.inputs,.cons (.cons trivial .nil)
       (.cons (.cons valid.bytes.1 .nil) (.cons (.cons valid.bytes.2 .nil) .nil))⟩
  obtain ⟨_,o,ev⟩ := (AutomaticOutcome.entry_progress valid.ready).2 _ admitted
  obtain ⟨_,⟨goal,post,ok⟩,family⟩ := AutomaticOutcome.evaluate_sound ev H
  rw [valid.output] at post
  cases post
  rw [valid.params.1] at family
  rw [valid.params.2]
  exact ⟨valid.sizes,o,ev,valid.body.answers family ok⟩


variable {rc ptr q x y z w : Felt} {H : RunContext}

/-- On a successful child, the three specific records suffice for existence
and uniqueness of the exact arithmetic result. -/
theorem xor_result (h : check p c cert md = .ok (d,r))
    (ev : AutomaticOutcome.evaluate p md d.mix (inputs d rc) = .ok (.success [[q],[0,x,y,z,w]]))
    (records : Three H.heap ptr x y z w) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (d.caller.params.map Prod.fst) [[rc],[ptr]]
    ¬ IllTyped P H d.caller.entry V ∧
      ∀ vs, Returns P H d.caller.entry V vs ↔
        vs = [[q],[ptr+5+5+5],[0,0,lane (lane (lane x y) z) w]] := by
  obtain ⟨_,o,run,all⟩ := progress h rc ptr H
  rw [ev] at run
  cases run
  exact ⟨all.safe, fun vs => (all.exact vs).trans (by simpa [TypedFlow.Byte.Result] using
    (records.exact (r := q) (vs := vs)))⟩

/-- A missing first record is a genuine no-return case, never an input
precondition error. In particular this applies to the empty heap. -/
theorem no_record (h : check p c cert md = .ok (d,r))
    (ev : AutomaticOutcome.evaluate p md d.mix (inputs d rc) = .ok (.success [[q],[0,x,y,z,w]]))
    (absent : ∀ ys, ¬ Builtin.bitwise.Record H.heap ptr [x,y] ys) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (d.caller.params.map Prod.fst) [[rc],[ptr]]
    ¬ IllTyped P H d.caller.entry V ∧ ∀ vs, ¬ Returns P H d.caller.entry V vs := by
  obtain ⟨_,o,run,all⟩ := progress h rc ptr H
  rw [ev] at run
  cases run
  exact ⟨all.safe, fun vs ret => missing_first absent (((all.exact vs).mp ret).2)⟩

variable {mem : Memory} {base : Nat} {s₀ t : Registers}

/-- Every returning caller trace agrees with the actual memory records,
without assuming any external builtin computation law. -/
theorem check_sound (h : check p c cert md = .ok (d,r))
    (run : Automatic.Run p c cert md r d.caller [[rc],[ptr]] mem base s₀ t) :
    ∃ o vs, AutomaticOutcome.evaluate p md d.mix (inputs d rc) = .ok o ∧
      TypedFlow.Byte.Result mem ptr o vs ∧
      Returns (strictMeaning p md) ⟨mem,base+c.bytecode.toList.length⟩ d.caller.entry
        (Refine.Env.ofList (d.caller.params.map Prod.fst) [[rc],[ptr]]) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  obtain ⟨e,hfe,pc⟩ := run.entry
  obtain ⟨enabled,N,hr,ap,range⟩ := run.trace
  obtain ⟨size,o,ev,all⟩ := progress h rc ptr ⟨mem,base+c.bytecode.toList.length⟩
  obtain ⟨vs,ret,stack,fp⟩ :=
    check_sound_typed p c cert md r (components h).1 d.caller e hfe [[rc],[ptr]] size mem base s₀ t N
      run.loaded run.bound run.total pc run.frame run.params enabled hr run.ret run.fp ap range
      (safeTyping _ _) all.safe
  exact ⟨o,vs,ev,(all.exact vs).mp ret,ret,stack,fp⟩

/-- For the exact three records, the checked machine stack has the folded
middle lane, the original range result and the three pointer advances. -/
theorem check_xor (h : check p c cert md = .ok (d,r))
    (ev : AutomaticOutcome.evaluate p md d.mix (inputs d rc) = .ok (.success [[q],[0,x,y,z,w]]))
    (records : Three mem ptr x y z w)
    (run : Automatic.Run p c cert md r d.caller [[rc],[ptr]] mem base s₀ t) :
    (stackRef 5).eval mem t = some [q,ptr+5+5+5,0,0,lane (lane (lane x y) z) w] ∧
      t.fp = s₀.fp := by
  obtain ⟨o,vs,hv,_,ret,stack,fp⟩ := check_sound h run
  have same := (xor_result (H := ⟨mem,base+c.bytecode.toList.length⟩) h ev records).2 vs
  cases same.mp ret
  exact ⟨stack,fp⟩

/-- The remaining entries enjoy total Sierra families in every context.
Their conditional machine conclusion is the same as for ordinary outcomes. -/
theorem remaining_sound {f : SFunc} {args : List Sierra.Value}
    (h : check p c cert md = .ok (d,r)) (other : f ≠ d.caller)
    (ha : Automatic.Admissible p f args)
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ∃ o ptr, AutomaticOutcome.evaluate p md f args = .ok o ∧
      Returns (strictMeaning p md) ⟨mem,base+c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) args) (o.render ptr) ∧
      (stackRef (o.render ptr).flatten.length).eval mem t = some (o.render ptr).flatten ∧
      t.fp = s₀.fp := by
  obtain ⟨e,hfe,pc⟩ := run.entry
  obtain ⟨enabled,N,hr,ap,range⟩ := run.trace
  have ready := ((accepted h).remaining f (List.of_mem_zip hfe).1).resolve_left other
  obtain ⟨size,o,ev⟩ := (AutomaticOutcome.entry_progress ready).2 _ ha
  have family := (AutomaticOutcome.evaluate_sound ev ⟨mem,base+c.bytecode.toList.length⟩).2.2
  obtain ⟨vs,ret,stack,fp⟩ :=
    check_sound_typed p c cert md r (components h).1 f e hfe args size mem base s₀ t N
      run.loaded run.bound run.total pc run.frame run.params enabled hr run.ret run.fp ap range
      (safeTyping _ _) family.safe
  obtain ⟨ptr,rfl⟩ := (family.exact vs).mp ret
  exact ⟨o,ptr,ev,ret,stack,fp⟩


/-- Supply a free fifteen-cell region in otherwise arbitrary total memory.
The Sierra result holds at every program limit. No CASM existence premise
is used to show that this set of results is inhabited. -/
theorem provision (h : check p c cert md = .ok (d,r))
    (ev : AutomaticOutcome.evaluate p md d.mix (inputs d rc) = .ok (.success [[q],[0,x,y,z,w]]))
    (lo : 2^15 ≤ ptr.val) (hi : ptr.val + 15 < PRIME)
    (background : Heap) (total : ∀ i, (background i).isSome) :
    ∃ heap : Heap, (∀ i, (heap i).isSome) ∧
      (∀ i, i < ptr.val ∨ ptr.val + 15 ≤ i → heap i = background i) ∧
      heap.Cells ptr.val (records x y z w) ∧
      ∀ limit vs, Returns (strictMeaning p md) ⟨heap,limit⟩ d.caller.entry
        (Refine.Env.ofList (d.caller.params.map Prod.fst) [[rc],[ptr]]) vs ↔
        vs = [[q],[ptr+5+5+5],[0,0,lane (lane (lane x y) z) w]] := by
  obtain ⟨heap,three,all,keep,cells,_⟩ := total_records background ptr x y z w lo hi total
  exact ⟨heap,all,keep,cells,fun limit => (xor_result (H := ⟨heap,limit⟩) h ev three).2⟩

/-- Reading the fifteen physical cells suffices for an admitted machine
run. The high pointer rules out an alternative, wrapped address lift. -/
theorem check_cells (h : check p c cert md = .ok (d,r))
    (ev : AutomaticOutcome.evaluate p md d.mix (inputs d rc) = .ok (.success [[q],[0,x,y,z,w]]))
    (lo : 2^15 ≤ ptr.val) (hi : ptr.val + 15 < PRIME)
    (cells : Heap.Cells mem ptr.val (records x y z w))
    (run : Automatic.Run p c cert md r d.caller [[rc],[ptr]] mem base s₀ t) :
    (stackRef 5).eval mem t = some [q,ptr+5+5+5,0,0,lane (lane (lane x y) z) w] ∧
      t.fp = s₀.fp ∧ (ptr + 5 + 5 + 5).val = ptr.val + 15 := by
  obtain ⟨exactRecords,past⟩ := three_of_cells lo hi cells
  exact ⟨(check_xor h ev exactRecords run).1, (check_xor h ev exactRecords run).2, past⟩

end HairyCairoChecker.V1.AutomaticByte
