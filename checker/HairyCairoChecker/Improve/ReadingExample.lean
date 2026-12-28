import HairyCairoChecker.EndToEnd.CellsRuns
import HairyCairoChecker.Improve.Realized

/-! # One run that satisfies every premise of `Join.EveryRun`

The theorems about accepted runs have many premises. If no run could satisfy them together, the theorems would say nothing. Here is
a run that does: `reading` is a value of `Join.Reading`, whose fields are these premises, for the compiled Cairo program

    fn main(x: felt252) -> felt252 { x + 1 }

with the argument 41. Lean's kernel checks it.

**What it does not show.** The program has no gas counter, no system call, no builtin, no array and no box. So the premises about these
hold because there is nothing to say: the gas of the caller is zero, no reply and no record is left open, and no range is checked. We
have no such example for an entry point of a contract. That `accept` accepts this program is evaluated by
compiled code (`#guard` at the end), because the checks of the CASM do not reduce in the kernel. -/

namespace HairyCairoChecker.Improve.ReadingExample

open HairyCairoChecker.V1 (Sierra Casm Cert)
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Improve
open HairyCairoSpec.Trust (AirFns)
open HairyCairoSpec.Sierra (RunContext)
open EndToEnd.Cells.Runs (memory next_step)

/-! ## The program, as `hc certify` wrote it -/

private def ofType (t : Nat) : Lean.Json := .mkObj [("Type", .mkObj [("id", t)])]

/-- The Sierra program. -/
def code : Sierra where
  types := [(0, ⟨"felt252", []⟩), (1, ⟨"Const", [ofType 0, .mkObj [("Value", .arr #[1, .arr #[1]])]]⟩)]
  libfuncs := [(0, ⟨"const_as_immediate", [ofType 1]⟩), (1, ⟨"felt252_add", []⟩), (2, ⟨"store_temp", [ofType 0]⟩)]
  stmts := #[.invoke 0 [] [⟨none, [1]⟩], .invoke 1 [0, 1] [⟨none, [2]⟩], .invoke 2 [2] [⟨none, [2]⟩], .ret [2]]
  funcs := [⟨0, 0, [(0, 0)], [0]⟩]
  sizes := [(0, ⟨1, true⟩)]
  declared := [(0, [true, true, true, false]), (1, [false, false, false, false])]

/-- `[ap] = [fp - 3] + 1; ap++` and `ret`. -/
def casm : Casm := ⟨some .cairo222, #[5198983563776458752, 1, 2345108766317314046], []⟩

/-- The certificate. -/
def cert : Cert where
  upstream := .cairo222
  complete := true
  codeSize := 3
  params := [[[.deref ⟨.fp, -3⟩]]]
  entries := [some 0]
  stmts := #[
    ⟨0, "const", 0, [⟨some 0, [[.imm 1]]⟩], []⟩,
    ⟨0, "felt252_binop", 0, [⟨some 0, [[.binOp .add ⟨.fp, -3⟩ (.imm 1)]]⟩], []⟩,
    ⟨0, "store_temp", 0, [⟨some 1, [[.deref ⟨.ap, -1⟩]]⟩], []⟩,
    ⟨2, "return", 0, [], []⟩]

private def priced : Priced where
  sierra := code
  listing := ⟨#[.op 0 0 [] [(1, [1])], .op 1 1 [0, 1] [(2, [2])], .op 2 2 [2] [(3, [2])], .ret [2]], #[(0, [0])]⟩
  tariff := ⟨fun _ => 0, fun _ => []⟩
  paid := 0

/-- The types of the three operations. -/
def signature : Std.HashMap Nat Signature :=
  ((({} : Std.HashMap Nat Signature).insert 0 ⟨[], [[0]]⟩).insert 1 ⟨[0, 0], [[0]]⟩).insert 2 ⟨[0], [[0]]⟩

/-- The meanings of the three operations. -/
def table : Std.HashMap Nat Decl :=
  ((({} : Std.HashMap Nat Decl).insert 0 (.known (.const (.word 1)))).insert 1 (.known .feltAdd)).insert 2 (.known .keep)

/-- What `accept` compares: the program with itself. -/
def join : Join where
  pair := ⟨priced, priced, table, [0]⟩
  md := {}
  signature := signature
  shapes := .ofList [(0, .word none)]

/-- What the declared types say. -/
def types : Std.HashMap Nat Ty := .ofList [(0, .any 1)]

/-- Where the variables are at each statement. -/
def report : V1.Report where
  certified := 3
  glue := 1
  uncertified := []
  hints := 0
  envs := #[some [(0, [.deref ⟨.fp, -3⟩])], some [(0, [.deref ⟨.fp, -3⟩]), (1, [.imm 1])],
    some [(2, [.binOp .add ⟨.fp, -3⟩ (.imm 1)])], some [(2, [.deref ⟨.ap, -1⟩])]]

/-! ## The run -/

/-- The code is at 1, the argument at 97, and the result goes to 100. The word after the footer points to the table of prices at 1000,
which is all zero. Addresses are taken modulo the prime. -/
def mem : Memory := fun a => memory [5198983563776458752, 1, 2345108766317314046] [(5, 1000), (97, 41), (100, 42)] (a % PRIME)

/-- The registers before the run. -/
def first : Registers := ⟨1, 100, 100⟩

/-- The registers at `ret`. -/
def last : Registers := ⟨3, 101, 100⟩

/-- Some hash functions, and a point of the curve for every addition. -/
def air : AirFns where
  pedersen _ := [0]
  poseidon _ := [0, 0, 0]
  ecOp _ := [874739451078007766457464989774322083649278607533249481151382481072868806602,
    152666792071518830868575557812948353041420400780739481342941381225525861407]

private abbrev live : Registers → Prop :=
  (V1.annotOf join.code casm cert join.md report.envs).Live mem false 1 first.fp

private abbrev R : RunContext := ⟨mem, 1 + casm.bytecode.toList.length⟩

private theorem at_ret : (V1.annotOf join.code casm cert join.md report.envs).RetPc 1 last.pc :=
  ⟨3, by decide, ⟨[2], rfl⟩, by decide +kernel⟩

private theorem goes : Step mem first last := next_step (by decide +kernel)

private theorem starts : live first := by
  refine ⟨.inl (by constructor <;> decide +kernel), ?_⟩
  rintro ⟨⟨r, lt, ⟨args, ret⟩, pc⟩, -⟩
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
    have : r < 4 := lt
    omega
  rcases this with rfl | rfl | rfl | rfl
  · cases ret
  · cases ret
  · cases ret
  · exact absurd pc (by decide +kernel)

private theorem reached {m : Nat} {u : Registers} (h : RunS mem live m first u) : u = first ∨ u = last := by
  cases h with
  | done => exact .inl rfl
  | step _ one rest =>
    cases one.det goes
    cases rest with
    | done => exact .inr rfl
    | step inside => exact (inside.2 ⟨at_ret, rfl⟩).elim

-- With these the kernel can look a type up in a table.
private instance (x : Option Ty) : Decidable (x = some (.any 1)) := match x with
  | some (.any n) => if h : n = 1 then .isTrue (by rw [h]) else .isFalse (by simpa using h)
  | none | some (.int ..) | some (.nonzero _) | some .prices | some (.nullable _) | some (.array _) | some (.box _)
  | some (.struct _) | some (.enum _) | some (.exact _) | some .empty | some (.variant ..) | some .point | some .curve
  | some (.span ..) => .isFalse nofun

private instance (x : Option Shape) : Decidable (x = some (.word none)) := match x with
  | some (.word none) => .isTrue rfl
  | none | some (.word (some _)) | some .due | some (.cells _) | some (.array _) | some (.box _) | some .system | some .gas
  | some .prices | some (.blank _) | some (.struct _) | some (.enum _) => .isFalse nofun

-- The index of any other key than 0 depends on the word size of the machine, which the kernel does not know.
private theorem signed0 : join.signature[0]? = some ⟨[], [[0]]⟩ := by simp [join, signature, Std.HashMap.getElem_insert]

private theorem signed1 : join.signature[1]? = some ⟨[0, 0], [[0]]⟩ := by
  simp [join, signature, Std.HashMap.getElem_insert]

private theorem signed2 : join.signature[2]? = some ⟨[0], [[0]]⟩ := by simp [join, signature]

private theorem decl0 : join.pair.decl 0 = some (.known (.const (.word 1))) := by
  simp [join, table, Pair.decl, Std.HashMap.getElem_insert]

private theorem decl1 : join.pair.decl 1 = some (.known .feltAdd) := by
  simp [join, table, Pair.decl, Std.HashMap.getElem_insert]

private theorem decl2 : join.pair.decl 2 = some (.known .keep) := by simp [join, table, Pair.decl]

private theorem shape : join.shapesOf [0] = some [.word none] := by
  have b : join.shapes[0]? = some (.word none) := by decide +kernel
  simp [Join.shapesOf, b]

private theorem known : join.ty types 0 = some (.any 1) := by
  have a : types[0]? = some (.any 1) := by decide +kernel
  have b : join.shapes[0]? = some (.word none) := by decide +kernel
  have c : Ty.fits (.any 1) (.word none) = true := by simp [Ty.fits, Ty.size, Shape.size]
  have d : (Ty.any 1).size = (Shape.word none).size := by simp [Ty.size, Shape.size]
  unfold Join.ty
  rw [a, b]
  simp only [Option.bind_eq_bind, Option.bind_some, c, d, beq_self_eq_true, Bool.true_and]
  rfl

private theorem fits_any (t : Ty) (h : t.size = 1) : t.le (.any 1) = true := by
  unfold Ty.le
  simp [Ty.free, Ty.size, h]

private theorem settled_of {lib : Nat} {i : Impl} {ps : List Nat} {us : List Ty} {u : Ty}
    (impl : join.impl lib lib = some i) (signed : join.signature[lib]? = some ⟨ps, [[0]]⟩)
    (operands : join.tys types ps = some us)
    (inferred : Infer.infer ((join.code.libfuncs.lookup lib).any (·.generic == "array_append")) i us = some [[u]])
    (one : u.size = 1) (ready : Infer.ready i us = true) :
    join.settled types lib lib 0 0 = true ∧ join.prepared types lib lib = true := by
  constructor
  · unfold Join.settled Join.answers
    have declared : join.tys types [0] = some [.any 1] := by simp [Join.tys, known]
    simp [impl, signed, operands, inferred, declared, fits_any u one]
  · unfold Join.prepared
    simp [impl, signed, operands, ready]

private theorem settled {lib : Nat} (h : lib < 3) :
    join.settled types lib lib 0 0 = true ∧ join.prepared types lib lib = true := by
  have size1 : (Ty.any 1).size = 1 := by simp [Ty.size]
  have : lib = 0 ∨ lib = 1 ∨ lib = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact settled_of (i := .const 1) (ps := []) (u := .exact [1]) (us := []) (by decide +kernel) signed0 rfl rfl
      (by simp [Ty.size]) rfl
  · exact settled_of (i := .feltBinOp .add) (ps := [0, 0]) (u := .any 1) (us := [.any 1, .any 1]) (by decide +kernel)
      signed1 (by simp [Join.tys, known]) rfl size1 (by simp [Infer.ready, size1])
  · exact settled_of (i := .storeTemp) (ps := [0]) (u := .any 1) (us := [.any 1]) (by decide +kernel) signed2
      (by simp [Join.tys, known]) rfl size1 rfl

private theorem supplied : join.Supplied types R air (V1.Arrived join.code casm cert join.md report mem false 1 first)
    (V1.Performed join.code casm cert join.md report mem false 1 first) := by
  have three {i lib : Nat} (h : join.libAt i = some lib) : (i = 0 ∧ lib = 0) ∨ (i = 1 ∧ lib = 1) ∨ (i = 2 ∧ lib = 2) := by
    match i, h with
    | 0, h | 1, h | 2, h => cases h; simp
    | 3, h => cases h
    | _ + 4, h => cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b ins outs lib us ts k t w _ named declared known' type _ open_ _
    have settled : join.settled types lib i b k = true := by
      have small : lib < 3 ∧ i = lib := by rcases three named with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      obtain ⟨small, rfl⟩ := small
      have signed : ∃ ps, join.signature[i]? = some ⟨ps, [[0]]⟩ := by
        rcases three named with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨_, signed0⟩
        · exact ⟨_, signed1⟩
        · exact ⟨_, signed2⟩
      obtain ⟨ps, signed⟩ := signed
      rw [signed] at declared
      match b, declared with
      | 0, declared =>
        cases declared
        rw [show join.tys types [0] = some [.any 1] by simp [Join.tys, known]] at known'
        cases known'
        match k, type with
        | 0, _ => exact (settled small).1
    rw [settled] at open_
    cases open_
  · intro i b ins outs lib ss ts _ named called
    rcases three named with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd called (by decide +kernel)
  · intro i ins lib sem _ named _ open_
    have prepared : join.prepared types lib i = true := by
      rcases three named with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (settled (by decide)).2
    rw [prepared] at open_
    cases open_
  · intro i b ins outs lib op _ named impl
    have none : V1.Provenance.needs op = [] := by
      rcases three named with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases impl <;> rfl
    intro K a need
    rw [none] at need
    cases need
  · intro u v x y k _ _
    exact ⟨_, _, rfl, by unfold Sierra.Curve.On; decide +kernel⟩
  · refine ⟨⟨1000, by decide +kernel⟩, ?_⟩
    have all : ∀ s ∈ HairyCairoSpec.Sierra.Price.slots, R.heap (R.priceTable.val + s) = some 0 := by decide +kernel
    exact fun s mem => ⟨0, all s mem, by decide⟩

/-- **A run that satisfies every premise**, for any way to read the results. It starts with 41 and returns 42. -/
def reading (dec : List Val → EndToEnd.Ending) : join.Reading types casm cert report dec where
  f := ⟨0, 0, [(0, 0)], [0]⟩
  start := 0
  j := 0
  ss := [.word none]
  ts := [.word none]
  us := [.any 1]
  args := [[41]]
  mem := mem
  base := 1
  s := first
  t := last
  steps := 1
  enabled := false
  F := air
  vs := [[42]]
  L := [(0, 0, [], [[1]]), (1, 0, [[41], [1]], [[42]]), (2, 0, [[42]], [[42]])]
  refund _ _ := 0
  host _ _ := ⟨0, .failed []⟩
  member := by simp [join, Join.code, priced, code, cert]
  named := rfl
  takes := shape
  gives := shape
  types := by simp [Join.tys, known]
  sizes := rfl
  good := ⟨rfl, trivial⟩
  given := by decide
  loaded := V1.Automatic.loaded (by decide +kernel)
  small := by decide +kernel
  total _ := rfl
  field a := by simp [mem]
  pc := rfl
  ap := rfl
  params := by decide +kernel
  run := .step starts goes (.done _)
  final := at_ret
  fp := rfl
  bound m u h := by rcases reached h with rfl | rfl <;> decide
  ranged := .inr fun m u i comp _ _ lt is cell k rc => by
    have none : ∀ i < 4, ((V1.compAt join.code casm cert join.md report.envs i).all fun c => c.rcBase.isNone) = true := by
      decide +kernel
    have := none i lt
    rw [is] at this
    simp only [Option.all_some, rc, Option.isNone_some] at this
    cases this
  supplied := supplied
  traced := by
    refine .invoke (b := 0) (vals := []) (outs := [[1]]) (t := 1) (xs := [1]) rfl rfl ?_ ?_ rfl rfl <|
      .invoke (b := 0) (vals := [[41], [1]]) (outs := [[42]]) (t := 2) (xs := [2]) rfl rfl ?_ ?_ rfl rfl <|
      .invoke (b := 0) (vals := [[42]]) (outs := [[42]]) (t := 3) (xs := [2]) rfl rfl ?_ ?_ rfl rfl <| .ret (args := [2]) rfl rfl
    all_goals rw [ite_eq_right (by decide +kernel)]
    · exact rfl
    · exact ⟨rfl, rfl, by decide +kernel⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨rfl, 41, 1, rfl, by decide +kernel⟩
    · exact ⟨_, rfl⟩
    · exact ⟨rfl, _, rfl, rfl⟩
  out := by decide +kernel
  hosted := by
    have silent (H : HairyCairoSpec.Sierra.Heap) :
        join.marks H [(0, 0, [], [[1]]), (1, 0, [[41], [1]], [[42]]), (2, 0, [[42]], [[42]])] = [] := by
      have a : join.libAt 0 = some 0 := rfl
      have b : join.libAt 1 = some 1 := rfl
      have c : join.libAt 2 = some 2 := rfl
      simp [Join.marks, Join.shown, a, b, c, decl0, decl1, decl2]
    refine ⟨?_, ?_⟩
    · intro x mem lib ss ts named squash
      have three : lib = 0 ∨ lib = 1 ∨ lib = 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> cases named <;> simp
      rcases three with rfl | rfl | rfl
      · rw [decl0] at squash; cases squash
      · rw [decl1] at squash; cases squash
      · rw [decl2] at squash; cases squash
    · rw [silent]
      trivial

/-- There is a run with all premises. -/
theorem exists_reading (dec : List Val → EndToEnd.Ending) : Nonempty (join.Reading types casm cert report dec) :=
  ⟨reading dec⟩

/-! ## `accept` accepts the program

This is compiled code, and no theorem uses it. It says that the tables above are the ones that `accept` makes. -/

private def costs : Gas.Costs :=
  ⟨"", [(0, "const_as_immediate", [0]), (1, "felt252_add", [0]), (2, "store_temp", [100])], [], [], [(0, 100)]⟩

#guard match accept code code costs costs "" "" signature casm cert with
  | .error _ => false
  | .ok ⟨x, _⟩ => x.join.pair.new.listing.rows == join.pair.new.listing.rows &&
    x.join.pair.new.listing.funcs == join.pair.new.listing.funcs && x.join.pair.old.listing.rows == join.pair.old.listing.rows &&
    [0, 1, 2].all (fun lib => x.join.pair.decl lib == join.pair.decl lib) && x.join.md.gas.isEmpty && x.join.md.usages.isEmpty &&
    x.join.shapes.toList == join.shapes.toList && (match x.types.toList with | [(0, .any 1)] => true | _ => false) && x.report.envs == report.envs

end HairyCairoChecker.Improve.ReadingExample
