//! `o2-run check-contracts`: blocking runtime checks of the opt-in external
//! contracts (issue #44) on one execution of the pinned VM (cairo-vm 3.2.0
//! under cairo-lang-runner 2.22.0).
//!
//! The run is the ordinary testing run of `::main`. After `end_run` and
//! `relocate` it checks, independently of the VM's own builtin code where a
//! check says so:
//!
//! * `artifact_binding`: the executed bytecode is header ++ the checked CASM
//!   artifact ++ one footer RET, so the program tail is RET at base + len.
//! * `final_stack`: each builtin pointer main returns lies in its own segment
//!   and equals the used cells (cairo-vm `final_stack`), which sets the stop
//!   pointers `verify_secure_runner` reads.
//! * `secure_runner`: cairo-vm `verify_secure_runner(verify_builtins = true)`
//!   with the program segment sized bytecode + 1: the runner itself writes
//!   the cost-table pointer in the word after the footer RET.
//! * `builtin_recompute`: every instance recomputed here, not by the VM:
//!   range check < 2^128, rc96 < 2^96, bitwise, Pedersen, Poseidon, EC-op
//!   (starknet-types-core), AddMod/MulMod gate congruences and header chain.
//! * `cost_table`: the cost segment equals the pinned 2.22.0 table below,
//!   each price < 2^32, and the word after the footer RET points at it.
//! * `syscall_shape`: the System segment parses as consecutive records of
//!   the pinned 2.22.0 syscall widths, ends at the returned System pointer,
//!   has flag 0 or 1, and `gas_out <= gas_in` on every record.
//! * `segments_disjoint`: the relocation table is contiguous, so every
//!   segment is disjoint after relocation, and the relocated end is below 2^64.
//! * `const_allocations`: the executed AllocConstantSize results (the
//!   ec_state_init boxes among them), read from the relocated trace, are
//!   pairwise disjoint and end below 2^64.
//! * `segment_allocations`: each executed AllocSegment result is the base of
//!   its own segment created after the runner's. Segments are contiguous after
//!   relocation, so equal bases mean that all but the last are empty, and the
//!   segments still share no address (`AllocMinimal.disjoint`).
//! * `dictionary_arena`: at each allocation in the segment arena the counts
//!   grow by one and do not wrap, the new segment is its own VM segment, and
//!   after relocation a slot whose start a later slot shares is empty
//!   (`ArenaContract`).
//! * `dictionary_squash`: each squash closed the slot whose index its hint
//!   stored, and that slot is the VM segment of the squashed pointer. After
//!   relocation no other nonempty slot ends there, unless the closed one is
//!   empty (`Squash.Registered`). The segment identity is read from the
//!   unrelocated memory. The relocated contract cannot state it.
//! * `cheatcodes`: number of executed cheatcode hints; zero is required in
//!   the production profile.
//!
//! The dense relocated memory, with absent builtin outputs filled by the
//! recomputed values (holes elsewhere written as 0) and every builtin segment
//! extended to whole instances (`whole_instances`), is written as
//! `hc-execution/closed/v1`, bound to the artifact by sha256. The builtin
//! segments (base and rows after relocation) are written as
//! `hc-builtin-segments/v1`, bound to that file by sha256. All output is an
//! untrusted witness of this one run. `hc-check qualify` evaluates the proved
//! checker on both files, and tools/check_contracts.py derives the table
//! again from the unrelocated store, since a table that omits a segment or a
//! row would otherwise pass. Nothing here speaks for any other run.

use std::path::PathBuf;

use anyhow::{Context, Result, anyhow, bail, ensure};
use cairo_lang_casm::hints::{CoreHint, CoreHintBase, Hint, StarknetHint};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_runner::casm_run::{build_cairo_runner, run_function_with_runner};
use cairo_lang_runner::{
    RunResultValue, SierraCasmRunner, StarknetState, initialize_vm, token_gas_cost,
};
use cairo_lang_sierra::extensions::gas::CostTokenType;
use cairo_lang_sierra::program::GenericArg;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_vm::types::builtin_name::BuiltinName;
use cairo_vm::types::relocatable::{MaybeRelocatable, Relocatable};
use cairo_vm::vm::runners::cairo_runner::CairoRunner;
use cairo_vm::vm::security::verify_secure_runner;
use num_bigint::BigUint;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use starknet_types_core::curve::ProjectivePoint;
use starknet_types_core::felt::Felt;
use starknet_types_core::hash::{Pedersen, Poseidon, StarkHash};

use super::{load, metadata};
use cairo_lang_casm::instructions::{
    AssertEqInstruction, CallInstruction, Instruction, InstructionBody, RetInstruction,
};
use cairo_lang_casm::operand::{BinOpOperand, CellRef, DerefOrImmediate, Operation, Register, ResOperand};
use cairo_lang_utils::bigint::BigIntAsHex;

fn push(b: ResOperand) -> Instruction {
    Instruction {
        body: InstructionBody::AssertEq(AssertEqInstruction { a: CellRef { register: Register::AP, offset: 0 }, b }),
        inc_ap: true,
        hints: vec![],
    }
}

fn deref(register: Register, offset: i16) -> ResOperand {
    ResOperand::Deref(CellRef { register, offset })
}

/// A hint-free CairoZero-style image of the checked CASM for the independent
/// VMs: `wrapper ++ artifact ++ RET`. The wrapper (written here, not
/// upstream's entry code) pushes main's builtin arguments from the runner's
/// initial stack and the same initial gas, calls main, then pushes every
/// returned builtin pointer in declaration order so that the runner's
/// final_stack reads them, and returns. Programs with hints, other parameter
/// types or a cost-table read are not wrapped; the reason is reported.
fn wrapped(
    checked: &[Felt],
    entry: usize,
    params: &[(String, i16)],
    returns: &[(String, i16)],
    declared: &[BuiltinName],
    gas: Option<&Felt>,
) -> std::result::Result<Value, String> {
    let k = declared.len() as i16;
    let mut head = vec![];
    for (ty, size) in params {
        if let Some(name) = builtin_of(ty) {
            let i = declared.iter().position(|d| *d == name).ok_or("undeclared builtin")? as i16;
            head.push(push(deref(Register::FP, -2 - k + i)));
        } else if ty == "GasBuiltin" && *size == 1 {
            let g = gas.ok_or("no initial gas")?;
            head.push(push(ResOperand::Immediate(BigIntAsHex { value: g.to_bigint() })));
        } else {
            return Err(format!("parameter {ty}"));
        }
    }
    let total: i16 = returns.iter().map(|(_, s)| *s).sum();
    let mut tail = vec![];
    for (j, d) in declared.iter().enumerate() {
        let mut at = 0i16;
        let mut found = None;
        for (ty, size) in returns {
            if builtin_of(ty) == Some(*d) {
                found = Some(at);
            }
            at += *size;
        }
        let r = found.ok_or("builtin not returned")?;
        tail.push(push(deref(Register::AP, -(total + j as i16 - r))));
    }
    tail.push(Instruction { body: InstructionBody::Ret(RetInstruction {}), inc_ap: false, hints: vec![] });
    let call_at: usize = head.iter().map(|i| i.body.op_size()).sum();
    let wrapper_len = call_at + 2 + tail.iter().map(|i| i.body.op_size()).sum::<usize>();
    let call = Instruction {
        body: InstructionBody::Call(CallInstruction {
            target: DerefOrImmediate::Immediate(BigIntAsHex { value: ((wrapper_len + entry - call_at) as i64).into() }),
            relative: true,
        }),
        inc_ap: false,
        hints: vec![],
    };
    let mut words: Vec<Felt> = vec![];
    for i in head.iter().chain([&call]).chain(&tail) {
        words.extend(i.assemble().encode().iter().map(Felt::from));
    }
    if words.len() != wrapper_len {
        return Err("wrapper size".to_owned());
    }
    words.extend_from_slice(checked);
    words.push(Felt::from(RET));
    Ok(json!({
        "words": words.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "entry": 0,
        "main": wrapper_len + entry,
        "declared": declared.iter().map(|d| d.to_str()).collect::<Vec<_>>(),
        "returns": total,
        "pushed": declared.len(),
    }))
}

/// The image limit of `hc-check qualify`.
const IMAGE_LIMIT: usize = 65536;
/// The footer word: `ret`.
const RET: u64 = 2345108766317314046;

/// cairo-lang-runner 2.22.0 `token_gas_cost`, pinned here (the source calls
/// them dummy values). Drift from the linked runner is a failure.
const PINNED_COSTS: [(CostTokenType, u64); 7] = [
    (CostTokenType::Pedersen, 4050),
    (CostTokenType::Poseidon, 491),
    (CostTokenType::Bitwise, 583),
    (CostTokenType::EcOp, 4085),
    (CostTokenType::AddMod, 230),
    (CostTokenType::MulMod, 604),
    (CostTokenType::Blake, 3334),
];

/// The 2.22.0 syscall ABI: request cells after selector and gas, and success
/// response cells after gas and flag (cairo-lang-runner casm_run handlers).
/// A failure always answers one span (two cells).
const SYSCALLS: [(&str, usize, usize); 25] = [
    ("StorageWrite", 3, 0),
    ("StorageRead", 2, 1),
    ("GetBlockHash", 1, 1),
    ("GetExecutionInfo", 0, 1),
    ("EmitEvent", 4, 0),
    ("SendMessageToL1", 3, 0),
    ("Keccak", 2, 2),
    ("Sha256ProcessBlock", 2, 1),
    ("Sha512ProcessBlock", 2, 1),
    ("Secp256k1New", 4, 2),
    ("Secp256k1Add", 2, 1),
    ("Secp256k1Mul", 3, 1),
    ("Secp256k1GetPointFromX", 3, 2),
    ("Secp256k1GetXy", 1, 4),
    ("Secp256r1New", 4, 2),
    ("Secp256r1Add", 2, 1),
    ("Secp256r1Mul", 3, 1),
    ("Secp256r1GetPointFromX", 3, 2),
    ("Secp256r1GetXy", 1, 4),
    ("Deploy", 5, 3),
    ("CallContract", 4, 2),
    ("LibraryCall", 4, 2),
    ("ReplaceClass", 1, 0),
    ("GetClassHashAt", 1, 1),
    ("MetaTxV0", 6, 2),
];

/// The Sierra type of each VM builtin and the `hc-check qualify` segment kind.
fn builtin_of(ty: &str) -> Option<BuiltinName> {
    Some(match ty {
        "RangeCheck" => BuiltinName::range_check,
        "Pedersen" => BuiltinName::pedersen,
        "Bitwise" => BuiltinName::bitwise,
        "EcOp" => BuiltinName::ec_op,
        "Poseidon" => BuiltinName::poseidon,
        "RangeCheck96" => BuiltinName::range_check96,
        "AddMod" => BuiltinName::add_mod,
        "MulMod" => BuiltinName::mul_mod,
        _ => return None,
    })
}

fn kind_of(name: BuiltinName) -> Option<&'static str> {
    Some(match name {
        BuiltinName::pedersen => "Pedersen",
        BuiltinName::poseidon => "Poseidon",
        BuiltinName::bitwise => "Bitwise",
        BuiltinName::ec_op => "EcOp",
        BuiltinName::range_check96 => "RangeCheck96",
        BuiltinName::add_mod => "AddMod",
        BuiltinName::mul_mod => "MulMod",
        _ => return None,
    })
}

/// One check outcome. `contracts` names the ids (or mirrored ids from other
/// branches) whose runtime qualification the check supports.
struct Check {
    id: &'static str,
    ok: Option<bool>,
    detail: String,
    contracts: &'static [&'static str],
}

impl Check {
    fn json(&self) -> Value {
        json!({
            "id": self.id,
            "status": match self.ok { Some(true) => "pass", Some(false) => "fail", None => "not-applicable" },
            "detail": self.detail,
            "contracts": self.contracts,
        })
    }
}

fn int(v: &Felt) -> BigUint {
    v.to_biguint()
}

/// AllocSegment results that no fresh segment of their own accounts for.
fn unowned_allocations(results: &[BigUint], bases: &[usize], first: usize) -> Vec<String> {
    let mut sorted = results.to_vec();
    sorted.sort();
    sorted
        .chunk_by(|a, b| a == b)
        .filter_map(|same| {
            let owners = bases.iter().skip(first).filter(|b| BigUint::from(**b) == same[0]).count();
            (same.len() > owners).then(|| {
                format!("{} AllocSegment results at {}, {owners} fresh segments start there", same.len(), same[0])
            })
        })
        .collect()
}

/// The dictionaries of one run, read back from its segment arena.
#[derive(Debug, Default)]
struct Dictionaries {
    allocations: usize,
    squashes: usize,
    /// Slots that start and end at the same cell.
    empty: usize,
    /// Pairs of slots with the same start after relocation.
    shared_starts: usize,
    arena_errors: Vec<String>,
    squash_errors: Vec<String>,
}

/// Replays the arena segment up to the pointer main returned: triples
/// `(infos, allocated, finalized)`, one more per allocation or squash.
/// `closed` lists the executed `GetSegmentArenaIndex` hints in order, as the
/// squashed pointer and the stored index. `layouts` are the segment bases to
/// evaluate the relocated statements under.
fn dictionaries(
    mem: &Mem<'_>,
    layouts: &[&[usize]],
    stop: Relocatable,
    closed: &[(Option<Relocatable>, Option<Felt>)],
) -> Dictionaries {
    let mut out = Dictionaries::default();
    let seg = stop.segment_index as usize;
    let count = |off: usize| mem.felt(seg, off).and_then(|x| usize::try_from(int(&x)).ok());
    let triple = |off: usize| Some((mem.ptr(seg, off)?, count(off + 1)?, count(off + 2)?));
    let Some(first) = triple(0).filter(|t| t.1 == 0 && t.2 == 0 && stop.offset.is_multiple_of(3) && stop.offset >= 3) else {
        out.arena_errors.push(format!("malformed initial arena record, pointer at {}", stop.offset));
        return out;
    };
    let infos = first.0;
    let slot = |i: usize| -> Option<(Relocatable, Relocatable)> {
        let at = infos.offset + 3 * i;
        Some((mem.ptr(infos.segment_index as usize, at)?, mem.ptr(infos.segment_index as usize, at + 1)?))
    };
    let mut before = first;
    for off in (3..stop.offset).step_by(3) {
        let Some(now) = triple(off) else {
            out.arena_errors.push(format!("malformed arena record at {off}"));
            return out;
        };
        let (_, n, done) = before;
        if now == (infos, n + 1, done) {
            out.allocations += 1;
        } else if now == (infos, n, done + 1) && done < n {
            out.squashes += 1;
            // The slot this squash closed carries the ordinal `done`.
            let ordinal = |i: usize| mem.felt(infos.segment_index as usize, infos.offset + 3 * i + 2);
            let picked: Vec<usize> = (0..n).filter(|i| ordinal(*i) == Some(Felt::from(done))).collect();
            let [index] = picked[..] else {
                out.squash_errors.push(format!("squash {done} closed the slots {picked:?}"));
                return out;
            };
            let Some((start, end)) = slot(index) else {
                out.squash_errors.push(format!("squash {done}: unreadable slot {index}"));
                return out;
            };
            if closed.get(done) != Some(&(Some(end), Some(Felt::from(index)))) {
                out.squash_errors.push(format!("squash {done}: slot {index} is not the one of the squashed pointer"));
            }
            if start.segment_index != end.segment_index || start.offset != 0 {
                out.squash_errors.push(format!("squash {done}: slot {index} is not one segment"));
            }
            for bases in layouts {
                let flat = |r: Relocatable| bases[r.segment_index as usize] + r.offset;
                let (start, end) = (flat(start), flat(end));
                for (i, other) in (0..n).filter_map(|i| Some((i, slot(i)?))) {
                    let (s, e) = (flat(other.0), flat(other.1));
                    if e == end && s != start && s != end && start != end {
                        out.squash_errors.push(format!("squash {done}: slots {index} and {i} both end at {end}"));
                    }
                }
            }
        } else {
            out.arena_errors.push(format!("arena record at {off} is neither an allocation nor a squash"));
            return out;
        }
        before = now;
    }
    let slots: Option<Vec<_>> = (0..before.1).map(slot).collect();
    let Some(slots) = slots else {
        out.arena_errors.push("unreadable dictionary slot".to_owned());
        return out;
    };
    out.empty = slots.iter().filter(|(s, e)| s == e).count();
    for (j, (start, _)) in slots.iter().enumerate() {
        if start.offset != 0 || slots[..j].iter().any(|(s, _)| s.segment_index == start.segment_index) {
            out.arena_errors.push(format!("slot {j} does not start its own segment"));
        }
        for (n, bases) in layouts.iter().enumerate() {
            let flat = |r: Relocatable| bases[r.segment_index as usize] + r.offset;
            for (i, (s, e)) in slots[..j].iter().enumerate().filter(|(_, (s, _))| flat(*s) == flat(*start)) {
                out.shared_starts += usize::from(n == 0);
                if flat(*e) != flat(*s) {
                    out.arena_errors.push(format!("nonempty slot {i} and slot {j} both start at {}", flat(*s)));
                }
            }
        }
    }
    if closed.len() != out.squashes {
        out.squash_errors.push(format!("{} squash hints, {} squashes", closed.len(), out.squashes));
    }
    out
}

/// Segment bases from address 1, with every builtin segment `(segment, width)`
/// extended to whole instances, as a prover lays them out, and the end.
///
/// The VM's own relocation ends a segment at its last accessed cell. If main
/// never reads the last instance's final outputs, that row would run into the
/// next segment, and no instance rule could be stated for it.
fn whole_instances(sizes: &[usize], widths: &[(usize, usize)]) -> (Vec<usize>, usize) {
    let mut at = 1;
    let mut bases = Vec::with_capacity(sizes.len());
    for (i, size) in sizes.iter().enumerate() {
        bases.push(at);
        let width = widths.iter().find(|(seg, _)| *seg == i).map_or(1, |(_, w)| *w);
        at += size.div_ceil(width) * width;
    }
    (bases, at)
}

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// Memory access by segment and offset.
struct Mem<'a>(&'a CairoRunner);

impl Mem<'_> {
    fn get(&self, seg: usize, off: usize) -> Option<MaybeRelocatable> {
        self.0.vm.get_maybe(&Relocatable::from((seg as isize, off)))
    }
    fn felt(&self, seg: usize, off: usize) -> Option<Felt> {
        match self.get(seg, off)? {
            MaybeRelocatable::Int(x) => Some(x),
            MaybeRelocatable::RelocatableValue(_) => None,
        }
    }
    fn ptr(&self, seg: usize, off: usize) -> Option<Relocatable> {
        match self.get(seg, off)? {
            MaybeRelocatable::RelocatableValue(r) => Some(r),
            MaybeRelocatable::Int(_) => None,
        }
    }
    fn felt_at(&self, r: Relocatable) -> Option<Felt> {
        match self.0.vm.get_maybe(&r)? {
            MaybeRelocatable::Int(x) => Some(x),
            MaybeRelocatable::RelocatableValue(_) => None,
        }
    }
}

/// Recomputed builtin outputs (segment, offset, value) for absent cells, and
/// a list of disagreements.
struct Recompute {
    fills: Vec<(usize, usize, Felt)>,
    errors: Vec<String>,
}

fn recompute(mem: &Mem<'_>, name: BuiltinName, seg: usize, cells: usize, out: &mut Recompute) {
    let expect = |off: usize, value: Felt, out: &mut Recompute| match mem.get(seg, off) {
        None => out.fills.push((seg, off, value)),
        Some(MaybeRelocatable::Int(x)) if x == value => {}
        Some(other) => out.errors.push(format!("{name:?} cell {off}: {other} != {value}")),
    };
    let inputs = |base: usize, n: usize, out: &mut Recompute| -> Option<Vec<Felt>> {
        let xs: Option<Vec<Felt>> = (0..n).map(|j| mem.felt(seg, base + j)).collect();
        if xs.is_none() {
            out.errors.push(format!("{name:?} instance at {base}: missing or non-felt input"));
        }
        xs
    };
    let bound = |bits: u32, out: &mut Recompute| {
        for off in 0..cells {
            match mem.felt(seg, off) {
                Some(x) if x.bits() <= bits as usize => {}
                Some(x) => out.errors.push(format!("{name:?} cell {off}: {x} >= 2^{bits}")),
                None => out.errors.push(format!("{name:?} cell {off}: missing or non-felt")),
            }
        }
    };
    match name {
        BuiltinName::range_check => bound(128, out),
        BuiltinName::range_check96 => bound(96, out),
        BuiltinName::pedersen => {
            for base in (0..cells).step_by(3) {
                if let Some(x) = inputs(base, 2, out) {
                    expect(base + 2, Pedersen::hash(&x[0], &x[1]), out);
                }
            }
        }
        BuiltinName::poseidon => {
            for base in (0..cells).step_by(6) {
                if let Some(x) = inputs(base, 3, out) {
                    let mut s = [x[0], x[1], x[2]];
                    Poseidon::hades_permutation(&mut s);
                    for (j, v) in s.into_iter().enumerate() {
                        expect(base + 3 + j, v, out);
                    }
                }
            }
        }
        BuiltinName::bitwise => {
            for base in (0..cells).step_by(5) {
                if let Some(x) = inputs(base, 2, out) {
                    let (a, b) = (int(&x[0]), int(&x[1]));
                    if a.bits() > 251 || b.bits() > 251 {
                        out.errors.push(format!("bitwise instance at {base}: input >= 2^251"));
                        continue;
                    }
                    for (j, v) in [&a & &b, &a ^ &b, &a | &b].into_iter().enumerate() {
                        expect(base + 2 + j, Felt::from(v), out);
                    }
                }
            }
        }
        BuiltinName::ec_op => {
            for base in (0..cells).step_by(7) {
                if let Some(x) = inputs(base, 5, out) {
                    let (Ok(p), Ok(q)) = (
                        ProjectivePoint::from_affine(x[0], x[1]),
                        ProjectivePoint::from_affine(x[2], x[3]),
                    ) else {
                        out.errors.push(format!("ec_op instance at {base}: point not on the curve"));
                        continue;
                    };
                    let r = &p + &(&q * x[4]);
                    match r.to_affine() {
                        Ok(r) => {
                            expect(base + 5, r.x(), out);
                            expect(base + 6, r.y(), out);
                        }
                        Err(_) => out.errors.push(format!("ec_op instance at {base}: result is infinity")),
                    }
                }
            }
        }
        BuiltinName::add_mod | BuiltinName::mul_mod => modulo(mem, name, seg, cells, out),
        _ => out.errors.push(format!("{name:?}: no recompute rule")),
    }
}

/// AddMod/MulMod with batch size 1: header p0..p3, values_ptr, offsets_ptr,
/// n; while n > 1 the next instance keeps p and values_ptr, advances offsets
/// by 3 and decreases n by 1; after n = 1 a new batch may start; the last
/// instance has n = 1. Every gate satisfies
/// `a op b = c (mod p)` with 96-bit limbs.
fn modulo(mem: &Mem<'_>, name: BuiltinName, seg: usize, cells: usize, out: &mut Recompute) {
    let mul = name == BuiltinName::mul_mod;
    let limb_bound = BigUint::from(1u8) << 96u32;
    let mut prev: Option<(Vec<Felt>, Relocatable, Relocatable, BigUint)> = None;
    let rows = cells.div_ceil(7);
    for row in 0..rows {
        let base = row * 7;
        let header = || -> Option<(Vec<Felt>, Relocatable, Relocatable, BigUint)> {
            let p: Option<Vec<Felt>> = (0..4).map(|j| mem.felt(seg, base + j)).collect();
            Some((p?, mem.ptr(seg, base + 4)?, mem.ptr(seg, base + 5)?, int(&mem.felt(seg, base + 6)?)))
        };
        let Some((p, values, offsets, n)) = header() else {
            out.errors.push(format!("{name:?} row {row}: malformed header"));
            return;
        };
        // A row continues the previous batch while that batch has more than
        // one gate left; after n = 1 a new batch (a new circuit) may start.
        if let Some((pp, pv, po, pn)) = prev.as_ref().filter(|p| p.3 > BigUint::from(1u8)) {
            let next = (*po + 3usize).ok();
            if &p != pp || values != *pv || Some(offsets) != next || &n + 1u8 != *pn {
                out.errors.push(format!("{name:?} row {row}: header chain broken"));
            }
        }
        let limbs = |r: Relocatable| -> Option<BigUint> {
            let mut v = BigUint::from(0u8);
            for j in (0..4usize).rev() {
                let x = int(&mem.felt_at((r + j).ok()?)?);
                if x >= limb_bound {
                    return None;
                }
                v = (v << 96u32) + x;
            }
            Some(v)
        };
        let modulus = p.iter().rev().fold(BigUint::from(0u8), |acc, x| (acc << 96u32) + int(x));
        let gate = || -> Option<(BigUint, BigUint, BigUint)> {
            let off = |k: usize| -> Option<usize> { usize::try_from(int(&mem.felt_at((offsets + k).ok()?)?)).ok() };
            let at = |o: usize| (values + o).ok();
            Some((limbs(at(off(0)?)?)?, limbs(at(off(1)?)?)?, limbs(at(off(2)?)?)?))
        };
        match gate() {
            _ if modulus == BigUint::from(0u8) || p.iter().any(|x| int(x) >= limb_bound) => {
                out.errors.push(format!("{name:?} row {row}: invalid modulus"))
            }
            None => out.errors.push(format!("{name:?} row {row}: missing or wide gate value")),
            Some((a, b, c)) => {
                let lhs = if mul { &a * &b } else { &a + &b };
                if lhs % &modulus != c % &modulus {
                    out.errors.push(format!("{name:?} row {row}: gate is not congruent"));
                }
            }
        }
        prev = Some((p, values, offsets, n));
    }
    if let Some((_, _, _, n)) = prev
        && n != BigUint::from(1u8)
    {
        out.errors.push(format!("{name:?}: last row has n = {n}, not 1"));
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Profile {
    Production,
    Test,
}

impl std::str::FromStr for Profile {
    type Err = anyhow::Error;
    fn from_str(s: &str) -> Result<Self> {
        match s {
            "production" => Ok(Self::Production),
            "test" => Ok(Self::Test),
            _ => bail!("profile is production or test"),
        }
    }
}

/// Artifact words are signed decimal (negative words denote p - |w|).
fn words(doc: &Value) -> Result<Vec<Felt>> {
    doc["bytecode"]
        .as_array()
        .context("artifact has no bytecode")?
        .iter()
        .map(|w| {
            let s = w.as_str().context("bytecode word")?;
            s.parse::<num_bigint::BigInt>().map(|b| Felt::from(&b)).map_err(|e| anyhow!("bytecode word {s}: {e}"))
        })
        .collect()
}

pub fn run(
    path: PathBuf,
    artifact: PathBuf,
    available_gas: Option<usize>,
    profile: Profile,
    execution: PathBuf,
    segment_table: PathBuf,
    store: Option<PathBuf>,
) -> Result<()> {
    let program = load(&path)?;
    let meta = metadata(available_gas.is_some());
    let builder = RunnableBuilder::new(program.clone(), meta.clone())?;
    let runner = SierraCasmRunner::new(program, meta, OrderedHashMap::default(), None)?;
    let function = runner.find_function("::main")?;
    let (mut hp, ctx) =
        runner.prepare_starknet_context(function, vec![], available_gas, StarknetState::default())?;
    let mut checks = vec![];
    let main_entry = builder.casm_program().debug_info.sierra_statement_info[function.entry_point.0].start_offset;

    // The executed bytecode is header ++ artifact ++ RET.
    let artifact_bytes = std::fs::read(&artifact)?;
    let checked = words(&serde_json::from_slice(&artifact_bytes)?)?;
    let bytecode: Vec<Felt> = ctx.bytecode.iter().map(Felt::from).collect();
    let header = bytecode.len().checked_sub(checked.len() + 1);
    let bound = header.is_some_and(|h| {
        h > 0 && bytecode[h..h + checked.len()] == checked[..] && bytecode[h + checked.len()] == Felt::from(RET)
    });
    checks.push(Check {
        id: "artifact_binding",
        ok: Some(bound),
        detail: format!("{} executed words, {} checked CASM words, header {:?}", bytecode.len(), checked.len(), header),
        contracts: &["starknet_os.program_tail"],
    });
    ensure!(bound, "the executed bytecode is not header ++ {} ++ RET", artifact.display());

    let end = ctx.bytecode.len();
    let data = ctx.bytecode.iter().map(Felt::from).map(Into::into).collect();
    let mut vm = build_cairo_runner(data, ctx.builtins.clone(), ctx.hints_dict.clone())?;
    let mut tail = None;
    run_function_with_runner(
        |raw| {
            tail = (raw.get_pc() + end).ok();
            initialize_vm(raw, end)
        },
        &mut hp,
        &mut vm,
    )
    .map_err(|e| anyhow!("run failed: {e}"))?;
    let tail = tail.context("missing address after bytecode")?;

    // Result value, as the testing runner reports it.
    let trace = vm.relocated_trace.as_ref().context("missing trace")?;
    let last = trace.last().context("empty execution")?;
    let first_call = trace.iter().position(|r| r.pc > last.pc).context("missing call")?;
    let last_ret = trace.iter().rposition(|r| r.pc > last.pc).context("missing return")?;
    let steps = last_ret + 1 - first_call;
    let returns = builder.generic_id_and_size_from_concrete(&function.signature.ret_types);
    let (results, gas) = runner.get_results_data(&returns, &vm.relocated_memory, last.ap);
    let value = match results.into_iter().next() {
        None => RunResultValue::Success(vec![]),
        Some((ty, values)) => {
            let decl = function
                .signature
                .ret_types
                .iter()
                .map(|t| builder.type_long_id(t))
                .find(|d| d.generic_id == ty)
                .context("unknown result type")?;
            let inner = match decl.generic_args.as_slice() {
                [GenericArg::UserType(id), GenericArg::Type(inner), ..]
                    if ty.0.as_str() == "Enum"
                        && id.debug_name.as_ref().is_some_and(|n| n.starts_with("core::panics::PanicResult::")) =>
                {
                    Some(builder.type_size(inner))
                }
                _ => None,
            };
            SierraCasmRunner::handle_main_return_value(inner, values, &vm.relocated_memory)
        }
    };
    let (status, values) = match &value {
        RunResultValue::Success(v) => ("success", v),
        RunResultValue::Panic(v) => ("panic", v),
    };

    // Executed cheatcode hints.
    let cheat_pcs: Vec<usize> = ctx
        .hints_dict
        .iter()
        .filter(|(_, hs)| {
            hs.iter().any(|h| {
                matches!(hp.string_to_hint.get(&h.code), Some(Hint::Starknet(StarknetHint::Cheatcode { .. })))
            })
        })
        .map(|(pc, _)| *pc)
        .collect();
    let executed = trace.iter().filter(|r| r.pc >= 1 && cheat_pcs.contains(&(r.pc - 1))).count();
    checks.push(Check {
        id: "cheatcodes",
        ok: Some(profile == Profile::Test || executed == 0),
        detail: format!(
            "{executed} executed cheatcode hints ({} static sites), profile {}",
            cheat_pcs.len(),
            if profile == Profile::Test { "test" } else { "production" }
        ),
        contracts: &["host.cheatcode"],
    });

    // Final builtin stacks: main's returned pointers sit at [ap - total, ap).
    let ap = vm.vm.get_ap();
    let total: usize = returns.iter().map(|(_, s)| *s as usize).sum();
    let mut offset = ap.offset.checked_sub(total).context("return frame")?;
    let mut returned = vec![];
    let mut system = None;
    let mut arena = None;
    for (ty, size) in &returns {
        if let Some(name) = builtin_of(ty.0.as_str()) {
            returned.push((name, Relocatable::from((ap.segment_index, offset))));
        } else if ty.0.as_str() == "System" {
            system = Some(Relocatable::from((ap.segment_index, offset)));
        } else if ty.0.as_str() == "SegmentArena" {
            arena = Some(Relocatable::from((ap.segment_index, offset)));
        }
        offset += *size as usize;
    }
    let mut stack_errors = vec![];
    {
        let vmc = &mut vm.vm;
        for b in vmc.builtin_runners.iter_mut() {
            match returned.iter().find(|(n, _)| *n == b.name()) {
                Some((_, cell)) => {
                    if let Err(e) = b.final_stack(&vmc.segments, (*cell + 1usize)?) {
                        stack_errors.push(format!("{:?}: {e}", b.name()));
                    }
                }
                None => stack_errors.push(format!("{:?}: main returns no pointer", b.name())),
            }
        }
    }
    checks.push(Check {
        id: "final_stack",
        ok: Some(stack_errors.is_empty()),
        detail: if stack_errors.is_empty() {
            format!("{} builtin stop pointers equal the used cells", returned.len())
        } else {
            stack_errors.join("; ")
        },
        contracts: &["model.builtin_segments", "RcSegment"],
    });
    let secure = if stack_errors.is_empty() {
        // The program segment is the bytecode plus the one word the runner
        // writes after it (the cost-table pointer, checked by `cost_table`).
        verify_secure_runner(&vm, true, Some(end + 1)).err().map(|e| e.to_string())
    } else {
        Some("skipped: stop pointers unset".to_owned())
    };
    checks.push(Check {
        id: "secure_runner",
        ok: Some(secure.is_none()),
        detail: secure.unwrap_or_else(|| "verify_secure_runner(verify_builtins = true, program segment = bytecode + cost pointer) passed".to_owned()),
        contracts: &["model.builtin_segments", "RcSegment"],
    });

    // Independent builtin recompute.
    let mem = Mem(&vm);
    let table = vm.vm.segments.relocate_segments().map_err(|e| anyhow!("relocation table: {e}"))?;
    let n = vm.vm.segments.num_segments();
    let widths: Vec<(usize, usize)> =
        vm.vm.builtin_runners.iter().map(|b| (b.base(), b.cells_per_instance() as usize)).collect();
    let sizes: Vec<usize> = (0..n).map(|i| vm.vm.get_segment_size(i).unwrap_or(0)).collect();
    let (layout, layout_end) = whole_instances(&sizes, &widths);
    let mut rc = Recompute { fills: vec![], errors: vec![] };
    let mut segments = serde_json::Map::new();
    let mut builtins = serde_json::Map::new();
    let mut rc128 = Recompute { fills: vec![], errors: vec![] };
    for b in &vm.vm.builtin_runners {
        let seg = b.base();
        let cells = vm.vm.get_segment_used_size(seg).unwrap_or(0);
        let width = b.cells_per_instance() as usize;
        let rows = cells.div_ceil(width);
        builtins.insert(
            b.name().to_str().to_owned(),
            json!({ "segment": seg, "base": layout[seg], "cells": cells, "instances": rows }),
        );
        if b.name() == BuiltinName::range_check {
            recompute(&mem, b.name(), seg, cells, &mut rc128);
        } else {
            recompute(&mem, b.name(), seg, cells, &mut rc);
        }
        if let Some(kind) = kind_of(b.name())
            && rows > 0
        {
            segments.insert(kind.to_owned(), json!({ "base": layout[seg], "rows": rows }));
        }
    }
    checks.push(Check {
        id: "builtin_recompute",
        ok: Some(rc.errors.is_empty()),
        detail: if rc.errors.is_empty() {
            format!("{} absent outputs recomputed", rc.fills.len())
        } else {
            rc.errors.join("; ")
        },
        contracts: &["model.builtin_segments"],
    });
    checks.push(Check {
        id: "range_check_recompute",
        ok: Some(rc128.errors.is_empty()),
        detail: if rc128.errors.is_empty() { "every range-check cell < 2^128".to_owned() } else { rc128.errors.join("; ") },
        contracts: &["RcSegment"],
    });

    // Cost table and its pointer after the footer RET.
    let mut cost_errors = vec![];
    match mem.ptr(tail.segment_index as usize, tail.offset) {
        Some(ptr) if ptr.offset == 0 => {
            let seg = ptr.segment_index as usize;
            let size = vm.vm.get_segment_used_size(seg).unwrap_or(0);
            if size != CostTokenType::iter_precost().len() {
                cost_errors.push(format!("cost segment has {size} cells"));
            }
            for (token, price) in PINNED_COSTS {
                if token_gas_cost(token) as u64 != price {
                    cost_errors.push(format!("{token:?}: linked runner price {} != pinned {price}", token_gas_cost(token)));
                }
                let off = token.offset_in_builtin_costs() as usize;
                match mem.felt(seg, off) {
                    Some(x) if x == Felt::from(price) && price < 1 << 32 => {}
                    other => cost_errors.push(format!("{token:?} at {off}: {other:?}")),
                }
            }
        }
        other => cost_errors.push(format!("word after the footer RET is {other:?}")),
    }
    checks.push(Check {
        id: "cost_table",
        ok: Some(cost_errors.is_empty()),
        detail: if cost_errors.is_empty() {
            "pinned 2.22.0 prices, each < 2^32, pointed to by the word after RET".to_owned()
        } else {
            cost_errors.join("; ")
        },
        contracts: &["runtime.builtin_costs", "starknet_os.program_tail"],
    });

    // Syscall records in the System segment.
    let (sys_ok, sys_detail, calls) = match system.and_then(|cell| mem.ptr(cell.segment_index as usize, cell.offset)) {
        None => (None, "main has no System pointer".to_owned(), 0),
        Some(stop) => syscalls(&mem, stop),
    };
    checks.push(Check {
        id: "syscall_shape",
        ok: sys_ok,
        detail: sys_detail.clone(),
        contracts: &["starknet_os.syscall_io"],
    });
    checks.push(Check {
        id: "syscall_gas",
        ok: sys_ok,
        detail: sys_detail,
        contracts: &["STARKNET-SYSCALL-GAS-HOST"],
    });

    // Disjoint segments after relocation, below 2^64.
    let mut seg_errors = vec![];
    for i in 0..n {
        let end = table[i] + sizes[i];
        if i + 1 < n && end != table[i + 1] {
            seg_errors.push(format!("segment {i} ends at {end}, next starts at {}", table[i + 1]));
        }
        if (end as u128) >= 1u128 << 64 {
            seg_errors.push(format!("segment {i} ends at {end} >= 2^64"));
        }
    }
    checks.push(Check {
        id: "segments_disjoint",
        ok: Some(seg_errors.is_empty()),
        detail: if seg_errors.is_empty() {
            format!("{n} segments contiguous and disjoint after relocation, end {}", vm.relocated_memory.len())
        } else {
            seg_errors.join("; ")
        },
        contracts: &["runtime.ec_init_alloc", "alloc.segments"],
    });

    // Executed allocations: AllocConstantSize (ec_state_init boxes and other
    // constant-size objects) and AllocSegment, read from the relocated trace.
    let relocated = &vm.relocated_memory;
    let cell = |c: &CellRef, ap: usize, fp: usize| -> Option<usize> {
        let base = if c.register == Register::AP { ap } else { fp };
        usize::try_from(base as i64 + c.offset as i64).ok()
    };
    let read = |a: usize| -> Option<BigUint> { relocated.get(a).copied().flatten().map(|x| int(&x)) };
    let mut boxes: Vec<(BigUint, BigUint)> = vec![];
    let mut fresh: Vec<BigUint> = vec![];
    let mut alloc_errors = vec![];
    // Executed dictionary hints, over the unrelocated memory: relocation loses
    // which segment a pointer belongs to when some segments are empty.
    let mut new_dicts = 0;
    let mut closed: Vec<(Option<Relocatable>, Option<Felt>)> = vec![];
    let stack = ap.segment_index as usize;
    let raw = |c: &CellRef, ap: usize, fp: usize| cell(c, ap, fp).and_then(|a| a.checked_sub(table[stack]));
    for row in trace.iter().filter(|r| r.pc >= 1) {
        let Some(hs) = ctx.hints_dict.get(&(row.pc - 1)) else { continue };
        for h in hs {
            match hp.string_to_hint.get(&h.code) {
                Some(Hint::Core(CoreHintBase::Core(CoreHint::AllocConstantSize { size, dst }))) => {
                    let size = match size {
                        ResOperand::Immediate(v) => v.value.to_biguint(),
                        ResOperand::Deref(c) => cell(c, row.ap, row.fp).and_then(read),
                        _ => None,
                    };
                    match (size, cell(dst, row.ap, row.fp).and_then(read)) {
                        (Some(n), Some(ptr)) => boxes.push((ptr, n)),
                        _ => alloc_errors.push(format!("AllocConstantSize at pc {}: unreadable", row.pc - 1)),
                    }
                }
                Some(Hint::Core(CoreHintBase::Core(CoreHint::AllocSegment { dst }))) => {
                    match cell(dst, row.ap, row.fp).and_then(read) {
                        Some(ptr) => fresh.push(ptr),
                        None => alloc_errors.push(format!("AllocSegment at pc {}: unreadable", row.pc - 1)),
                    }
                }
                Some(Hint::Core(CoreHintBase::Core(CoreHint::AllocFelt252Dict { .. }))) => new_dicts += 1,
                Some(Hint::Core(CoreHintBase::Core(CoreHint::GetSegmentArenaIndex { dict_end_ptr, dict_index }))) => {
                    let (base, shift) = match dict_end_ptr {
                        ResOperand::Deref(c) => (Some(c), Some(0)),
                        ResOperand::BinOp(BinOpOperand { op: Operation::Add, a, b: DerefOrImmediate::Immediate(b) }) => {
                            (Some(a), usize::try_from(b.value.clone()).ok())
                        }
                        _ => (None, None),
                    };
                    let ptr = base.and_then(|c| raw(c, row.ap, row.fp)).and_then(|off| mem.ptr(stack, off));
                    let ptr = ptr.zip(shift).and_then(|(p, d)| (p + d).ok());
                    closed.push((ptr, raw(dict_index, row.ap, row.fp).and_then(|off| mem.felt(stack, off))));
                }
                _ => {}
            }
        }
    }
    let limit = BigUint::from(1u8) << 64u32;
    let mut sorted = boxes.clone();
    sorted.sort();
    let mut const_errors = alloc_errors.clone();
    for w in sorted.windows(2) {
        if &w[0].0 + &w[0].1 > w[1].0 {
            const_errors.push(format!("boxes at {} (+{}) and {} overlap", w[0].0, w[0].1, w[1].0));
        }
    }
    if sorted.last().is_some_and(|(p, n)| p + n >= limit) {
        const_errors.push("a box ends at or above 2^64".to_owned());
    }
    checks.push(Check {
        id: "const_allocations",
        ok: Some(const_errors.is_empty()),
        detail: if const_errors.is_empty() {
            format!("{} executed constant-size allocations pairwise disjoint, below 2^64", boxes.len())
        } else {
            const_errors.join("; ")
        },
        contracts: &["runtime.ec_init_alloc"],
    });
    // Fresh segments come after the runner's own.
    let mut seg_alloc_errors = alloc_errors;
    seg_alloc_errors.extend(unowned_allocations(&fresh, &table, 2 + vm.vm.builtin_runners.len() + 1));
    checks.push(Check {
        id: "segment_allocations",
        ok: Some(seg_alloc_errors.is_empty()),
        detail: if seg_alloc_errors.is_empty() {
            format!("{} executed AllocSegment results are bases of their own fresh, disjoint segments", fresh.len())
        } else {
            seg_alloc_errors.join("; ")
        },
        contracts: &["alloc.segments"],
    });

    // Every dictionary allocation and squash, from the segment arena.
    let found = match arena.and_then(|c| mem.ptr(c.segment_index as usize, c.offset)) {
        Some(stop) => {
            let mut found = dictionaries(&mem, &[&table, &layout], stop, &closed);
            if found.allocations != new_dicts {
                found.arena_errors.push(format!("{new_dicts} allocation hints, {} allocations", found.allocations));
            }
            found
        }
        None if new_dicts + closed.len() == 0 => Dictionaries::default(),
        None => {
            let missing = vec!["dictionary hints ran, but main returns no arena pointer".to_owned()];
            Dictionaries { arena_errors: missing.clone(), squash_errors: missing, ..Default::default() }
        }
    };
    // A malformed arena stops the replay, so no squash after it was checked.
    let squash_errors = [&found.arena_errors[..], &found.squash_errors[..]].concat();
    for (id, errors, seen, what, contracts) in [
        (
            "dictionary_arena",
            &found.arena_errors,
            found.allocations,
            "allocations have exact counts and their own segments",
            &["runtime.segment_arena"],
        ),
        (
            "dictionary_squash",
            &squash_errors,
            found.squashes,
            "squashes closed the slot of the squashed pointer",
            &["runtime.dict_squash"],
        ),
    ] {
        checks.push(Check {
            id,
            ok: (seen > 0 || !errors.is_empty()).then_some(errors.is_empty()),
            detail: if errors.is_empty() {
                format!("{seen} {what}; {} empty, {} shared starts", found.empty, found.shared_starts)
            } else {
                errors.join("; ")
            },
            contracts,
        });
    }

    // Dense memory in the whole-instance layout, with recomputed outputs.
    let mut dense: Vec<Option<Felt>> = vec![None; layout_end];
    for seg in 0..n {
        for off in 0..sizes[seg] {
            dense[layout[seg] + off] = match mem.get(seg, off) {
                Some(MaybeRelocatable::Int(x)) => Some(x),
                Some(MaybeRelocatable::RelocatableValue(r)) => {
                    let segment = usize::try_from(r.segment_index).context("temporary segment")?;
                    Some(Felt::from(layout.get(segment).context("unknown segment")? + r.offset))
                }
                None => None,
            };
        }
    }
    let holes_before = dense.iter().skip(1).filter(|x| x.is_none()).count();
    for (seg, off, v) in &rc.fills {
        let end = layout.get(seg + 1).copied().unwrap_or(layout_end);
        let at = layout[*seg] + off;
        ensure!(at < end && dense[at].is_none(), "a recomputed output leaves its segment");
        dense[at] = Some(*v);
    }
    let written = dense.len() <= IMAGE_LIMIT;
    if written {
        let memory: Vec<String> = dense.iter().map(|x| x.unwrap_or(Felt::ZERO).to_string()).collect();
        let doc = json!({
            "format": "hc-execution/closed/v1",
            "casm_sha256": hex(&artifact_bytes),
            "steps": steps,
            "memory": memory,
        });
        let bytes = serde_json::to_string(&doc)? + "\n";
        std::fs::write(&execution, &bytes)?;
        let doc = json!({
            "format": "hc-builtin-segments/v1",
            "execution_sha256": hex(bytes.as_bytes()),
            "segments": segments,
        });
        std::fs::write(&segment_table, serde_json::to_string(&doc)? + "\n")?;
    }
    // The unrelocated store with the same fills, for the cairo-vm-lean
    // differential (tools/cairo_vm_lean_contracts.lean).
    if let Some(store) = &store {
        let mut cells = vec![];
        for seg in 0..n {
            for off in 0..layout.get(seg + 1).copied().unwrap_or(layout_end) - layout[seg] {
                let v = match mem.get(seg, off) {
                    Some(MaybeRelocatable::Int(x)) => json!(x.to_string()),
                    Some(MaybeRelocatable::RelocatableValue(r)) => json!([r.segment_index, r.offset]),
                    None => match rc.fills.iter().find(|(s, o, _)| *s == seg && *o == off) {
                        Some((_, _, v)) => json!(v.to_string()),
                        None => continue,
                    },
                };
                cells.push(json!([seg, off, v]));
            }
        }
        let named: Vec<Value> =
            vm.vm.builtin_runners.iter().map(|b| json!([b.name().to_str(), b.base()])).collect();
        std::fs::write(store, serde_json::to_string(&json!({ "cells": cells, "builtins": named }))? + "\n")?;
    }
    let cost_accessed = vm.vm.is_accessed(&tail).unwrap_or(true);
    // Main's raw return cells (felts; null for a pointer), for the other engines.
    let return_cells: Vec<Value> = (0..total)
        .map(|j| match mem.get(ap.segment_index as usize, ap.offset - total + j) {
            Some(MaybeRelocatable::Int(x)) => json!(x.to_string()),
            _ => Value::Null,
        })
        .collect();
    let named = |tys: &[cairo_lang_sierra::ids::ConcreteTypeId]| -> Vec<(String, i16)> {
        builder.generic_id_and_size_from_concrete(tys).into_iter().map(|(t, n)| (t.0.to_string(), n)).collect()
    };
    let initial_gas = match hp.user_args.first() {
        Some(v) if available_gas.is_some() => match v.as_slice() {
            [cairo_lang_runner::Arg::Value(g)] => Some(*g),
            _ => None,
        },
        _ => None,
    };
    let image_for_vms = if !ctx.hints_dict.is_empty() {
        Err("hints".to_owned())
    } else if cost_accessed {
        Err("cost-table".to_owned())
    } else {
        wrapped(
            &checked,
            main_entry,
            &named(&function.signature.param_types),
            &named(&function.signature.ret_types),
            &ctx.builtins,
            initial_gas.as_ref(),
        )
    };
    let report = json!({
        "format": "contract-checks/v1",
        "cost_pointer_accessed": cost_accessed,
        "main_entry": main_entry,
        "return_cells": return_cells,
        "independent_image": match &image_for_vms { Ok(v) => v.clone(), Err(e) => json!({ "skip": e }) },
        "builtin_order": ctx.builtins.iter().map(|b| b.to_str()).collect::<Vec<_>>(),
        "engine": "cairo-vm 3.2.0 (o2-run, cairo-lang-runner 2.22.0)",
        "profile": if profile == Profile::Test { "test" } else { "production" },
        "status": status,
        "values": values.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "gas_counter": gas.as_ref().map(ToString::to_string),
        "steps": steps,
        "syscalls": calls,
        "dictionaries": {
            "allocations": found.allocations,
            "squashes": found.squashes,
            "empty": found.empty,
            "shared_starts": found.shared_starts,
        },
        "builtins": builtins,
        "segments": segments,
        "image_written": written,
        "image_cells": dense.len(),
        "image_holes": holes_before,
        "recomputed_fills": rc.fills.len(),
        "checks": checks.iter().map(Check::json).collect::<Vec<_>>(),
    });
    println!("{}", serde_json::to_string(&report)?);
    Ok(())
}

/// Walk the System segment from offset 0 to the returned pointer.
fn syscalls(mem: &Mem<'_>, stop: Relocatable) -> (Option<bool>, String, usize) {
    let seg = stop.segment_index as usize;
    let mut a = 0usize;
    let mut count = 0usize;
    while a < stop.offset {
        let Some(selector) = mem.felt(seg, a) else {
            return (Some(false), format!("record {count} at {a}: no selector"), count);
        };
        let bytes = selector.to_bytes_be();
        let name = String::from_utf8_lossy(&bytes).trim_start_matches('\0').to_owned();
        let Some(&(_, inputs, outputs)) = SYSCALLS.iter().find(|(n, _, _)| *n == name) else {
            return (Some(false), format!("record {count} at {a}: unknown selector {name:?}"), count);
        };
        let request = 2 + inputs;
        let (Some(gas_in), Some(gas_out), Some(flag)) =
            (mem.felt(seg, a + 1), mem.felt(seg, a + request), mem.felt(seg, a + request + 1))
        else {
            return (Some(false), format!("{name} at {a}: missing gas or flag"), count);
        };
        if int(&gas_out) > int(&gas_in) {
            return (Some(false), format!("{name} at {a}: gas_out {gas_out} > gas_in {gas_in}"), count);
        }
        let width = if flag == Felt::ZERO {
            outputs
        } else if flag == Felt::ONE {
            2
        } else {
            return (Some(false), format!("{name} at {a}: flag {flag}"), count);
        };
        for j in 0..width {
            if mem.get(seg, a + request + 2 + j).is_none() {
                return (Some(false), format!("{name} at {a}: response cell {j} absent"), count);
            }
        }
        a += request + 2 + width;
        count += 1;
    }
    if a != stop.offset {
        return (Some(false), format!("records end at {a}, System pointer at {}", stop.offset), count);
    }
    (Some(true), format!("{count} records of the pinned widths, gas_out <= gas_in on each"), count)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fresh VM holding the given segments; only its memory is used.
    fn vm(segments: &[Vec<Option<MaybeRelocatable>>]) -> CairoRunner {
        let mut runner = build_cairo_runner(vec![], vec![], Default::default()).unwrap();
        for cells in segments {
            let base = runner.vm.add_memory_segment();
            for (i, cell) in cells.iter().enumerate() {
                if let Some(v) = cell {
                    runner.vm.insert_value((base + i).unwrap(), v.clone()).unwrap();
                }
            }
        }
        runner
    }

    fn felts(xs: &[u128]) -> Vec<Option<MaybeRelocatable>> {
        xs.iter().map(|x| Some(Felt::from(*x).into())).collect()
    }

    fn check(name: BuiltinName, segments: &[Vec<Option<MaybeRelocatable>>], cells: usize) -> Recompute {
        let mut out = Recompute { fills: vec![], errors: vec![] };
        recompute(&Mem(&vm(segments)), name, 0, cells, &mut out);
        out
    }

    #[test]
    fn a_partial_last_instance_keeps_its_own_cells() {
        // Segment 1 is Bitwise and its last OR output was never read.
        assert_eq!(whole_instances(&[3, 9, 4], &[(1, 5)]), (vec![1, 4, 14], 18));
        assert_eq!(whole_instances(&[3, 10, 4], &[(1, 5)]), (vec![1, 4, 14], 18));
        assert_eq!(whole_instances(&[3, 0, 4], &[(1, 5)]), (vec![1, 4, 4], 8));
    }

    #[test]
    fn allocations_have_their_own_segments() {
        let run = |xs: &[u32]| {
            let results: Vec<BigUint> = xs.iter().map(|x| BigUint::from(*x)).collect();
            unowned_allocations(&results, &[1, 5, 9, 9, 12], 2).len()
        };
        // Segments 2 (empty) and 3 both start at 9.
        assert_eq!(run(&[9, 12, 9]), 0);
        assert_eq!(run(&[9, 9, 9]), 1);
        assert_eq!(run(&[12, 12]), 1);
        assert_eq!(run(&[5, 10]), 2);
    }

    /// Four dictionaries, of which only the third is used, squashed in order.
    /// Segment 0 is the arena, 1 the slots, 2 to 5 the dictionaries. `edit`
    /// changes the slots and the executed hints.
    fn four(edit: impl FnOnce(&mut Vec<Option<MaybeRelocatable>>, &mut Vec<(Option<Relocatable>, Option<Felt>)>)) -> Dictionaries {
        let at = |segment: isize, off: usize| Relocatable::from((segment, off));
        let mut arena = vec![];
        for (n, done) in (0..=4).map(|n| (n, 0)).chain((1..=4).map(|done| (4, done))) {
            arena.push(Some(at(1, 0).into()));
            arena.extend(felts(&[n, done]));
        }
        let ends = [at(2, 0), at(3, 0), at(4, 6), at(5, 0)];
        let mut slots = vec![];
        for (i, end) in ends.iter().enumerate() {
            slots.extend([Some(at(2 + i as isize, 0).into()), Some((*end).into())]);
            slots.extend(felts(&[i as u128]));
        }
        let mut closed: Vec<_> = ends.iter().enumerate().map(|(i, e)| (Some(*e), Some(Felt::from(i)))).collect();
        edit(&mut slots, &mut closed);
        let bases = [1, 28, 40, 40, 40, 46, 46];
        let stop = at(0, arena.len());
        dictionaries(&Mem(&vm(&[arena, slots])), &[&bases], stop, &closed)
    }

    #[test]
    fn empty_dictionaries_share_starts_and_ends() {
        let good = four(|_, _| {});
        assert!(good.arena_errors.is_empty() && good.squash_errors.is_empty(), "{good:?}");
        // Slots (40, 40), (40, 40), (40, 46), (46, 46) after relocation.
        assert_eq!((good.allocations, good.squashes, good.empty, good.shared_starts), (4, 4, 3, 3));
    }

    #[test]
    fn dictionary_records_are_refused() {
        let at = |segment: isize, off: usize| Some(MaybeRelocatable::from((segment, off)));
        // Closing the empty fourth slot instead of the third is a valid relocated
        // record (same end), and is refused by the segment of the pointer.
        let swapped = four(|slots, closed| {
            slots.swap(8, 11);
            closed[2].1 = Some(Felt::from(3));
            closed[3].1 = Some(Felt::from(2));
        });
        assert_eq!((swapped.arena_errors.len(), swapped.squash_errors.len()), (0, 2), "{swapped:?}");
        // Two slots over one nonempty segment.
        let aliased = four(|slots, _| (slots[9], slots[10]) = (at(4, 0), at(4, 6)));
        assert!(!aliased.arena_errors.is_empty());
        // A slot that starts inside another nonempty one and ends with it.
        let nested = four(|slots, closed| {
            (slots[9], slots[10]) = (at(4, 3), at(4, 6));
            closed[3].0 = Some(Relocatable::from((4, 6)));
        });
        assert!(nested.squash_errors.iter().any(|e| e.contains("both end at 46")), "{nested:?}");
        assert!(!four(|slots, _| slots[2] = slots[5].clone()).squash_errors.is_empty());
        assert!(!four(|_, closed| closed.truncate(3)).squash_errors.is_empty());
    }

    #[test]
    fn records_are_recomputed() {
        let good = check(BuiltinName::bitwise, &[felts(&[12, 10, 8, 6, 14])], 5);
        assert!(good.errors.is_empty() && good.fills.is_empty());
        assert_eq!(check(BuiltinName::bitwise, &[felts(&[12, 10, 9, 6, 14])], 5).errors.len(), 1);
        // An absent output is filled with the recomputed value, an absent input is an error.
        let mut hole = felts(&[12, 10, 8, 6, 14]);
        hole[3] = None;
        let filled = check(BuiltinName::bitwise, &[hole.clone()], 5);
        assert!(filled.errors.is_empty());
        assert_eq!(filled.fills, vec![(0, 3, Felt::from(6))]);
        hole[1] = None;
        assert_eq!(check(BuiltinName::bitwise, &[hole], 5).errors.len(), 1);
        // The hash identity is checked here, unlike in `hc-check qualify`.
        let hash = Pedersen::hash(&Felt::from(1), &Felt::from(2));
        let row = |out: Felt| vec![Some(Felt::from(1).into()), Some(Felt::from(2).into()), Some(out.into())];
        assert!(check(BuiltinName::pedersen, &[row(hash)], 3).errors.is_empty());
        assert_eq!(check(BuiltinName::pedersen, &[row(hash + Felt::ONE)], 3).errors.len(), 1);
    }

    #[test]
    fn ranges_are_bounded() {
        assert!(check(BuiltinName::range_check96, &[felts(&[(1 << 96) - 1])], 1).errors.is_empty());
        assert_eq!(check(BuiltinName::range_check96, &[felts(&[1 << 96])], 1).errors.len(), 1);
        assert!(check(BuiltinName::range_check, &[felts(&[u128::MAX])], 1).errors.is_empty());
        let wide = vec![Some((Felt::from(u128::MAX) + Felt::ONE).into())];
        assert_eq!(check(BuiltinName::range_check, &[wide], 1).errors.len(), 1);
    }

    /// One AddMod batch over 7: 3 + 5 = 1, with `n` in its header.
    fn add_mod(n: u128, sum: u128) -> Recompute {
        let at = |segment: isize| Some(MaybeRelocatable::from((segment, 0)));
        let mut header = felts(&[7, 0, 0, 0]);
        header.extend([at(1), at(2)]);
        header.extend(felts(&[n]));
        let values = felts(&[3, 0, 0, 0, 5, 0, 0, 0, sum, 0, 0, 0]);
        check(BuiltinName::add_mod, &[header, values, felts(&[0, 4, 8])], 7)
    }

    #[test]
    fn modular_batches_are_congruent_and_complete() {
        assert!(add_mod(1, 1).errors.is_empty());
        assert_eq!(add_mod(1, 2).errors.len(), 1);
        assert_eq!(add_mod(2, 1).errors.len(), 1);
    }

    #[test]
    fn syscall_records_keep_their_shape() {
        let selector = |name: &str| Felt::from_bytes_be_slice(name.as_bytes());
        // GetBlockHash: selector, gas, block | gas, flag, hash.
        let record = |gas_out: u128, flag: u128| {
            let mut cells = vec![Some(selector("GetBlockHash").into())];
            cells.extend(felts(&[100, 7, gas_out, flag, 9]));
            cells
        };
        let run = |cells: Vec<Option<MaybeRelocatable>>, stop: usize| {
            syscalls(&Mem(&vm(&[cells])), Relocatable::from((0, stop))).0
        };
        assert_eq!(run(record(90, 0), 6), Some(true));
        assert_eq!(run(record(101, 0), 6), Some(false));
        assert_eq!(run(record(90, 2), 6), Some(false));
        assert_eq!(run(record(90, 0), 5), Some(false));
        let mut unknown = record(90, 0);
        unknown[0] = Some(selector("Unknown").into());
        assert_eq!(run(unknown, 6), Some(false));
    }
}
