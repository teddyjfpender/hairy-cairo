//! Core hints: prover-supplied values attached to an instruction, kept structured (name, named
//! inputs, named output cells) so a certificate can say which cells a hint writes.
//!
//! Both of upstream's renderings are reproduced, so a CASM artifact matches the oracle's field for
//! field: [`Hint::debug`] is Rust's `Debug` of `Hint::Core(CoreHintBase::Core(..))` (the artifact's
//! `hints`), and [`Hint::python`] is `PythonicHint::get_pythonic_hint`
//! (`cairo-lang-casm-2.22.0/src/hints/mod.rs`, cited, not copied), which prefixes the
//! instruction's `text`.

use crate::instruction::Register;
use crate::operand::{CellRef, DerefOrImm, Operation, ResOperand};

/// A core hint, e.g. `TestLessThan { lhs, rhs } into { dst }`. For every hint the compiler emits,
/// upstream's field order is the inputs followed by the outputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hint {
    /// Upstream's variant name, e.g. `TestLessThan`.
    pub name: &'static str,
    /// Named inputs.
    pub inputs: Vec<(&'static str, ResOperand)>,
    /// Named output cells.
    pub outputs: Vec<(&'static str, CellRef)>,
}

fn cell_debug(c: CellRef) -> String {
    let reg = if c.register == Register::Ap { "AP" } else { "FP" };
    format!("CellRef {{ register: {reg}, offset: {} }}", c.offset)
}

fn deref_or_imm_debug(d: &DerefOrImm) -> String {
    match d {
        DerefOrImm::Deref(c) => format!("Deref({})", cell_debug(*c)),
        DerefOrImm::Imm(v) => format!("Immediate(BigIntAsHex {{ value: {v} }})"),
    }
}

fn res_debug(r: &ResOperand) -> String {
    match r {
        ResOperand::Deref(c) => deref_or_imm_debug(&DerefOrImm::Deref(*c)),
        ResOperand::DoubleDeref(c, k) => format!("DoubleDeref({}, {k})", cell_debug(*c)),
        ResOperand::Imm(v) => deref_or_imm_debug(&DerefOrImm::Imm(v.clone())),
        ResOperand::BinOp(op, a, b) => format!(
            "BinOp(BinOpOperand {{ op: {}, a: {}, b: {} }})",
            if *op == Operation::Add { "Add" } else { "Mul" },
            cell_debug(*a),
            deref_or_imm_debug(b)
        ),
    }
}

/// Hints of upstream's `StarknetHint` (the rest are `CoreHint`s).
const STARKNET_HINTS: [&str; 2] = ["SystemCall", "Cheatcode"];

/// Upstream's `ResOperandAsAddressFormatter`.
fn as_address(r: &ResOperand) -> String {
    match r {
        ResOperand::Deref(c) => memory(*c),
        ResOperand::DoubleDeref(c, k) => format!("memory[{} + {k}]", memory(*c)),
        ResOperand::Imm(v) => v.to_string(),
        ResOperand::BinOp(op, a, b) => {
            let b = match b {
                DerefOrImm::Deref(c) => memory(*c),
                DerefOrImm::Imm(v) => v.to_string(),
            };
            let op = if *op == Operation::Add { " + " } else { " * " };
            format!("{}{op}{b}", memory(*a))
        }
    }
}

/// Upstream's `formatdoc!` blocks: each line after a newline, and a final newline.
fn block(lines: &[String]) -> String {
    let mut out = String::new();
    for l in lines {
        out.push('\n');
        out.push_str(l);
    }
    out.push('\n');
    out
}

fn memory(c: CellRef) -> String {
    format!("memory{c}")
}

/// Upstream's `ResOperandAsIntegerFormatter`.
fn as_integer(r: &ResOperand) -> String {
    match r {
        ResOperand::Deref(c) => memory(*c),
        ResOperand::DoubleDeref(c, k) => format!("memory[{} + {k}]", memory(*c)),
        ResOperand::Imm(v) => v.to_string(),
        ResOperand::BinOp(op, a, b) => {
            let b = match b {
                DerefOrImm::Deref(c) => memory(*c),
                DerefOrImm::Imm(v) => v.to_string(),
            };
            let op = if *op == Operation::Add { " + " } else { " * " };
            format!("({}{op}{b}) % PRIME", memory(*a))
        }
    }
}

impl Hint {
    /// The cells the hint writes.
    pub fn output_cells(&self) -> impl Iterator<Item = CellRef> + '_ {
        self.outputs.iter().map(|(_, c)| *c)
    }

    /// Rust's `Debug` rendering, e.g.
    /// `Core(Core(AllocSegment { dst: CellRef { register: AP, offset: 0 } }))`.
    pub fn debug(&self) -> String {
        let fields: Vec<String> = self
            .inputs
            .iter()
            .map(|(n, r)| match (*n, r) {
                ("selector", ResOperand::Imm(v)) => {
                    format!("selector: BigIntAsHex {{ value: {v} }}")
                }
                _ => format!("{n}: {}", res_debug(r)),
            })
            .chain(self.outputs.iter().map(|(n, c)| format!("{n}: {}", cell_debug(*c))))
            .collect();
        if self.name == "AddTrace" {
            format!("External({} {{ {} }})", self.name, fields.join(", "))
        } else if STARKNET_HINTS.contains(&self.name) {
            format!("Starknet({} {{ {} }})", self.name, fields.join(", "))
        } else {
            format!("Core(Core({} {{ {} }}))", self.name, fields.join(", "))
        }
    }

    /// Upstream's Python rendering, or `None` for a hint this module does not know. One arm per
    /// upstream hint, transcribed from `get_pythonic_hint`.
    #[allow(clippy::too_many_lines)]
    pub fn python(&self) -> Option<String> {
        let ins: Vec<&ResOperand> = self.inputs.iter().map(|(_, r)| r).collect();
        let outs: Vec<CellRef> = self.output_cells().collect();
        let pair = |a: CellRef, b: CellRef| format!("({}, {})", memory(a), memory(b));
        Some(match (self.name, ins.as_slice(), outs.as_slice()) {
            ("AddTrace",[flag],[]) => format!("AddTrace {{ flag: {} }}",as_integer(flag)),
            ("DebugPrint",[start,end],[]) => block(&[
                format!("curr = {}",as_address(start)),format!("end = {}",as_address(end)),
                "while curr != end:".into(),"    print(hex(memory[curr]))".into(),"    curr += 1".into(),
            ]),
            ("EvalCircuit",[na,a,nm,m],[]) => block(&[
                "from starkware.cairo.lang.builtins.modulo.mod_builtin_runner import ModBuiltinRunner".into(),
                String::new(),"ModBuiltinRunner.fill_memory(".into(),"        memory=memory,".into(),
                format!("        add_mod=({}, builtin_runners[\"add_mod_builtin\"], {}),",as_address(a),as_integer(na)),
                format!("        mul_mod=({}, builtin_runners[\"mul_mod_builtin\"], {}),",as_address(m),as_integer(nm)),
                ")".into(),
            ]),
            ("Cheatcode", [_,_,_], [_,_]) => "raise NotImplementedError(\"Cheatcode\")".into(),
            ("AllocSegment", [], [dst]) => format!("{} = segments.add()", memory(*dst)),
            ("TestLessThan", [lhs, rhs], [dst]) => {
                format!("{} = {} < {}", memory(*dst), as_integer(lhs), as_integer(rhs))
            }
            ("TestLessThanOrEqual", [lhs, rhs], [dst]) => {
                format!("{} = {} <= {}", memory(*dst), as_integer(lhs), as_integer(rhs))
            }
            ("WideMul128", [lhs, rhs], [high, low]) => format!(
                "{} = divmod({} * {}, 2**128)",
                pair(*high, *low),
                as_integer(lhs),
                as_integer(rhs)
            ),
            ("DivMod", [lhs, rhs], [q, r]) => {
                format!("{} = divmod({}, {})", pair(*q, *r), as_integer(lhs), as_integer(rhs))
            }
            ("TestLessThanOrEqualAddress", [lhs, rhs], [dst]) => {
                format!("{} = {} <= {}", memory(*dst), as_address(lhs), as_address(rhs))
            }
            ("SquareRoot", [v], [dst]) => block(&[
                "import math".into(),
                format!("{} = math.isqrt({})", memory(*dst), as_integer(v)),
            ]),
            ("U256InvModN", [b0,b1,n0,n1], [g0,g1,s0,s1,t0,t1]) => {
                let write = |dst, rhs: &str| format!("    {} = {rhs}", memory(dst));
                let limbs = |name: &str, lo, hi| [
                    write(lo,&format!("{name} & 0x{}", "f".repeat(32))),
                    write(hi,&format!("{name} >> 128")),
                ];
                let mut lines = vec![
                    "from starkware.python.math_utils import igcdex".into(),
                    String::new(),
                    format!("b = {} + ({} << 128)", as_integer(b0),as_integer(b1)),
                    format!("n = {} + ({} << 128)", as_integer(n0),as_integer(n1)),
                    String::new(),
                    "(_, r, g) = igcdex(n, b)".into(),
                    "if n == 1:".into(),
                    write(*g0,"1"),write(*g1,"0"),
                    write(*s0,&as_integer(b0)),write(*s1,&as_integer(b1)),
                    write(*t0,"1"),write(*t1,"0"),
                    "elif g != 1:".into(),
                    "    if g % 2 == 0:".into(),
                    "        g = 2".into(),
                    "    s = b // g".into(),
                    "    t = n // g".into(),
                ];
                lines.extend(limbs("g",*g0,*g1));
                lines.extend(limbs("s",*s0,*s1));
                lines.extend(limbs("t",*t0,*t1));
                lines.extend(["else:".into(),"    r %= n".into(),"    k = (r * b - 1) // n".into(),write(*g0,"0")]);
                lines.extend(limbs("r",*s0,*s1));
                lines.extend(limbs("k",*t0,*t1));
                block(&lines)
            }
            ("Uint256SquareRoot", [lo, hi], [s0, s1, rl, rh, ge]) => block(&[
                "import math;".into(),
                format!("value = {} + {} * 2**128", as_integer(lo), as_integer(hi)),
                "root = math.isqrt(value)".into(),
                "remainder = value - root ** 2".into(),
                format!("{} = root & 0xFFFFFFFFFFFFFFFF", memory(*s0)),
                format!("{} = root >> 64", memory(*s1)),
                format!("{} = remainder & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF", memory(*rl)),
                format!("{} = remainder >> 128", memory(*rh)),
                format!("{} = root * 2 - remainder >= 2**128", memory(*ge)),
            ]),
            ("SystemCall", [system], []) => {
                format!("syscall_handler.syscall(syscall_ptr={})", as_address(system))
            }
            ("FieldSqrt",[value],[dst]) => block(&[
                "from starkware.crypto.signature.signature import FIELD_PRIME".into(),
                "from starkware.python.math_utils import is_quad_residue, sqrt".into(),
                String::new(),format!("val = {}",as_integer(value)),
                "if is_quad_residue(val, FIELD_PRIME):".into(),
                format!("    {} = sqrt(val, FIELD_PRIME)",memory(*dst)),
                "else:".into(),
                format!("    {} = sqrt(val * 3, FIELD_PRIME)",memory(*dst)),
            ]),
            ("RandomEcPoint", [], [x, y]) => block(&[
                "from starkware.crypto.signature.signature import ALPHA, BETA, FIELD_PRIME".into(),
                "from starkware.python.math_utils import random_ec_point".into(),
                format!("{} = random_ec_point(FIELD_PRIME, ALPHA, BETA)", pair(*x, *y)),
            ]),
            ("AllocFelt252Dict", [ptr], []) => {
                let a = as_address(ptr);
                block(&[
                    "if '__dict_manager' not in globals():".into(),
                    "    from starkware.cairo.common.dict import DictManager".into(),
                    "    __dict_manager = DictManager()".into(),
                    String::new(),
                    "if '__segment_index_to_arena_index' not in globals():".into(),
                    "    # A map from the relocatable value segment index to the index in the".into(),
                    "    # arena.".into(),
                    "    __segment_index_to_arena_index = {}".into(),
                    String::new(),
                    format!("# {a} is the address of the next SegmentArenaBuiltin."),
                    format!("# memory[{a} - 2] is the number of allocated segments."),
                    format!("index = memory[{a} - 2]"),
                    String::new(),
                    "segment_start = __dict_manager.new_default_dict(".into(),
                    "    segments, 0, temp_segment=index > 0".into(),
                    ")".into(),
                    String::new(),
                    "# Update '__segment_index_to_arena_index'.".into(),
                    "__segment_index_to_arena_index[segment_start.segment_index] = index".into(),
                    String::new(),
                    "# Update 'SegmentInfo::start'.".into(),
                    format!("# memory[{a} - 3] is the address of the segment arena infos"),
                    "# segment. index * 3 is added to get the address of the new SegmentInfo."
                        .into(),
                    format!("memory[memory[{a} - 3] + index * 3] = segment_start"),
                ])
            }
            ("Felt252DictEntryInit", [ptr, key], []) => block(&[
                format!("dict_tracker = __dict_manager.get_tracker({})", as_address(ptr)),
                "dict_tracker.current_ptr += 3".into(),
                format!(
                    "memory[{} + 1] = dict_tracker.data[{}]",
                    as_address(ptr),
                    as_integer(key)
                ),
            ]),
            ("Felt252DictEntryUpdate", [ptr, v], []) => block(&[
                format!("dict_tracker = __dict_manager.get_tracker({})", as_address(ptr)),
                format!(
                    "dict_tracker.data[memory[{} - 3]] = {}",
                    as_address(ptr),
                    as_integer(v)
                ),
            ]),
            ("GetSegmentArenaIndex", [end], [idx]) => block(&[
                format!("{} = __segment_index_to_arena_index[", memory(*idx)),
                format!("    {}.segment_index", as_address(end)),
                "]".into(),
            ]),
            ("InitSquashData", [accesses, ptr_diff, n], [big_keys, first_key]) => block(&[
                "dict_access_size = 3".into(),
                format!("address = {}", as_address(accesses)),
                format!(
                    "assert {} % dict_access_size == 0, 'Accesses array size must be divisible by \
                     DictAccess.SIZE'",
                    as_integer(ptr_diff)
                ),
                format!("n_accesses = {}", as_integer(n)),
                "if '__squash_dict_max_size' in globals():".into(),
                "    assert n_accesses <= __squash_dict_max_size, f'squash_dict() can only be used \
                 with n_accesses<={__squash_dict_max_size}. ' f'Got: n_accesses={n_accesses}.'"
                    .into(),
                "# A map from key to the list of indices accessing it.".into(),
                "access_indices = {}".into(),
                "for i in range(n_accesses):".into(),
                "    key = memory[address + dict_access_size * i]".into(),
                "    access_indices.setdefault(key, []).append(i)".into(),
                "# Descending list of keys.".into(),
                "keys = sorted(access_indices.keys(), reverse=True)".into(),
                "# Are the keys used bigger than range_check bound.".into(),
                format!(
                    "{} = 1 if keys[0] >= range_check_builtin.bound else 0",
                    memory(*big_keys)
                ),
                format!("{} = key = keys.pop()", memory(*first_key)),
            ]),
            ("GetCurrentAccessIndex", [rc], []) => block(&[
                "current_access_indices = sorted(access_indices[key])[::-1]".into(),
                "current_access_index = current_access_indices.pop()".into(),
                format!("memory[{}] = current_access_index", as_address(rc)),
            ]),
            ("ShouldSkipSquashLoop", [], [dst]) => {
                format!("{} = 0 if current_access_indices else 1", memory(*dst))
            }
            ("GetCurrentAccessDelta", [], [dst]) => block(&[
                "new_access_index = current_access_indices.pop()".into(),
                format!("{} = new_access_index - current_access_index - 1", memory(*dst)),
                "current_access_index = new_access_index".into(),
            ]),
            ("ShouldContinueSquashLoop", [], [dst]) => {
                format!("{} = 1 if current_access_indices else 0", memory(*dst))
            }
            // Upstream's `formatdoc!` here starts without an empty line.
            ("GetNextDictKey", [], [dst]) => format!(
                "assert len(keys) > 0, 'No keys left but remaining_accesses > 0.'\n{} = key = \
                 keys.pop()\n",
                memory(*dst)
            ),
            ("AssertLeFindSmallArcs", [rc, a, b], []) => {
                let r = as_address(rc);
                let (a, b) = (as_integer(a), as_integer(b));
                block(&[
                    "import itertools".into(),
                    String::new(),
                    "from starkware.cairo.common.math_utils import assert_integer".into(),
                    format!("assert_integer({a})"),
                    format!("assert_integer({b})"),
                    format!("a = {a} % PRIME"),
                    format!("b = {b} % PRIME"),
                    "assert a <= b, f'a = {a} is not less than or equal to b = {b}.'".into(),
                    String::new(),
                    "# Find an arc less than PRIME / 3, and another less than PRIME / 2.".into(),
                    "lengths_and_indices = [(a, 0), (b - a, 1), (PRIME - 1 - b, 2)]".into(),
                    "lengths_and_indices.sort()".into(),
                    "assert lengths_and_indices[0][0] <= PRIME // 3 and lengths_and_indices[1][0] \
                     <= PRIME // 2"
                        .into(),
                    "excluded = lengths_and_indices[2][1]".into(),
                    String::new(),
                    format!("memory[{r} + 1], memory[{r} + 0] = ("),
                    "    divmod(lengths_and_indices[0][0], 3544607988759775765608368578435044694))"
                        .into(),
                    format!("memory[{r} + 3], memory[{r} + 2] = ("),
                    "    divmod(lengths_and_indices[1][0], 5316911983139663648412552867652567041))"
                        .into(),
                ])
            }
            ("AssertLeIsFirstArcExcluded", [], [dst]) => {
                format!("{} = 1 if excluded != 0 else 0", memory(*dst))
            }
            ("AssertLeIsSecondArcExcluded", [], [dst]) => {
                format!("{} = 1 if excluded != 1 else 0", memory(*dst))
            }
            ("AllocConstantSize", [size], [dst]) => block(&[
                "if '__boxed_segment' not in globals():".into(),
                "    __boxed_segment = segments.add()".into(),
                format!("{} = __boxed_segment", memory(*dst)),
                format!("__boxed_segment += {}", as_integer(size)),
            ]),
            _ => return None,
        })
    }
}
