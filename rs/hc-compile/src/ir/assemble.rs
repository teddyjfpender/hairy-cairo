//! Read structured CASM back into typed instructions. Re-encoding checks every
//! instruction field, including the redundant text, pc, operands and hint order.
//! No hint text or instruction text from the file is executed or copied out.

use std::collections::BTreeSet;

use super::{
    BigInt, Body, CasmInstr, CellRef, DerefOrImm, Hint, Operation, ResOperand, Value, placed,
};

fn cell(v: &Value) -> Option<CellRef> {
    let offset = i16::try_from(v["offset"].as_i64()?).ok()?;
    match v["register"].as_str()? {
        "AP" => Some(CellRef::ap(offset)),
        "FP" => Some(CellRef::fp(offset)),
        _ => None,
    }
}

fn tag(v: &Value) -> Option<(&str, &Value)> {
    let map = v.as_object()?;
    if map.len() != 1 {
        return None;
    }
    let (name, arg) = map.iter().next()?;
    Some((name, arg))
}

fn immediate(v: &Value) -> Option<BigInt> {
    let raw = v.as_str()?;
    if let Some(digits) = raw.strip_prefix("-0x") {
        return BigInt::parse_bytes(digits.as_bytes(), 16).map(std::ops::Neg::neg);
    }
    BigInt::parse_bytes(raw.strip_prefix("0x")?.as_bytes(), 16)
}

fn operand(v: &Value) -> Option<DerefOrImm> {
    match tag(v)? {
        ("Deref", x) => Some(DerefOrImm::Deref(cell(x)?)),
        ("Immediate", x) => Some(DerefOrImm::Imm(immediate(x)?)),
        _ => None,
    }
}

fn result(v: &Value) -> Option<ResOperand> {
    match tag(v)? {
        ("DoubleDeref", x) => {
            Some(ResOperand::DoubleDeref(cell(&x[0])?, i16::try_from(x[1].as_i64()?).ok()?))
        }
        ("BinOp", x) => {
            let op = match x["op"].as_str()? {
                "Add" => Operation::Add,
                "Mul" => Operation::Mul,
                _ => return None,
            };
            Some(ResOperand::BinOp(op, cell(&x["a"])?, operand(&x["b"])?))
        }
        _ => Some(operand(v)?.into()),
    }
}

// Field order matters to upstream's hint renderings. JSON member order does not.
// Each row gives the variant name, ordered inputs and ordered output cells.
const HINTS: &[(&str, &str, &str)] = &[
    ("AddTrace", "flag", ""),
    ("AllocConstantSize", "size", "dst"),
    ("AllocFelt252Dict", "segment_arena_ptr", ""),
    ("AllocSegment", "", "dst"),
    ("AssertLeFindSmallArcs", "range_check_ptr a b", ""),
    ("AssertLeIsFirstArcExcluded", "", "skip_exclude_a_flag"),
    ("AssertLeIsSecondArcExcluded", "", "skip_exclude_b_minus_a"),
    ("Cheatcode", "selector input_start input_end", "output_start output_end"),
    ("DebugPrint", "start end", ""),
    ("DivMod", "lhs rhs", "quotient remainder"),
    ("EvalCircuit", "n_add_mods add_mod_builtin n_mul_mods mul_mod_builtin", ""),
    ("Felt252DictEntryInit", "dict_ptr key", ""),
    ("Felt252DictEntryUpdate", "dict_ptr value", ""),
    ("FieldSqrt", "val", "sqrt"),
    ("GetCurrentAccessDelta", "", "index_delta_minus1"),
    ("GetCurrentAccessIndex", "range_check_ptr", ""),
    ("GetNextDictKey", "", "next_key"),
    ("GetSegmentArenaIndex", "dict_end_ptr", "dict_index"),
    ("InitSquashData", "dict_accesses ptr_diff n_accesses", "big_keys first_key"),
    ("LinearSplit", "value scalar max_x", "x y"),
    ("RandomEcPoint", "", "x y"),
    ("ShouldContinueSquashLoop", "", "should_continue"),
    ("ShouldSkipSquashLoop", "", "should_skip_loop"),
    ("SquareRoot", "value", "dst"),
    ("SystemCall", "system", ""),
    ("TestLessThan", "lhs rhs", "dst"),
    ("TestLessThanOrEqual", "lhs rhs", "dst"),
    ("TestLessThanOrEqualAddress", "lhs rhs", "dst"),
    ("U256InvModN", "b0 b1 n0 n1", "g0_or_no_inv g1_option s_or_r0 s_or_r1 t_or_k0 t_or_k1"),
    (
        "Uint256DivMod",
        "dividend0 dividend1 divisor0 divisor1",
        "quotient0 quotient1 remainder0 remainder1",
    ),
    (
        "Uint256SquareRoot",
        "value_low value_high",
        "sqrt0 sqrt1 remainder_low remainder_high sqrt_mul_2_minus_remainder_ge_u128",
    ),
    (
        "Uint512DivModByUint256",
        "dividend0 dividend1 dividend2 dividend3 divisor0 divisor1",
        "quotient0 quotient1 quotient2 quotient3 remainder0 remainder1",
    ),
    ("WideMul128", "lhs rhs", "high low"),
];

fn hint(v: &Value) -> Option<Hint> {
    let (key, args) = tag(v)?;
    let &(name, ins, outs) = HINTS.iter().find(|h| h.0 == key)?;
    let inputs = ins
        .split_ascii_whitespace()
        .map(|k| {
            let r = if k == "selector" {
                ResOperand::Imm(immediate(&args[k])?)
            } else {
                result(&args[k])?
            };
            Some((k, r))
        })
        .collect::<Option<_>>()?;
    let outputs =
        outs.split_ascii_whitespace().map(|k| Some((k, cell(&args[k])?))).collect::<Option<_>>()?;
    Some(Hint { name, inputs, outputs })
}

fn instruction(v: &Value) -> Option<CasmInstr> {
    let body = match tag(&v["body"])? {
        ("AddAp", x) => Body::AddAp(result(x)?),
        ("AssertEq", x) => Body::AssertEq(cell(&x["a"])?, result(&x["b"])?),
        ("Call", x) => {
            Body::Call { relative: x["relative"].as_bool()?, target: operand(&x["target"])? }
        }
        ("Jump", x) => {
            Body::Jump { relative: x["relative"].as_bool()?, target: operand(&x["target"])? }
        }
        ("Jnz", x) => {
            Body::Jnz { condition: cell(&x["condition"])?, target: operand(&x["jump_offset"])? }
        }
        ("Ret", _) => Body::Ret,
        _ => return None,
    };
    Some(CasmInstr {
        body,
        inc_ap: v["inc_ap"].as_bool()?,
        hints: v["hints"].as_array()?.iter().map(hint).collect::<Option<_>>()?,
    })
}

fn validate_metadata(v: &Value, starts: &BTreeSet<usize>) -> Option<()> {
    if v["format"] != "o2-casm/v0" {
        return None;
    }
    v["producer"].as_str()?;
    let size = v.as_object()?.len().checked_sub(usize::from(v.get("constant_words").is_some()))?;
    let statements = if size == 7 {
        v["gas"].as_bool()?;
        let stmts = v["statements"].as_array()?;
        for stmt in stmts {
            if !starts.contains(&usize::try_from(stmt.as_u64()?).ok()?) && stmt != &v["code_size"] {
                return None;
            }
        }
        Some(stmts)
    } else if size == 5 || (size == 6 && v["gas"] == true) {
        // Optimized metered IR retains its mode. Reusing a base
        // statement map after changing instruction offsets is invalid.
        None
    } else {
        return None;
    };
    for f in v["functions"].as_array()? {
        f["name"].as_str()?;
        f["params"].as_u64()?;
        f["returns"].as_u64()?;
        let entry = usize::try_from(f["entry"].as_u64()?).ok()?;
        if !starts.contains(&entry) {
            return None;
        }
        if let Some(stmt) = f.get("entry_statement") {
            let index = usize::try_from(stmt.as_u64()?).ok()?;
            if let Some(stmts) = statements
                && stmts.get(index)? != &f["entry"]
            {
                return None;
            }
            if f.as_object()?.len() != 5 {
                return None;
            }
        } else if statements.is_some() || v["gas"] == true || f.as_object()?.len() != 4 {
            return None;
        }
    }
    Some(())
}

fn constants(doc: &Value) -> Result<Vec<BigInt>, String> {
    let Some(field) = doc.get("constant_words") else { return Ok(Vec::new()) };
    let cells = field.as_array().ok_or("invalid constant_words")?;
    if doc["gas"] != true || cells.is_empty() {
        return Err("expected nonempty metered constant_words".into());
    }
    let mut tail = Vec::with_capacity(cells.len());
    for cell in cells {
        let raw = cell.as_str().ok_or("expected signed decimal constant")?;
        let n = raw.parse::<BigInt>().map_err(|_| "invalid signed decimal constant")?;
        if n.to_string() != raw {
            return Err("noncanonical signed decimal constant".into());
        }
        tail.push(n);
    }
    Ok(tail)
}

// A segment call returns to a two-word assertion that derives a pointer
// from the saved return PC. A zero-cell box can point one past its segment.
fn segment_pointer(i: &CasmInstr, return_pc: usize, start: usize, end: usize) -> bool {
    let Body::AssertEq(dst, ResOperand::BinOp(Operation::Add, src, DerefOrImm::Imm(k))) = &i.body
    else {
        return false;
    };
    i.inc_ap
        && i.hints.is_empty()
        && *dst == CellRef::ap(0)
        && *src == CellRef::ap(-1)
        && usize::try_from(BigInt::from(return_pc) + k).is_ok_and(|p| start < p && p <= end)
}

// The assembler has no Sierra declarations. It can check code boundaries,
// the return opcode and the range of the pointer. The base emitter and
// independent replay must bind exact segment starts and data to Sierra.
fn check_targets(
    code: &[CasmInstr],
    starts: &BTreeSet<usize>,
    end: usize,
    tail: &[BigInt],
) -> Result<(), String> {
    let footer = end.checked_add(tail.len()).ok_or("excessive constant segment")?;
    let ret = CasmInstr::ret().words()?;
    if !tail.is_empty() && !tail.starts_with(&ret) {
        return Err("missing constant segment return".into());
    }
    for (index, (&pc, i)) in starts.iter().zip(code).enumerate() {
        let (offset, call) = match &i.body {
            Body::Call { relative: true, target: DerefOrImm::Imm(k) } => (k, true),
            Body::Jump { relative: true, target: DerefOrImm::Imm(k) }
            | Body::Jnz { target: DerefOrImm::Imm(k), .. } => (k, false),
            Body::Call { .. } if !tail.is_empty() => {
                return Err("expected direct relative call with constant segments".into());
            }
            _ => continue,
        };
        let target = usize::try_from(BigInt::from(pc) + offset)
            .map_err(|_| format!("invalid relative target at pc {pc}"))?;
        if starts.contains(&target) {
            continue;
        }
        // The runner installs a separate ret at the very end, also used
        // by local_into_box when there are no constants.
        if call && !i.inc_ap && i.hints.is_empty() {
            if target == footer {
                continue;
            }
            if (end..footer).contains(&target)
                && tail[target - end..].starts_with(&ret)
                && code
                    .get(index + 1)
                    .is_some_and(|next| segment_pointer(next, pc + i.size(), target, footer))
            {
                continue;
            }
        }
        return Err(format!("invalid relative target {target} at pc {pc}"));
    }
    Ok(())
}

/// Reassemble a base or transformed o2-casm/v0 document as a normal CASM artifact.
/// Checks the encoding and layout only. Optimization correctness needs a separate replay.
pub fn assemble_o2(doc: &Value, producer: &str) -> Result<Value, String> {
    let mut code = Vec::new();
    let mut words = Vec::new();
    let mut starts = BTreeSet::new();
    for v in doc["instructions"].as_array().ok_or("missing instructions")? {
        let pc = words.len();
        starts.insert(pc);
        let i = instruction(v).ok_or_else(|| format!("invalid instruction or hint at pc {pc}"))?;
        if &placed(pc, &i)? != v {
            return Err(format!("inconsistent instruction at pc {pc}"));
        }
        words.extend(i.words()?);
        code.push(i);
    }
    if doc["code_size"] != words.len() {
        return Err("wrong code size".into());
    }
    validate_metadata(doc, &starts).ok_or("invalid o2-casm/v0 header or function layout")?;
    let tail = constants(doc)?;
    check_targets(&code, &starts, words.len(), &tail)?;
    words.extend(tail);
    crate::certificate::artifact(&code, &words, producer)
}
