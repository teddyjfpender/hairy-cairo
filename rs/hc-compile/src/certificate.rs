//! The `hc-cert/sierra-casm/v1` certificate (docs/spec/04-certificates.md §4.2) of a compilation,
//! stated from this compiler's own layout, branch ap changes and output references, and the CASM
//! artifact in the oracle's `casm.json` shape.
//!
//! Which statements are claimed, under which implementation and citing which lemma, follows the
//! documented rules of 04 §4.2.1 with this compiler's own type sizes. On every program both
//! compile, the canonical encoding is byte-identical to the oracle's (`hc-oracle cert`) and the
//! Haskell producer's (`hc-hs compile --cert-v1`); `hc-conform differential` enforces both.

use hc_casm::{CellRef, DerefOrImm, Register};
use hc_sierra::{GenericArg, LongId, SierraProgram, Statement, TypeId};
use serde_json::{Value, json};

use crate::compiler::CompiledProgram;
use crate::expression::{ApChange, CellExpr, CellOperator};
use crate::registry::Registry;

/// Format tag.
pub const FORMAT: &str = "hc-cert/sierra-casm/v1";

/// Upstream the certificate is stated against.
pub const UPSTREAM: &str = "cairo-lang-2.19.6";

/// Fully qualified soundness lemma of each implementation (04 §4.2.1).
pub fn lemma(implementation: &str) -> Option<&'static str> {
    Some(match implementation {
        "felt252_binop" => "HairyCairoSpec.Refine.felt252BinOpImpl_sound",
        "const" => "HairyCairoSpec.Refine.felt252ConstImpl_sound",
        "rename" => "HairyCairoSpec.Refine.renameImpl_sound",
        "dup" => "HairyCairoSpec.Refine.dupImpl_sound",
        "drop" => "HairyCairoSpec.Refine.dropImpl_sound",
        "store_temp" => "HairyCairoSpec.Refine.storeTempImpl_sound",
        "jump" => "HairyCairoSpec.Refine.jumpImpl_sound",
        "branch_align" => "HairyCairoSpec.Refine.branchAlignImpl_sound",
        "felt252_is_zero" => "HairyCairoSpec.Refine.felt252IsZeroImpl_sound",
        "u128_overflowing_add" => "HairyCairoSpec.Refine.u128OverflowingAddImpl_sound",
        "small_overflowing_add" => "HairyCairoSpec.Refine.smallOverflowingAddImpl_sound",
        "overflowing_sub" => "HairyCairoSpec.Refine.uintOverflowingSubImpl_sound",
        "uint_eq" => "HairyCairoSpec.Refine.uintEqImpl_sound",
        "enum_init" => "HairyCairoSpec.Refine.enumInitImpl_sound",
        "enum_match" => "HairyCairoSpec.Refine.enumMatch2Impl_sound",
        _ => return None,
    })
}

fn type_arg(a: Option<&GenericArg>) -> Option<TypeId> {
    match a {
        Some(GenericArg::Type(t)) => Some(*t),
        _ => None,
    }
}

fn long_of(prog: &SierraProgram, t: TypeId) -> Option<&LongId> {
    prog.types.iter().find(|d| d.id == t).map(|d| &d.long)
}

fn enum_variant_sizes(reg: &Registry, prog: &SierraProgram, t: TypeId) -> Option<Vec<usize>> {
    let long = long_of(prog, t)?;
    if long.generic != "Enum" {
        return None;
    }
    long.args.iter().skip(1).map(|m| reg.type_size(type_arg(Some(m))?)).collect()
}

/// The implementation a certificate claims for a libfunc (04 §4.2.1), if any.
pub fn implementation(
    reg: &Registry,
    prog: &SierraProgram,
    libfunc: &LongId,
) -> Option<&'static str> {
    let g = libfunc.generic.as_str();
    let args = &libfunc.args;
    let (width, suffix) = g.split_at(g.find('_').unwrap_or(g.len()));
    let small = ["u8", "u16", "u32", "u64"].contains(&width);
    let unsigned = small || width == "u128";
    Some(match g {
        "felt252_add" | "felt252_sub" | "felt252_mul" => "felt252_binop",
        "felt252_const" => matches!(args.first(), Some(GenericArg::Value(_))).then_some("const")?,
        "const_as_immediate" => {
            let c = long_of(prog, type_arg(args.first())?)?;
            match (c.generic.as_str(), c.args.as_slice()) {
                ("Const", [GenericArg::Type(inner), GenericArg::Value(_)])
                    if reg.type_size(*inner) == Some(1) =>
                {
                    "const"
                }
                _ => return None,
            }
        }
        "rename"
        | "dup"
        | "drop"
        | "store_temp"
        | "jump"
        | "branch_align"
        | "felt252_is_zero"
        | "u128_overflowing_add" => match g {
            "rename" => "rename",
            "dup" => "dup",
            "drop" => "drop",
            "store_temp" => "store_temp",
            "jump" => "jump",
            "branch_align" => "branch_align",
            "felt252_is_zero" => "felt252_is_zero",
            _ => "u128_overflowing_add",
        },
        _ if small && suffix == "_overflowing_add" => "small_overflowing_add",
        _ if unsigned && suffix == "_overflowing_sub" => "overflowing_sub",
        _ if unsigned && suffix == "_eq" => "uint_eq",
        "enum_init" => {
            let sizes = enum_variant_sizes(reg, prog, type_arg(args.first())?)?;
            let Some(GenericArg::Value(i)) = args.get(1) else { return None };
            let i = usize::try_from(i).ok()?;
            (sizes.len() <= 2 && i < sizes.len()).then_some("enum_init")?
        }
        "enum_match" => {
            let sizes = enum_variant_sizes(reg, prog, type_arg(args.first())?)?;
            (sizes.len() == 2).then_some("enum_match")?
        }
        "function_call" => "function_call",
        _ => return None,
    })
}

fn cell(c: CellRef) -> Value {
    json!({ "reg": if c.register == Register::Ap { "ap" } else { "fp" }, "off": c.offset })
}

fn cell_expr(e: &CellExpr) -> Value {
    match e {
        CellExpr::Deref(c) => json!({ "deref": cell(*c) }),
        CellExpr::DoubleDeref(c, k) => json!({ "double_deref": [cell(*c), k] }),
        CellExpr::Imm(v) => json!({ "imm": v.to_string() }),
        CellExpr::BinOp(op, a, b) => {
            let op = match op {
                CellOperator::Add => "add",
                CellOperator::Sub => "sub",
                CellOperator::Mul => "mul",
                CellOperator::Div => "div",
            };
            let b = match b {
                DerefOrImm::Deref(c) => json!({ "deref": cell(*c) }),
                DerefOrImm::Imm(v) => json!({ "imm": v.to_string() }),
            };
            json!({ "binop": { "op": op, "a": cell(*a), "b": b } })
        }
    }
}

fn ap_change(c: ApChange) -> Value {
    match c {
        ApChange::Known(n) => json!(n),
        ApChange::Unknown => json!("unknown"),
    }
}

/// The v1 certificate of a compilation (canonicalise with `hc_core::to_canonical`).
pub fn v1(prog: &SierraProgram, compiled: &CompiledProgram) -> Result<Value, String> {
    let reg = Registry::new(prog).map_err(|e| e.to_string())?;
    let mut functions = Vec::with_capacity(prog.functions.len());
    for f in &prog.functions {
        let sizes = f
            .params
            .iter()
            .map(|(_, t)| {
                reg.type_size(*t)
                    .and_then(|s| i64::try_from(s).ok())
                    .ok_or_else(|| format!("no size for parameter type {}", prog.type_name(*t)))
            })
            .collect::<Result<Vec<i64>, _>>()?;
        let mut start = -sizes.iter().sum::<i64>() - 2;
        let params: Vec<Value> = sizes
            .iter()
            .map(|&size| {
                let cells = (start..start + size)
                    .map(|off| json!({ "deref": { "reg": "fp", "off": off } }))
                    .collect();
                start += size;
                Value::Array(cells)
            })
            .collect();
        functions.push(json!({ "params": params }));
    }

    let mut pcs = Vec::with_capacity(compiled.instructions.len());
    let mut pc = 0;
    for i in &compiled.instructions {
        pcs.push(pc);
        pc += i.size();
    }
    let mut statements = Vec::with_capacity(compiled.statements.len());
    let mut complete = true;
    for (idx, si) in compiled.statements.iter().enumerate() {
        let name = match prog.statements.get(idx) {
            Some(Statement::Return(_)) => "return",
            Some(Statement::Invoke(inv)) => {
                let long = prog
                    .libfunc(inv.libfunc)
                    .ok_or_else(|| format!("statement {idx}: undeclared libfunc"))?;
                implementation(&reg, prog, long).unwrap_or("uncertified")
            }
            None => return Err(format!("statement {idx}: missing")),
        };
        complete &= name != "uncertified";
        let branches: Vec<Value> = if name == "return" {
            Vec::new()
        } else {
            si.branches
                .iter()
                .map(|b| {
                    let refs: Vec<Value> = b
                        .refs
                        .iter()
                        .map(|cells| Value::Array(cells.iter().map(cell_expr).collect()))
                        .collect();
                    json!({ "ap_change": ap_change(b.ap_change), "refs_out": refs })
                })
                .collect()
        };
        let hints: Vec<Value> = match lemma(name) {
            None => Vec::new(),
            Some(lemma) => compiled
                .instructions
                .iter()
                .zip(&pcs)
                .filter(|(i, pc)| !i.hints.is_empty() && (si.start..si.end).contains(*pc))
                .map(|(_, pc)| json!({ "pc": pc, "constrained_by": { "lemma": lemma } }))
                .collect(),
        };
        let mut entry =
            json!({ "pc": si.start, "impl": name, "branches": branches, "hints": hints });
        if let (true, Some(b)) = (name == "branch_align", si.branches.first()) {
            entry["align"] = ap_change(b.ap_change);
        }
        statements.push(entry);
    }
    let code_size = compiled.statements.last().map_or(0, |s| s.end);
    Ok(json!({
        "format": FORMAT,
        "upstream": UPSTREAM,
        "scope": if complete { "complete" } else { "partial" },
        "code_size": code_size,
        "inputs": { "sierra": "program.sierra.json", "casm": "program.casm.json" },
        "functions": functions,
        "statements": statements,
    }))
}

/// Upstream's Python rendering of a hint: `hc_casm`'s one-line renderings, plus the multi-line
/// `formatdoc!` blocks (which start with an empty line and end with a newline) of the hints the
/// extended subset emits.
fn hint_python(h: &hc_casm::Hint) -> Option<String> {
    if let Some(p) = h.python() {
        return Some(p);
    }
    let ins: Vec<String> = h.inputs.iter().map(|(_, r)| as_integer(r)).collect();
    let outs: Vec<String> = h.outputs.iter().map(|(_, c)| format!("memory{c}")).collect();
    let mask = "0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF";
    let lines: Vec<String> = match (h.name, ins.as_slice(), outs.as_slice()) {
        ("Uint256DivMod", [d0, d1, v0, v1], [q0, q1, r0, r1]) => vec![
            format!("dividend = {d0} + {d1} * 2**128"),
            format!("divisor = {v0} + {v1} * 2**128"),
            "quotient, remainder = divmod(dividend, divisor)".into(),
            format!("{q0} = quotient & {mask}"),
            format!("{q1} = quotient >> 128"),
            format!("{r0} = remainder & {mask}"),
            format!("{r1} = remainder >> 128"),
        ],
        ("Uint512DivModByUint256", [d0, d1, d2, d3, v0, v1], [q0, q1, q2, q3, r0, r1]) => vec![
            format!("dividend = {d0} + {d1} * 2**128 + {d2} * 2**256 + {d3} * 2**384"),
            format!("divisor = {v0} + {v1} * 2**128"),
            "quotient, remainder = divmod(dividend, divisor)".into(),
            format!("{q0} = quotient & {mask}"),
            format!("{q1} = (quotient >> 128) & {mask}"),
            format!("{q2} = (quotient >> 256) & {mask}"),
            format!("{q3} = quotient >> 384"),
            format!("{r0} = remainder & {mask}"),
            format!("{r1} = remainder >> 128"),
        ],
        ("LinearSplit", [v, sc, mx], [x, y]) => vec![
            format!("(value, scalar) = ({v}, {sc})"),
            format!("x = min(value // scalar, {mx})"),
            "y = value - x * scalar".into(),
            format!("{x} = x"),
            format!("{y} = y"),
        ],
        _ => return None,
    };
    let mut out = String::new();
    for l in &lines {
        out.push('\n');
        out.push_str(l);
    }
    out.push('\n');
    Some(out)
}

/// Upstream's `ResOperandAsIntegerFormatter`.
fn as_integer(r: &hc_casm::ResOperand) -> String {
    use hc_casm::{Operation, ResOperand};
    let deref_or_imm = |d: &DerefOrImm| match d {
        DerefOrImm::Deref(c) => format!("memory{c}"),
        DerefOrImm::Imm(v) => v.to_string(),
    };
    match r {
        ResOperand::Deref(c) => format!("memory{c}"),
        ResOperand::DoubleDeref(c, k) => format!("memory[memory{c} + {k}]"),
        ResOperand::Imm(v) => v.to_string(),
        ResOperand::BinOp(op, a, b) => {
            let op = if *op == Operation::Add { " + " } else { " * " };
            format!("(memory{a}{op}{}) % PRIME", deref_or_imm(b))
        }
    }
}

/// Upstream's instruction `text`: each hint's Python, wrapped as upstream's `Instruction`
/// `Display` does (a rendering that starts with a newline gets no padding spaces), then the body.
fn instruction_text(i: &hc_casm::CasmInstr) -> Result<String, String> {
    let mut out = String::new();
    for h in &i.hints {
        let p =
            hint_python(h).ok_or_else(|| format!("no Python rendering for hint {}", h.debug()))?;
        let (open, close) = if p.starts_with('\n') { ("%{", "%}\n") } else { ("%{ ", " %}\n") };
        out.push_str(open);
        out.push_str(&p);
        out.push_str(close);
    }
    out.push_str(&i.to_string());
    Ok(out)
}

/// The compiled program in the oracle's `casm.json` shape: every field but `producer` equals
/// upstream's (`rs/hc-oracle/src/casm.rs`), hint renderings included.
pub fn casm_artifact(compiled: &CompiledProgram, producer: &str) -> Result<Value, String> {
    let mut placed = Vec::with_capacity(compiled.instructions.len());
    let mut pc = 0;
    for i in &compiled.instructions {
        placed.push(json!({
            "pc": pc,
            "size": i.size(),
            "text": instruction_text(i)?,
            "hints": i.hints.iter().map(hc_casm::Hint::debug).collect::<Vec<_>>(),
        }));
        pc += i.size();
    }
    Ok(json!({
        "producer": producer,
        "bytecode": compiled.bytecode.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "instructions": placed,
    }))
}
