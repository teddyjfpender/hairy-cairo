//! The oracle's `hc-cert/sierra-casm/v1` certificate (docs/spec/04-certificates.md §4.2).
//!
//! What `hc-check sierra-casm` reads: per function, the parameter references at entry; per
//! statement, its first word, the registry implementation the checker will re-derive, each
//! branch's ap change and output references, and the soundness lemma each hint cites. Everything
//! else (instances, jump targets, environments) the checker recomputes.
//!
//! Sources in upstream (paths relative to the crate root in the cargo registry):
//! - statement layout and references:
//!   `cairo-lang-sierra-to-casm-2.19.6/src/compiler.rs` (`SierraStatementDebugInfo`,
//!   `StatementKindDebugInfo::Invoke`, `result_branch_changes`);
//! - reference expressions: `cairo-lang-casm-2.19.6/src/cell_expression.rs`;
//! - parameter sizes: `cairo-lang-runnable-utils-2.19.6/src/builder.rs` (`type_size`).
//!
//! Which statements are claimed, under which implementation name and citing which lemma, follows
//! the documented rules of docs/spec/04-certificates.md §4.2.1, including its table of claimable
//! sizes ([`claimable_size`]). `hs/hc-cert` produces the same bytes from the Haskell compiler's
//! own data.

use std::collections::BTreeMap;

use anyhow::{Result, anyhow, ensure};
use cairo_lang_casm::ap_change::ApChange;
use cairo_lang_casm::cell_expression::{CellExpression, CellOperator};
use cairo_lang_casm::operand::{CellRef, DerefOrImmediate, Register};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{
    ConcreteLibfuncLongId, ConcreteTypeLongId, GenericArg, Program, Statement,
};
use cairo_lang_sierra_to_casm::compiler::StatementKindDebugInfo;
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_sierra_to_casm::references::ReferenceExpression;
use serde_json::{Value, json};

/// Format tag of the certificate this module emits.
pub const FORMAT: &str = "hc-cert/sierra-casm/v1";

/// Where the certificate says its programs are, relative to itself (`hc-check <cert>`).
pub const INPUTS: [(&str, &str); 2] =
    [("sierra", "program.sierra.json"), ("casm", "program.casm.json")];

/// Fully qualified soundness lemma of each implementation (docs/spec/04 §4.2.1).
fn lemma(implementation: &str) -> Option<&'static str> {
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

/// Types of claimable size one (docs/spec/04 §4.2.1).
const SIZE_ONE: [&str; 31] = [
    "felt252",
    "u8",
    "u16",
    "u32",
    "u64",
    "u128",
    "i8",
    "i16",
    "i32",
    "i64",
    "i128",
    "bytes31",
    "RangeCheck",
    "Bitwise",
    "Pedersen",
    "Poseidon",
    "GasBuiltin",
    "Box",
    "Nullable",
    "BoundedInt",
    "EcOp",
    "SegmentArena",
    "System",
    "RangeCheck96",
    "AddMod",
    "MulMod",
    "BuiltinCosts",
    "ContractAddress",
    "ClassHash",
    "StorageAddress",
    "StorageBaseAddress",
];

/// The type declarations of a program, by id.
struct Types<'a>(BTreeMap<u64, &'a ConcreteTypeLongId>);

impl<'a> Types<'a> {
    fn new(program: &'a Program) -> Self {
        Self(program.type_declarations.iter().map(|d| (d.id.id, &d.long_id)).collect())
    }

    fn get(&self, ty: &ConcreteTypeId) -> Option<&'a ConcreteTypeLongId> {
        self.0.get(&ty.id).copied()
    }
}

fn type_arg(arg: &GenericArg) -> Option<&ConcreteTypeId> {
    match arg {
        GenericArg::Type(t) => Some(t),
        _ => None,
    }
}

fn value_arg(arg: &GenericArg) -> Option<&num_bigint::BigInt> {
    match arg {
        GenericArg::Value(v) => Some(v),
        _ => None,
    }
}

/// The claimable size of a type (docs/spec/04 §4.2.1), or `None` where the table is silent.
/// Where defined it must equal upstream's size (tested on the corpus).
pub fn claimable_size(program: &Program, ty: &ConcreteTypeId) -> Option<usize> {
    size_in(&Types::new(program), ty, 64)
}

fn size_in(types: &Types<'_>, ty: &ConcreteTypeId, fuel: usize) -> Option<usize> {
    let fuel = fuel.checked_sub(1)?;
    let long = types.get(ty)?;
    let generic = long.generic_id.0.as_str();
    let members = || long.generic_args.iter().skip(1).filter_map(type_arg);
    match generic {
        g if SIZE_ONE.contains(&g) => Some(1),
        "Array" | "Span" => Some(2),
        "NonZero" | "Snapshot" | "Uninitialized" => {
            size_in(types, long.generic_args.first().and_then(type_arg)?, fuel)
        }
        "Struct" => members().map(|m| size_in(types, m, fuel)).sum(),
        "Enum" => members()
            .map(|m| size_in(types, m, fuel))
            .collect::<Option<Vec<_>>>()
            .map(|s| 1 + s.into_iter().max().unwrap_or(0)),
        _ => None,
    }
}

fn enum_variants(types: &Types<'_>, ty: &ConcreteTypeId) -> Option<Vec<usize>> {
    let long = types.get(ty)?;
    if long.generic_id.0 != "Enum" {
        return None;
    }
    long.generic_args.iter().skip(1).filter_map(type_arg).map(|m| size_in(types, m, 64)).collect()
}

/// The implementation a certificate claims for a libfunc (docs/spec/04 §4.2.1), or `None`.
fn implementation(types: &Types<'_>, libfunc: &ConcreteLibfuncLongId) -> Option<&'static str> {
    let generic = libfunc.generic_id.0.as_str();
    let args = &libfunc.generic_args;
    let width = generic.split('_').next().unwrap_or_default();
    let small = ["u8", "u16", "u32", "u64"].contains(&width);
    let unsigned = small || width == "u128";
    Some(match generic {
        "felt252_add" | "felt252_sub" | "felt252_mul" => "felt252_binop",
        "felt252_const" => {
            args.first().and_then(value_arg)?;
            "const"
        }
        "const_as_immediate" => {
            let c = types.get(args.first().and_then(type_arg)?)?;
            let [inner, value] = c.generic_args.as_slice() else { return None };
            if c.generic_id.0 != "Const" || size_in(types, type_arg(inner)?, 64) != Some(1) {
                return None;
            }
            value_arg(value)?;
            "const"
        }
        "rename" => "rename",
        "dup" => "dup",
        "drop" => "drop",
        "store_temp" => "store_temp",
        "jump" => "jump",
        "branch_align" => "branch_align",
        "felt252_is_zero" => "felt252_is_zero",
        "u128_overflowing_add" => "u128_overflowing_add",
        g if small && g.ends_with("_overflowing_add") => "small_overflowing_add",
        g if unsigned && g.ends_with("_overflowing_sub") => "overflowing_sub",
        g if unsigned && g.ends_with("_eq") && g == format!("{width}_eq") => "uint_eq",
        "enum_init" => {
            let sizes = enum_variants(types, args.first().and_then(type_arg)?)?;
            let index = usize::try_from(args.get(1).and_then(value_arg)?).ok()?;
            if sizes.len() > 2 || index >= sizes.len() {
                return None;
            }
            "enum_init"
        }
        "enum_match" => {
            let sizes = enum_variants(types, args.first().and_then(type_arg)?)?;
            if sizes.len() != 2 {
                return None;
            }
            "enum_match"
        }
        "function_call" => "function_call",
        _ => return None,
    })
}

fn cell(c: CellRef) -> Value {
    let reg = if c.register == Register::AP { "ap" } else { "fp" };
    json!({ "reg": reg, "off": c.offset })
}

fn cell_expression(e: &CellExpression) -> Value {
    match e {
        CellExpression::Deref(c) => json!({ "deref": cell(*c) }),
        CellExpression::DoubleDeref(c, k) => json!({ "double_deref": [cell(*c), k] }),
        CellExpression::Immediate(v) => json!({ "imm": v.to_string() }),
        CellExpression::BinOp { op, a, b } => {
            let op = match op {
                CellOperator::Add => "add",
                CellOperator::Sub => "sub",
                CellOperator::Mul => "mul",
                CellOperator::Div => "div",
            };
            let b = match b {
                DerefOrImmediate::Deref(c) => json!({ "deref": cell(*c) }),
                DerefOrImmediate::Immediate(v) => json!({ "imm": v.value.to_string() }),
            };
            json!({ "binop": { "op": op, "a": cell(*a), "b": b } })
        }
    }
}

fn reference(r: &ReferenceExpression) -> Value {
    Value::Array(r.cells.iter().map(cell_expression).collect())
}

fn ap_change(change: ApChange) -> Value {
    match change {
        ApChange::Known(n) => json!(n),
        ApChange::Unknown => json!("unknown"),
    }
}

/// Builds the v1 certificate of `program` (canonicalise with `hc_core::to_canonical`).
pub fn sierra_casm(program: &Program) -> Result<Value> {
    let builder =
        RunnableBuilder::new(program.clone(), Some(MetadataComputationConfig::default()))?;
    let casm = builder.casm_program();
    let types = Types::new(program);
    let info = &casm.debug_info.sierra_statement_info;
    ensure!(info.len() == program.statements.len(), "statement debug info is incomplete");

    let mut pcs = Vec::with_capacity(casm.instructions.len());
    let mut pc = 0;
    for instruction in &casm.instructions {
        pcs.push(pc);
        pc += instruction.body.op_size();
    }

    let functions = program
        .funcs
        .iter()
        .map(|function| {
            let sizes: Vec<i16> =
                function.params.iter().map(|p| builder.type_size(&p.ty)).collect();
            let mut offset = -sizes.iter().sum::<i16>() - 2;
            let params: Vec<Value> = sizes
                .iter()
                .map(|&size| {
                    let cells = (offset..offset + size)
                        .map(|off| json!({ "deref": { "reg": "fp", "off": off } }))
                        .collect();
                    offset += size;
                    Value::Array(cells)
                })
                .collect();
            json!({ "params": params })
        })
        .collect::<Vec<_>>();

    let mut statements = Vec::with_capacity(program.statements.len());
    let mut complete = true;
    for (idx, (statement, debug)) in program.statements.iter().zip(info).enumerate() {
        let (name, branches) = match (statement, &debug.additional_kind_info) {
            (Statement::Return(_), StatementKindDebugInfo::Return(_)) => ("return", Vec::new()),
            (Statement::Invocation(invocation), StatementKindDebugInfo::Invoke(invoke)) => {
                let declaration = program
                    .libfunc_declarations
                    .iter()
                    .find(|d| d.id == invocation.libfunc_id)
                    .ok_or_else(|| anyhow!("statement {idx}: undeclared libfunc"))?;
                let name = implementation(&types, &declaration.long_id).unwrap_or("uncertified");
                let branches = invoke
                    .result_branch_changes
                    .iter()
                    .map(|changes| {
                        let refs: Vec<Value> =
                            changes.refs.iter().map(|r| reference(&r.expression)).collect();
                        json!({ "ap_change": ap_change(changes.ap_change), "refs_out": refs })
                    })
                    .collect();
                (name, branches)
            }
            _ => return Err(anyhow!("statement {idx}: debug info of the wrong kind")),
        };
        complete &= name != "uncertified";
        let hints: Vec<Value> = match lemma(name) {
            None => Vec::new(),
            Some(lemma) => casm
                .instructions
                .iter()
                .zip(&pcs)
                .filter(|(i, pc)| {
                    !i.hints.is_empty() && (debug.start_offset..debug.end_offset).contains(*pc)
                })
                .map(|(_, pc)| json!({ "pc": pc, "constrained_by": { "lemma": lemma } }))
                .collect(),
        };
        let mut entry = json!({
            "pc": debug.start_offset,
            "impl": name,
            "branches": branches,
            "hints": hints,
        });
        if name == "branch_align" {
            entry["align"] = entry["branches"][0]["ap_change"].clone();
        }
        statements.push(entry);
    }

    let code_size = info.last().map_or(0, |s| s.end_offset);
    Ok(json!({
        "format": FORMAT,
        "upstream": format!("cairo-lang-{}", crate::UPSTREAM_VERSION),
        "scope": if complete { "complete" } else { "partial" },
        "code_size": code_size,
        "inputs": Value::Object(INPUTS.iter().map(|(k, v)| ((*k).to_owned(), json!(v))).collect()),
        "functions": functions,
        "statements": statements,
    }))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use cairo_lang_runnable_utils::builder::RunnableBuilder;
    use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;

    use super::{FORMAT, claimable_size, sierra_casm};

    fn corpus() -> std::path::PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/corpus")
    }

    /// The claimable sizes agree with upstream wherever they are defined, on every type of every
    /// corpus program (the table was first inferred from upstream's behaviour).
    #[test]
    fn claimable_sizes_agree_with_upstream() {
        let mut checked = 0;
        for entry in std::fs::read_dir(corpus()).unwrap() {
            let dir = entry.unwrap().path();
            let path = dir.join("program.sierra.json");
            if !path.is_file() {
                continue;
            }
            let program = crate::sierra::read_json(&path).unwrap();
            let builder =
                RunnableBuilder::new(program.clone(), Some(MetadataComputationConfig::default()))
                    .unwrap();
            for declaration in &program.type_declarations {
                if let Some(size) = claimable_size(&program, &declaration.id) {
                    let upstream = usize::try_from(builder.type_size(&declaration.id)).unwrap();
                    assert_eq!(size, upstream, "{}: {}", dir.display(), declaration.long_id);
                    checked += 1;
                }
            }
        }
        assert!(checked > 0);
    }

    #[test]
    fn felt_arith_has_one_ordered_entry_per_statement() {
        let program =
            crate::sierra::read_json(&corpus().join("felt_arith/program.sierra.json")).unwrap();
        let cert = sierra_casm(&program).unwrap();
        assert_eq!(cert["format"], FORMAT);
        let statements = cert["statements"].as_array().unwrap();
        assert_eq!(statements.len(), program.statements.len());
        assert!(statements.windows(2).all(|w| w[0]["pc"].as_u64() <= w[1]["pc"].as_u64()));
    }
}
