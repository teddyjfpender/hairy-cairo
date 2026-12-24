//! What each statement of a contract class costs (`hc-meta/class-gas/v1`), for `hc gas`.
//!
//! Every price and every solved amount is read from the pinned upstream libraries. The class is
//! lowered by upstream's own class compiler, so the code offsets are those of the class that a
//! node runs. Nothing here is an estimate, and nothing is proved.
//!
//! One row of `statements` is `[pc, operation, cost, callee, targets]`. `operation` indexes
//! `operations` and `cost` indexes `costs`. A return has the operation `null`. `costs` holds, for
//! each branch, one number for each token of `tokens`. A cost leaves out the called function and
//! the amounts that the gas solver chose. Those amounts are in `amounts`. `results` has
//! `[statement, variant]` for each statement that makes the result of an entry point: variant 0
//! is a value and variant 1 a panic.
//!
//! Every access to a dictionary pays for a new key, and the squash gives back the difference for
//! each repeated one. One row `[statement, pc, gas]` of `refunds` says that the squash gives back
//! `gas` each time the machine passes `pc`.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, bail};
use cairo_lang_runner::token_gas_cost;
use cairo_lang_sierra::extensions::circuit::CircuitInfo;
use cairo_lang_sierra::extensions::gas::CostTokenType;
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{BranchTarget, GenericArg, Program, Statement, StatementIdx};
use cairo_lang_sierra_gas::core_libfunc_cost::{
    DICT_SQUASH_REPEATED_ACCESS_COST, DICT_SQUASH_UNIQUE_KEY_COST, InvocationCostInfoProvider,
    SYSTEM_CALL_COST, core_libfunc_cost,
};
use cairo_lang_sierra_gas::gas_info::GasInfo;
use cairo_lang_sierra_to_casm::circuit::CircuitsInfo;
use cairo_lang_sierra_to_casm::metadata::{Metadata, calc_metadata};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use cairo_lang_starknet_classes::casm_contract_class::{CasmContractClass, ENTRY_POINT_COST};
use cairo_lang_starknet_classes::contract_class::{ContractClass, ContractEntryPoint};
use cairo_lang_starknet_classes::keccak::starknet_keccak;
use cairo_lang_utils::bigint::BigUintAsHex;
use serde_json::{Value, json};

/// Format tag of [`class_gas`].
pub const CLASS_GAS_FORMAT: &str = "hc-meta/class-gas/v1";

/// Operations whose payment `hc gas` cannot follow. They keep gas for later.
const REFUSED: [&str; 5] =
    ["coupon_buy", "coupon_refund", "coupon_call", "gas_reserve_create", "gas_reserve_utilize"];

/// Operations with an amount that the gas solver chose.
const SOLVED: [&str; 3] = ["withdraw_gas", "withdraw_gas_all", "redeposit_gas"];

type Tokens = Vec<i64>;

struct Site<'a> {
    info: &'a ProgramRegistryInfo,
    circuits: &'a CircuitsInfo,
    metadata: &'a Metadata,
    statement: StatementIdx,
}

impl InvocationCostInfoProvider for Site<'_> {
    fn type_size(&self, ty: &ConcreteTypeId) -> usize {
        usize::try_from(self.info.type_sizes[ty]).expect("Sierra type sizes are nonnegative")
    }

    fn token_usages(&self, token: CostTokenType) -> usize {
        usize::try_from(amount(self.metadata, self.statement, token)).unwrap_or(0)
    }

    fn ap_change_var_value(&self) -> usize {
        self.metadata.ap_change_info.variable_values.get(&self.statement).copied().unwrap_or(0)
    }

    fn circuit_info(&self, ty: &ConcreteTypeId) -> &CircuitInfo {
        &self.circuits.circuits[ty]
    }
}

fn amount(metadata: &Metadata, statement: StatementIdx, token: CostTokenType) -> i64 {
    metadata.gas_info.variable_values.get(&(statement, token)).copied().unwrap_or(0)
}

fn tokens() -> impl Iterator<Item = CostTokenType> {
    std::iter::once(CostTokenType::Const).chain(CostTokenType::iter_precost().copied())
}

/// Give equal values one index.
#[derive(Default)]
struct Table<T> {
    index: BTreeMap<T, usize>,
    rows: Vec<T>,
}

impl<T: Clone + Ord> Table<T> {
    fn add(&mut self, row: T) -> usize {
        *self.index.entry(row).or_insert_with_key(|row| {
            self.rows.push(row.clone());
            self.rows.len() - 1
        })
    }
}

struct Statements {
    rows: Vec<Value>,
    operations: Vec<String>,
    costs: Vec<Vec<Tokens>>,
    amounts: Vec<Value>,
}

fn statements(
    program: &Program,
    metadata: &Metadata,
    offsets: &[(usize, usize)],
) -> Result<Statements> {
    let info = ProgramRegistryInfo::new(program).map_err(|e| anyhow!("registry: {e}"))?;
    let circuits =
        CircuitsInfo::new(&info.registry, program.type_declarations.iter().map(|t| &t.id))
            .map_err(|e| anyhow!("circuits: {e:?}"))?;
    let declared: BTreeMap<u64, _> =
        program.libfunc_declarations.iter().map(|d| (d.id.id, &d.long_id)).collect();
    let entries: BTreeMap<u64, usize> =
        program.funcs.iter().map(|f| (f.id.id, f.entry_point.0)).collect();
    // Solved amounts are left out of the costs, so this has none of them.
    let unsolved = GasInfo::default();
    let (mut operations, mut costs) = (Table::default(), Table::default());
    let (mut rows, mut amounts) = (Vec::new(), Vec::new());
    for (i, statement) in program.statements.iter().enumerate() {
        let (pc, _) = offsets.get(i).context("a Sierra statement has no code offset")?;
        let Statement::Invocation(call) = statement else {
            rows.push(json!([pc, null, null, null, []]));
            continue;
        };
        let long = declared.get(&call.libfunc_id.id).context("undeclared operation")?;
        let name = long.generic_id.to_string();
        if REFUSED.contains(&name.as_str()) {
            bail!("operation {name} is not supported");
        }
        let statement = StatementIdx(i);
        let site = Site { info: &info, circuits: &circuits, metadata, statement };
        let libfunc = info
            .registry
            .get_libfunc(&call.libfunc_id)
            .map_err(|e| anyhow!("operation {name}: {e}"))?;
        let branches: Vec<Tokens> = core_libfunc_cost(&unsolved, statement, libfunc, &site)
            .iter()
            .map(|cost| tokens().map(|t| cost.get(&t).copied().unwrap_or(0)).collect())
            .collect();
        if branches.len() != call.branches.len() {
            bail!("operation {name}: the price list has another number of branches");
        }
        let callee = (name == "function_call")
            .then(|| {
                long.generic_args.iter().find_map(|arg| match arg {
                    GenericArg::UserFunc(id) => entries.get(&id.id).copied(),
                    _ => None,
                })
            })
            .map(|entry| entry.context("a call has no function"))
            .transpose()?;
        let targets: Vec<usize> = call
            .branches
            .iter()
            .map(|branch| match branch.target {
                BranchTarget::Fallthrough => i + 1,
                BranchTarget::Statement(to) => to.0,
            })
            .collect();
        if SOLVED.contains(&name.as_str()) {
            let row: Tokens = tokens().map(|t| amount(metadata, statement, t)).collect();
            amounts.push(json!([i, row]));
        }
        rows.push(json!([pc, operations.add(name), costs.add(branches), callee, targets]));
    }
    Ok(Statements { rows, operations: operations.rows, costs: costs.rows, amounts })
}

/// Statements that make the last value that an entry point returns, with the variant of the enum.
fn results(program: &Program, entries: &[&ContractEntryPoint]) -> Vec<(usize, u64)> {
    let functions = entries.iter().filter_map(|point| program.funcs.get(point.function_idx));
    let types: BTreeSet<u64> =
        functions.filter_map(|f| f.signature.ret_types.last()).map(|ty| ty.id).collect();
    let variants: BTreeMap<u64, u64> = program
        .libfunc_declarations
        .iter()
        .filter(|declared| declared.long_id.generic_id.0 == "enum_init")
        .filter_map(|declared| match declared.long_id.generic_args.as_slice() {
            [GenericArg::Type(ty), GenericArg::Value(variant)] if types.contains(&ty.id) => {
                Some((declared.id.id, u64::try_from(variant).ok()?))
            }
            _ => None,
        })
        .collect();
    let calls = program.statements.iter().enumerate().filter_map(|(i, statement)| {
        let Statement::Invocation(call) = statement else { return None };
        Some((i, *variants.get(&call.libfunc_id.id)?))
    });
    calls.collect()
}

/// Function names of the interface of a class by selector.
fn names(source: &[u8]) -> Result<BTreeMap<String, String>> {
    fn visit(items: &Value, out: &mut BTreeMap<String, String>) {
        for item in items.as_array().into_iter().flatten() {
            if let ("function" | "constructor" | "l1_handler", Some(name)) =
                (item["type"].as_str().unwrap_or(""), item["name"].as_str())
            {
                let selector = starknet_keccak(name.as_bytes());
                out.insert(format!("{selector:#x}"), name.to_owned());
            }
            visit(&item["items"], out);
        }
    }
    let class: Value = serde_json::from_slice(source).context("not a contract class")?;
    let mut out = BTreeMap::new();
    match class["abi"].as_str() {
        // Nodes give the interface as text.
        Some(text) => visit(&serde_json::from_str(text).unwrap_or(Value::Null), &mut out),
        None => visit(&class["abi"], &mut out),
    }
    Ok(out)
}

/// Offset of the only conditional jump backwards in the code from `start` to `end`.
///
/// In the squash of a dictionary this is the end of the loop over the repeated accesses to one key.
fn loop_end(code: &[BigUintAsHex], start: usize, end: usize) -> Result<usize> {
    let mut found = Vec::new();
    let mut pc = start;
    while pc < end {
        let word = &code.get(pc).context("no instruction")?.value;
        let word = u64::try_from(word).context("not an instruction")?;
        let flag = |bit: u32| word >> (48 + bit) & 1 == 1;
        let immediate = flag(2);
        if flag(9) && immediate {
            let jump = &code.get(pc + 1).context("a jump has no target")?.value;
            // Negative numbers are above every offset.
            if jump.bits() > 64 {
                found.push(pc);
            }
        }
        pc += if immediate { 2 } else { 1 };
    }
    match found[..] {
        [pc] => Ok(pc),
        _ => bail!("the squash of a dictionary has {} loops and not one", found.len()),
    }
}

fn refunds(
    statements: &Statements,
    code: &[BigUintAsHex],
    offsets: &[(usize, usize)],
) -> Result<Vec<Value>> {
    let gas = DICT_SQUASH_UNIQUE_KEY_COST.cost() - DICT_SQUASH_REPEATED_ACCESS_COST.cost();
    let squash = statements.operations.iter().position(|name| name == "felt252_dict_squash");
    let mut rows = Vec::new();
    for (i, row) in statements.rows.iter().enumerate() {
        if squash.is_some_and(|squash| row[1] == json!(squash)) {
            let (start, end) = offsets[i];
            rows.push(json!([i, loop_end(code, start, end)?, gas]));
        }
    }
    Ok(rows)
}

/// The costs of one Starknet contract class.
pub fn class_gas(source: &[u8]) -> Result<Value> {
    let class: ContractClass = serde_json::from_slice(source).context("not a contract class")?;
    let extracted = class.extract_sierra_program(false)?;
    let trial = crate::backend::Trial::extract_class(source)?;
    let program = extracted.program.clone();
    let version = extracted.sierra_version;
    let compiler = extracted.compiler_version;
    let config = crate::casm::entry_config(&program, &trial.entries)?;
    let points = class.entry_points_by_type.clone();
    let sierra_felts = class.sierra_program.len();
    let (casm, debug) = CasmContractClass::from_contract_class_with_debug_info(
        class,
        extracted,
        false,
        usize::MAX,
    )?;
    let info = ProgramRegistryInfo::new(&program).map_err(|e| anyhow!("registry: {e}"))?;
    let metadata = calc_metadata(&program, &info, config)?;
    let offsets: Vec<(usize, usize)> =
        debug.sierra_statement_info.iter().map(|s| (s.start_offset, s.end_offset)).collect();
    let code_end = offsets.iter().map(|&(_, end)| end).max().unwrap_or(0);
    let statements = statements(&program, &metadata, &offsets)?;
    let refunds = refunds(&statements, &casm.bytecode, &offsets)?;
    let Statements { rows, operations, costs, amounts } = statements;
    let names = names(source)?;
    let entry = |kind: &str, points: &[ContractEntryPoint]| -> Result<Vec<Value>> {
        points
            .iter()
            .map(|point| {
                let function =
                    program.funcs.get(point.function_idx).context("invalid entry index")?;
                let selector = format!("{:#x}", point.selector);
                Ok(json!({
                    "type": kind,
                    "name": names.get(&selector),
                    "selector": selector,
                    "statement": function.entry_point.0,
                }))
            })
            .collect()
    };
    let mut entries = entry("EXTERNAL", &points.external)?;
    entries.extend(entry("L1_HANDLER", &points.l1_handler)?);
    entries.extend(entry("CONSTRUCTOR", &points.constructor)?);
    let all: Vec<_> =
        points.external.iter().chain(&points.l1_handler).chain(&points.constructor).collect();
    let results = results(&program, &all);
    Ok(json!({
        "format": CLASS_GAS_FORMAT,
        "upstream": format!("cairo-lang-{}", crate::UPSTREAM_VERSION),
        "class_sha256": hc_core::digest::sha256_hex(source),
        "sierra_version": [version.major, version.minor, version.patch],
        "compiler_version": compiler.to_string(),
        "sierra_felts": sierra_felts,
        "casm_felts": casm.bytecode.len(),
        "tokens": tokens().map(|t| t.name()).collect::<Vec<_>>(),
        "prices": tokens().map(token_gas_cost).collect::<Vec<_>>(),
        "entry_gas": ENTRY_POINT_COST,
        "syscall_prepaid": SYSTEM_CALL_COST,
        "entries": entries,
        "code_end": code_end,
        "operations": operations,
        "costs": costs,
        "statements": rows,
        "amounts": amounts,
        "results": results,
        "refunds": refunds,
    }))
}
