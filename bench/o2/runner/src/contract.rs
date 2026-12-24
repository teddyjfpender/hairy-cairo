//! Execute the actual class entry functions in the Cairo testing VM. The
//! upstream run always uses the supplied class budgets and a fresh lowering.
//! A proposed program must first pass a separate hc verify invocation.
use super::*;
use anyhow::ensure;
use cairo_lang_runner::{casm_run, initialize_vm};
use cairo_lang_sierra::{extensions::gas::CostTokenType, program::Function};
use sha3::{Digest, Keccak256};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

mod host;

fn selector(s: &str) -> Felt {
    let mut bytes = Keccak256::digest(s.as_bytes());
    bytes[0] &= 3;
    Felt::from_bytes_be_slice(&bytes)
}

fn read(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&std::fs::read(path)?)?)
}
fn felt(v: &Value) -> Result<Felt> {
    if let Some(n) = v.as_u64() {
        return Ok(Felt::from(n));
    }
    let s = v.as_str().context("expected decimal or hexadecimal felt")?;
    if let Some(name) = s.strip_prefix("selector:") {
        return Ok(selector(name));
    }
    if s.starts_with("0x") {
        Felt::from_hex(s)
    } else {
        Felt::from_dec_str(s)
    }
    .map_err(|_| anyhow!("bad felt {s}"))
}

fn cells(v: &Value) -> Result<Vec<Felt>> {
    v.as_array()
        .context("expected calldata list")?
        .iter()
        .map(felt)
        .collect()
}

fn number(v: &Value) -> Result<usize> {
    Ok(usize::try_from(
        v.as_u64().context("nonnegative integer required")?,
    )?)
}

fn digest(d: &Value) -> Result<String> {
    Ok(format!("{:x}", Keccak256::digest(serde_json::to_vec(d)?)))
}

struct Image {
    entries: BTreeMap<usize, usize>,
    code: Vec<Instruction>,
    tail: Vec<num_bigint::BigInt>,
    words: usize,
}

impl Image {
    fn parse(value: Value, builder: &RunnableBuilder) -> Result<Self> {
        ensure!(
            value["gas"] == true && value["format"] == "o2-casm/v0",
            "expected metered IR"
        );
        let mut code = vec![];
        let mut starts = BTreeSet::new();
        let mut words = 0;
        for i in value["instructions"].as_array().context("instructions")? {
            ensure!(number(&i["pc"])? == words, "noncontiguous candidate code");
            let ins = instruction_from_json(i)?;
            starts.insert(words);
            words += ins.body.op_size();
            code.push(ins);
        }
        ensure!(
            words == number(&value["code_size"])?,
            "incorrect candidate size"
        );
        let mut entries = BTreeMap::new();
        for f in value["functions"].as_array().context("functions")? {
            let pc = number(&f["entry"])?;
            ensure!(
                starts.contains(&pc)
                    && entries.insert(number(&f["entry_statement"])?, pc).is_none(),
                "invalid candidate entry"
            );
        }
        let tail = constants::checked(&value, &code, builder, true)?;
        words += tail.len();
        Ok(Self {
            entries,
            code,
            tail,
            words,
        })
    }

    fn prepare(
        &self,
        builder: &RunnableBuilder,
        f: &Function,
        hp: &mut cairo_lang_runner::CairoHintProcessor<'_>,
        ctx: &mut PreparedStarknetContext,
    ) -> Result<()> {
        let entry = *self
            .entries
            .get(&f.entry_point.0)
            .context("missing entry")?;
        let params = builder.generic_id_and_size_from_concrete(&f.signature.param_types);
        let returns = builder.generic_id_and_size_from_concrete(&f.signature.ret_types);
        let (header, builtins) =
            create_entry_code_from_params(&params, &returns, entry, EntryCodeConfig::testing())?;
        ensure!(builtins == ctx.builtins, "different builtin ABI");
        let mut words = vec![];
        let mut hints = vec![];
        for ins in header.iter().chain(&self.code) {
            if !ins.hints.is_empty() {
                hints.push((words.len(), ins.hints.clone()));
            }
            words.extend(ins.assemble().encode());
        }
        words.extend(self.tail.iter().cloned());
        for ins in create_code_footer() {
            words.extend(ins.assemble().encode());
        }
        let (dict, names) = build_hints_dict(&hints);
        hp.string_to_hint = names;
        ctx.bytecode = words;
        ctx.hints_dict = dict;
        Ok(())
    }
}

struct Contract {
    builder: RunnableBuilder,
    runner: SierraCasmRunner,
    by_selector: BTreeMap<Felt, usize>,
    words: usize,
}

impl Contract {
    fn new(
        program: Program,
        class: &Value,
        stock: &Value,
        costs: BTreeMap<usize, i32>,
    ) -> Result<Self> {
        ensure!(
            stock["compiler_version"] == cairo_lang_filesystem::db::CORELIB_VERSION,
            "wrong stock version"
        );
        let mut cfg = MetadataComputationConfig::default();
        let mut by_selector = BTreeMap::new();
        let mut entries = BTreeSet::new();
        let mut offsets = vec![];
        for kind in ["CONSTRUCTOR", "EXTERNAL", "L1_HANDLER"] {
            let funcs = class["entry_points_by_type"][kind]
                .as_array()
                .context("missing Sierra entry points")?;
            let labels = stock["entry_points_by_type"][kind]
                .as_array()
                .context("missing CASM entries")?;
            ensure!(funcs.len() == labels.len(), "entry count differs");
            for (row, label) in funcs.iter().zip(labels) {
                let key = felt(&row["selector"])?;
                ensure!(key == felt(&label["selector"])?, "entry selector differs");
                let index = number(&row["function_idx"])?;
                let f = program
                    .funcs
                    .get(index)
                    .context("entry index outside Sierra")?;
                let pc = f.entry_point.0;
                let cost = *costs.get(&pc).context("missing fixed gas charge")?;
                ensure!(
                    cost >= 0 && by_selector.insert(key, index).is_none(),
                    "invalid or duplicate entry"
                );
                entries.insert(pc);
                offsets.push((pc, number(&label["offset"])?));
                cfg.function_set_costs.insert(
                    f.id.clone(),
                    [(CostTokenType::Const, cost)].into_iter().collect(),
                );
            }
        }
        ensure!(
            costs.keys().copied().eq(entries),
            "unexpected entry budgets"
        );
        let builder = RunnableBuilder::new(program.clone(), Some(cfg.clone()))?;
        let runner = SierraCasmRunner::new(program, Some(cfg), OrderedHashMap::default(), None)?;
        let code = builder.casm_program();
        for (stmt, offset) in offsets {
            ensure!(
                code.debug_info.sierra_statement_info[stmt].start_offset == offset,
                "entry offset differs"
            );
        }
        let built = code.assemble();
        let expected = stock["bytecode"].as_array().context("stock words")?;
        ensure!(
            built.bytecode.len() == expected.len(),
            "stock length mismatch"
        );
        for (i, (a, b)) in built.bytecode.iter().zip(expected).enumerate() {
            ensure!(Felt::from(a) == felt(b)?, "stock word mismatch at {i}");
        }
        ensure!(
            serde_json::to_value(&built.hints)? == stock["hints"],
            "stock hints differ"
        );
        Ok(Self {
            builder,
            runner,
            by_selector,
            words: expected.len(),
        })
    }

    fn call(
        &self,
        step: &Value,
        prior: &mut StarknetState,
        image: Option<&Image>,
    ) -> Result<Value> {
        let name = step["name"].as_str().context("missing name")?;
        let index = *self
            .by_selector
            .get(&selector(name))
            .with_context(|| format!("no entry {name}"))?;
        let f = &self.builder.sierra_program().funcs[index];
        let args = vec![Arg::Array(
            cells(&step["calldata"])?
                .into_iter()
                .map(Arg::Value)
                .collect(),
        )];
        let budget = step
            .get("gas")
            .map(number)
            .transpose()?
            .unwrap_or(1usize << 40);
        let (mut hp, mut ctx) =
            self.runner
                .prepare_starknet_context(f, args, Some(budget), prior.clone())?;
        host::prepare(&mut hp, step)?;
        if let Some(img) = image {
            img.prepare(&self.builder, f, &mut hp, &mut ctx)?;
        }
        let mut hp = host::Trace {
            inner: hp,
            effects: vec![],
        };
        let run = casm_run::run_function(
            ctx.bytecode.iter(),
            ctx.builtins,
            |vm| initialize_vm(vm, ctx.bytecode.len()),
            &mut hp,
            ctx.hints_dict,
        )?;
        let last = run.relocated_trace.last().context("empty trace")?.pc;
        let start = run
            .relocated_trace
            .iter()
            .position(|r| r.pc > last)
            .context("missing call")?;
        let stop = run
            .relocated_trace
            .iter()
            .rposition(|r| r.pc > last)
            .context("missing return")?
            + 1;
        let mut used = run.used_resources;
        used.n_steps = stop - start;
        used += &hp.inner.syscalls_used_resources.basic_resources;
        let builtins: BTreeMap<_, _> = used
            .builtin_instance_counter
            .iter()
            .filter(|(_, v)| **v != 0)
            .map(|(name, n)| (name.to_string(), *n))
            .collect();
        let types = self
            .builder
            .generic_id_and_size_from_concrete(&f.signature.ret_types);
        let (returned, gas) = self.runner.get_results_data(&types, &run.memory, run.ap);
        let [(_, values)] = returned.as_slice() else {
            bail!("expected one ABI return")
        };
        let [tag, lo, hi] = values.as_slice() else {
            bail!("expected a result tag and two span pointers")
        };
        let status = if *tag == Felt::ZERO {
            "success"
        } else if *tag == Felt::ONE {
            "panic"
        } else {
            bail!("invalid tag")
        };
        let lo = usize::try_from(lo.to_biguint())?;
        let hi = usize::try_from(hi.to_biguint())?;
        let values = run
            .memory
            .get(lo..hi)
            .context("invalid return span")?
            .iter()
            .copied()
            .collect::<Option<Vec<_>>>()
            .context("missing return cell")?;
        let left = usize::try_from(gas.context("missing gas")?.to_biguint())?;
        let consumed = budget.checked_sub(left).context("invalid gas refund")?;
        if let Some(expected) = step.get("expect") {
            ensure!(
                cells(expected)? == values,
                "unexpected {status} data {:?}",
                values
            );
        }
        if step["probe_status"] == true {
            ensure!(
                step.get("expect").is_none(),
                "cannot assert a probe outcome"
            );
        } else {
            ensure!(
                status
                    == step
                        .get("status")
                        .and_then(Value::as_str)
                        .unwrap_or("success"),
                "{name} returned {status}: {values:?}"
            );
        }
        let syscalls: BTreeMap<_, _> = hp.inner.syscalls_used_resources.syscalls.iter().collect();
        ensure!(
            syscalls.values().copied().sum::<usize>() == hp.effects.len(),
            "unobserved syscall"
        );
        // A budget probe runs from exactly the pre-call state. Its writes,
        // including fixture seed data, must never affect the next probe or call.
        let isolated = step["probe_only"] == true;
        ensure!(
            !isolated || (step["probe_status"] == true && step.get("gas").is_some()),
            "isolated probes require an explicit budget and probe_status"
        );
        if status == "success" && !isolated {
            *prior = hp.inner.starknet_state;
        }
        let effects = Value::Array(hp.effects);
        let mut result = json!({"name":name,"statement":f.entry_point.0,"status":status,
            "values":values.iter().map(ToString::to_string).collect::<Vec<_>>(),
            "gas_consumed":consumed,"gas_counter":left,"builtins":builtins,"syscalls":syscalls,
            "effects_keccak":digest(&effects)?,"steps":used.n_steps,"memory_holes":used.n_memory_holes});
        if step["profile"] == true && image.is_none() {
            let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
            for item in &run.relocated_trace[start..stop] {
                let pc = item
                    .pc
                    .checked_sub(last + 1)
                    .context("trace enters wrapper")?;
                *counts.entry(pc).or_default() += 1;
            }
            let info = &self.builder.casm_program().debug_info.sierra_statement_info;
            let visits: BTreeMap<usize, usize> = info
                .iter()
                .enumerate()
                .filter(|(_, s)| s.end_offset > s.start_offset)
                .filter_map(|(i, s)| counts.get(&s.start_offset).map(|n| (i, *n)))
                .collect();
            result["reference_pcs"] = json!(counts);
            result["statement_visits"] = json!(visits);
        }
        result["effects"] = effects;
        Ok(result)
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    path: PathBuf,
    class: PathBuf,
    stock: PathBuf,
    costs: PathBuf,
    scenario: PathBuf,
    casm: Option<PathBuf>,
    compact_products: bool,
    separate: bool,
) -> Result<()> {
    let program = load(&path)?;
    let c = Contract::new(
        program,
        &read(&class)?,
        &read(&stock)?,
        serde_json::from_slice(&std::fs::read(costs)?)?,
    )?;
    let image = casm
        .map(|p| Image::parse(read(&p)?, &c.builder))
        .transpose()?;
    let mut base = StarknetState::default();
    let mut other = StarknetState::default();
    let mut rows = vec![];
    let mut candidates = vec![];
    let fixture = read(&scenario)?;
    for (index, step) in fixture["calls"]
        .as_array()
        .context("missing calls")?
        .iter()
        .enumerate()
    {
        let label = || format!("call {index} {}", step["name"]);
        let mut old = c.call(step, &mut base, None).with_context(label)?;
        let profile = old
            .as_object_mut()
            .context("invalid result")?
            .remove("reference_pcs");
        let visits = old.as_object_mut().and_then(|o| o.remove("statement_visits"));
        if let Some(img) = &image {
            let mut new = c.call(step, &mut other, Some(img)).with_context(label)?;
            if separate {
                candidates.push(new);
                rows.push(old);
                continue;
            }
            if compact_products {
                let rc = "range_check_builtin";
                let used = |r: &Value| -> Result<usize> {
                    r["builtins"]
                        .get(rc)
                        .map(number)
                        .transpose()
                        .map(|v| v.unwrap_or(0))
                };
                let (a, b) = (used(&old)?, used(&new)?);
                ensure!(
                    a >= b && (a - b) % 3 == 0,
                    "{}: unexpected range checks {a} -> {b}",
                    label()
                );
                old["range_checks"] = json!([a, b]);
                new["range_checks"] = old["range_checks"].clone();
                // Preserve the original builtin map in the report, exposing both RC counts.
                if a != b {
                    new["builtins"][rc] = json!(a);
                }
            }
            for metric in ["steps", "memory_holes"] {
                let a = number(&old[metric])?;
                let b = number(&new[metric])?;
                old[metric] = json!([a, b]);
                new[metric] = old[metric].clone();
            }
            ensure!(
                old == new,
                "{}: result, gas, builtin or syscall mismatch",
                label()
            );
        }
        if fixture["include_effects"] != true {
            old.as_object_mut()
                .context("invalid result")?
                .remove("effects");
        }
        if let Some(counts) = profile {
            old["reference_pcs"] = counts;
            old["statement_visits"] = json!(visits);
        }
        rows.push(old);
    }
    ensure!(!rows.is_empty(), "no calls");
    let mut report =
        json!({"stock_words":c.words,"candidate_words":image.map(|i|i.words),"calls":rows});
    if separate {
        report["candidate_calls"] = json!(candidates);
    }
    println!("{report}");
    Ok(())
}

// Derive these from the pinned OZ storage declarations and the Cairo
// ByteArray store algorithm. No execution, class or trace is an input.
pub(super) fn token_layout() -> Result<()> {
    use num_bigint::BigUint;
    use starknet_types_core::hash::Poseidon;
    let mut keys = BTreeMap::new();
    for name in [
        "Ownable_owner",
        "Ownable_pending_owner",
        "ERC20_total_supply",
        "ERC20_name",
        "ERC20_symbol",
        "OwnershipTransferred",
        "Approval",
        "Transfer",
    ] {
        keys.insert(name.to_owned(), selector(name).to_string());
    }
    for name in ["ERC20_name", "ERC20_symbol"] {
        let mut state = [
            selector(name),
            Felt::ZERO,
            Felt::from_bytes_be_slice(b"ByteArray"),
        ];
        Poseidon::hades_permutation(&mut state);
        let bound = (BigUint::from(1u32) << 251usize) - BigUint::from(256u32);
        keys.insert(
            format!("{name}_data"),
            (state[0].to_biguint() % bound).to_string(),
        );
    }
    for a in [11, 22] {
        keys.insert(
            format!("balance_{a}"),
            host::storage_key(&json!(["ERC20_balances", a]))?.to_string(),
        );
    }
    keys.insert(
        "allowance".to_owned(),
        host::storage_key(&json!(["ERC20_allowances", 11, 33]))?.to_string(),
    );
    println!("{}", serde_json::to_string(&keys)?);
    Ok(())
}
