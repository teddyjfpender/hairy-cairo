//! Run system calls and contract entries on the testing host of cairo-lang-runner 2.22.0 and print
//! what was seen. Every reply comes from upstream's `CairoHintProcessor`. This program only writes
//! requests, reads replies and sets the invocation context.
//!
//! host-run run CLASS SCENARIO      CLASS is a .cairo file with one contract or a class artifact
//! host-run class [--allow-warnings [--contract PATH]] CAIRO    PATH: the module of the contract
//! host-run addresses TUPLES        [[salt, class, [calldata], deployer], ...]
//! host-run selectors NAME...
//! host-run programs GAS SIERRA...  run `main` of each program in a new state
use anyhow::{Context, Result, anyhow, bail, ensure};
use cairo_lang_runner::{Arg, SierraCasmRunner, StarknetState};
use cairo_lang_sierra::extensions::gas::CostTokenType;
use cairo_lang_sierra::ids::{FunctionId, UserTypeId};
use cairo_lang_sierra::program::{Function, GenericArg, Program, VersionedProgram};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_starknet::contract::ContractInfo;
use cairo_lang_starknet_classes::contract_class::ContractClass;
use cairo_lang_starknet_classes::keccak::starknet_keccak;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use serde_json::{Value, json};
use starknet_types_core::felt::{Felt, NonZeroFelt};
use starknet_types_core::hash::{Pedersen, StarkHash};
use std::collections::BTreeMap;
use std::path::Path;

mod chain;
mod observe;

/// The charge that Starknet adds to every entry point.
const ENTRY_COST: i32 = 10_000;
/// The result type of every entry point.
const RESULT: &str = "core::panics::PanicResult::<(core::array::Span::<core::felt252>,)>";

fn felt(v: &Value) -> Result<Felt> {
    let s = v.as_str().context("expected a decimal string")?;
    Felt::from_dec_str(s).map_err(|_| anyhow!("bad felt {s}"))
}

fn felts(v: &Value) -> Result<Vec<Felt>> {
    v.as_array().context("expected a list")?.iter().map(felt).collect()
}

fn number(v: &Value) -> Result<usize> {
    Ok(usize::try_from(v.as_u64().context("expected a number")?)?)
}

fn list<'a>(v: &'a Value, key: &str) -> Result<&'a Vec<Value>> {
    v[key].as_array().with_context(|| format!("missing list {key}"))
}

fn words(v: &[Felt]) -> Value {
    json!(v.iter().map(ToString::to_string).collect::<Vec<_>>())
}

/// Compile a contract with the pinned compiler and corelib, and the `cfg` that Scarb sets for a contract. Without `contract`, the path
/// of its module, there must be only one. A warning is an error unless warnings are allowed.
fn compile(path: &Path, contract: Option<&str>, warnings: bool) -> Result<ContractClass> {
    use cairo_lang_compiler::CompilerConfig;
    use cairo_lang_compiler::db::RootDatabase;
    use cairo_lang_compiler::project::setup_project;
    use cairo_lang_filesystem::cfg::{Cfg, CfgSet};
    use cairo_lang_filesystem::db::init_dev_corelib;
    use cairo_lang_filesystem::ids::CrateInput;
    use cairo_lang_starknet::compile::compile_contract_in_prepared_db;
    use cairo_lang_starknet::starknet_plugin_suite;

    let corelib = std::env::var_os("HC_CORELIB").context("set HC_CORELIB to corelib/src")?;
    let mut db = RootDatabase::builder()
        .with_cfg(CfgSet::from_iter([Cfg::kv("target", "starknet-contract")]))
        .with_default_plugin_suite(starknet_plugin_suite())
        .build()?;
    init_dev_corelib(&mut db, corelib.into());
    let crates = setup_project(&mut db, path).map_err(|e| anyhow!("{e:?}"))?;
    let ids = CrateInput::into_crate_ids(&db, crates.clone());
    let mut config = CompilerConfig { replace_ids: true, ..CompilerConfig::default() };
    config.diagnostics_reporter = config.diagnostics_reporter.with_crates(&crates);
    if warnings {
        config.diagnostics_reporter = config.diagnostics_reporter.allow_warnings();
    }
    compile_contract_in_prepared_db(&db, contract, ids, config)
}

struct Class {
    program: Program,
    entries: BTreeMap<Felt, FunctionId>,
    constructor: Option<FunctionId>,
}

impl Class {
    fn load(path: &Path) -> Result<Self> {
        let class = if path.extension().is_some_and(|e| e == "cairo") {
            compile(path, None, false)?
        } else {
            serde_json::from_slice(&std::fs::read(path)?)?
        };
        let mut program = class.extract_sierra_program(true)?.program;
        // The runner recognises the panic wrapper by the name of its user type. An artifact keeps
        // that name on the declared type only, and one of Scarb has no names. There the id says
        // which type is the result of an entry point, because it is the hash of the name.
        let result = UserTypeId::from_string(RESULT);
        for t in &mut program.type_declarations {
            if let Some(GenericArg::UserType(u)) = t.long_id.generic_args.first_mut() {
                u.debug_name = Some(match &t.id.debug_name {
                    Some(name) => name.clone(),
                    None if u.id == result.id => RESULT.into(),
                    None => "unnamed".into(),
                });
            }
        }
        let id = |index: usize| -> Result<FunctionId> {
            Ok(program.funcs.get(index).context("entry outside the program")?.id.clone())
        };
        let points = &class.entry_points_by_type;
        let mut entries = BTreeMap::new();
        for e in &points.external {
            let selector = Felt::from_bytes_be_slice(&e.selector.to_bytes_be());
            ensure!(entries.insert(selector, id(e.function_idx)?).is_none(), "repeated selector");
        }
        let constructor = points.constructor.first().map(|e| id(e.function_idx)).transpose()?;
        Ok(Self { entries, constructor, program })
    }

    fn function(&self, id: &FunctionId) -> Result<&Function> {
        self.program.funcs.iter().find(|f| f.id == *id).context("missing function")
    }

    /// The function of `constructor` or of a selector.
    fn entry(&self, name: &Value) -> Result<&FunctionId> {
        match name.as_str() {
            Some("constructor") => self.constructor.as_ref().context("no constructor"),
            _ => self.entries.get(&felt(name)?).context("unknown entry"),
        }
    }

    /// Every entry point pays the charge of Starknet first.
    fn config(&self) -> MetadataComputationConfig {
        let mut config = MetadataComputationConfig::default();
        for f in self.entries.values().chain(&self.constructor) {
            config
                .function_set_costs
                .insert(f.clone(), [(CostTokenType::Const, ENTRY_COST)].into_iter().collect());
        }
        config
    }

    /// Several class hashes may stand for this class, each with some of its entry points.
    fn runner(&self, classes: &[Value]) -> Result<SierraCasmRunner> {
        let mut infos = OrderedHashMap::default();
        for c in classes {
            let mut externals = OrderedHashMap::default();
            for s in felts(&c["entries"])? {
                externals.insert(s, self.entries.get(&s).context("unknown entry")?.clone());
            }
            let constructor = if c["constructor"] == true {
                Some(self.constructor.clone().context("the class has no constructor")?)
            } else {
                None
            };
            let info =
                ContractInfo { constructor, externals, l1_handlers: OrderedHashMap::default() };
            ensure!(infos.insert(felt(&c["hash"])?, info).is_none(), "repeated class hash");
        }
        Ok(SierraCasmRunner::new(self.program.clone(), Some(self.config()), infos, None)?)
    }
}

/// One episode shares its state. A successful step keeps its changes. A failed entry does not, which
/// is the choice of this program: upstream has no caller there that could roll back.
fn episode(class: &Class, runner: &SierraCasmRunner, spec: &Value) -> Result<Value> {
    let mut state = StarknetState::default();
    observe::context(runner, &mut state, spec)?;
    let mut seen = vec![];
    for step in list(spec, "steps")? {
        let address = felt(&step["address"])?;
        let caller = felt(&step["caller"])?;
        observe::invocation(runner, &mut state, address, caller)?;
        if let Some(calls) = step.get("calls") {
            let calls = calls.as_array().context("expected calls")?;
            seen.push(json!({ "calls": observe::direct(runner, &mut state, calls)? }));
            continue;
        }
        if step.get("chain").is_some() {
            let (row, next) = chain::run(class, runner, state, list(step, "chain")?)?;
            state = next;
            seen.push(row);
            continue;
        }
        let f = class.function(class.entry(&step["entry"])?)?;
        let args =
            vec![Arg::Array(felts(&step["calldata"])?.into_iter().map(Arg::Value).collect())];
        let (mut row, next, mut memory) =
            observe::entry(runner, f, args, number(&step["gas"])?, state.clone(), true)?;
        if row["ending"] == "returned" {
            state = next;
        }
        if step["memory"] == true {
            observe::complete(&mut memory);
            row["hashes"] = observe::hashes(&memory);
            row["memory"] =
                json!(memory.iter().map(|c| c.map(|v| v.to_string())).collect::<Vec<_>>());
        }
        seen.push(row);
    }
    let world = observe::world(runner, &mut state, &spec["watch"])?;
    Ok(json!({ "steps": seen, "world": world }))
}

/// The system calls of `main`, from the pinned Sierra JSON of an ordinary program.
fn program(path: &str, gas: usize) -> Result<Value> {
    let versioned: VersionedProgram = serde_json::from_slice(&std::fs::read(path)?)?;
    let program = versioned.into_v1()?.program;
    let config = Some(MetadataComputationConfig::default());
    let runner = SierraCasmRunner::new(program, config, OrderedHashMap::default(), None)?;
    let f = runner.find_function("::main")?;
    Ok(observe::entry(&runner, f, vec![], gas, StarknetState::default(), false)?.0)
}

/// `calculate_contract_address`, which upstream keeps private. Each address used in a scenario is
/// also compared with the one that upstream's `Deploy` returns.
fn addresses(tuples: &Value) -> Result<Value> {
    let bound = NonZeroFelt::try_from(Felt::from(2).pow(251u32) - Felt::from(256))
        .map_err(|_| anyhow!("zero bound"))?;
    let prefix = Felt::from_bytes_be_slice(b"STARKNET_CONTRACT_ADDRESS");
    let mut out = vec![];
    for t in tuples.as_array().context("expected tuples")? {
        let data = Pedersen::hash_array(&felts(&t[2])?);
        let hash = Pedersen::hash_array(&[prefix, felt(&t[3])?, felt(&t[0])?, felt(&t[1])?, data]);
        out.push(hash.mod_floor(&bound).to_string());
    }
    Ok(json!(out))
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let read = |p: &str| -> Result<Value> { Ok(serde_json::from_slice(&std::fs::read(p)?)?) };
    let out = match args.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
        ["run", class, scenario] => {
            let class = Class::load(Path::new(class))?;
            let scenario = read(scenario)?;
            let runner = class.runner(list(&scenario, "classes")?)?;
            let mut rows = vec![];
            for (i, e) in list(&scenario, "episodes")?.iter().enumerate() {
                rows.push(episode(&class, &runner, e).with_context(|| format!("episode {i}"))?);
            }
            json!(rows)
        }
        ["class", source] => serde_json::to_value(compile(Path::new(source), None, false)?)?,
        ["class", "--allow-warnings", source] => {
            serde_json::to_value(compile(Path::new(source), None, true)?)?
        }
        ["class", "--allow-warnings", "--contract", contract, source] => {
            serde_json::to_value(compile(Path::new(source), Some(contract), true)?)?
        }
        ["addresses", tuples] => addresses(&read(tuples)?)?,
        ["programs", gas, paths @ ..] => {
            json!(paths.iter().map(|p| program(p, gas.parse()?)).collect::<Result<Vec<_>>>()?)
        }
        ["selectors", names @ ..] => {
            let hash = |n: &&str| starknet_keccak(n.as_bytes()).to_string();
            json!(names.iter().map(hash).collect::<Vec<_>>())
        }
        _ => bail!(
            "usage: host-run run CLASS SCENARIO | class [--allow-warnings [--contract PATH]] CAIRO | addresses TUPLES | selectors NAME... | programs GAS SIERRA..."
        ),
    };
    println!("{out}");
    Ok(())
}
