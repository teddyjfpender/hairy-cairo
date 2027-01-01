//! `hc-oracle`: command-line access to the pinned upstream compiler and runner.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, bail, ensure};
use cairo_lang_sierra::program::Program;
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use clap::{Parser, Subcommand};
use hc_oracle::{
    call, casm, certificate, compile, corelib, crates, libfuncs, lowered, run, sierra, vm_run,
    wrapper,
};

#[derive(Debug, Parser)]
#[command(version = hc_oracle::UPSTREAM_VERSION, about = "Upstream cairo-lang as an oracle")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

/// One-key map types in addition to the original address and address-pair cases.
#[derive(Clone, Copy, Debug, clap::ValueEnum)]
enum MapKey {
    U32,
    Felt252,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Compile a .cairo file or `cairo_project.toml` directory to Sierra JSON (-o - for stdout).
    Compile {
        source: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
        /// Also write the textual Sierra rendering here.
        #[arg(long)]
        text: Option<PathBuf>,
        /// Disable automatic gas withdrawals, as cairo-run without --available-gas.
        #[arg(long)]
        no_gas: bool,
        /// Path to `corelib/src`; defaults to `$HC_CORELIB`, the copy in the download or the cache.
        #[arg(long)]
        corelib: Option<PathBuf>,
        /// Compile a program that has warnings, and print them.
        #[arg(long)]
        allow_warnings: bool,
        /// The edition of a .cairo file, for example `2024_07`. The default is `2023_01`.
        #[arg(long, value_name = "NAME", value_parser = compile::edition)]
        edition: Option<compile::Edition>,
    },
    /// Compile the first crate of a JSON file that holds the text of all files (`hc-crates/v1`, see
    /// `hc_oracle::crates`). Warnings do not stop it. If the program is refused, the exit code is 1 and
    /// the messages have an error.
    CompileCrates {
        crates: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
        /// Write the errors and warnings here, as a JSON array.
        #[arg(long)]
        messages: PathBuf,
        /// Disable automatic gas withdrawals, as cairo-run without --available-gas.
        #[arg(long)]
        no_gas: bool,
        /// Path to `corelib/src`; defaults to `$HC_CORELIB`, the copy in the download or the cache.
        #[arg(long)]
        corelib: Option<PathBuf>,
    },
    /// Parse Sierra assembly with the pinned upstream grammar.
    Assemble {
        source: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Dump upstream's final lowered IR of a .cairo file as `hc-lir/v1` JSON (the Sierra
    /// generator's input; see `hc_oracle::lowered`).
    Lowered {
        source: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
        #[arg(long)]
        corelib: Option<PathBuf>,
    },
    /// Resolve named free functions under a complete hc-meta/project/v1 compiler configuration.
    LoweredProject {
        project: PathBuf,
        #[arg(long, required = true)]
        function: Vec<String>,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Decode a Sierra class into input.sierra.json and input.entries.json in a new directory.
    ClassInputs {
        source: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Compile a Sierra contract class using the pinned Starknet class wrapper.
    ClassCasm {
        source: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Print the hash by which Starknet knows a Sierra class, or `none` for a class without an ABI.
    ClassHash { source: PathBuf },
    /// Print both versions of the hash of a compiled class as JSON.
    CompiledClassHash { source: PathBuf },
    /// Resolve a selector or one concrete built-in map path for the storage layout tool.
    #[command(hide = true)]
    StorageBase {
        name: String,
        /// Override `ContractAddress` on a single-key map.
        #[arg(long)]
        key_type: Option<MapKey>,
        #[arg(num_args = 0..=2)]
        keys: Vec<String>,
    },
    /// Make a contract class from a Sierra program, for tests of tools that read classes.
    ClassPack(Pack),
    /// Run entry points of two contract classes on the same inputs, and look for a difference.
    ClassDiffer(Differ),
    /// Run all entry points of a contract class on many inputs, and list what the runs did. For
    /// `tools/check_facts_command.py`.
    ClassObserve(Observe),
    /// Repackage a versioned Sierra program with the original class ABI and entry points.
    ClassRepack(Repack),
    /// Lower Sierra JSON to the CASM artifact (JSON).
    Casm {
        sierra: PathBuf,
        /// Prescribe Const costs by function entry statement (JSON object).
        #[arg(long, conflicts_with = "no_gas")]
        entry_costs: Option<PathBuf>,
        /// Lower unmetered Sierra using only the AP solver.
        #[arg(long)]
        no_gas: bool,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Run an entry point and print resources as JSON.
    Run {
        sierra: PathBuf,
        /// Replay to collect program-relative VM instruction PCs.
        #[arg(long)]
        trace: bool,
        /// Metered differential test. Expose both gas counters, with this pre-entry budget.
        #[arg(long, conflicts_with = "no_gas")]
        available_gas: Option<usize>,
        /// Skip gas metadata for unmetered Sierra.
        #[arg(long)]
        no_gas: bool,
        /// One decimal felt per argument. Repeat in function parameter order.
        #[arg(long = "arg", allow_negative_numbers = true)]
        args: Vec<String>,
        /// Suffix of the entry function name.
        #[arg(long, default_value = "::main")]
        entry: String,
    },
    /// Run the CASM of one function on the upstream VM, honestly or with the memory of a dishonest
    /// prover, and print the outcomes. For the operation workbench `hc op`.
    CodeRun { input: PathBuf },
    /// Run a CASM artifact on the upstream VM and write its memory, trace and segments before
    /// relocation (`hc-test/vm-run/v1`), for `tools/check_vm_contracts.py`.
    VmRun {
        sierra: PathBuf,
        /// The CASM artifact to run in place of upstream's own lowering of the Sierra.
        #[arg(long)]
        casm: PathBuf,
        /// Run behind upstream's executable wrapper, with an empty input. The entry must have the
        /// signature of an executable. For `tools/check_dictionary_runs.py`.
        #[arg(long)]
        executable: bool,
        #[arg(short, long)]
        output: PathBuf,
        /// Suffix of the entry function name.
        #[arg(long, default_value = "::main")]
        entry: String,
    },
    /// Run one function with the words of a CASM artifact, and write how it ended as JSON, for
    /// `hc run`. The program prints on standard output.
    Call(CallArgs),
    /// Assemble a program with upstream's executable wrapper, without gas, and write the words and
    /// the header's instructions (`hc-test/executable/v1`), for `tools/check_arena_validation.py`.
    Executable {
        sierra: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
        /// Suffix of the entry function name.
        #[arg(long, default_value = "::main")]
        entry: String,
    },
    /// Execute host-free Sierra with upstream's simulator, independently of CASM.
    Simulate {
        sierra: PathBuf,
        /// Collect statement and branch indices by replaying the upstream primitives.
        #[arg(long)]
        trace: bool,
        /// Scalar gas only. Charge the selected function before interpreting its body.
        #[arg(long)]
        available_gas: Option<usize>,
        /// One decimal scalar per explicit argument, in signature order.
        #[arg(long = "arg")]
        args: Vec<String>,
        /// Unique suffix of the entry function name.
        #[arg(long, default_value = "::main")]
        entry: String,
    },
    /// Write the oracle's `hc-cert/sierra-casm/v1` certificate (canonical JSON) for a Sierra
    /// JSON program; with `--draft`, the draft that records upstream's layout and gas metadata.
    /// `--claims registry` claims every statement the checker's registry certifies and adds the
    /// entry table and the gas metadata input (`certificate::v1::Claims`).
    Cert {
        sierra: PathBuf,
        /// Fixed Const costs by function entry statement.
        #[arg(long, conflicts_with = "draft")]
        entry_costs: Option<PathBuf>,
        #[arg(short, long)]
        output: PathBuf,
        #[arg(long)]
        draft: bool,
        #[arg(long, value_enum, default_value = "baseline")]
        claims: ClaimsArg,
    },
    /// Write upstream's gas metadata (`hc-meta/gas/v1`, canonical JSON): the constant amount of
    /// each withdrawal, redeposit or unspent gas query, the input of `hc-check --meta`.
    GasMeta {
        sierra: PathBuf,
        /// Prescribe Const costs by function entry statement (JSON object).
        #[arg(long)]
        entry_costs: Option<PathBuf>,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Write local gas costs (`hc-meta/gas-costs/v1`, canonical JSON) for the draft Lean
    /// solver. See `hc_oracle::gas_costs` for the inputs and `gas-meta` for the amounts.
    GasCosts {
        sierra: PathBuf,
        /// Bind fixed entry costs into a v2 verifier cost table.
        #[arg(long)]
        entry_costs: Option<PathBuf>,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Write what each statement of a contract class costs (`hc-meta/class-gas/v1`), for
    /// `hc gas`.
    ClassGas {
        /// Sierra contract class (JSON).
        source: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Run entry points of a contract class with the official runner (`hc-test/class-run/v1`), for
    /// `tools/test_bound.py`.
    ClassRun {
        /// Sierra contract class (JSON).
        source: PathBuf,
        /// JSON list of sequences of calls with `selector`, `calldata` and `gas`.
        calls: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Run chains of entry points of several classes on one state each (`hc-test/class-chain/v1`), for
    /// `tools/check_upgrade_command.py`.
    ClassChain {
        /// JSON list of chains of steps with `class` (a file), `selector` and `calldata`.
        chains: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Write the functions, declarations and statements of Cairo files (`hc-meta/outline/v1`),
    /// for `hc gas diff`. The input is a JSON list of paths, because the list can be long.
    Outline {
        /// JSON file with a list of paths.
        list: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Write the syntax trees of Cairo files (`hc-meta/syntax/v1`), for `hc advise`.
    Syntax {
        /// JSON list of source files.
        list: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Write the storage layouts and the classes of the contracts of a Scarb project
    /// (`hc-meta/storage/v1`) into a new directory, for `hc upgrade-check`.
    StorageLayout {
        /// The project as `hc` describes it (`hc-meta/project/v1`).
        project: PathBuf,
        #[arg(short, long)]
        output: PathBuf,
    },
    /// Print upstream's size of every sized type of a Sierra JSON program, as a JSON object
    /// from type id to cells (types upstream gives no size are absent).
    TypeSizes { sierra: PathBuf },
    /// Print the upstream specialized signatures, widths and branch layouts.
    Signatures { sierra: PathBuf },
    /// Print every generic libfunc id upstream supports, as a JSON array.
    Libfuncs {
        /// Only those whose signature has the gas counter.
        #[arg(long)]
        gas: bool,
    },
    /// Print the pinned upstream version.
    Version,
}

/// The claim table of `hc-oracle cert`.
#[derive(Clone, Copy, Debug, clap::ValueEnum)]
enum ClaimsArg {
    Baseline,
    Registry,
}

fn entry_config(
    program: &Program,
    input: Option<&Path>,
    output: &Path,
) -> Result<MetadataComputationConfig> {
    let Some(path) = input else { return Ok(MetadataComputationConfig::default()) };
    casm::entry_config(program, &read_entries(path, output)?)
}

fn read_entries(path: &Path, output: &Path) -> Result<std::collections::BTreeMap<usize, i64>> {
    if output.try_exists()? {
        ensure!(path.canonicalize()? != output.canonicalize()?, "entry cost input aliases output");
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let a = path.metadata()?;
            let b = output.metadata()?;
            ensure!((a.dev(), a.ino()) != (b.dev(), b.ino()), "entry cost input aliases output");
        }
    }
    let raw =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    hc_core::entry::parse(&raw).map_err(anyhow::Error::msg)
}

fn write(path: &Path, contents: &str) -> Result<()> {
    std::fs::write(path, contents).with_context(|| format!("writing {}", path.display()))
}

#[derive(clap::Args, Debug)]
struct Pack {
    sierra: PathBuf,
    /// Kind and function of an entry point, such as `external:contract::transfer`.
    #[arg(long = "entry", required = true)]
    entries: Vec<String>,
    /// The ABI (JSON).
    #[arg(long)]
    abi: Option<PathBuf>,
    #[arg(short, long)]
    output: PathBuf,
}

fn class_pack(args: &Pack) -> Result<()> {
    let split = |entry: &String| {
        let (kind, name) = entry.split_once(':').context("an entry is KIND:FUNCTION")?;
        Ok((kind.to_owned(), name.to_owned()))
    };
    let entries = args.entries.iter().map(split).collect::<Result<Vec<_>>>()?;
    let abi = match &args.abi {
        Some(path) => Some(serde_json::from_slice(&std::fs::read(path)?)?),
        None => None,
    };
    let class = hc_oracle::backend::pack_class(&sierra::read_json(&args.sierra)?, &entries, abi)?;
    std::fs::write(&args.output, class)
        .with_context(|| format!("writing {}", args.output.display()))
}

#[derive(clap::Args, Debug)]
struct Differ {
    old: PathBuf,
    new: PathBuf,
    /// Kind and selector of an entry point, such as `external:0x123`. The kinds are `external`,
    /// `constructor` and `l1_handler`. A statement of each class can follow, as in
    /// `external:0x123:40:42`.
    /// The search prefers inputs that reach it.
    #[arg(long = "entry", required = true)]
    entries: Vec<String>,
    /// Inputs for each entry point.
    #[arg(long, default_value_t = 2000)]
    inputs: usize,
    /// Seconds for each entry point.
    #[arg(long, default_value_t = 20)]
    seconds: u64,
    /// The same seed gives the same inputs.
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// Two calls that panic with other data are no difference.
    #[arg(long)]
    ignore_panic_data: bool,
    #[arg(short, long)]
    output: PathBuf,
}

fn class_differ(args: &Differ) -> Result<()> {
    let read =
        |path: &Path| std::fs::read(path).with_context(|| format!("reading {}", path.display()));
    let targets = args.entries.iter().map(|entry| {
        let parts: Vec<&str> = entry.split(':').collect();
        let (kind, selector, near) = match parts[..] {
            [kind, selector] => (kind, selector, None),
            [kind, selector, old, new] => (kind, selector, Some((old.parse()?, new.parse()?))),
            _ => bail!("an entry is KIND:SELECTOR or KIND:SELECTOR:STATEMENT:STATEMENT"),
        };
        Ok(hc_oracle::differ::Target { kind: kind.into(), selector: selector.into(), near })
    });
    let targets = targets.collect::<Result<Vec<_>>>()?;
    let limits = hc_oracle::differ::Limits {
        inputs: args.inputs,
        time: std::time::Duration::from_secs(args.seconds),
        seed: args.seed,
        quiet: args.ignore_panic_data,
    };
    // A program can make the runner panic. That is one input without an answer.
    std::panic::set_hook(Box::new(|_| {}));
    let found = hc_oracle::differ::search(&read(&args.old)?, &read(&args.new)?, &targets, limits);
    let _ = std::panic::take_hook();
    write(&args.output, &(serde_json::to_string(&found?)? + "\n"))
}

#[derive(clap::Args, Debug)]
struct Observe {
    class: PathBuf,
    /// Inputs for each entry point.
    #[arg(long, default_value_t = 500)]
    inputs: usize,
    /// Seconds for each entry point.
    #[arg(long, default_value_t = 20)]
    seconds: u64,
    /// The same seed gives the same inputs.
    #[arg(long, default_value_t = 1)]
    seed: u64,
    #[arg(short, long)]
    output: PathBuf,
}

fn class_observe(args: &Observe) -> Result<()> {
    let class =
        std::fs::read(&args.class).with_context(|| format!("reading {}", args.class.display()))?;
    let time = std::time::Duration::from_secs(args.seconds);
    let limits =
        hc_oracle::differ::Limits { inputs: args.inputs, time, seed: args.seed, quiet: false };
    std::panic::set_hook(Box::new(|_| {}));
    let found = hc_oracle::differ::observe(&class, limits);
    let _ = std::panic::take_hook();
    write(&args.output, &(serde_json::to_string(&found?)? + "\n"))
}

#[derive(clap::Args, Debug)]
struct Repack {
    source: PathBuf,
    sierra: PathBuf,
    /// New contract class file. Existing paths are refused.
    #[arg(short, long)]
    output: PathBuf,
    /// Accept internal functions that also take and return the gas counter, both last.
    #[arg(long)]
    pass_gas: bool,
    /// Accept new types, and new declarations that only compute values.
    #[arg(long)]
    compute: bool,
}

fn repack(Repack { source, sierra: input, output, pass_gas, compute }: &Repack) -> Result<()> {
    use std::io::Write;

    ensure!(output != source && output != input, "output must be distinct from both inputs");
    ensure!(!output.try_exists()?, "output already exists: {}", output.display());
    let original =
        std::fs::read(source).with_context(|| format!("reading {}", source.display()))?;
    let allowed = hc_oracle::backend::Additions { pass_gas: *pass_gas, compute: *compute };
    let bytes = hc_oracle::backend::repack_class(&original, &sierra::read_json(input)?, allowed)?;
    // Exclusive creation also rejects dangling symlinks and concurrent writers.
    std::fs::File::create_new(output)
        .with_context(|| format!("creating {}", output.display()))?
        .write_all(&bytes)
        .with_context(|| format!("writing {}", output.display()))
}

fn write_gas_costs(input: &Path, output: &Path, entry_costs: Option<&Path>) -> Result<()> {
    let bytes = std::fs::read(input)?;
    let program = sierra::from_json_str(std::str::from_utf8(&bytes)?)?;
    let table = if let Some(path) = entry_costs {
        let entries = read_entries(path, output)?;
        let config = casm::entry_config(&program, &entries)?;
        let mut table = hc_oracle::gas_costs::gas_costs_config(&program, &bytes, config)?;
        table["format"] = serde_json::json!("hc-meta/gas-costs/v2");
        table["entry_costs"] = hc_core::entry::rows(&entries);
        table
    } else {
        hc_oracle::gas_costs::gas_costs(&program, &bytes)?
    };
    let costs = hc_core::to_canonical(&table)?;
    write(output, &(costs + "\n"))
}

fn compile_source(
    source: &Path,
    output: &Path,
    text: Option<PathBuf>,
    corelib: Option<PathBuf>,
    settings: compile::Settings,
) -> Result<()> {
    let corelib = corelib::resolve(corelib)?;
    let (program, warnings) = compile::compile(source, &corelib, &settings)?;
    eprint!("{warnings}");
    let json = sierra::to_json(&program)?;
    if output == Path::new("-") {
        use std::io::Write;
        std::io::stdout().lock().write_all(json.as_bytes())?;
    } else {
        write(output, &json)?;
    }
    if let Some(text) = text {
        write(&text, &program.to_string())?;
    }
    Ok(())
}

fn compile_crates(
    input: &Path,
    output: &Path,
    messages: &Path,
    corelib: Option<PathBuf>,
    gas: bool,
) -> Result<()> {
    let bytes = std::fs::read(input).with_context(|| format!("reading {}", input.display()))?;
    let input = serde_json::from_slice(&bytes).context("parsing the crates")?;
    let (program, found) = crates::compile(input, corelib::resolve(corelib)?, gas)?;
    write(messages, &(serde_json::to_string(&found)? + "\n"))?;
    let program = program.context("the program has errors")?;
    write(output, &sierra::to_json(&program)?)
}

fn from_text(source: &Path, output: &Path) -> Result<()> {
    let text =
        std::fs::read_to_string(source).with_context(|| format!("reading {}", source.display()))?;
    write(output, &sierra::to_json(&sierra::from_text(&text)?)?)
}

#[derive(Debug, clap::Args)]
struct CallArgs {
    sierra: PathBuf,
    /// The CASM artifact to run.
    #[arg(long)]
    casm: PathBuf,
    /// Name of the function. The default is `main`, or the only function.
    #[arg(long)]
    entry: Option<String>,
    /// Run a program without a gas counter.
    #[arg(long)]
    no_gas: bool,
    #[arg(long, default_value_t = run::AVAILABLE_GAS, conflicts_with = "no_gas")]
    available_gas: usize,
    /// Stop after this number of steps.
    #[arg(long, default_value_t = 10_000_000)]
    max_steps: usize,
    #[arg(short, long)]
    output: PathBuf,
    /// One Cairo value for each parameter, such as 7, true, 'abc' or [1, 2].
    #[arg(allow_negative_numbers = true)]
    args: Vec<String>,
}

fn call_function(options: CallArgs) -> Result<()> {
    let CallArgs { sierra: input, casm, entry, no_gas, available_gas, max_steps, output, args } =
        options;
    let gas = (!no_gas).then_some(available_gas);
    let request = call::Request { entry, args, gas, max_steps };
    let answer = call::call(&sierra::read_json(&input)?, &words(&casm)?, &request)
        .map_err(|e| anyhow!("{e:#}"))?;
    write(&output, &(serde_json::to_string(&answer)? + "\n"))
}

/// The code and the hints of a CASM artifact.
fn words(casm: &Path) -> Result<run::CasmProgram> {
    let bytes = std::fs::read(casm).with_context(|| format!("reading {}", casm.display()))?;
    let artifact: casm::CasmArtifact = serde_json::from_slice(&bytes)?;
    let hints = artifact.instructions.into_iter().filter(|i| !i.hints.is_empty());
    Ok(run::CasmProgram {
        bytecode: artifact.bytecode,
        hints: hints.map(|i| (i.pc, i.hints)).collect(),
    })
}

fn record(input: &Path, casm: &Path, output: &Path, entry: &str, executable: bool) -> Result<()> {
    let words = words(casm)?;
    let program = sierra::read_json(input)?;
    let report = if executable {
        vm_run::vm_run_executable(&program, entry, &words)?
    } else {
        vm_run::vm_run(&program, entry, &words)?
    };
    write(output, &serde_json::to_string(&report)?)
}

fn assemble(input: &Path, output: &Path, entry: &str) -> Result<()> {
    let report = wrapper::executable(&sierra::read_json(input)?, entry)?;
    write(output, &(serde_json::to_string_pretty(&report)? + "\n"))
}

fn class_inputs(source: &Path, output: &Path) -> Result<()> {
    let input = hc_oracle::backend::Trial::extract_class(&std::fs::read(source)?)?;
    std::fs::create_dir(output)?;
    std::fs::write(output.join("input.sierra.json"), input.sierra)?;
    std::fs::write(output.join("input.entries.json"), serde_json::to_vec(&input.entries)?)?;
    Ok(())
}

/// These reports have empty fields, which canonical JSON has no form for.
fn write_json(output: &Path, value: &serde_json::Value) -> Result<()> {
    write(output, &(serde_json::to_string(value)? + "\n"))
}

fn write_class_gas(source: &Path, output: &Path) -> Result<()> {
    write_json(output, &hc_oracle::class_gas::class_gas(&std::fs::read(source)?)?)
}

fn write_class_run(source: &Path, calls: &Path, output: &Path) -> Result<()> {
    let calls: Vec<Vec<hc_oracle::class_run::Call>> =
        serde_json::from_slice(&std::fs::read(calls)?)?;
    write_json(output, &hc_oracle::class_run::class_run(&std::fs::read(source)?, &calls)?)
}

fn write_class_chain(chains: &Path, output: &Path) -> Result<()> {
    let chains: Vec<Vec<hc_oracle::class_run::Step>> =
        serde_json::from_slice(&std::fs::read(chains)?)?;
    write_json(output, &hc_oracle::class_run::class_chain(&chains)?)
}

fn write_outline(list: &Path, output: &Path) -> Result<()> {
    let paths: Vec<PathBuf> = serde_json::from_slice(&std::fs::read(list)?)?;
    write_json(output, &hc_oracle::outline::outlines(&paths)?)
}

fn write_syntax(list: &Path, output: &Path) -> Result<()> {
    let paths: Vec<PathBuf> = serde_json::from_slice(&std::fs::read(list)?)?;
    write_json(output, &hc_oracle::syntax::syntax(&paths)?)
}

fn write_casm(input: &Path, output: &Path, no_gas: bool, costs: Option<&Path>) -> Result<()> {
    let program = sierra::read_json(input)?;
    let config = (!no_gas).then(|| entry_config(&program, costs, output)).transpose()?;
    let artifact = casm::sierra_to_casm_config(&program, config)?;
    write(output, &(serde_json::to_string_pretty(&artifact)? + "\n"))
}

fn write_gas_meta(input: &Path, output: &Path, costs: Option<&Path>) -> Result<()> {
    let program = sierra::read_json(input)?;
    let bytes = std::fs::read(input)?;
    let config = entry_config(&program, costs, output)?;
    let meta = certificate::gas_meta_with_config(&program, &bytes, config)?;
    write(output, &(hc_core::to_canonical(&meta)? + "\n"))
}

fn print_class_hash(source: &Path) -> Result<()> {
    let hash = hc_oracle::class_hash::class_hash(&std::fs::read(source)?)?;
    println!("{}", hash.map_or_else(|| "none".to_owned(), |hash| format!("{hash:#066x}")));
    Ok(())
}

fn print_compiled_class_hash(source: &Path) -> Result<()> {
    let hash = hc_oracle::compiled_hash::compiled_class_hash(&std::fs::read(source)?)?;
    println!("{}", serde_json::to_string(&hash)?);
    Ok(())
}

fn print_type_sizes(input: &Path) -> Result<()> {
    let sizes = certificate::v1::type_sizes(&sierra::read_json(input)?)?;
    println!("{}", hc_core::to_canonical(&sizes)?);
    Ok(())
}

// Same default path as Core's starknet::storage::Map. Custom Store and Hash
// implementations are out of scope. Only the final address is reduced.
fn storage_base(name: &str, keys: &[String], key_type: Option<MapKey>) -> Result<()> {
    use cairo_lang_starknet_classes::keccak::starknet_keccak;
    use cairo_vm::Felt252;
    use num_bigint::BigUint;
    use starknet_types_core::hash::{Pedersen, StarkHash};

    ensure!(key_type.is_none() || keys.len() == 1, "--key-type requires exactly one key");
    let address_bound = BigUint::from(1u32) << 251usize;
    let (bound, label) = match key_type {
        Some(MapKey::U32) => (BigUint::from(u32::MAX) + 1u32, "u32"),
        Some(MapKey::Felt252) => (Felt252::MAX.to_biguint() + 1u32, "felt252"),
        None => (address_bound.clone(), "ContractAddress"),
    };
    let mut value = Felt252::from(starknet_keccak(name.as_bytes()));
    for key in keys {
        let number = key.parse::<BigUint>().context("expected a decimal map key")?;
        ensure!(number.to_string() == *key, "expected a canonical decimal map key");
        ensure!(number < bound, "map key outside {label}");
        value = Pedersen::hash(&value, &Felt252::from(number));
    }
    println!("{}", value.to_biguint() % (address_bound - 256u32));
    Ok(())
}

fn lower_file(source: &Path, output: &Path, corelib: Option<PathBuf>) -> Result<()> {
    let corelib = corelib::resolve(corelib)?;
    lowered::write_dump(source, &corelib, output)
}

fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Compile { source, output, text, corelib, no_gas, allow_warnings, edition } => {
            let settings = compile::Settings { gas: !no_gas, allow_warnings, edition };
            compile_source(&source, &output, text, corelib, settings)?;
        }
        Command::CompileCrates { crates, output, messages, no_gas, corelib } => {
            compile_crates(&crates, &output, &messages, corelib, !no_gas)?;
        }
        Command::Assemble { source, output } => from_text(&source, &output)?,
        Command::LoweredProject { project, output, function } => {
            write_json(&output, &hc_oracle::layout::lowered_project(&project, &function)?)?;
        }
        Command::Lowered { source, output, corelib } => lower_file(&source, &output, corelib)?,
        Command::ClassInputs { source, output } => class_inputs(&source, &output)?,
        Command::ClassCasm { source, output } => {
            write(&output, &hc_oracle::backend::recompile_class(&std::fs::read(source)?)?)?;
        }
        Command::ClassHash { source } => print_class_hash(&source)?,
        Command::CompiledClassHash { source } => print_compiled_class_hash(&source)?,
        Command::StorageBase { name, keys, key_type } => storage_base(&name, &keys, key_type)?,
        Command::ClassPack(args) => class_pack(&args)?,
        Command::ClassDiffer(args) => class_differ(&args)?,
        Command::ClassObserve(args) => class_observe(&args)?,
        Command::ClassRepack(args) => repack(&args)?,
        Command::Casm { sierra: input, output, no_gas, entry_costs } => {
            write_casm(&input, &output, no_gas, entry_costs.as_deref())?;
        }
        Command::Run { sierra: input, entry, args, no_gas, available_gas, trace } => {
            let program = sierra::read_json(&input)?;
            let bytecode_len =
                u64::try_from(casm::sierra_to_casm_with(&program, !no_gas)?.bytecode.len())?;
            let report = run::run_budget(
                &program,
                &entry,
                bytecode_len,
                &args,
                !no_gas,
                run::Observations { available_gas, trace },
            )?;
            println!("{}", serde_json::to_string_pretty(&report)?);
        }
        Command::Call(args) => call_function(args)?,
        Command::CodeRun { input } => {
            let input = serde_json::from_slice(&std::fs::read(&input)?)?;
            println!("{}", serde_json::to_string(&hc_oracle::code_run::run(&input)?)?);
        }
        Command::VmRun { sierra, casm, executable, output, entry } => {
            record(&sierra, &casm, &output, &entry, executable)?;
        }
        Command::Executable { sierra, output, entry } => assemble(&sierra, &output, &entry)?,
        Command::Simulate { sierra: input, entry, args, available_gas, trace } => {
            let report = hc_oracle::simulation::run_budget(
                &sierra::read_json(&input)?,
                &entry,
                &args,
                available_gas,
                trace,
            )?;
            println!("{}", serde_json::to_string(&report)?);
        }
        Command::Cert { sierra: input, output, draft, claims, entry_costs } => {
            let program = sierra::read_json(&input)?;
            let claims = match claims {
                ClaimsArg::Baseline => certificate::v1::Claims::Baseline,
                ClaimsArg::Registry => certificate::v1::Claims::Registry,
            };
            let cert = if draft {
                certificate::sierra_casm(&program)?
            } else {
                let config = entry_config(&program, entry_costs.as_deref(), &output)?;
                certificate::v1::sierra_casm_config(&program, claims, config)?
            };
            let cert = hc_core::to_canonical(&cert)?;
            write(&output, &(cert + "\n"))?;
        }
        Command::GasMeta { sierra: input, output, entry_costs } => {
            write_gas_meta(&input, &output, entry_costs.as_deref())?;
        }
        Command::GasCosts { sierra: input, output, entry_costs } => {
            write_gas_costs(&input, &output, entry_costs.as_deref())?;
        }
        Command::ClassGas { source, output } => write_class_gas(&source, &output)?,
        Command::ClassRun { source, calls, output } => write_class_run(&source, &calls, &output)?,
        Command::ClassChain { chains, output } => write_class_chain(&chains, &output)?,
        Command::Outline { list, output } => write_outline(&list, &output)?,
        Command::Syntax { list, output } => write_syntax(&list, &output)?,
        Command::StorageLayout { project, output } => {
            hc_oracle::layout::layouts(&project, &output)?;
        }
        Command::TypeSizes { sierra } => print_type_sizes(&sierra)?,
        Command::Signatures { sierra: input } => {
            let rows = hc_oracle::simulation::signatures(&sierra::read_json(&input)?)?;
            println!("{}", serde_json::to_string(&rows)?);
        }
        Command::Libfuncs { gas } => {
            println!("{}", serde_json::to_string_pretty(&libfuncs::ids(gas)?)?);
        }
        Command::Version => println!("cairo-lang {}", hc_oracle::UPSTREAM_VERSION),
    }
    Ok(())
}
