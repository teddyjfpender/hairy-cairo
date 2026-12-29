//! `hc`: the production compiler's command line.
//!
//! Sierra compilation has a Haskell twin in `hc-hs` with byte-identical output, which `hc-conform`
//! uses for differential testing. `compile` exits 3 when the program lies outside the supported
//! subset (conformance reports it as UNSUPPORTED, not as a failure), 1 on any other error. The
//! commands for users have the codes of `exit`.

mod calls;
mod certify;
mod checked;
mod class;
mod closed;
mod compare;
mod derive;
mod diff;
mod engine;
mod exit;
mod explain;
mod facts;
mod fresh;
mod gas;
mod help;
mod identity;
mod lines;
mod lir;
mod manifest;
mod names;
mod near;
mod op;
mod os;
mod output;
mod places;
mod problem;
mod process;
mod progress;
mod project;
mod report;
mod review;
mod run;
mod same;
mod scratch;
mod smt;
mod summary;
mod unique_json;
mod upgrade;
mod upstream;
mod words;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command as Process, ExitCode};

use anyhow::{Context, Result, anyhow};
use clap::error::{ContextKind, ContextValue, ErrorKind};
use clap::{CommandFactory, FromArgMatches, Parser, Subcommand};
use hc_core::CairoTarget;

use problem::{Code, Problem};

/// Exit status for a program outside the supported subset.
const EXIT_UNSUPPORTED: u8 = exit::UNKNOWN;

#[derive(Debug, Parser)]
#[command(name = "hc", version, about = "hairy-cairo compiler (experimental)")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Inspect, replay or verify evidence for a Starknet OS run.
    Os(os::Options),
    /// Compile a program or read a contract class, and report what is proved about it.
    Certify(certify::Options),
    /// Run a function in the official Cairo VM, and show its result or its panic.
    Run(run::Options),
    /// Show which source lines use the gas of Starknet Foundry tests, or compare versions.
    Gas(gas::Options),
    /// Propose patches that save gas in Starknet Foundry tests.
    Advise(gas::advise::Options),
    /// Limit the gas of an entry point of a contract, for all inputs.
    Bound(gas::bound::Options),
    /// Build native artifacts for an offline Scarb workspace.
    Build(project::Options),
    /// Validate a closed comparison against original Cairo bytes before emitting a bundle.
    CompileClosed {
        /// Original single-file source in the closed, unmetered comparison fragment.
        source: PathBuf,
        /// New bundle directory. No output is published on rejection.
        #[arg(short = 'o')]
        out: PathBuf,
        /// Independent semantic profile, required even if a certificate names one.
        #[arg(long)]
        target_cairo: CairoTarget,
        /// Select the native compiler or audit both stages of the upstream compiler.
        #[arg(long, value_enum, default_value_t = closed::Pipeline::Native)]
        pipeline: closed::Pipeline,
    },
    /// Replay the complete closed verification against an independently provided source.
    VerifyClosed {
        /// Candidate data artifacts with fixed names. No producer is run.
        bundle: PathBuf,
        #[arg(long)]
        against: PathBuf,
        #[arg(long)]
        target_cairo: CairoTarget,
        #[arg(long, value_enum, default_value_t = closed::Pipeline::Native)]
        pipeline: closed::Pipeline,
    },
    /// Construct an untrusted closed VM memory witness from a hint-free CASM file.
    ClosedWitness {
        casm: PathBuf,
        #[arg(short = 'o')]
        out: PathBuf,
    },
    /// Compile Sierra text or versioned JSON to the CASM artifact (`casm.json`), optionally writing the
    /// `hc-cert/sierra-casm/v1` certificate (canonical JSON).
    #[command(visible_alias = "compile-sierra")]
    Compile {
        /// Sierra source (.sierra or .sierra.json).
        sierra: PathBuf,
        /// Enforce metered Const gas by function-entry statement (JSON object).
        /// Strict verification requires a corresponding v2 cost table.
        #[arg(long, conflicts_with = "no_gas")]
        entry_costs: Option<PathBuf>,
        /// Add or change operations (docs/operation-workbench.md). The result is not Cairo, and no
        /// certificate can cover it.
        #[arg(long, value_name = "FILE", conflicts_with_all =
            ["no_gas", "cert_v1", "gas_meta", "claims", "require_complete"])]
        operations: Option<PathBuf>,
        /// Output CASM artifact.
        #[arg(short = 'o')]
        out: PathBuf,
        #[command(flatten)]
        options: Backend,
    },
    /// Compile Cairo through an explicit front end and optionally lower with this Rust backend.
    CompileCairo {
        /// A Cairo source file or project directory.
        source: PathBuf,
        /// Versioned Sierra JSON output. Use - for stdout.
        #[arg(short = 'o')]
        out: PathBuf,
        /// Native uses hc-hs. Upstream uses hc-oracle. Compare requires both to
        /// agree on Sierra after renumbering declarations, then emits native output.
        #[arg(long, value_enum, default_value_t = Frontend::Native)]
        frontend: Frontend,
        #[command(flatten)]
        source_options: SourceOptions,
        #[command(flatten)]
        options: Backend,
    },
    /// Make a contract or an off-chain program cheaper, and check each change.
    Optimize {
        /// With --contract a contract class, a Cairo file or a project. Otherwise a Cairo file or a
        /// project, or versioned Sierra JSON with --sierra.
        source: PathBuf,
        /// Write the new program, the inputs and the evidence to a new directory.
        #[arg(short = 'o', long, value_name = "DIR")]
        out: PathBuf,
        #[command(flatten)]
        options: engine::Options,
    },
    /// Check the output of `hc optimize` again, against a source that you choose.
    Verify {
        /// Directory written by hc optimize.
        bundle: PathBuf,
        /// The original, which you trust: a Cairo file or project, versioned Sierra JSON with --sierra,
        /// or with --contract a contract class.
        #[arg(long, value_name = "SOURCE")]
        against: PathBuf,
        /// Also compare the class file that you will declare with the verified program. Everything
        /// else in it must be as in the original class, which --against has to name.
        #[arg(long, value_name = "FILE", requires = "contract")]
        class: Option<PathBuf>,
        #[command(flatten)]
        options: engine::Options,
    },
    /// List what changed between two versions of a contract: entry points, ABI and size.
    Diff(diff::Options),
    /// Compare the behaviour of two versions of a contract.
    Same(same::Options),
    /// Check that the storage of a new version fits what the deployed one has written.
    UpgradeCheck(upgrade::Options),
    /// Join all comparisons of two versions in one page for a pull request.
    Review(review::Options),
    /// List what each entry point can do: storage, calls, events, and who may cause it.
    Facts(facts::Options),
    /// List how each entry point can fail, with the texts.
    Panics(facts::Options),
    /// Assemble structured CASM into bytecode and rendered hints. This does not verify optimizations.
    AssembleIr {
        /// Structured o2-casm/v0 document.
        path: PathBuf,
        /// Output CASM artifact.
        #[arg(short = 'o')]
        out: PathBuf,
    },
    /// Read versioned Sierra JSON or text and print canonical Sierra assembly.
    SierraText { path: PathBuf },
    /// Test a new or changed Sierra operation: its price, its results and its proof goal.
    Op(op::Options),
    /// Try a rewrite rule on many programs, or look for new ones with --mine.
    Rule(engine::lab::Options),
    /// Print section sizes of a textual Sierra program as compact JSON.
    SierraSections { path: PathBuf },
    /// Explain a code of an error, a code of a check or a word of a report.
    Explain(explain::Options),
    /// Decode one instruction word (decimal) and print it.
    Decode { word: String },
    /// Print the version and, with --json, the supported certification options.
    Version {
        /// Print a machine-readable description of this build.
        #[arg(long)]
        json: bool,
        /// Also locate the checker, oracle and contract runner and hash their files.
        #[arg(long, requires = "json")]
        tools: bool,
    },
}

#[derive(Debug, Clone, Copy, clap::ValueEnum)]
enum Frontend {
    Native,
    Upstream,
    Compare,
}

#[derive(Debug, clap::Args)]
struct SourceOptions {
    #[command(flatten)]
    proof: derive::Options,
    /// Compile a program that has warnings, and print them.
    #[arg(long)]
    allow_warnings: bool,
    /// The edition of a .cairo file, for example `2024_07`. The default is `2023_01`.
    #[arg(long, value_name = "NAME", value_parser = EDITIONS)]
    edition: Option<String>,
    /// Also write textual Sierra.
    #[arg(long)]
    text: Option<PathBuf>,
    /// Also generate CASM.
    #[arg(long)]
    casm: Option<PathBuf>,
    /// Bind a function-entry cost map to this exact Sierra lowering.
    #[arg(long, requires = "casm", conflicts_with = "no_gas")]
    entry_costs: Option<PathBuf>,
    #[command(flatten)]
    lir: lir::Options,
}

#[derive(Debug, clap::Args)]
struct Backend {
    /// Cairo lowering and metadata profile (2.22.0).
    #[arg(long, value_name = "VERSION")]
    target_cairo: Option<CairoTarget>,
    /// Compile unmetered Sierra (also disables automatic withdrawals in Cairo).
    #[arg(long)]
    no_gas: bool,
    /// Output a v1 certificate for the CASM.
    #[arg(long = "cert-v1")]
    cert_v1: Option<PathBuf>,
    /// Also write structured CASM for the optimizer.
    #[arg(long = "o2-ir")]
    o2_ir: Option<PathBuf>,
    /// Write this compiler's solved gas amounts, bound to the input bytes.
    #[arg(long, conflicts_with = "no_gas")]
    gas_meta: Option<PathBuf>,
    /// Which statements to claim. Defaults to baseline on Sierra, registry on Cairo.
    #[arg(long, value_enum)]
    claims: Option<ClaimsArg>,
    #[command(flatten)]
    policy: checked::Policy,
}

#[derive(Debug, Clone, Copy, clap::ValueEnum)]
enum ClaimsArg {
    Baseline,
    Registry,
}

/// Why `compile` stopped.
enum Failure {
    Unsupported(String),
    Other(anyhow::Error),
}

impl Failure {
    /// The same for a command with a report. What it does not support has the exit code for unknown.
    fn error(self) -> anyhow::Error {
        match self {
            Self::Unsupported(reason) => {
                Problem { code: Code::Unsupported, reason, next: None }.into()
            }
            Self::Other(error) => error,
        }
    }
}

impl From<anyhow::Error> for Failure {
    fn from(e: anyhow::Error) -> Self {
        Self::Other(e)
    }
}

/// A front end ran and said no. `message` is its own text.
#[derive(Debug)]
struct Rejected {
    command: &'static str,
    status: std::process::ExitStatus,
    message: String,
}

impl std::fmt::Display for Rejected {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} failed ({}): {}", self.command, self.status, self.message)
    }
}

impl std::error::Error for Rejected {}

/// What a front end says when it stops.
fn refused(command: &'static str, output: &std::process::Output) -> Failure {
    let message = String::from_utf8_lossy(&output.stderr).trim().to_owned();
    if output.status.code() == Some(i32::from(EXIT_UNSUPPORTED)) {
        return Failure::Unsupported(message);
    }
    Failure::Other(Rejected { command, status: output.status, message }.into())
}

struct FrontInput {
    bytes: Vec<u8>,
    sources: Vec<PathBuf>,
    /// The warnings of the front end, in its own words.
    warnings: Vec<String>,
}

impl FrontInput {
    /// Show the warnings to the user of a command that has no report of its own.
    fn warn(&self) {
        for warning in &self.warnings {
            eprintln!("{warning}");
        }
    }
}

/// The editions of Cairo 2.22.0. The first one is the default of the official compiler for a file
/// without a manifest.
const EDITIONS: [&str; 5] = ["2023_01", "2023_10", "2023_11", "2024_07", "2025_12"];
/// The edition of a new project from `scarb new`.
const NEWEST: &str = EDITIONS[EDITIONS.len() - 1];

/// How a front end reads a program.
#[derive(Clone, Copy)]
struct Reading<'a> {
    gas: bool,
    target: CairoTarget,
    /// Compile a program that has warnings, as Scarb does.
    allow_warnings: bool,
    /// The edition of a file without a manifest. The official compiler uses the first one.
    edition: Option<&'a str>,
    /// What Scarb says about one target.
    metadata: Option<&'a Path>,
}

impl Reading<'_> {
    /// Refuse a program that has warnings, as `cairo-compile` does.
    const fn strict(gas: bool, target: CairoTarget) -> Self {
        Self { gas, target, allow_warnings: false, edition: None, metadata: None }
    }

    /// Accept a program that has warnings. They say nothing about the correctness of the output.
    const fn lenient(gas: bool, target: CairoTarget) -> Self {
        Self { allow_warnings: true, ..Self::strict(gas, target) }
    }
}

fn tool(var: &str, command: &str) -> PathBuf {
    std::env::var_os(var).map_or_else(
        || {
            if let Ok(mut sibling) = std::env::current_exe() {
                sibling.set_file_name(command);
                if sibling.is_file() {
                    return sibling;
                }
            }
            PathBuf::from(command)
        },
        PathBuf::from,
    )
}

fn oracle() -> PathBuf {
    tool("HC_ORACLE", "hc-oracle")
}

/// Invoke only the requested front end. Neither the oracle nor hc-hs is linked into hc.
fn frontend_bytes(
    source: &Path,
    mode: Frontend,
    reading: &Reading<'_>,
    capture: Option<&lir::Capture<'_>>,
) -> Result<FrontInput, Failure> {
    let target = reading.target;
    let (var, command, subcommand) = match mode {
        Frontend::Native => ("HC_HS", "hc-hs", "compile-cairo"),
        Frontend::Upstream => ("HC_ORACLE", "hc-oracle", "compile"),
        Frontend::Compare => {
            let mut native = frontend_bytes(source, Frontend::Native, reading, capture)?;
            let upstream = frontend_bytes(source, Frontend::Upstream, reading, None)?;
            compare::require_match(&native.bytes, &upstream.bytes).with_context(|| {
                format!("OBL-FRONTEND: native and Cairo {target} Sierra comparison failed")
            })?;
            for path in [tool("HC_HS", "hc-hs"), oracle()] {
                if path.is_file() {
                    native.sources.push(path);
                }
            }
            return Ok(native);
        }
    };
    let exe = if matches!(mode, Frontend::Upstream) { oracle() } else { tool(var, command) };
    if matches!(mode, Frontend::Upstream) {
        let version = process::output(Process::new(&exe).arg("version"))
            .with_context(|| format!("cannot run {command} (set {var})"))?;
        if !version.status.success()
            || version.stdout.trim_ascii() != format!("cairo-lang {target}").as_bytes()
        {
            return Err(anyhow!("expected cairo-lang {target} from hc-oracle").into());
        }
    }
    let mut proc = Process::new(&exe);
    proc.arg(subcommand)
        .arg(std::path::absolute(source).context("resolving Cairo input")?)
        .args(["-o", "-"]);
    if matches!(mode, Frontend::Native) {
        proc.arg("--with-sources").args(["--target-cairo", target.version()]);
        if let Some(path) = reading.metadata {
            proc.env("HC_SCARB_METADATA", path);
        }
        if let Some(capture) = capture {
            capture.request(&mut proc);
        }
    }
    if !reading.gas {
        proc.arg("--no-gas");
    }
    if reading.allow_warnings {
        proc.arg("--allow-warnings");
    }
    if let Some(edition) = reading.edition {
        proc.args(["--edition", edition]);
    }
    let output =
        process::output(&mut proc).with_context(|| format!("cannot run {command} (set {var})"))?;
    if !output.status.success() {
        return Err(refused(command, &output));
    }
    let mut sources = vec![source.to_path_buf()];
    let messages = String::from_utf8_lossy(&output.stderr);
    let native = matches!(mode, Frontend::Native);
    // The official compiler shows the line of each warning below it.
    let warnings = messages
        .lines()
        .filter(|line| !native || line.starts_with("warning: "))
        .map(str::to_owned)
        .collect();
    if native {
        let report = output
            .stderr
            .split(|&b| b == b'\n')
            .find_map(|line| line.strip_prefix(b"hc-sources "))
            .context("hc-hs omitted the native source list")?;
        let files: Vec<PathBuf> =
            serde_json::from_slice(report).context("hc-hs returned invalid source paths")?;
        sources.extend(files);
    }
    Ok(FrontInput { bytes: output.stdout, sources, warnings })
}

fn compile_cairo(
    source: &Path,
    out: &Path,
    frontend: Frontend,
    source_options: &SourceOptions,
    options: &Backend,
) -> Result<(), Failure> {
    options.policy.validate(options)?;
    let text = source_options.text.as_deref();
    let casm = source_options.casm.as_deref();
    let cert = options.cert_v1.as_deref();
    let meta = options.gas_meta.as_deref();
    let ir = options.o2_ir.as_deref();
    if casm.is_none()
        && (cert.is_some()
            || ir.is_some()
            || meta.is_some()
            || options.claims.is_some()
            || options.policy.require_complete)
    {
        return Err(anyhow!(
            "backend options including --cert-v1 and --require-complete require --casm"
        )
        .into());
    }
    let target = options.target_cairo.unwrap_or(CairoTarget::DEFAULT);
    let proof_input = source_options.proof.snapshot(source)?;
    let capture = source_options.lir.capture(frontend, options)?;
    let reading = Reading {
        allow_warnings: source_options.allow_warnings,
        edition: source_options.edition.as_deref(),
        ..Reading::strict(!options.no_gas, target)
    };
    let input = frontend_bytes(source, frontend, &reading, capture.as_ref())?;
    input.warn();
    let FrontInput { bytes, mut sources, .. } = input;
    sources.extend(source_options.entry_costs.iter().cloned());
    options.policy.protect(&mut sources);
    if matches!(frontend, Frontend::Upstream) && options.policy.require_complete {
        let oracle = oracle();
        if oracle.is_file() {
            sources.push(oracle);
        }
    }
    let program = hc_sierra::parse_json(&bytes).map_err(|e| anyhow!("{e}"))?;
    let mut files = match casm {
        Some(dst) => compile(
            &bytes,
            &program,
            dst,
            options,
            ClaimsArg::Registry,
            source_options.entry_costs.as_deref(),
        )?,
        None => Vec::new(),
    };
    if let Some(capture) = capture {
        files.extend(capture.collect(&bytes, &program, target, !options.no_gas)?);
    }
    if let Some(src) = proof_input {
        let receipt = source_options.prove(&src, &bytes, options, target, &files)?;
        if std::fs::read(source).context("rechecking source")? != src {
            return Err(anyhow!("source changed during compilation").into());
        }
        files.push(receipt);
    }
    if let Some(path) = text {
        files.push((path.to_owned(), hc_sierra::render(&program).into_bytes()));
    }
    let root = (!matches!(frontend, Frontend::Native) && source.is_dir()).then_some(source);
    if out == Path::new("-") {
        use std::io::Write;
        options.policy.publish(&sources, files, root)?;
        std::io::stdout().lock().write_all(&bytes).context("writing Sierra JSON")?;
    } else {
        files.push((out.to_path_buf(), bytes));
        options.policy.publish(&sources, files, root)?;
    }
    Ok(())
}

/// Whether a file belongs to the core library that `HC_CORELIB` names. Without this variable `hc-hs`
/// reads no files of a core library.
fn corelib(path: &Path) -> bool {
    let set = std::env::var_os("HC_CORELIB").and_then(|dir| Path::new(&dir).canonicalize().ok());
    set.is_some_and(|dir| path.starts_with(dir))
}

fn canonical(value: &serde_json::Value) -> Result<Vec<u8>> {
    Ok((hc_core::to_canonical(value)? + "\n").into_bytes())
}

fn lower(
    program: &hc_sierra::SierraProgram,
    gas: bool,
    entries: Option<&BTreeMap<usize, i64>>,
) -> Result<hc_compile::CompiledProgram, Failure> {
    let result = match entries {
        Some(costs) => hc_compile::compile_with_entry_costs(program, costs),
        None => hc_compile::compile_with_gas(program, gas),
    };
    result.map_err(|e| {
        if e.is_unsupported() {
            Failure::Unsupported(e.to_string())
        } else {
            Failure::Other(anyhow!("{e}"))
        }
    })
}

fn compile(
    bytes: &[u8],
    program: &hc_sierra::SierraProgram,
    out: &Path,
    options: &Backend,
    default_claims: ClaimsArg,
    entry_costs: Option<&Path>,
) -> Result<Vec<output::Artifact>, Failure> {
    let strict = options.policy.require_complete;
    let target = options.target_cairo.unwrap_or(CairoTarget::DEFAULT);
    let claims =
        options.claims.unwrap_or(if strict { ClaimsArg::Registry } else { default_claims });
    if matches!(claims, ClaimsArg::Baseline)
        && (options.cert_v1.is_some() || options.claims.is_some())
        && program.libfuncs.iter().any(|d| d.long.generic == "enum_match_v2")
    {
        return Err(Failure::Unsupported("enum_match_v2 requires registry claims".into()));
    }
    let entries = if let Some(path) = entry_costs {
        if !strict && (options.cert_v1.is_some() || options.claims.is_some()) {
            return Err(
                anyhow!("entry cost certificates require --require-complete and --costs").into()
            );
        }
        let input = std::fs::read_to_string(path)
            .with_context(|| format!("reading entry costs from {}", path.display()))?;
        Some(
            hc_core::entry::parse(&input)
                .map_err(anyhow::Error::msg)
                .context("invalid --entry-costs")?,
        )
    } else {
        None
    };
    let compiled = lower(program, !options.no_gas, entries.as_ref())?;
    let artifact = hc_compile::certificate::casm_artifact(&compiled, "hc 0.0.0")
        .map_err(|e| anyhow!("{e}"))?;
    let ir = if options.o2_ir.is_some() {
        Some(
            hc_compile::ir::o2_document(program, &compiled, !options.no_gas)
                .map_err(Failure::Unsupported)?,
        )
    } else {
        None
    };
    let certificate = if strict || options.cert_v1.is_some() {
        let claims = match claims {
            ClaimsArg::Baseline => hc_compile::certificate::Claims::Baseline,
            ClaimsArg::Registry => hc_compile::certificate::Claims::Registry,
        };
        let cert = hc_compile::certificate::v1_for(target, program, &compiled, claims)
            .map_err(|e| anyhow!("{e}"))?;
        if strict {
            checked::require_complete(program, &cert)?;
        }
        Some(canonical(&cert)?)
    } else {
        None
    };
    let metadata = if options.gas_meta.is_some() || (strict && !options.no_gas) {
        Some(canonical(&hc_compile::certificate::gas_meta_for(target, program, &compiled, bytes))?)
    } else {
        None
    };
    let ir_bytes = ir.as_ref().map(canonical).transpose()?;
    let mut casm = serde_json::to_vec(&artifact).map_err(anyhow::Error::from)?;
    casm.push(b'\n');
    let mut files = Vec::new();
    if strict {
        if let Some(doc) = &ir {
            let rebuilt =
                hc_compile::ir::assemble_o2(doc, "hc 0.0.0").map_err(anyhow::Error::msg)?;
            if rebuilt != artifact {
                return Err(anyhow!("structured CASM round-trip differs from lowering").into());
            }
        }
        let evidence = checked::Evidence {
            sierra: bytes,
            casm: &casm,
            cert: certificate.as_deref().context("missing registry certificate")?,
            meta: metadata.as_deref(),
            ir: ir_bytes.as_deref(),
        };
        let receipt = options.policy.check(&evidence, entries.as_ref(), target)?;
        if let Some(path) = &options.policy.receipt {
            files.push((path.clone(), receipt));
        }
    }
    files.push((out.to_owned(), casm));
    for (dst, data) in
        [(&options.o2_ir, ir_bytes), (&options.gas_meta, metadata), (&options.cert_v1, certificate)]
    {
        if let (Some(path), Some(data)) = (dst, data) {
            files.push((path.clone(), data));
        }
    }
    Ok(files)
}

fn read(path: &Path) -> Result<Vec<u8>> {
    std::fs::read(path).with_context(|| format!("reading {}", path.display()))
}

fn execute(command: Command) -> Result<(), Failure> {
    match command {
        // `main` runs these commands, because they have exit codes of their own.
        Command::Certify(_)
        | Command::Run(_)
        | Command::Gas(_)
        | Command::Advise(_)
        | Command::Bound(_)
        | Command::Diff(_)
        | Command::Same(_)
        | Command::UpgradeCheck(_)
        | Command::Review(_)
        | Command::Facts(_)
        | Command::Panics(_)
        | Command::Op(_)
        | Command::Rule(_)
        | Command::Explain(_)
        | Command::Optimize { .. }
        | Command::Verify { .. } => {}
        Command::Os(options) => os::run(&options)?,
        Command::Build(options) => project::run(&options)?,
        Command::CompileClosed { source, out, target_cairo, pipeline } => {
            closed::process(&source, &out, target_cairo, pipeline, false)?;
        }
        Command::VerifyClosed { against, bundle, target_cairo, pipeline } => {
            closed::process(&against, &bundle, target_cairo, pipeline, true)?;
        }
        Command::ClosedWitness { casm, out } => {
            let input = std::fs::read(&casm).context("reading closed CASM")?;
            let witness = hc_compile::execution::closed(&input).map_err(anyhow::Error::msg)?;
            output::write(&[casm], vec![(out, canonical(&witness)?)], &[])?;
        }
        Command::Compile { sierra, out, entry_costs, operations: Some(file), options } => {
            op::compile(&sierra, &file, entry_costs.as_deref(), &out, options.o2_ir)?;
        }
        Command::Compile { sierra, out, entry_costs, operations: None, options } => {
            options.policy.validate(&options)?;
            let bytes = read(&sierra)?;
            let program = if options.policy.require_complete {
                hc_sierra::parse_json(&bytes)
                    .map_err(|e| anyhow!("--require-complete needs versioned Sierra JSON: {e}"))?
            } else {
                hc_sierra::read_program(&bytes).map_err(|e| anyhow!("{e}"))?
            };
            let files = compile(
                &bytes,
                &program,
                &out,
                &options,
                ClaimsArg::Baseline,
                entry_costs.as_deref(),
            )?;
            let mut sources = vec![sierra];
            sources.extend(entry_costs);
            options.policy.protect(&mut sources);
            options.policy.publish(&sources, files, None)?;
        }
        Command::CompileCairo { source, out, frontend, source_options, options } => {
            compile_cairo(&source, &out, frontend, &source_options, &options)?;
        }
        Command::AssembleIr { path, out } => {
            let bytes = read(&path)?;
            let ir = serde_json::from_slice(&bytes).context("invalid CASM JSON")?;
            let casm = hc_compile::ir::assemble_o2(&ir, "hc 0.0.0").map_err(|e| anyhow!("{e}"))?;
            let data = serde_json::to_string(&casm).map_err(anyhow::Error::from)? + "\n";
            output::write(&[path], vec![(out, data.into_bytes())], &[])?;
        }
        Command::SierraText { path } => {
            let bytes = read(&path)?;
            let p = hc_sierra::read_program(&bytes).map_err(|e| anyhow!("{e}"))?;
            print!("{}", hc_sierra::render(&p));
        }
        Command::SierraSections { path } => {
            let text = std::fs::read_to_string(&path)
                .with_context(|| format!("reading {}", path.display()))?;
            let program = hc_sierra::parse(&text).map_err(anyhow::Error::from)?;
            let sections = BTreeMap::from([
                ("functions", program.functions.len()),
                ("libfuncs", program.libfuncs.len()),
                ("statements", program.statements.len()),
                ("types", program.types.len()),
            ]);
            println!("{}", serde_json::to_string(&sections).map_err(anyhow::Error::from)?);
        }
        Command::Decode { word } => {
            let word: u128 = word.parse().with_context(|| format!("`{word}` is not a word"))?;
            let instruction = hc_casm::decode(word).map_err(|err| anyhow!("{err}"))?;
            println!("{instruction:?}");
        }
        Command::Version { json: false, .. } => version(),
        Command::Version { json: true, tools } => println!("{}", identity::version(tools)),
    }
    Ok(())
}

fn version() {
    println!(
        "hc 0.0.0 (experimental Sierra->CASM compiler, Sierra v1, upstream cairo-lang {}, target 2.22.0)\ncommit {}",
        CairoTarget::DEFAULT,
        identity::commit()
    );
}

/// What to do about an error in the arguments of `page`, the command with its subcommand.
fn correct(error: &clap::Error, page: &str, arguments: &[String]) -> String {
    let text = |kind| match error.get(kind) {
        Some(ContextValue::String(text)) => Some(text.clone()),
        Some(ContextValue::Strings(all)) => all.first().cloned(),
        _ => None,
    };
    let lists = format!("`hc {page} --help` lists the arguments");
    // The parser also suggests names that have little in common with the word.
    let meant = |given, name| {
        let (Some(given), Some(name)) = (text(given), text(name)) else { return lists.clone() };
        let [word, close] = [&given, &name].map(|text| text.trim_start_matches('-'));
        near::nearest(word, [close])
            .map_or_else(|| lists.clone(), |_| format!("use {name}, if you mean this one. {lists}"))
    };
    match error.kind() {
        ErrorKind::InvalidSubcommand if page.is_empty() || !help::is_command(page) => {
            let all = "`hc --help` lists the commands";
            if Path::new(page).exists() {
                let path = process::word(page);
                return format!(
                    "put a command before the path, such as `hc run {path}` or `hc certify {path}`. {all}"
                );
            }
            near::nearest(page, help::names())
                .map_or_else(|| all.to_owned(), |name| format!("use `hc {name}`, if you mean this one. {all}"))
        }
        // A word before another command is taken for the path.
        _ if page == "gas" && arguments.get(1).is_some_and(|word| near::nearest(word, ["diff"]).is_some()) => {
            "use `hc gas diff OLD NEW` to compare two versions. `hc gas diff --help` lists the arguments".into()
        }
        ErrorKind::UnknownArgument => meant(ContextKind::InvalidArg, ContextKind::SuggestedArg),
        ErrorKind::InvalidValue => meant(ContextKind::InvalidValue, ContextKind::SuggestedValue),
        ErrorKind::MissingRequiredArgument => help::example(page, arguments)
            .map_or(lists.clone(), |line| format!("write it like this: `{line}`. {lists}")),
        _ => lists,
    }
}

/// Print an error in the arguments. It is JSON if the caller wants JSON, and help is not an error.
fn usage(error: &clap::Error) -> ExitCode {
    let arguments: Vec<String> =
        std::env::args_os().skip(1).map(|word| word.to_string_lossy().into_owned()).collect();
    let as_json = arguments.iter().any(|argument| argument == "--json");
    let overview = error.kind() == ErrorKind::DisplayHelpOnMissingArgumentOrSubcommand;
    if !error.use_stderr() || overview && !as_json {
        error.exit();
    }
    let command = arguments.first().map_or("", String::as_str);
    // `hc gas diff` has arguments of its own.
    let part = arguments.get(1).filter(|word| command == "gas" && *word == "diff");
    let page = part.map_or_else(|| command.to_owned(), |_| format!("{command} diff"));
    let text = error.to_string();
    // The names of missing arguments follow on lines of their own.
    let lines: Vec<&str> = text.lines().take_while(|line| !line.is_empty()).collect();
    let reason = if as_json {
        lines.iter().map(|line| line.trim()).collect::<Vec<_>>().join(" ")
    } else {
        lines.join("\n")
    };
    let reason = reason.trim_start_matches("error: ").to_owned();
    let problem = Problem::new(Code::Usage, reason, correct(error, &page, &arguments));
    problem::print(command, as_json, exit::ERROR, &problem.into())
}

fn main() -> ExitCode {
    let matches = help::grouped(Cli::command()).try_get_matches();
    let command = match matches.and_then(|matches| Cli::from_arg_matches(&matches)) {
        Ok(cli) => cli.command,
        Err(error) => return usage(&error),
    };
    // The single steps are short, or parts of other programs.
    if let Some(name) = std::env::args().nth(1).and_then(|name| help::reporting(&name)) {
        progress::watch(name);
    }
    match &command {
        Command::Certify(options) => return certify::run(options),
        Command::Run(options) => return run::run(options),
        Command::Gas(options) => return gas::run(options),
        Command::Advise(options) => return gas::advise::run(options),
        Command::Bound(options) => return gas::bound::run(options),
        Command::Diff(options) => return diff::run(options),
        Command::Same(options) => return same::run(options),
        Command::UpgradeCheck(options) => return upgrade::run(options),
        Command::Review(options) => return review::run(options),
        Command::Facts(options) => return facts::run(options, facts::View::Facts),
        Command::Panics(options) => return facts::run(options, facts::View::Panics),
        Command::Op(options) => return op::run(options),
        Command::Rule(options) => return engine::lab::run(options),
        Command::Explain(options) => return explain::run(options),
        Command::Optimize { source, out, options } => {
            return engine::run(source, out, options, engine::Mode::Build);
        }
        Command::Verify { bundle, against, class, options } => {
            return engine::run(against, bundle, options, engine::Mode::Verify(class.as_deref()));
        }
        _ => {}
    }
    // The single steps have the codes of their twin hc-hs.
    match execute(command) {
        Ok(()) => ExitCode::SUCCESS,
        Err(Failure::Unsupported(why)) => {
            eprintln!("{why}");
            ExitCode::from(EXIT_UNSUPPORTED)
        }
        Err(Failure::Other(e)) => problem::print("", false, 1, &e),
    }
}

#[cfg(test)]
mod tests {
    use clap::CommandFactory;

    /// A release build does not look for two options or groups with one name.
    #[test]
    fn the_command_line_is_consistent() {
        super::Cli::command().debug_assert();
    }
}
